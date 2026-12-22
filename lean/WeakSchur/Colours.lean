import WeakSchur.Lower

/-! # Block colourings with more than two colours (Theorem 4 of the paper)

The colours are `0, 1, …, n`, so there are `n + 1` of them. Colour `i + 1` gets a small block of
`s i` integers near `1` and a long block `[a i, a (i+1) - 1]`; colour `0` gets the rest below `a 0`. -/

open Finset

namespace WeakSchur

/-- `k` distinct positive integers of one colour with sum `≤ N` of the same colour, any colours. -/
def MonoC {C : Type*} (k N : ℕ) (χ : ℕ → C) : Prop :=
  ∃ S : Finset ℕ, S.card = k ∧ 0 ∉ S ∧ ∑ x ∈ S, x ≤ N ∧ ∀ x ∈ S, χ x = χ (∑ y ∈ S, y)

/-- Integers used by the small blocks before block `i`. -/
def pre (s : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range i, s j

/-- The starting points of the long blocks. -/
def start (k n : ℕ) (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => k * (k + 1) / 2 + k * pre s n
  | i + 1 => s i * pre s i + s i * (s i + 1) / 2 + (k - s i) * start k n s i
      + (k - s i) * (k - s i - 1) / 2

/-- `k` distinct integers, each in `[p+1, p+s]` or at least `a`, have a large sum. -/
lemma block_sum_ge {k s p a : ℕ} (hs : s < k) (hpa : p + s ≤ a) (S : Finset ℕ) (hc : S.card = k)
    (h : ∀ x ∈ S, (p < x ∧ x ≤ p + s) ∨ a ≤ x) :
    s * p + s * (s + 1) / 2 + (k - s) * a + (k - s) * (k - s - 1) / 2 ≤ ∑ x ∈ S, x := by
  classical
  have hp := sum_filter_add_sum_filter_not S (fun x => x ≤ p + s) (fun x => x)
  have hq := card_filter_add_card_filter_not (s := S) (fun x => x ≤ p + s)
  set A := S.filter (fun x => x ≤ p + s)
  set C := S.filter (fun x => ¬ x ≤ p + s)
  have hA1 : ∀ x ∈ C, a ≤ x := by
    intro x hx
    have := mem_filter.1 hx
    rcases h x this.1 with h | h
    · exact absurd h.2 this.2
    · exact h
  -- the elements of `A` that lie in the small block or equal `a = p + s`
  have hA2 : ∀ x ∈ A, p + 1 ≤ x ∨ s = 0 := by
    intro x hx
    have := mem_filter.1 hx
    rcases h x this.1 with h | h
    · left; omega
    · by_cases h0 : s = 0
      · right; exact h0
      · left; omega
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · -- no small block
    have hall : ∀ x ∈ S, a ≤ x := by
      intro x hx
      rcases h x hx with h | h
      · omega
      · exact h
    have h1 := sum_ge k S a hc hall
    have h2 := two_tri' k
    simp only [Nat.sub_zero, zero_mul, Nat.zero_div, zero_add]
    nlinarith
  have hA3 : ∀ x ∈ A, p + 1 ≤ x := fun x hx => (hA2 x hx).resolve_right (by omega)
  have hAs : A.card ≤ s := by
    have : A ⊆ Icc (p + 1) (p + s) := fun x hx => mem_Icc.2 ⟨hA3 x hx, (mem_filter.1 hx).2⟩
    have := card_le_card this
    rw [Nat.card_Icc] at this; omega
  have a1 := sum_ge _ A (p + 1) rfl hA3
  have a2 := sum_ge _ C a rfl hA1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hAs
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hs
  have hCc : C.card = d + t + 1 := by omega
  rw [hCc] at a2
  simp only [Nat.add_sub_cancel] at a2
  have e : k - s = t + 1 := by omega
  rw [e]
  have h1 := two_tri s
  have h3 := two_tri' (t + 1)
  simp only [Nat.add_sub_cancel] at h3 ⊢
  have a1' : 2 * A.card * p + A.card * (A.card + 1) ≤ 2 * ∑ x ∈ A, x := by
    rcases hn : A.card with _ | n
    · simp
    · rw [hn] at a1; simp only [Nat.add_sub_cancel] at a1; nlinarith
  have hgoal : 2 * (s * p) + s * (s + 1) + 2 * ((t + 1) * a) + (t + 1) * t ≤ 2 * ∑ x ∈ S, x := by
    rw [← hp, hd]
    have : d * (2 * p + (A.card + d + A.card)) ≤ d * (2 * a) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  omega

section

variable {k n : ℕ} {s : ℕ → ℕ}

lemma pre_mono (s : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : pre s i ≤ pre s j :=
  sum_le_sum_of_subset (range_mono h)

lemma pre_succ (s : ℕ → ℕ) (i : ℕ) : pre s (i + 1) = pre s i + s i := sum_range_succ _ _

lemma start_step (hs : ∀ i, s i < k) (i : ℕ) : start k n s i ≤ start k n s (i + 1) := by
  have h1 : 1 ≤ k - s i := by have := hs i; omega
  have h2 := Nat.mul_le_mul_right (start k n s i) h1
  rw [start]; omega

lemma start_mono (hs : ∀ i, s i < k) : Monotone (start k n s) :=
  monotone_nat_of_le_succ (start_step hs)

lemma pre_lt_start (hk : 1 ≤ k) (hs : ∀ i, s i < k) (i : ℕ) : pre s n < start k n s i := by
  have h0 : pre s n < start k n s 0 := by
    have h1 := two_tri k
    have h2 : 0 < k * (k + 1) := Nat.mul_pos hk (by omega)
    have h3 := Nat.le_mul_of_pos_left (pre s n) hk
    rw [start]; omega
  exact h0.trans_le (start_mono hs (Nat.zero_le i))

/-- The block colouring. -/
noncomputable def blockCol (k n : ℕ) (s : ℕ → ℕ) (x : ℕ) : ℕ := by
  classical
  exact if x ≤ pre s n then Nat.findGreatest (fun i => pre s i < x) n + 1
    else ((range n).filter fun i => start k n s i ≤ x).card

lemma blockCol_large (hs : ∀ i, s i < k) {x i : ℕ} (hx : pre s n < x) (hi : i < n) :
    i < blockCol k n s x ↔ start k n s i ≤ x := by
  classical
  unfold blockCol
  rw [ite_eq_right (by omega)]
  have key : ∃ m ≤ n, ∀ j < n, start k n s j ≤ x ↔ j < m := by
    by_cases h : ∃ j, j < n ∧ x < start k n s j
    · refine ⟨Nat.find h, (Nat.find_spec h).1.le, fun j hj => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
      · by_contra hc
        have := start_mono (n := n) hs (not_lt.1 hc)
        have := (Nat.find_spec h).2
        omega
      · have := Nat.find_min h h1
        by_contra hc; exact this ⟨hj, by omega⟩
    · push Not at h
      exact ⟨n, le_rfl, fun j hj => ⟨fun _ => hj, fun _ => h j hj⟩⟩
  obtain ⟨m, hm, hmj⟩ := key
  have : (range n).filter (fun i => start k n s i ≤ x) = range m := by
    ext j; simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact (hmj j h1).1 h2
    · intro h1; exact ⟨by omega, (hmj j (by omega)).2 h1⟩
  rw [this, card_range, hmj i hi]

lemma blockCol_le (x : ℕ) (hx : pre s n < x) : blockCol k n s x ≤ n := by
  classical
  unfold blockCol
  rw [ite_eq_right (by omega)]
  exact (card_filter_le _ _).trans (by rw [card_range])

lemma blockCol_small {x : ℕ} (h1 : 1 ≤ x) (hx : x ≤ pre s n) :
    ∃ i < n, blockCol k n s x = i + 1 ∧ pre s i < x ∧ x ≤ pre s i + s i := by
  classical
  unfold blockCol
  rw [ite_eq_left hx]
  set i := Nat.findGreatest (fun i => pre s i < x) n with hi
  have h0 : pre s 0 < x := by simp [pre]; omega
  have hP : pre s i < x := Nat.findGreatest_spec (P := fun i => pre s i < x) (Nat.zero_le n) h0
  have hin : i ≤ n := Nat.findGreatest_le n
  have hin' : i ≠ n := by rintro e; rw [e] at hP; omega
  refine ⟨i, by omega, rfl, hP, ?_⟩
  rw [← pre_succ]
  by_contra hc
  exact Nat.findGreatest_is_greatest (P := fun i => pre s i < x) (n := n) (k := i + 1)
    (by omega) (by omega) (by omega)

/-- **Theorem 4.** With `n + 1` colours there is a colouring without a monochromatic solution up to
`start k n s n - 1`, for all sizes `s i < k` of the small blocks. -/
theorem block_colouring (hk : 1 ≤ k) (hs : ∀ i, s i < k) :
    ∃ χ : ℕ → ℕ, (∀ x, 1 ≤ x → χ x ≤ n) ∧ ¬ MonoC k (start k n s n - 1) χ := by
  classical
  refine ⟨blockCol k n s, fun x hx => ?_, ?_⟩
  · rcases le_or_gt x (pre s n) with h | h
    · obtain ⟨i, hi, e, _⟩ := blockCol_small (k := k) hx h
      rw [e]; exact hi
    · exact blockCol_le x h
  rintro ⟨S, hc, h0, hN, hχ⟩
  have h1 : ∀ x ∈ S, 1 ≤ x := fun x hx => Nat.one_le_iff_ne_zero.2 fun h => h0 (h ▸ hx)
  have hpos := pre_lt_start (n := n) hk hs n
  set y := ∑ x ∈ S, x with hy
  -- the sum is beyond the small blocks or has positive colour; look at its colour
  rcases hcol : blockCol k n s y with _ | i
  · -- colour 0: all summands are above the small blocks
    have hall : ∀ x ∈ S, pre s n + 1 ≤ x := by
      intro x hx
      by_contra hc'
      obtain ⟨j, _, e, _⟩ := blockCol_small (k := k) (h1 x hx) (show x ≤ pre s n by omega)
      have := hχ x hx
      omega
    have h2 := sum_ge k S (pre s n + 1) hc hall
    have h3 : start k n s 0 ≤ y := by
      have h4 := two_tri k
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at h2
      rw [start]; nlinarith
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · omega
    · have h5 := pre_lt_start (n := n) hk hs 0
      have := (blockCol_large hs (show pre s n < y by omega) hn).2 h3
      omega
  · -- colour `i + 1`
    have hin : i < n := by
      rcases le_or_gt y (pre s n) with h | h
      · have hy1 : 1 ≤ y := by
          obtain ⟨x, hx⟩ : S.Nonempty := card_pos.1 (by omega)
          exact (h1 x hx).trans (single_le_sum (f := fun x => x) (by simp) hx)
        obtain ⟨j, hj, e, _⟩ := blockCol_small (k := k) hy1 h
        omega
      · have := blockCol_le (k := k) (s := s) y h; omega
    have hall : ∀ x ∈ S, (pre s i < x ∧ x ≤ pre s i + s i) ∨ start k n s i ≤ x := by
      intro x hx
      have e := hχ x hx
      rw [hcol] at e
      rcases le_or_gt x (pre s n) with h | h
      · obtain ⟨j, hj, e', h2, h3⟩ := blockCol_small (k := k) (h1 x hx) h
        have : j = i := by omega
        subst this; exact Or.inl ⟨h2, h3⟩
      · right; exact (blockCol_large hs h hin).1 (by omega)
    have hpa : pre s i + s i ≤ start k n s i := by
      rw [← pre_succ]
      exact (pre_mono s hin).trans (pre_lt_start hk hs i).le
    have h2 := block_sum_ge (hs i) hpa S hc hall
    have h3 : start k n s (i + 1) ≤ y := by rw [start]; exact h2
    have h4 := pre_lt_start (n := n) hk hs (i + 1)
    rcases Nat.lt_or_ge (i + 1) n with h5 | h5
    · have := (blockCol_large hs (show pre s n < y by omega) h5).2 h3
      omega
    · have : i + 1 = n := by omega
      rw [this] at h3; omega

end

/-- Corollary 5. Three colours: with two small blocks of size `⌊k/6⌋` the bound exceeds
`(k^4 + 5 k^3 - 8 k + 4) / 2` for every `k ≥ 24`. -/
theorem three_colours {k : ℕ} (hk : 24 ≤ k) :
    k ^ 4 + 5 * k ^ 3 + 4 < 2 * start k 2 (fun _ => k / 6) 2 + 8 * k := by
  set s := k / 6 with hs
  obtain ⟨r, hr6, hr⟩ : ∃ r < 6, k = 6 * s + r := ⟨k % 6, Nat.mod_lt _ (by omega), by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, s = t + 4 := ⟨s - 4, by omega⟩
  have e0 : pre (fun _ => s) 0 = 0 := by simp [pre]
  have e1 : pre (fun _ => s) 1 = s := by simp [pre]
  have e2 : pre (fun _ => s) 2 = 2 * s := by simp [pre]
  obtain ⟨d, hd⟩ : ∃ d, k - s = d := ⟨_, rfl⟩
  have hd' : d = 5 * s + r := by omega
  simp only [start, e0, e1, e2, hd]
  have h1 := two_tri k
  have h2 := two_tri s
  have h3 := two_tri' d
  set A := k * (k + 1) / 2
  set B := s * (s + 1) / 2
  set C := d * (d - 1) / 2
  have h4 : 2 * C + d = d * d := by
    rw [h3]
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have key : 2 * (s * s + B + d * (s * 0 + B + d * (A + k * (2 * s)) + C) + C) + (d * d + d)
      = 2 * (s * s) + s * (s + 1) + d * (s * (s + 1) + d * (k * (k + 1) + 4 * (k * s)) + d * d)
        + d * d := by
    rw [← h1, ← h2]; nlinarith
  suffices k ^ 4 + 5 * k ^ 3 + 4 + (d * d + d) < 2 * (s * s) + s * (s + 1)
      + d * (s * (s + 1) + d * (k * (k + 1) + 4 * (k * s)) + d * d) + d * d + 8 * k by omega
  rw [hd', hr, ht]
  -- in each residue class the difference is a polynomial in `t` with positive coefficients
  interval_cases r
  · refine Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (n := _) (k := 204 * t ^ 4 + 2464 * t ^ 3 + 9992 * t ^ 2
      + 13932 * t + 1324) (by omega)) ?_
    ring
  · refine Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (n := _) (k := 204 * t ^ 4 + 2600 * t ^ 3 + 11274 * t ^ 2
      + 17604 * t + 4208) (by omega)) ?_
    ring
  · refine Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (n := _) (k := 204 * t ^ 4 + 2736 * t ^ 3 + 12614 * t ^ 2
      + 21634 * t + 7578) (by omega)) ?_
    ring
  · refine Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (n := _) (k := 204 * t ^ 4 + 2872 * t ^ 3 + 14012 * t ^ 2
      + 26034 * t + 11464) (by omega)) ?_
    ring
  · refine Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (n := _) (k := 204 * t ^ 4 + 3008 * t ^ 3 + 15468 * t ^ 2
      + 30816 * t + 15896) (by omega)) ?_
    ring
  · refine Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (n := _) (k := 204 * t ^ 4 + 3144 * t ^ 3 + 16982 * t ^ 2
      + 35992 * t + 20904) (by omega)) ?_
    ring

/-- For every `k ≥ 24` there is a 3-colouring without a monochromatic solution that reaches beyond
the bound `(k^4 + 5 k^3 - 8 k + 4) / 2` of Ahmed, Boza, Revuelta and Sanz. -/
theorem three_colours_exists {k : ℕ} (hk : 24 ≤ k) :
    ∃ N, k ^ 4 + 5 * k ^ 3 + 4 < 2 * (N + 1) + 8 * k ∧
      ∃ χ : ℕ → ℕ, (∀ x, 1 ≤ x → χ x ≤ 2) ∧ ¬ MonoC k N χ := by
  refine ⟨start k 2 (fun _ => k / 6) 2 - 1, ?_, block_colouring (by omega) fun _ => by omega⟩
  have := three_colours hk
  have h := pre_lt_start (k := k) (n := 2) (s := fun _ => k / 6) (by omega) (fun _ => by omega) 2
  omega

/-- For two colours the bound is `G_s`. -/
example : start 20 1 (fun _ => 4) 1 = 4770 := by decide
example : start 24 2 (fun i => if i = 0 then 3 else 4) 2 = 201092 := by decide

end WeakSchur

#print axioms WeakSchur.block_colouring
#print axioms WeakSchur.three_colours_exists
