import WeakSchur.Main

/-! # More than two colours

Block colourings (Theorem 4 of the paper) and the extension of a colouring by one more colour
(Lemma 5 and Corollary 6).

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

/-- **Extension lemma** (Lemma 5 of the paper, for two old colours). Let `χ` have no monochromatic
solution up to `W - 1`, and let `ρ c` be a lower bound for the sums of `k - 1` distinct integers of
colour `c` below `W`. With a third colour one reaches `k W + k(k-1)/2 + ρ true + ρ false - 1`. -/
theorem extension {k W : ℕ} (hk : 2 ≤ k) (hW : 1 ≤ W) {χ : ℕ → Bool} (hχ : ¬ Mono k (W - 1) χ)
    (ρ : Bool → ℕ) (hρ : ∀ c, ∀ S : Finset ℕ, S.card + 1 = k → (∀ x ∈ S, 1 ≤ x ∧ x < W ∧ χ x = c) →
      ρ c ≤ ∑ x ∈ S, x) (hρW : ∀ c, ρ c ≤ k * W) :
    ∃ χ' : ℕ → ℕ, (∀ x, χ' x ≤ 2) ∧
      ¬ MonoC k (k * W + k * (k - 1) / 2 + ρ true + ρ false - 1) χ' := by
  classical
  set X := k * W + k * (k - 1) / 2 with hX
  have hT := two_tri' k
  have hWX : W ≤ X := (Nat.le_mul_of_pos_left W (by omega)).trans (Nat.le_add_right _ _)
  -- the start of the new block of colour `c`
  let st : Bool → ℕ := fun c => if c then X else X + ρ true
  have hst : ∀ c, X ≤ st c := by intro c; cases c <;> simp [st]
  refine ⟨fun x => if x < W then (if χ x then 1 else 0) else if x < X then 2
    else if x < X + ρ true then 1 else 0, fun x => by simp only; split_ifs <;> omega, ?_⟩
  rintro ⟨S, hc, h0, hN, hS⟩
  have h1 : ∀ x ∈ S, 1 ≤ x := fun x hx => Nat.one_le_iff_ne_zero.2 fun h => h0 (h ▸ hx)
  have hle : ∀ x ∈ S, x ≤ ∑ y ∈ S, y := fun x hx => single_le_sum (f := fun x => x) (by simp) hx
  have hX1 : 1 ≤ X := by omega
  set y := ∑ x ∈ S, x with hy
  -- colour `2`: all summands are at least `W`
  by_cases h2 : W ≤ y ∧ y < X
  · have hall : ∀ x ∈ S, W ≤ x := by
      intro x hx
      have e := hS x hx
      simp only [show ¬ y < W by omega, h2.2, ite_true, ite_false] at e
      by_contra hc'
      simp only [show x < W by omega, ite_true] at e
      split_ifs at e; omega
    have h3 := sum_ge k S W hc hall
    have h4 : 2 * X = 2 * (k * W) + k * (k - 1) := by rw [hX, mul_add, hT]
    nlinarith
  -- an old colour `c`
  obtain ⟨c, hyc, hxc⟩ : ∃ c : Bool, ((y < W ∧ χ y = c) ∨ (st c ≤ y ∧ y < st c + ρ c)) ∧
      ∀ x ∈ S, (x < W ∧ χ x = c) ∨ st c ≤ x := by
    by_cases hyW : y < W
    · refine ⟨χ y, Or.inl ⟨hyW, rfl⟩, fun x hx => Or.inl ?_⟩
      have hxW : x < W := (hle x hx).trans_lt hyW
      have e := hS x hx
      simp only [hyW, hxW, ite_true] at e
      refine ⟨hxW, ?_⟩
      revert e
      cases χ x <;> cases χ y <;> simp
    · have hyX : X ≤ y := by omega
      by_cases hy1 : y < X + ρ true
      · refine ⟨true, Or.inr ⟨by simpa [st] using hyX, by simpa [st] using hy1⟩, fun x hx => ?_⟩
        have e := hS x hx
        simp only [hyW, show ¬ y < X by omega, hy1, ite_true, ite_false] at e
        by_cases hxW : x < W
        · left; refine ⟨hxW, ?_⟩
          simp only [hxW, ite_true] at e
          by_contra hc'; simp [hc'] at e
        · right
          simp only [hxW, ite_false] at e
          by_contra hc'
          have : x < X := by simpa [st] using hc'
          simp [this] at e
      · refine ⟨false, Or.inr ⟨by simp only [st]; simp; omega, by simp only [st]; simp; omega⟩,
          fun x hx => ?_⟩
        have e := hS x hx
        simp only [hyW, show ¬ y < X by omega, hy1, ite_false] at e
        by_cases hxW : x < W
        · left; refine ⟨hxW, ?_⟩
          simp only [hxW, ite_true] at e
          cases hh : χ x
          · rfl
          · simp [hh] at e
        · right
          simp only [hxW, ite_false] at e
          by_contra hc'
          have h5 : x < X + ρ true := by simpa [st] using hc'
          by_cases h6 : x < X
          · simp [h6] at e
          · simp [h6, h5] at e
  rcases hyc with ⟨hyW, hyc⟩ | ⟨hy1, hy2⟩
  · -- the sum is old: contradiction to `hχ`
    refine hχ ⟨S, hc, h0, by omega, fun x hx => ?_⟩
    rcases hxc x hx with h | h
    · rw [h.2, ← hyc]
    · have := hst c; have := hle x hx; omega
  · -- the sum is new
    by_cases hnew : ∃ x ∈ S, st c ≤ x
    · obtain ⟨x, hx, hxs⟩ := hnew
      have h3 := add_sum_erase S (fun x => x) hx
      have hcard : (S.erase x).card + 1 = k := by rw [card_erase_of_mem hx, hc]; omega
      by_cases hnew2 : ∃ z ∈ S.erase x, st c ≤ z
      · obtain ⟨z, hz, hzs⟩ := hnew2
        have h4 : z ≤ ∑ x ∈ S.erase x, x := single_le_sum (f := fun x => x) (by simp) hz
        have := hst c
        have := hρW c
        omega
      · push Not at hnew2
        have h4 := hρ c (S.erase x) hcard (fun z hz => by
          rcases hxc z (mem_of_mem_erase hz) with h | h
          · exact ⟨h1 z (mem_of_mem_erase hz), h⟩
          · exact absurd h (by have := hnew2 z hz; omega))
        omega
    · push Not at hnew
      -- all summands are old, so the sum is too small
      have h3 : ∑ x ∈ S, x ≤ S.card * W := by
        rw [← smul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun x hx => ?_
        rcases hxc x hx with h | h
        · exact h.1.le
        · exact absurd h (by have := hnew x hx; omega)
      rw [hc] at h3
      have := hst c
      have : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
      omega

/-- **Corollary 6.** For `k ≥ 19` three colours reach `(k+1) F k + k(k-1)/2 - 2k`. -/
theorem three_colours {k : ℕ} (hk : 19 ≤ k) : ∃ N, N + 2 * k = (k + 1) * F k + k * (k - 1) / 2 ∧
    ∃ χ : ℕ → ℕ, (∀ x, χ x ≤ 2) ∧ ¬ MonoC k N χ := by
  obtain ⟨s, hs1, hs2⟩ : ∃ s, 4 * s ≤ k ∧ k ≤ 4 * s + 4 := ⟨k / 4, by omega, by omega⟩
  have hs : s < k := by omega
  have hF := (F_eq_G_iff hk hs).2 ⟨hs1, hs2⟩
  have hnot := three_blocks hs
  set τ := k * (k + 1) / 2 + k * s with hτ
  rw [← hF] at hnot
  have hTk := two_tri k
  have hτs : s ≤ τ := (Nat.le_mul_of_pos_left s (by omega : 0 < k)).trans (Nat.le_add_left _ _)
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  -- the least sums of `k - 1` blue and of `k - 1` red integers
  set ρ₁ := m * (s + 1) + m * (m - 1) / 2 with hρ₁
  set ρ₀ := s * 0 + s * (s + 1) / 2 + (m - s) * τ + (m - s) * (m - s - 1) / 2 with hρ₀
  have e1 := two_tri' m
  have e2 := two_tri s
  have e3 := two_tri' (m - s)
  have e4 := two_tri' (k - s)
  have e5 := two_tri' k
  obtain ⟨t, ht⟩ : ∃ t, m = s + t + 1 := ⟨m - s - 1, by omega⟩
  have f1 : m - s = t + 1 := by omega
  have f2 : k - s = t + 2 := by omega
  have f3 : k - s - 1 = t + 1 := by omega
  have f4 : t + 1 - 1 = t := by omega
  have f5 : m - 1 = s + t := by omega
  have f6 : k - 1 = s + t + 1 := by omega
  -- `ρ₁ + ρ₀ = F k - 2 k + 1`
  have hsum : ρ₁ + ρ₀ + 2 * k = F k + 1 := by
    rw [hF]
    unfold G
    rw [← hτ, hρ₁, hρ₀, f1, f2, f4, f5]
    rw [f1, f4] at e3
    rw [f2] at e4
    rw [f5] at e1
    rw [show t + 2 - 1 = t + 1 by omega] at e4 ⊢
    zify at *
    nlinarith
  obtain ⟨χ', h1, h2⟩ := extension (by omega : 2 ≤ k) (by have := hsum; omega) hnot
    (fun c => if c then ρ₁ else ρ₀) (by
      intro c S hc hS
      cases c
      · simp only [Bool.false_eq_true, ite_false]
        refine block_sum_ge (k := m) (s := s) (p := 0) (a := τ) (by omega) (by omega) S (by omega) ?_
        intro x hx
        obtain ⟨g1, -, g3⟩ := hS x hx
        rw [decide_eq_false_iff_not] at g3
        omega
      · simp only [ite_true]
        have g := sum_ge m S (s + 1) (by omega) (fun x hx => by
          have := (hS x hx).2.2
          rw [decide_eq_true_eq] at this; omega)
        have : 2 * ρ₁ = 2 * m * (s + 1) + m * (m - 1) := by rw [hρ₁, mul_add, e1]; ring
        omega) (by
      intro c
      have : F k ≤ k * F k := Nat.le_mul_of_pos_left _ (by omega)
      cases c <;> simp <;> omega)
  refine ⟨_, ?_, χ', h1, h2⟩
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have : (k + 1) * F k = k * F k + F k := by ring
  have hF1 : 0 < k * F k := Nat.mul_pos (by omega) (by omega)
  omega

/-- For every `k ≥ 20` this is more than the bound `(k^4 + 5 k^3 - 8 k + 4) / 2` of Ahmed, Boza,
Revuelta and Sanz. -/
theorem three_colours_exists {k : ℕ} (hk : 20 ≤ k) :
    ∃ N, k ^ 4 + 5 * k ^ 3 + 4 < 2 * (N + 1) + 8 * k ∧
      ∃ χ : ℕ → ℕ, (∀ x, χ x ≤ 2) ∧ ¬ MonoC k N χ := by
  obtain ⟨N, h1, h2⟩ := three_colours (show 19 ≤ k by omega)
  refine ⟨N, ?_, h2⟩
  have h3 := F_large (show 19 ≤ k by omega)
  have h4 : (if k % 4 = 2 then (0 : ℤ) else if k % 4 = 0 then 4 else 1) ≤ 4 := by
    split_ifs <;> norm_num
  have h5 := two_tri' k
  have zk : (20 : ℤ) ≤ k := by exact_mod_cast hk
  have h6 : (N + 2 * k : ℤ) = (k + 1) * F k + (k * (k - 1) / 2 : ℕ) := by exact_mod_cast h1
  have h7 : (2 * (k * (k - 1) / 2 : ℕ) : ℤ) = k * (k - 1) := by
    have : ((k * (k - 1) : ℕ) : ℤ) = k * (k - 1) := by
      push_cast [Nat.cast_sub (show 1 ≤ k by omega)]; ring
    rw [← this]; exact_mod_cast h5
  -- `16 F ≥ 8 (k³ + 4k² - 5k + 2) + 16 (k - 1)`
  have h8 : (8 * (k ^ 3 + 4 * k ^ 2 - 5 * k + 2) + 16 * (k - 1) : ℤ) ≤ 16 * F k := by
    have h9 : (16 : ℤ) * (k - 1) + 16 ≤ (k - 2) ^ 2 - 4 := by nlinarith
    have h10 := mul_le_mul_of_nonneg_left h9 (show (0 : ℤ) ≤ k - 1 by linarith)
    have h11 := mul_le_mul_of_nonneg_left h4 (show (0 : ℤ) ≤ k - 1 by linarith)
    nlinarith
  have h12 := mul_le_mul_of_nonneg_left h8 (show (0 : ℤ) ≤ k + 1 by linarith)
  zify
  nlinarith

/-- For two colours the bound is `G_s`. -/
example : start 20 1 (fun _ => 4) 1 = 4770 := by decide
example : start 24 2 (fun i => if i = 0 then 3 else 4) 2 = 201092 := by decide

end WeakSchur

#print axioms WeakSchur.block_colouring
#print axioms WeakSchur.extension
#print axioms WeakSchur.three_colours
#print axioms WeakSchur.three_colours_exists
