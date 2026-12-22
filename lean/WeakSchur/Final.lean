import WeakSchur.Case3

/-! # The near-extremal case (Section 5 of the paper) -/

open Finset

namespace WeakSchur

section Arith

variable {k s D u c σ N : ℤ}

lemma Near.param (h : Near k s D u c σ N) :
    (∃ b : ℕ, s = 2 ∧ k = 7 + b) ∨ ∃ a b : ℕ, s = 3 + a ∧ k = 9 + 2 * a + b := by
  have h1 := h.s2
  have h2 := h.ks
  rcases eq_or_lt_of_le h1 with h3 | h3
  · obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k - 7 by omega)
    exact Or.inl ⟨b, by omega, by omega⟩
  · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ s - 3 by omega)
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k - 2 * s - 3 by omega)
    exact Or.inr ⟨a, b, by omega, by omega⟩

/-- (14) of the paper. -/
lemma Near.sigma_ge (h : Near k s D u c σ N) (hD : 0 ≤ D) (hu : 0 ≤ u)
    (hσ : 2 * σ + 2 * D = k * (k + 1) + 2 * (k * s)) : 5 * (s + u) + 4 * k - 2 ≤ 2 * σ := by
  have hs := h.s2
  have hks := h.ks
  have hκ : 0 < 2 * (k - s - 2) := by linarith
  have h1 : 0 ≤ (k - s - 2) * D := mul_nonneg (by linarith) hD
  suffices 0 ≤ 2 * (k - s - 2) * (2 * σ - (5 * (s + u) + 4 * k - 2)) by
    have := le_of_mul_le_mul_left (a := 2 * (k - s - 2)) (b := 0)
      (c := 2 * σ - (5 * (s + u) + 4 * k - 2)) (by rw [mul_zero]; exact this) hκ
    linarith
  have e : 2 * σ = k * (k + 1) + 2 * (k * s) - 2 * D := by linarith
  rw [e]
  have bound : ∀ L, 2 * (k - s - 2) * D + 2 * (k - s - 1) * u ≤ L →
      2 * (k - s - 2) * (2 * D + 5 * u) ≤ 5 * L := by
    intro L hL; nlinarith
  rcases h.param with ⟨b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩
  · have h2 := bound _ (h.lam2 rfl)
    have : 0 ≤ 268 + 151 * (b : ℤ) + 31 * b ^ 2 + 2 * b ^ 3 := by positivity
    nlinarith
  · have h2 := bound _ (h.lam3 (by omega))
    have ha : (0 : ℤ) ≤ a := by positivity
    have hb : (0 : ℤ) ≤ b := by positivity
    have : 0 ≤ 2 * ((9 + 2 * a + b : ℤ) - (3 + a) - 2) * ((9 + 2 * a + b) * ((9 + 2 * a + b) + 1)
        + 2 * ((9 + 2 * a + b) * (3 + a)) - 5 * (3 + a) - 4 * (9 + 2 * a + b) + 2)
        - 5 * (((9 + 2 * a + b : ℤ) - 1) * ((9 + 2 * a + b) + 2 * (3 + a)) - 2) := by
      ring_nf; positivity
    nlinarith

/-- The upper estimate in (16) of the paper, doubled. -/
lemma Near.upper (h : Near k s D u c σ N) (hu : 0 ≤ u)
    (hσ : 2 * σ + 2 * D = k * (k + 1) + 2 * (k * s)) :
    2 * c ≤ 2 * (k - 2) * (σ - u) - (k - 1) * (k - 2) + 4 * σ - 4 * (s + u) - 4 * k + 2 := by
  have hs := h.s2
  have hks := h.ks
  have hc := h.c_le
  have hκ : 0 < k - s - 2 := by linarith
  -- the difference is at least `X`
  have hX : 0 ≤ s * (k * (k + 1) + 2 * (k * s)) - 2 * (s + 2) * D - 2 * s * u
      - 2 * (k ^ 2 - k * s + s ^ 2 + 3 * s) := by
    suffices 0 ≤ (k - s - 2) * (s * (k * (k + 1) + 2 * (k * s)) - 2 * (s + 2) * D - 2 * s * u
        - 2 * (k ^ 2 - k * s + s ^ 2 + 3 * s)) by
      exact le_of_mul_le_mul_left (by rw [mul_zero]; exact this) hκ
    have bound : ∀ L, 2 * (k - s - 2) * D + 2 * (k - s - 1) * u ≤ L →
        (k - s - 2) * (2 * (s + 2) * D + 2 * s * u) ≤ (s + 2) * L := by
      intro L hL
      have h1 := mul_le_mul_of_nonneg_left hL (show 0 ≤ s + 2 by linarith)
      have h2 : 0 ≤ u * (2 * k - s - 2) := mul_nonneg hu (by linarith)
      nlinarith
    rcases h.param with ⟨b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩
    · have h2 := bound _ (h.lam2 rfl)
      have : 0 ≤ 218 + 92 * (b : ℤ) + 10 * b ^ 2 := by positivity
      nlinarith
    · have h2 := bound _ (h.lam3 (by omega))
      have : 0 ≤ ((9 + 2 * a + b : ℤ) - (3 + a) - 2) * ((3 + a) * ((9 + 2 * a + b)
          * ((9 + 2 * a + b) + 1) + 2 * ((9 + 2 * a + b) * (3 + a)))
          - 2 * ((9 + 2 * a + b) ^ 2 - (9 + 2 * a + b) * (3 + a) + (3 + a) ^ 2 + 3 * (3 + a)))
          - ((3 + a) + 2) * (((9 + 2 * a + b : ℤ) - 1) * ((9 + 2 * a + b) + 2 * (3 + a)) - 2) := by
        ring_nf; positivity
      nlinarith
  have e : 2 * k * σ = k * (k * (k + 1) + 2 * (k * s) - 2 * D) := by rw [← hσ]; ring
  nlinarith

/-- `N ≥ 4σ`. -/
lemma Near.four_sigma (h : Near k s D u c σ N) (hD : 0 ≤ D)
    (hσ : 2 * σ + 2 * D = k * (k + 1) + 2 * (k * s))
    (hf : k ^ 3 + 4 * k ^ 2 + 2 ≤ 2 * N + 5 * k) : 4 * σ ≤ N := by
  have hs := h.s2
  have hks := h.ks
  have h1 : k * (2 * s + 3) ≤ k * k := mul_le_mul_of_nonneg_left hks (by linarith)
  have h2 : 0 ≤ k * ((k - 3) * (k - 1)) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  nlinarith

end Arith

namespace Cfg

variable {k N s : ℕ} {R B : ℕ → Prop} (h : Cfg k N s R B)
include h

/-- Section 5 of the paper: near-extremal colourings are not good either. -/
lemma final {u : ℕ} (hu : Nat.nth R (s + u) = sig k B)
    (hn : Near (k : ℤ) s (del k s B) u (csum k R) (sig k B) N) : False := by
  classical
  set σ := sig k B with hσdef
  set c := csum k R with hcdef
  have hk := h.hk
  have hsk := h.hs
  have hσ : (2 * σ + 2 * del k s B : ℤ) = k * (k + 1) + 2 * (k * s) := by
    have := h.sig_del; zify at this; linarith
  have hf : (k ^ 3 + 4 * k ^ 2 + 2 : ℤ) ≤ 2 * N + 5 * k := by exact_mod_cast h.hf
  have E3 := hn.sigma_ge (by positivity) (by positivity) hσ
  have E5 := hn.upper (by positivity) hσ
  have E6 := hn.four_sigma (by positivity) hσ hf
  have E7 := hn.c_ge
  have hks := hn.ks
  have hs2 := hn.s2
  have hcN : c ≤ N := by
    have h1 := hn.c_le
    have h2 := two_G hsk
    have h3 : (G k s : ℤ) ≤ N := by exact_mod_cast h.hG
    have h4 : (0 : ℤ) ≤ (k - s) * u := mul_nonneg (by linarith) (by positivity)
    have h5 : (0 : ℤ) ≤ (k - s - 2) * del k s B := mul_nonneg (by linarith) (by positivity)
    zify; nlinarith
  -- counting below `σ`
  have cR : Nat.count R σ = s + u := by rw [← hu]; exact Nat.count_nth_of_infinite h.infR _
  set n := Nat.count B σ with hndef
  have hn1 : n + (s + u) + 1 = σ := by
    have := h.toGood.count_add (σ - 1)
    rw [show σ - 1 + 1 = σ by omega, cR] at this
    omega
  have hbn : ∀ i, Nat.nth B i < σ ↔ i < n := fun i => nth_lt_iff_count h.infB
  -- `b_i = i + 1 + #(red below b_i)`
  have hbR : ∀ i, Nat.count R (Nat.nth B i) + i + 1 = Nat.nth B i := by
    intro i
    have h1 := h.toGood.count_add (Nat.nth B i - 1)
    have h2 := h.b_ge i
    rw [show Nat.nth B i - 1 + 1 = Nat.nth B i by omega, Nat.count_nth_of_infinite h.infB] at h1
    omega
  have gap : ∀ i, i + 1 < n → Nat.nth B (i + 1) ≤ Nat.nth B i + (s + u) + 1 := by
    intro i hi
    have h1 := hbR (i + 1)
    have h2 := h.b_ge i
    have h3 := Nat.count_monotone R (le_of_lt ((hbn (i + 1)).2 hi))
    rw [cR] at h3
    omega
  -- the best `(k-2)`-subset
  set 𝓔 := ((range n).powersetCard (k - 2)).filter
    fun E => ∑ i ∈ E, Nat.nth B i + (2 * (s + u) + 2 * k - 1) ≤ c with h𝓔
  have hlow : range (k - 2) ∈ 𝓔 := by
    rw [h𝓔, mem_filter, mem_powersetCard]
    refine ⟨⟨range_mono (by omega), card_range _⟩, ?_⟩
    have h1 : σ = ∑ i ∈ range (k - 2), Nat.nth B i + Nat.nth B (k - 2) + Nat.nth B (k - 1) := by
      rw [hσdef, sig, show k = k - 2 + 1 + 1 by omega, sum_range_succ, sum_range_succ]
      rw [show k - 2 + 1 + 1 - 2 = k - 2 by omega, show k - 2 + 1 + 1 - 1 = k - 2 + 1 by omega]
    have h2 := h.b_ge (k - 2)
    have h3 := h.hbk
    omega
  obtain ⟨E, hE, hmax⟩ := exists_max_image 𝓔 (fun E => ∑ i ∈ E, Nat.nth B i) ⟨_, hlow⟩
  obtain ⟨hE1, hEc⟩ := mem_filter.1 hE
  obtain ⟨hEsub, hEcard⟩ := mem_powersetCard.1 hE1
  set e := ∑ i ∈ E, Nat.nth B i with hedef
  obtain ⟨t, ht⟩ : ∃ t, c = e + t := ⟨c - e, by omega⟩
  have ht1 : 2 * (s + u) + 2 * k ≤ t + 1 := by omega
  have ht2 : t + 2 * (s + u) + 2 * k ≤ 2 * σ + 1 := by
    by_cases hmv : ∃ i ∈ E, i + 1 ∉ E ∧ i + 1 < n
    · obtain ⟨i, hi, hi1, hin⟩ := hmv
      have hne : i + 1 ∉ E.erase i := fun hc => hi1 (mem_of_mem_erase hc)
      have hsum : ∑ j ∈ insert (i + 1) (E.erase i), Nat.nth B j + Nat.nth B i
          = e + Nat.nth B (i + 1) := by
        rw [sum_insert hne]
        have := add_sum_erase E (Nat.nth B) hi
        omega
      by_contra hc
      have hmem : insert (i + 1) (E.erase i) ∈ 𝓔 := by
        rw [h𝓔, mem_filter, mem_powersetCard]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro j hj
          rcases mem_insert.1 hj with rfl | hj
          · exact mem_range.2 hin
          · exact hEsub (mem_of_mem_erase hj)
        · rw [card_insert_of_notMem hne, card_erase_of_mem hi, hEcard]; omega
        · have := gap i hin; omega
      have h1 := hmax _ hmem
      have h2 := (nth_lt h.infB (i := i) (j := i + 1)).2 (by omega)
      omega
    · -- `E` consists of the last `k - 2` indices
      push Not at hmv
      have hne : E.Nonempty := card_pos.1 (by omega)
      set a := E.min' hne with hadef
      have ha := E.min'_mem hne
      have hup : ∀ d, a + d < n → a + d ∈ E := by
        intro d
        induction d with
        | zero => intro _; exact ha
        | succ d ih =>
          intro hd
          by_contra hc
          have := hmv (a + d) (ih (by omega)) hc
          omega
      have hEeq : E = Ico a n := by
        ext j
        rw [mem_Ico]
        constructor
        · intro hj; exact ⟨E.min'_le j hj, mem_range.1 (hEsub hj)⟩
        · rintro ⟨h1, h2⟩
          have := hup (j - a) (by omega)
          rwa [show a + (j - a) = j by omega] at this
      have han : a + (k - 2) = n := by
        have := hEcard
        rw [hEeq, Nat.card_Ico] at this
        omega
      have hsum : ∑ j ∈ range (k - 2), (a + 1 + s + j) ≤ e := by
        rw [hedef, hEeq, sum_Ico_eq_sum_range, show n - a = k - 2 by omega]
        refine sum_le_sum fun j _ => ?_
        have h1 := hbR (a + j)
        have h2 : k + s ≤ Nat.nth B (a + j) := by
          rw [← h.hbk, nth_le h.infB]; omega
        have h3 := Nat.count_monotone R h2
        have h4 : Nat.count R (k + s) = s := by
          have h5 := hbR (k - 1)
          rw [h.hbk] at h5; omega
        rw [h4] at h3
        omega
      rw [sum_add_distrib, sum_const, card_range, smul_eq_mul] at hsum
      have h5 := Finset.sum_range_id_mul_two (k - 2)
      obtain ⟨m, hm⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      have e1 : k - 2 = m + 1 := by omega
      rw [e1] at hsum h5 han
      rw [Nat.add_sub_cancel] at h5
      zify at hsum h5 han hn1 ht hm ⊢
      have ha' : (a : ℤ) = σ - 1 - (s + u) - (m + 1) := by linarith
      rw [ha'] at hsum
      rw [hm] at E5 ⊢
      nlinarith
  -- the pairs `{y, t - y}`
  set W := (range (s + u)).image (Nat.nth R) ∪ E.image (Nat.nth B) with hW
  have hWc : W.card ≤ (s + u) + (k - 2) := by
    refine (card_union_le _ _).trans ?_
    rw [card_image_nth h.infR, card_image_nth h.infB, card_range, hEcard]
  set y : ℕ → ℕ := fun i => (t - σ) + 1 + i with hy
  have hpair : ∃ i < (s + u) + k - 1, y i ∉ W ∧ t - y i ∉ W := by
    by_contra hc
    push Not at hc
    have h1 := card_le_card_of_injOn (s := range ((s + u) + k - 1)) (t := W)
      (fun i => if y i ∈ W then y i else t - y i) (by
        intro i hi
        have hi := mem_range.1 (mem_coe.1 hi)
        by_cases hw : y i ∈ W
        · simp only [hw, ite_true]; exact mem_coe.2 hw
        · simp only [hw, ite_false]; exact mem_coe.2 (hc i hi hw)) (by
        intro i hi j hj hij
        have hi := mem_range.1 (mem_coe.1 hi)
        have hj := mem_range.1 (mem_coe.1 hj)
        have a1 : 2 * y i < t := by simp only [hy]; omega
        have a2 : 2 * y j < t := by simp only [hy]; omega
        have a3 : y i = y j → i = j := by simp only [hy]; omega
        simp only at hij
        split_ifs at hij <;> exact a3 (by omega))
    rw [card_range] at h1
    omega
  obtain ⟨i, hi, hw1, hw2⟩ := hpair
  set y₁ := y i with hy1
  have b1 : 1 ≤ y₁ ∧ 2 * y₁ < t ∧ t - y₁ < σ := by
    simp only [hy1, hy]; omega
  have blue : ∀ z, 1 ≤ z → z < σ → z ∉ W → B z := by
    intro z h1 h2 h3
    refine (h.or h1).resolve_left fun hR => h3 ?_
    obtain ⟨j, hj⟩ := exists_nth hR
    have : j < s + u := by rw [← nth_lt h.infR, hj, hu]; exact h2
    exact mem_union_left _ (mem_image.2 ⟨j, mem_range.2 this, hj⟩)
  have B1 := blue y₁ b1.1 (by omega) hw1
  have B2 := blue (t - y₁) (by omega) b1.2.2 hw2
  have n2 : t - y₁ ∉ E.image (Nat.nth B) := fun hc => hw2 (mem_union_right _ hc)
  have n1 : y₁ ∉ insert (t - y₁) (E.image (Nat.nth B)) := by
    intro hc
    rcases mem_insert.1 hc with hc | hc
    · omega
    · exact hw1 (mem_union_right _ hc)
  have hs : ∑ x ∈ insert y₁ (insert (t - y₁) (E.image (Nat.nth B))), x = c := by
    rw [sum_insert n1, sum_insert n2, sum_image_nth h.infB]; omega
  have r1 : R c := by
    rw [← hs]
    refine h.hB _ ?_ ?_ (by rw [hs]; exact hcN)
    · rw [card_insert_of_notMem n1, card_insert_of_notMem n2, card_image_nth h.infB, hEcard]; omega
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact B1
      · rcases mem_insert.1 hx with rfl | hx
        · exact B2
        · obtain ⟨j, _, rfl⟩ := mem_image.1 hx; exact h.Bb j
  have hs' : ∑ x ∈ (range k).image (Nat.nth R), x = c := by rw [sum_image_nth h.infR]; rfl
  have r2 : B c := by
    rw [← hs']
    refine h.hR _ (by rw [card_image_nth h.infR, card_range]) ?_ (by rw [hs']; exact hcN)
    intro x hx; obtain ⟨j, _, rfl⟩ := mem_image.1 hx; exact h.Rr j
  exact h.disj r1 r2

end Cfg

end WeakSchur
