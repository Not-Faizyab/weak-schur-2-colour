import WeakSchur.Defs

/-! # Lower bound: the three-block and four-block colourings -/

open Finset

namespace WeakSchur

/-- `m` distinct integers that are at least `a` have sum at least `a + (a+1) + ⋯ + (a+m-1)`. -/
lemma sum_ge (m : ℕ) : ∀ (S : Finset ℕ) (a : ℕ), S.card = m → (∀ x ∈ S, a ≤ x) →
    2 * m * a + m * (m - 1) ≤ 2 * ∑ x ∈ S, x := by
  induction m with
  | zero => intro S a _ _; simp
  | succ m ih =>
    intro S a hc ha
    have hne : S.Nonempty := card_pos.1 (by omega)
    have hM := S.max'_mem hne
    have hsub : S ⊆ Icc a (S.max' hne) := fun x hx => mem_Icc.2 ⟨ha x hx, S.le_max' x hx⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Icc, hc] at hcard
    have h1 := ih (S.erase (S.max' hne)) a (by rw [card_erase_of_mem hM, hc]; rfl)
      (fun x hx => ha x (mem_of_mem_erase hx))
    have h2 := add_sum_erase S (fun x => x) hM
    rw [← h2]
    have h3 : a + m ≤ S.max' hne := by omega
    rcases m with _ | m
    · omega
    · simp only [Nat.add_sub_cancel] at h1 ⊢
      nlinarith

/-- `m` distinct integers that are at most `a` have sum at most `a + (a-1) + ⋯ + (a-m+1)`. -/
lemma sum_le (m : ℕ) : ∀ (S : Finset ℕ) (a : ℕ), S.card = m → (∀ x ∈ S, x ≤ a) →
    2 * ∑ x ∈ S, x + m * (m - 1) ≤ 2 * m * a := by
  induction m with
  | zero => intro S a hc _; simp [card_eq_zero.1 hc]
  | succ m ih =>
    intro S a hc ha
    have hne : S.Nonempty := card_pos.1 (by omega)
    have hM := S.min'_mem hne
    have hsub : S ⊆ Icc (S.min' hne) a := fun x hx => mem_Icc.2 ⟨S.min'_le x hx, ha x hx⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Icc, hc] at hcard
    have h1 := ih (S.erase (S.min' hne)) a (by rw [card_erase_of_mem hM, hc]; rfl)
      (fun x hx => ha x (mem_of_mem_erase hx))
    have h2 := add_sum_erase S (fun x => x) hM
    rw [← h2]
    have h3 : S.min' hne + m ≤ a := by omega
    rcases m with _ | m
    · omega
    · simp only [Nat.add_sub_cancel] at h1 ⊢
      nlinarith

/-- The key estimate: if every element of `S` is in `[1,s]` or at least `k(k+1)/2 + ks`,
then the sum is at least `G_s`. -/
lemma red_sum_ge {k s : ℕ} (hs : s < k) (S : Finset ℕ) (hc : S.card = k)
    (h : ∀ x ∈ S, (1 ≤ x ∧ x ≤ s) ∨ k * (k + 1) / 2 + k * s ≤ x) : G k s ≤ ∑ x ∈ S, x := by
  classical
  have hp := sum_filter_add_sum_filter_not S (fun x => x ≤ s) (fun x => x)
  have hq := card_filter_add_card_filter_not (s := S) (fun x => x ≤ s)
  set A := S.filter (fun x => x ≤ s)
  set C := S.filter (fun x => ¬ x ≤ s)
  set τ := k * (k + 1) / 2 + k * s with hτ
  have hks : s ≤ τ := (Nat.le_mul_of_pos_left s (by omega : 0 < k)).trans (Nat.le_add_left _ _)
  have hA1 : ∀ x ∈ A, 1 ≤ x := by
    intro x hx
    have := mem_filter.1 hx
    rcases h x this.1 with h | h
    · exact h.1
    · have h2 := two_tri k
      have : 0 < k * (k + 1) := Nat.mul_pos (by omega) (by omega)
      omega
  have hAs : A.card ≤ s := by
    have : A ⊆ Icc 1 s := fun x hx => mem_Icc.2 ⟨hA1 x hx, (mem_filter.1 hx).2⟩
    simpa using card_le_card this
  have hC1 : ∀ x ∈ C, τ ≤ x := by
    intro x hx
    have := mem_filter.1 hx
    rcases h x this.1 with h | h
    · exact absurd h.2 this.2
    · exact h
  have a1 := sum_ge _ A 1 rfl hA1
  have a2 := sum_ge _ C τ rfl hC1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hAs
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hs
  have hCc : C.card = d + t + 1 := by omega
  rw [hCc] at a2
  have hG : 2 * G k s = s * (s + 1) + 2 * (t + 1) * τ + (t + 1) * t := by
    have e : k - s = t + 1 := by omega
    unfold G
    rw [e, ← hτ]
    have h1 := two_tri s
    have h3 := two_tri' (t + 1)
    simp only [Nat.add_sub_cancel] at h3 ⊢
    nlinarith
  have hA2 : 2 * ∑ x ∈ A, x ≥ A.card * (A.card + 1) := by
    rcases hn : A.card with _ | n
    · simp
    · rw [hn] at a1; simp only [Nat.add_sub_cancel] at a1; nlinarith
  simp only [Nat.add_sub_cancel] at a2
  have hτ2 : s + d ≤ 2 * τ := by omega
  have hgoal : 2 * G k s ≤ 2 * ∑ x ∈ S, x := by
    rw [hG, ← hp]
    rw [hd]
    have : d * (A.card + d + A.card) ≤ d * (2 * τ) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  omega

/-- Three blocks: `[1,s]`, `[s+1, T+ks-1]`, `[T+ks, G_s-1]`. -/
lemma three_blocks {k s : ℕ} (hs : s < k) :
    ∃ χ : ℕ → Bool, ¬ Mono k (G k s - 1) χ := by
  set τ := k * (k + 1) / 2 + k * s with hτ
  refine ⟨fun n => decide (s < n ∧ n < τ), ?_⟩
  rintro ⟨S, hc, h0, hN, hχ⟩
  have h1 : ∀ x ∈ S, 1 ≤ x := fun x hx => Nat.one_le_iff_ne_zero.2 fun h => h0 (h ▸ hx)
  by_cases hb : s < ∑ y ∈ S, y ∧ ∑ y ∈ S, y < τ
  · have hS : ∀ x ∈ S, s + 1 ≤ x := by
      intro x hx
      have := hχ x hx
      simp only [hb, and_self, decide_true, decide_eq_true_eq] at this
      exact this.1
    have := sum_ge k S (s + 1) hc hS
    have h2 := two_tri k
    rcases k with _ | k
    · omega
    · simp only [Nat.add_sub_cancel] at this
      nlinarith
  · have hS : ∀ x ∈ S, (1 ≤ x ∧ x ≤ s) ∨ τ ≤ x := by
      intro x hx
      have := hχ x hx
      simp only [hb, decide_false, decide_eq_false_iff_not] at this
      have := h1 x hx
      omega
    have h3 := red_sum_ge hs S hc hS
    have h4 : 0 < G k s := by
      have := two_tri k
      have h5 : 0 < k * (k + 1) := Nat.mul_pos (by omega) (by omega)
      have h6 : 0 < k - s := by omega
      have h7 : 0 < (k - s) * τ := Nat.mul_pos h6 (by omega)
      unfold G
      rw [← hτ]
      omega
    omega

/-- Four blocks: `{1}`, `[2, T+k-1]`, `[T+k, c-1]`, `[c, c+T-2]` with `c = G_1`. -/
lemma four_blocks {k : ℕ} (hk : 5 ≤ k) :
    ∃ χ : ℕ → Bool, ¬ Mono k (G k 1 + k * (k + 1) / 2 - 2) χ := by
  set T := k * (k + 1) / 2 with hT
  have h2 := two_tri k
  rw [← hT] at h2
  set c := G k 1 with hcdef
  have hG := two_G (show 1 < k by omega)
  rw [← hcdef] at hG
  refine ⟨fun n => decide ((2 ≤ n ∧ n < T + k) ∨ c ≤ n), ?_⟩
  rintro ⟨S, hc, h0, hN, hχ⟩
  have h1 : ∀ x ∈ S, 1 ≤ x := fun x hx => Nat.one_le_iff_ne_zero.2 fun h => h0 (h ▸ hx)
  by_cases hb : (2 ≤ ∑ y ∈ S, y ∧ ∑ y ∈ S, y < T + k) ∨ c ≤ ∑ y ∈ S, y
  · have hS : ∀ x ∈ S, (2 ≤ x ∧ x < T + k) ∨ c ≤ x := by
      intro x hx
      have := hχ x hx
      simp only [hb, decide_true, decide_eq_true_eq] at this
      exact this
    have hTk : 2 * k ≤ T := by nlinarith
    have hcT : T + k ≤ c := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
      zify; zify at h2; push_cast at hG h2 ⊢
      have : (0 : ℤ) ≤ m := Int.natCast_nonneg m
      nlinarith [pow_nonneg this 2, pow_nonneg this 3]
    have g1 : T + k ≤ ∑ y ∈ S, y := by
      have := sum_ge k S 2 hc (fun x hx => by rcases hS x hx with h | h <;> omega)
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at this
      nlinarith
    have g2 : c ≤ ∑ y ∈ S, y := by omega
    by_cases hl : ∃ x ∈ S, c ≤ x
    · obtain ⟨x, hx, hcx⟩ := hl
      have := sum_ge (k - 1) (S.erase x) 2 (by rw [card_erase_of_mem hx, hc])
        (fun y hy => by rcases hS y (mem_of_mem_erase hy) with h | h <;> omega)
      have h3 := add_sum_erase S (fun x => x) hx
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      simp only [show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel] at this
      have h4 : ∑ x ∈ S, x + 2 ≤ c + T := by omega
      nlinarith
    · push Not at hl
      have := sum_le k S (T + k - 1) hc (fun x hx => by
        rcases hS x hx with h | h
        · omega
        · exact absurd h (by have := hl x hx; omega))
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
      obtain ⟨T', hT'⟩ : ∃ T', T + (m + 5) - 1 = T' := ⟨_, rfl⟩
      have hT2 : T' + 1 = T + (m + 5) := by omega
      rw [hT'] at this
      simp only [show m + 5 - 1 = m + 4 by omega] at this
      zify at this hT2 h2 g2
      push_cast at hG
      nlinarith
  · have hS : ∀ x ∈ S, (1 ≤ x ∧ x ≤ 1) ∨ T + k * 1 ≤ x := by
      intro x hx
      have := hχ x hx
      simp only [hb, decide_false, decide_eq_false_iff_not] at this
      have := h1 x hx
      omega
    have h3 := red_sum_ge (show 1 < k by omega) S hc hS
    omega

/-- No `N < F k` forces a monochromatic solution. -/
theorem lower_bound {k : ℕ} (hk : 5 ≤ k) : ∃ χ : ℕ → Bool, ¬ Mono k (F k - 1) χ := by
  rcases F_cases hk with h | ⟨s, hs, h⟩
  · have hG := two_G (show 1 < k by omega)
    have h2 := two_tri k
    have e : F k - 1 = G k 1 + k * (k + 1) / 2 - 2 := by
      have : F k + 1 = G k 1 + k * (k + 1) / 2 := by
        zify at h2 ⊢
        push_cast at hG h2 ⊢
        nlinarith
      omega
    rw [e]
    exact four_blocks hk
  · rw [h]
    exact three_blocks hs

end WeakSchur
