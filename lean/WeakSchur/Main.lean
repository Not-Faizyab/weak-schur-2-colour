import WeakSchur.Lower
import WeakSchur.Upper

/-! # Main theorem -/

open Finset

namespace WeakSchur

/-- **Main theorem** (Theorem 1 of the paper). For `k ≥ 5`, `F k` is the least `N` such that every 2-colouring has `k`
distinct positive integers with sum at most `N`, all of the same colour as their sum. -/
theorem two_colour_weak_schur {k : ℕ} (hk : 5 ≤ k) :
    IsLeast {N : ℕ | ∀ χ : ℕ → Bool, Mono k N χ} (F k) := by
  refine ⟨upper_bound hk, fun N hN => ?_⟩
  by_contra hc
  obtain ⟨χ, hχ⟩ := lower_bound hk
  obtain ⟨S, h1, h2, h3, h4⟩ := hN χ
  exact hχ ⟨S, h1, h2, by omega, h4⟩

/-- `Mono` in terms of `x₁ + ⋯ + x_k = y` with pairwise distinct `x_i` in `[1, N]` and `y ≤ N`. -/
theorem mono_iff {k N : ℕ} {χ : ℕ → Bool} : Mono k N χ ↔
    ∃ (x : Fin k → ℕ) (y : ℕ), Function.Injective x ∧ (∀ i, 1 ≤ x i ∧ x i ≤ N) ∧ y ≤ N ∧
      ∑ i, x i = y ∧ ∀ i, χ (x i) = χ y := by
  constructor
  · rintro ⟨S, h1, h2, h3, h4⟩
    have hs : ∑ i, S.orderEmbOfFin h1 i = ∑ x ∈ S, x := by
      rw [← sum_image (s := univ) (g := S.orderEmbOfFin h1) (f := fun x => x)
        (fun a _ b _ h => (S.orderEmbOfFin h1).injective h)]
      congr 1
      ext x
      simp
    refine ⟨S.orderEmbOfFin h1, _, (S.orderEmbOfFin h1).injective, fun i => ?_, h3, hs, fun i =>
      h4 _ (S.orderEmbOfFin_mem h1 i)⟩
    have hm := S.orderEmbOfFin_mem h1 i
    refine ⟨Nat.one_le_iff_ne_zero.2 fun h => h2 (h ▸ hm), ?_⟩
    exact (single_le_sum (f := fun x => x) (by simp) hm).trans h3
  · rintro ⟨x, y, h1, h2, h3, h4, h5⟩
    have hs : ∑ z ∈ univ.image x, z = y := by rw [sum_image (fun a _ b _ h => h1 h), h4]
    refine ⟨univ.image x, ?_, ?_, by rw [hs]; exact h3, ?_⟩
    · rw [card_image_of_injective _ h1, card_univ, Fintype.card_fin]
    · intro h0
      obtain ⟨i, _, hi⟩ := mem_image.1 h0
      have := (h2 i).1; omega
    · intro z hz
      obtain ⟨i, _, rfl⟩ := mem_image.1 hz
      rw [hs]; exact h5 i

/-- For `5 ≤ k ≤ 19` the value is the lower bound of Ahmed, Boza, Revuelta and Sanz. -/
theorem two_colour_weak_schur_small {k : ℕ} (hk : 5 ≤ k) (hk' : k ≤ 19) :
    IsLeast {N : ℕ | ∀ χ : ℕ → Bool, Mono k N χ} ((k ^ 3 + 4 * k ^ 2 - 5 * k + 2) / 2) := by
  rw [← F_small hk hk']; exact two_colour_weak_schur hk

/-- Closed form for `k ≥ 19` (Corollary 2 of the paper, multiplied by 16). -/
theorem F_large {k : ℕ} (hk : 19 ≤ k) :
    (16 * F k : ℤ) = 8 * k * (k ^ 2 + 2 * k - 1)
      + (k - 1) * ((k - 2) ^ 2 - (if k % 4 = 2 then 0 else if k % 4 = 0 then 4 else 1)) := by
  set ε : ℤ := if k % 4 = 2 then 0 else if k % 4 = 0 then 4 else 1 with hε
  -- the square of `k - 2 - 4 s` is at least `ε`, with equality for a suitable `s`
  have hsq : ∀ s : ℕ, ε ≤ ((k : ℤ) - 2 - 4 * s) ^ 2 := by
    intro s
    rw [hε]
    split_ifs with h1 h2
    · positivity
    · have : (k : ℤ) - 2 - 4 * s ≤ -2 ∨ 2 ≤ (k : ℤ) - 2 - 4 * s := by omega
      rcases this with h | h <;> nlinarith
    · have : (k : ℤ) - 2 - 4 * s ≤ -1 ∨ 1 ≤ (k : ℤ) - 2 - 4 * s := by omega
      rcases this with h | h <;> nlinarith
  have hex : ∃ s < k, ((k : ℤ) - 2 - 4 * s) ^ 2 = ε := by
    rw [hε]
    have h4 : k % 4 = 2 ∨ k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 3 := by omega
    rcases h4 with h | h | h | h
    · refine ⟨(k - 2) / 4, by omega, ?_⟩
      have : (k : ℤ) - 2 - 4 * ((k - 2) / 4 : ℕ) = 0 := by omega
      rw [this]; simp [h]
    · refine ⟨k / 4, by omega, ?_⟩
      have : (k : ℤ) - 2 - 4 * (k / 4 : ℕ) = -2 := by omega
      rw [this]; simp [h]
    · refine ⟨(k - 1) / 4, by omega, ?_⟩
      have : (k : ℤ) - 2 - 4 * ((k - 1) / 4 : ℕ) = -1 := by omega
      rw [this]; simp [h]
    · refine ⟨(k - 3) / 4, by omega, ?_⟩
      have : (k : ℤ) - 2 - 4 * ((k - 3) / 4 : ℕ) = 1 := by omega
      rw [this]; simp [h]
  have hG : ∀ s < k, (16 * G k s : ℤ) = 8 * k * (k ^ 2 + 2 * k - 1)
      + (k - 1) * ((k - 2) ^ 2 - ((k : ℤ) - 2 - 4 * s) ^ 2) := by
    intro s hs
    have := two_G hs
    linear_combination 8 * this
  have h19 : (19 : ℤ) ≤ k := by exact_mod_cast hk
  have hε4 : ε ≤ 4 := by rw [hε]; split_ifs <;> norm_num
  have hε1 : k = 19 ∨ k = 20 ∨ 21 ≤ k := by omega
  apply le_antisymm
  · rcases F_cases (show 5 ≤ k by omega) with h | ⟨s, hs, h⟩
    · -- the four-block value is not larger
      have h1 : (16 : ℤ) * (k - 1) ≤ (k - 2) ^ 2 - ε := by
        rcases hε1 with rfl | rfl | h21
        · simp [hε]
        · simp [hε]
        · have : (21 : ℤ) ≤ k := by exact_mod_cast h21
          nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ k - 1 by linarith)
      nlinarith
    · rw [h, hG s hs]
      have := mul_le_mul_of_nonneg_left (hsq s) (show (0 : ℤ) ≤ k - 1 by linarith)
      nlinarith
  · obtain ⟨s, hs, h⟩ := hex
    have h1 := hG s hs
    rw [h] at h1
    have h2 : (G k s : ℤ) ≤ F k := by exact_mod_cast G_le_F (by omega) hs
    linarith

/-- For `k ≥ 19`, `G_s` is optimal exactly when `k/4 - 1 ≤ s ≤ k/4`. -/
theorem F_eq_G_iff {k s : ℕ} (hk : 19 ≤ k) (hs : s < k) : F k = G k s ↔ 4 * s ≤ k ∧ k ≤ 4 * s + 4 := by
  have h1 := F_large hk
  have h2 := two_G hs
  have h3 : (16 * G k s : ℤ) = 8 * k * (k ^ 2 + 2 * k - 1)
      + (k - 1) * ((k - 2) ^ 2 - ((k : ℤ) - 2 - 4 * s) ^ 2) := by linear_combination 8 * h2
  set ε : ℤ := if k % 4 = 2 then 0 else if k % 4 = 0 then 4 else 1 with hε
  have hk' : (0 : ℤ) < k - 1 := by omega
  have key : F k = G k s ↔ ((k : ℤ) - 2 - 4 * s) ^ 2 = ε := by
    constructor
    · intro h
      have h4 : (F k : ℤ) = G k s := by exact_mod_cast h
      have h5 : ((k : ℤ) - 1) * ((k : ℤ) - 2 - 4 * s) ^ 2 = (k - 1) * ε := by
        rw [h4] at h1; linarith
      exact mul_left_cancel₀ hk'.ne' h5
    · intro h
      rw [h] at h3
      have : (F k : ℤ) = G k s := by linarith
      exact_mod_cast this
  rw [key]
  constructor
  · intro h
    have h4 : ((k : ℤ) - 2 - 4 * s) ^ 2 ≤ 4 := by rw [h, hε]; split_ifs <;> norm_num
    have h5 : (k : ℤ) - 2 - 4 * s ≤ 2 := by nlinarith
    have h6 : -2 ≤ (k : ℤ) - 2 - 4 * s := by nlinarith
    omega
  · rintro ⟨h4, h5⟩
    have : (k : ℤ) - 2 - 4 * s = -2 ∨ (k : ℤ) - 2 - 4 * s = -1 ∨ (k : ℤ) - 2 - 4 * s = 0 ∨
        (k : ℤ) - 2 - 4 * s = 1 ∨ (k : ℤ) - 2 - 4 * s = 2 := by omega
    rcases this with h | h | h | h | h <;> rw [h, hε]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; norm_num
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
    · rw [ite_eq_left (by omega)]; norm_num
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; norm_num

/-- For `5 ≤ k ≤ 18` no three-block colouring is optimal. -/
lemma F_ne_G {k s : ℕ} (h5 : 5 ≤ k) (h18 : k ≤ 18) (hs : s < k) : F k ≠ G k s := by
  have : ∀ k ∈ Icc 5 18, ∀ s ∈ range k, F k ≠ G k s := by decide
  exact this k (mem_Icc.2 ⟨h5, h18⟩) s (mem_range.2 hs)

/-- `Mono` depends only on which integers in `[1, N]` have equal colours. -/
lemma Mono.congr {k N : ℕ} {χ χ' : ℕ → Bool}
    (h : ∀ m n, 1 ≤ m → m ≤ N → 1 ≤ n → n ≤ N → (χ m = χ n ↔ χ' m = χ' n)) (hm : Mono k N χ) :
    Mono k N χ' := by
  obtain ⟨S, h1, h2, h3, h4⟩ := hm
  refine ⟨S, h1, h2, h3, fun x hx => ?_⟩
  have h5 : 1 ≤ x := Nat.one_le_iff_ne_zero.2 fun e => h2 (e ▸ hx)
  have h6 : x ≤ ∑ y ∈ S, y := single_le_sum (f := fun x => x) (by simp) hx
  exact (h _ _ h5 (h6.trans h3) (h5.trans h6) h3).1 (h4 x hx)

/-- **The optimal colourings** (Theorem 3 of the paper). For every `k ≥ 5` a colouring of `[1, F k - 1]` has no
monochromatic solution if and only if one of its colour classes is
* `{1} ∪ [T + k, G_1 - 1]`, where `T = k(k+1)/2` (only for `k ≤ 19`), or
* `[1, s] ∪ [T + k s, F k - 1]` with `k/4 - 1 ≤ s ≤ k/4` (only for `k ≥ 19`). -/
theorem optimal_colourings {k : ℕ} (hk : 5 ≤ k) (χ : ℕ → Bool) :
    ¬ Mono k (F k - 1) χ ↔ ∃ c : Bool,
      (k ≤ 19 ∧ ∀ n, 1 ≤ n → n ≤ F k - 1 →
        (χ n = c ↔ n = 1 ∨ (k * (k + 1) / 2 + k ≤ n ∧ n < G k 1))) ∨
      (19 ≤ k ∧ ∃ s, 4 * s ≤ k ∧ k ≤ 4 * s + 4 ∧ ∀ n, 1 ≤ n → n ≤ F k - 1 →
        (χ n = c ↔ n ≤ s ∨ k * (k + 1) / 2 + k * s ≤ n)) := by
  have hF := four_le_F hk
  have hF1 : 1 ≤ F k := by
    by_contra hc
    have h0 : (F k : ℤ) = 0 := by omega
    rw [h0] at hF
    have zk : (5 : ℤ) ≤ k := by exact_mod_cast hk
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ k - 5 by linarith) (show (0 : ℤ) ≤ k * k by positivity)]
  have hG := two_G (show 1 < k by omega)
  have hT : (2 * (k * (k + 1) / 2 : ℕ) : ℤ) = k * (k + 1) := by exact_mod_cast two_tri k
  push_cast at hG
  -- the four-block colouring is optimal exactly for `k ≤ 19`
  have four : k ≤ 19 ↔ F k + 1 = G k 1 + k * (k + 1) / 2 := by
    constructor
    · intro h
      have h1 := F_small hk h
      have h2 : (2 * F k : ℤ) = k ^ 3 + 4 * k ^ 2 - 5 * k + 2 := by
        rcases F_cases hk with h3 | ⟨s, hs, h3⟩
        · exact h3
        · rcases Nat.lt_or_ge k 19 with h4 | h4
          · exact absurd h3 (F_ne_G hk (by omega) hs)
          · have h5 : k = 19 := by omega
            subst h5
            have : F 19 = 4105 := by decide
            rw [this]; norm_num
      have h3 : (F k + 1 : ℤ) = G k 1 + (k * (k + 1) / 2 : ℕ) := by nlinarith
      exact_mod_cast h3
    · intro h
      by_contra hc
      have h1 := F_large (show 19 ≤ k by omega)
      have h2 : (F k + 1 : ℤ) = G k 1 + (k * (k + 1) / 2 : ℕ) := by exact_mod_cast h
      have h3 : (if k % 4 = 2 then (0 : ℤ) else if k % 4 = 0 then 4 else 1) ≤ 4 := by
        split_ifs <;> norm_num
      have zk : (20 : ℤ) ≤ k := by omega
      have h4 : (16 : ℤ) * (k - 1) < (k - 2) ^ 2 - 4 := by nlinarith
      have h5 := mul_lt_mul_of_pos_left h4 (show (0 : ℤ) < k - 1 by linarith)
      have h6 := mul_le_mul_of_nonneg_left h3 (show (0 : ℤ) ≤ k - 1 by linarith)
      nlinarith
  constructor
  · intro h
    obtain ⟨c, h1 | ⟨s, h1, h2, h3, h4⟩⟩ := shape_of_not_mono hk (by omega : F k ≤ F k - 1 + 1) h
    · exact ⟨c, Or.inl ⟨four.2 (by have := h1.1; omega), h1.2⟩⟩
    · have h5 : F k = G k s := by omega
      have h6 : 19 ≤ k := by
        by_contra hc
        exact F_ne_G hk (by omega) h2 h5
      have h7 := (F_eq_G_iff h6 h2).1 h5
      exact ⟨c, Or.inr ⟨h6, s, h7.1, h7.2, h4⟩⟩
  · rintro ⟨c, ⟨h1, h2⟩ | ⟨h1, s, h2, h3, h4⟩⟩ hm
    · have h5 := four.1 h1
      refine four_blocks hk ?_
      rw [show G k 1 + k * (k + 1) / 2 - 2 = F k - 1 by omega]
      refine hm.congr fun m n hm1 hm2 hn1 hn2 => ?_
      have e1 := h2 m hm1 hm2
      have e2 := h2 n hn1 hn2
      have e3 : ∀ x, 1 ≤ x → x ≤ F k - 1 → ((decide ((2 ≤ x ∧ x < k * (k + 1) / 2 + k) ∨ G k 1 ≤ x)
          = false) ↔ (x = 1 ∨ (k * (k + 1) / 2 + k ≤ x ∧ x < G k 1))) := by
        intro x hx1 hx2
        have hGT : k * (k + 1) / 2 + k ≤ G k 1 := by
          have := two_tri k
          have zk : (5 : ℤ) ≤ k := by exact_mod_cast hk
          zify; nlinarith [mul_nonneg (show (0 : ℤ) ≤ k - 5 by linarith) (show (0 : ℤ) ≤ k * k by positivity)]
        rw [decide_eq_false_iff_not]; omega
      have e4 := e3 m hm1 hm2
      have e5 := e3 n hn1 hn2
      rw [← e1] at e4
      rw [← e2] at e5
      revert e4 e5
      generalize decide ((2 ≤ m ∧ m < k * (k + 1) / 2 + k) ∨ G k 1 ≤ m) = a
      generalize decide ((2 ≤ n ∧ n < k * (k + 1) / 2 + k) ∨ G k 1 ≤ n) = b
      generalize χ m = a'
      generalize χ n = b'
      cases a <;> cases b <;> cases a' <;> cases b' <;> cases c <;> simp
    · have hs : s < k := by omega
      have h5 := (F_eq_G_iff h1 hs).2 ⟨h2, h3⟩
      refine three_blocks hs ?_
      rw [← h5]
      refine hm.congr fun m n hm1 hm2 hn1 hn2 => ?_
      have e1 := h4 m hm1 hm2
      have e2 := h4 n hn1 hn2
      have e3 : ∀ x, (decide (s < x ∧ x < k * (k + 1) / 2 + k * s) = false)
          ↔ (x ≤ s ∨ k * (k + 1) / 2 + k * s ≤ x) := by
        intro x; rw [decide_eq_false_iff_not]; omega
      have e4 := e3 m
      have e5 := e3 n
      rw [← e1] at e4
      rw [← e2] at e5
      revert e4 e5
      generalize decide (s < m ∧ m < k * (k + 1) / 2 + k * s) = a
      generalize decide (s < n ∧ n < k * (k + 1) / 2 + k * s) = b
      generalize χ m = a'
      generalize χ n = b'
      cases a <;> cases b <;> cases a' <;> cases b' <;> cases c <;> simp

example : F 5 = 101 := by decide
example : F 8 = 365 := by decide
example : F 19 = 4105 := by decide
example : F 20 = 4770 := by decide
example : F 25 = 9217 := by decide

end WeakSchur

#print axioms WeakSchur.two_colour_weak_schur
#print axioms WeakSchur.optimal_colourings
#print axioms WeakSchur.F_eq_G_iff
#print axioms WeakSchur.two_colour_weak_schur_small
#print axioms WeakSchur.F_large
#print axioms WeakSchur.mono_iff
