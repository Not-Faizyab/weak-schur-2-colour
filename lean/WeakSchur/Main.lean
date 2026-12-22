import WeakSchur.Lower
import WeakSchur.Upper

/-! # Main theorem -/

open Finset

namespace WeakSchur

/-- **Main theorem.** For `k ≥ 5`, `F k` is the least `N` such that every 2-colouring has `k`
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

example : F 5 = 101 := by decide
example : F 8 = 365 := by decide
example : F 19 = 4105 := by decide
example : F 20 = 4770 := by decide
example : F 25 = 9217 := by decide

end WeakSchur

#print axioms WeakSchur.two_colour_weak_schur
#print axioms WeakSchur.two_colour_weak_schur_small
#print axioms WeakSchur.F_large
#print axioms WeakSchur.mono_iff
