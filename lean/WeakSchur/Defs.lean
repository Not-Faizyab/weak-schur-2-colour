import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Nth

/-!
# Two-colour weak Schur numbers: definitions

`Mono k N χ` says that the colouring `χ` has `k` distinct positive integers of one colour whose sum
is at most `N` and has the same colour. (The summands are then automatically at most `N`.)
-/

open Finset

namespace WeakSchur

/-- There are `k` distinct positive integers, all of the same colour as their sum, with sum `≤ N`. -/
def Mono (k N : ℕ) (χ : ℕ → Bool) : Prop :=
  ∃ S : Finset ℕ, S.card = k ∧ 0 ∉ S ∧ ∑ x ∈ S, x ≤ N ∧ ∀ x ∈ S, χ x = χ (∑ y ∈ S, y)

/-- Twice the number `M` of the paper. Subtraction is truncated, which does not matter here:
the terms with `2 * s > k - 2` are `0`. -/
def M2 (k : ℕ) : ℕ := max (2 * (k - 1)) ((range k).sup fun s => s * (k - 2 - 2 * s))

/-- The value of the two-colour weak Schur number. -/
def F (k : ℕ) : ℕ := (k * (k ^ 2 + 2 * k - 1) + (k - 1) * M2 k) / 2

/-- The three-block bound `G_s`. -/
def G (k s : ℕ) : ℕ :=
  s * (s + 1) / 2 + (k - s) * (k * (k + 1) / 2 + k * s) + (k - s) * (k - s - 1) / 2

lemma two_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

lemma two_tri' (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

/-- `2 G_s` as a polynomial. -/
lemma two_G {k s : ℕ} (hs : s < k) :
    (2 * G k s : ℤ) = k * (k ^ 2 + 2 * k - 1) + (k - 1) * (s * (k - 2 - 2 * s)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hs
  have h1 := two_tri s
  have h2 := two_tri (s + t + 1)
  have h3 := two_tri' (t + 1)
  have e : s + t + 1 - s = t + 1 := by omega
  unfold G
  rw [e]
  simp only [Nat.add_sub_cancel] at h3 ⊢
  zify at h1 h2 h3 ⊢
  linear_combination h1 + (t + 1 : ℤ) * h2 + h3

lemma cast_poly {k : ℕ} (hk : 5 ≤ k) :
    ((k * (k ^ 2 + 2 * k - 1) + (k - 1) * M2 k : ℕ) : ℤ)
      = k * (k ^ 2 + 2 * k - 1) + (k - 1) * (M2 k : ℤ) := by
  have h : 1 ≤ k ^ 2 + 2 * k := by nlinarith
  push_cast [Nat.cast_sub h, Nat.cast_sub (show 1 ≤ k by omega)]
  ring

lemma M2_cases {k : ℕ} (hk : 5 ≤ k) :
    M2 k = 2 * (k - 1) ∨ ∃ s < k, 2 * s ≤ k - 2 ∧ M2 k = s * (k - 2 - 2 * s) := by
  unfold M2
  rcases le_total ((range k).sup fun s => s * (k - 2 - 2 * s)) (2 * (k - 1)) with h | h
  · left; exact max_eq_left h
  · obtain ⟨s, hs, e⟩ := Finset.exists_mem_eq_sup (range k) ⟨0, by simp; omega⟩
      (fun s => s * (k - 2 - 2 * s))
    right
    refine ⟨s, mem_range.1 hs, ?_, by rw [max_eq_right h, e]⟩
    by_contra hc
    have : k - 2 - 2 * s = 0 := by omega
    rw [e, this] at h
    omega

/-- `F k` is the four-block value or `G_s` for some `s`. -/
lemma F_cases {k : ℕ} (hk : 5 ≤ k) :
    (2 * F k : ℤ) = k ^ 3 + 4 * k ^ 2 - 5 * k + 2 ∨ ∃ s < k, F k = G k s := by
  have hc := cast_poly hk
  rcases M2_cases hk with h | ⟨s, hs, h2s, h⟩
  · left
    rw [h] at hc
    have h1 : ((2 * (k - 1) : ℕ) : ℤ) = 2 * (k - 1) := by
      push_cast [Nat.cast_sub (show 1 ≤ k by omega)]; ring
    rw [h1] at hc
    obtain ⟨c, hc'⟩ : ∃ c : ℤ, (k : ℤ) * (k - 1) = 2 * c := by
      obtain ⟨c, hc⟩ := Int.even_mul_pred_self (k : ℤ)
      exact ⟨c, by linarith⟩
    have h2 : ((k * (k ^ 2 + 2 * k - 1) + (k - 1) * (2 * (k - 1)) : ℕ) : ℤ)
        = 2 * (c * (k + 1) + k ^ 2 + (k - 1) ^ 2) := by
      rw [hc]; linear_combination (k + 1 : ℤ) * hc'
    have h3 : (F k : ℤ) = c * (k + 1) + k ^ 2 + (k - 1) ^ 2 := by
      unfold F
      rw [h]
      push_cast [h2]
      omega
    rw [h3]
    linear_combination (-(k + 1 : ℤ)) * hc'
  · right
    refine ⟨s, hs, ?_⟩
    have h1 : ((s * (k - 2 - 2 * s) : ℕ) : ℤ) = s * (k - 2 - 2 * s) := by
      push_cast [Nat.cast_sub h2s, Nat.cast_sub (show 2 ≤ k by omega)]; ring
    have h2 := two_G hs
    rw [h, h1, ← h2] at hc
    have h3 : k * (k ^ 2 + 2 * k - 1) + (k - 1) * (s * (k - 2 - 2 * s)) = 2 * G k s := by
      exact_mod_cast hc
    unfold F
    rw [h, h3]
    omega

lemma G_le_F {k s : ℕ} (hk : 5 ≤ k) (hs : s < k) : G k s ≤ F k := by
  have hc := cast_poly hk
  have h2 := two_G hs
  have hM : ((s : ℤ) * (k - 2 - 2 * s)) ≤ M2 k := by
    rcases le_total (2 * s) (k - 2) with h | h
    · have h1 : ((s * (k - 2 - 2 * s) : ℕ) : ℤ) = s * (k - 2 - 2 * s) := by
        push_cast [Nat.cast_sub h, Nat.cast_sub (show 2 ≤ k by omega)]; ring
      rw [← h1]
      have : s * (k - 2 - 2 * s) ≤ (range k).sup fun s => s * (k - 2 - 2 * s) :=
        Finset.le_sup (f := fun s => s * (k - 2 - 2 * s)) (mem_range.2 hs)
      exact_mod_cast this.trans (le_max_right _ _)
    · have : (k : ℤ) - 2 - 2 * s ≤ 0 := by omega
      nlinarith [Int.natCast_nonneg s, Int.natCast_nonneg (M2 k)]
  have h3 : (2 * G k s : ℤ) ≤ ((k * (k ^ 2 + 2 * k - 1) + (k - 1) * M2 k : ℕ) : ℤ) := by
    rw [hc, h2]
    have : (0 : ℤ) ≤ k - 1 := by omega
    nlinarith
  have h4 : 2 * G k s ≤ k * (k ^ 2 + 2 * k - 1) + (k - 1) * M2 k := by exact_mod_cast h3
  unfold F
  omega

lemma four_le_F {k : ℕ} (hk : 5 ≤ k) : (k ^ 3 + 4 * k ^ 2 - 5 * k + 2 : ℤ) ≤ 2 * F k := by
  have hc := cast_poly hk
  have hM : (2 * (k - 1) : ℤ) ≤ M2 k := by
    have : 2 * (k - 1) ≤ M2 k := le_max_left _ _
    omega
  have h3 : (k ^ 3 + 4 * k ^ 2 - 5 * k + 2 : ℤ)
      ≤ ((k * (k ^ 2 + 2 * k - 1) + (k - 1) * M2 k : ℕ) : ℤ) := by
    rw [hc]
    have : (0 : ℤ) ≤ k - 1 := by omega
    nlinarith
  -- the left side is even
  obtain ⟨c, hc'⟩ : ∃ c : ℤ, (k : ℤ) * (k - 1) = 2 * c := by
    obtain ⟨c, hc⟩ := Int.even_mul_pred_self (k : ℤ)
    exact ⟨c, by linarith⟩
  have h4 : (k ^ 3 + 4 * k ^ 2 - 5 * k + 2 : ℤ) = 2 * (c * (k + 1) + k ^ 2 + (k - 1) ^ 2) := by
    linear_combination (k + 1 : ℤ) * hc'
  rw [h4] at h3 ⊢
  unfold F
  push_cast
  push_cast at h3
  omega

/-- Closed form for `5 ≤ k ≤ 19`: the bound of Ahmed, Boza, Revuelta and Sanz. -/
lemma F_small {k : ℕ} (h5 : 5 ≤ k) (h19 : k ≤ 19) : F k = (k ^ 3 + 4 * k ^ 2 - 5 * k + 2) / 2 := by
  interval_cases k <;> decide

end WeakSchur
