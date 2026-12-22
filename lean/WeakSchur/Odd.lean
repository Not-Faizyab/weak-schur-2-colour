import WeakSchur.Config

/-! # Case 1 of the paper: the odd/even start -/

open Finset

namespace WeakSchur

/-- `{1, 3, …, 2m-1}` -/
def odds (m : ℕ) : Finset ℕ := (range m).image fun i => 2 * i + 1
/-- `{2, 4, …, 2m}` -/
def evens (m : ℕ) : Finset ℕ := (range m).image fun i => 2 * i + 2

lemma mem_odds {m x : ℕ} : x ∈ odds m ↔ x % 2 = 1 ∧ x < 2 * m := by
  simp only [odds, mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨x / 2, by omega, by omega⟩

lemma mem_evens {m x : ℕ} : x ∈ evens m ↔ x % 2 = 0 ∧ 1 ≤ x ∧ x ≤ 2 * m := by
  simp only [evens, mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨x / 2 - 1, by omega, by omega⟩

lemma card_odds (m : ℕ) : (odds m).card = m := by
  rw [odds, card_image_of_injective _ (fun a b h => by omega), card_range]

lemma card_evens (m : ℕ) : (evens m).card = m := by
  rw [evens, card_image_of_injective _ (fun a b h => by omega), card_range]

lemma sum_odds (m : ℕ) : ∑ x ∈ odds m, x = m * m := by
  rw [odds, sum_image (fun a _ b _ h => by omega)]
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; ring

lemma sum_evens (m : ℕ) : ∑ x ∈ evens m, x = m * (m + 1) := by
  rw [evens, sum_image (fun a _ b _ h => by omega)]
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; ring

namespace Cfg

variable {k N s : ℕ} {R B : ℕ → Prop} (h : Cfg k N s R B)
include h

lemma case1 (hs1 : s + 1 = k) (hodd : ∀ j < k, Nat.nth B j = 2 * j + 1) : False := by
  classical
  have hk := h.hk
  have hN : 3 * (k * k) + 1 ≤ N + 2 * k ∧ 3 * (k * k) ≤ N + k + 1 := by
    have := h.hf
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
    constructor <;> nlinarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
  have hkk : k * (k + 1) ≤ N := by nlinarith
  have hsig : sig k B = k * k := by
    unfold sig
    rw [sum_congr rfl fun j hj => hodd j (mem_range.1 hj), ← sum_odds, odds,
      sum_image (fun a _ b _ h => by omega)]
  have low : ∀ n, 1 ≤ n → n < 2 * k → (B n ↔ n % 2 = 1) := by
    intro n h1 h2
    constructor
    · intro hb
      obtain ⟨i, hi⟩ := exists_nth hb
      have hik : i < k := by
        by_contra hc
        have h3 := (nth_lt h.infB (i := k - 1) (j := i)).2 (by omega)
        rw [h.hbk] at h3; omega
      have := hodd i hik; omega
    · intro ho
      have := hodd (n / 2) (by omega)
      rw [show n = Nat.nth B (n / 2) by omega]; exact h.Bb _
  -- the first deviation from the pattern
  have hex : ∃ t, 2 * k ≤ t ∧ t ≤ k * (k + 1) ∧ ¬ (B t ↔ t % 2 = 1) := by
    by_contra hc
    push Not at hc
    have pat : ∀ n, 1 ≤ n → n ≤ k * (k + 1) → (B n ↔ n % 2 = 1) := by
      intro n h1 h2
      rcases lt_or_ge n (2 * k) with h3 | h3
      · exact low n h1 h3
      · have := hc n h3 h2; tauto
    have h1 : B (∑ x ∈ evens k, x) := by
      refine h.hR _ (card_evens k) ?_ (by rw [sum_evens]; exact hkk)
      intro x hx
      have hx := mem_evens.1 hx
      have h2 : 2 * k ≤ k * (k + 1) := by nlinarith
      exact (h.part x hx.2.1).2 (by rw [pat x hx.2.1 (by omega)]; omega)
    rw [sum_evens, pat _ (by nlinarith) le_rfl] at h1
    have := (Nat.even_mul_succ_self k); rw [Nat.even_iff] at this; omega
  have hP := Nat.find_spec hex
  have hmin := fun m => Nat.find_min (H := hex) (m := m)
  set t := Nat.find hex with ht
  obtain ⟨t1, t2, t3⟩ := hP
  have pat : ∀ n, 1 ≤ n → n < t → (B n ↔ n % 2 = 1) := by
    intro n h1 h2
    rcases lt_or_ge n (2 * k) with h3 | h3
    · exact low n h1 h3
    · by_contra hc; exact hmin n h2 ⟨h3, by omega, hc⟩
  have patR : ∀ n, 1 ≤ n → n < t → n % 2 = 0 → R n := fun n h1 h2 h3 =>
    (h.part n h1).2 (by rw [pat n h1 h2]; omega)
  have hsq : 5 * k ≤ k * k := Nat.mul_le_mul_right k hk
  have t2' : t ≤ k * k + k := by nlinarith
  by_cases hte : t % 2 = 0
  · have hB : B t := by
      by_contra hb; exact t3 ⟨fun x => absurd x hb, fun x => by omega⟩
    by_cases ht2 : t = 2 * k
    · -- `2k` is blue
      have m1 : 1 ∈ odds k := mem_odds.2 (by omega)
      have m3 : 3 ∈ odds k := mem_odds.2 (by omega)
      have mk : k * k ∉ evens (k - 2) := fun hc => by have := mem_evens.1 hc; omega
      have mt : t ∉ (odds k).erase 3 := fun hc => by
        have := mem_odds.1 (mem_of_mem_erase hc); omega
      have sQ := add_sum_erase (odds k) (fun x => x) m1
      have sY := add_sum_erase (odds k) (fun x => x) m3
      rw [sum_odds] at sQ sY
      have sZ : ∑ x ∈ insert (k * k) (evens (k - 2)), x = k * k + (k - 2) * (k - 2 + 1) := by
        rw [sum_insert mk, sum_evens]
      have sY' : ∑ x ∈ insert t ((odds k).erase 3), x = t + ∑ x ∈ (odds k).erase 3, x :=
        sum_insert mt
      have hZ : (k - 2) * (k - 2 + 1) + 3 * k = k * k + 2 := by
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      refine h.toGood.exchange (x := t - 2) (Z := insert (k * k) (evens (k - 2)))
        (Q := (odds k).erase 1) (Y := insert t ((odds k).erase 3))
        (patR _ (by omega) (by omega) (by omega)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · rw [← hsig]; exact h.sigR
        · have := mem_evens.1 hz; exact patR z (by omega) (by omega) (by omega)
      · intro hc
        rcases mem_insert.1 hc with hc | hc
        · omega
        · have := mem_evens.1 hc; omega
      · rw [card_insert_of_notMem mk, card_evens]; omega
      · intro q hq
        have := mem_odds.1 (mem_of_mem_erase hq)
        exact (pat q (by omega) (by omega)).2 (by omega)
      · rw [card_erase_of_mem m1, card_odds]; omega
      · intro y hy
        rcases mem_insert.1 hy with rfl | hy
        · exact hB
        · have := mem_odds.1 (mem_of_mem_erase hy)
          exact (pat y (by omega) (by omega)).2 (by omega)
      · rw [card_insert_of_notMem mt, card_erase_of_mem m3, card_odds]; omega
      · rw [sY']; omega
      · rw [sY']; intro hc
        rcases mem_insert.1 hc with hc | hc
        · omega
        · have := mem_evens.1 hc; omega
      · rw [sZ]; intro hc
        have := mem_odds.1 (mem_of_mem_erase hc); omega
      · rw [sZ, sY']; omega
    · -- `t > 2k` even is blue
      have m1 : 2 * k - 3 ∈ odds k := mem_odds.2 (by omega)
      have mt : t ∉ odds (k - 1) := fun hc => by have := mem_odds.1 hc; omega
      have sQ := add_sum_erase (odds k) (fun x => x) m1
      rw [sum_odds] at sQ
      have sY : ∑ x ∈ insert t (odds (k - 1)), x = t + (k - 1) * (k - 1) := by
        rw [sum_insert mt, sum_odds]
      have e1 : (k - 1) * (k - 1) + 2 * k = k * k + 1 := by
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      have e2 : (k - 1) * (k - 1 + 1) + k = k * k := by
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      refine h.toGood.exchange (x := t - 2) (Z := evens (k - 1))
        (Q := (odds k).erase (2 * k - 3)) (Y := insert t (odds (k - 1)))
        (patR _ (by omega) (by omega) (by omega)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro z hz; have := mem_evens.1 hz; exact patR z (by omega) (by omega) (by omega)
      · intro hc; have := mem_evens.1 hc; omega
      · rw [card_evens]; omega
      · intro q hq
        have := mem_odds.1 (mem_of_mem_erase hq)
        exact (pat q (by omega) (by omega)).2 (by omega)
      · rw [card_erase_of_mem m1, card_odds]; omega
      · intro y hy
        rcases mem_insert.1 hy with rfl | hy
        · exact hB
        · have := mem_odds.1 hy
          exact (pat y (by omega) (by omega)).2 (by omega)
      · rw [card_insert_of_notMem mt, card_odds]; omega
      · rw [sY]; omega
      · rw [sY]; intro hc; have := mem_evens.1 hc; omega
      · rw [sum_evens]; intro hc
        have := mem_odds.1 (mem_of_mem_erase hc); omega
      · rw [sum_evens, sY]; omega
  · -- `t` odd is red
    have hR : R t := (h.part t (by omega)).2 fun hb => t3 ⟨fun _ => by omega, fun _ => hb⟩
    have m1 : 2 * k - 2 ∈ evens k := mem_evens.2 (by omega)
    have mt : t ∉ evens (k - 1) := fun hc => by have := mem_evens.1 hc; omega
    have sQ := add_sum_erase (evens k) (fun x => x) m1
    rw [sum_evens] at sQ
    have sY : ∑ x ∈ insert t (evens (k - 1)), x = t + (k - 1) * (k - 1 + 1) := by
      rw [sum_insert mt, sum_evens]
    have e1 : (k - 1) * (k - 1) + 2 * k = k * k + 1 := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    have e2 : (k - 1) * (k - 1 + 1) + k = k * k := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    have e3 : k * (k + 1) = k * k + k := by ring
    refine h.toGood.symm.exchange (x := t - 2) (Z := odds (k - 1))
      (Q := (evens k).erase (2 * k - 2)) (Y := insert t (evens (k - 1)))
      ((pat _ (by omega) (by omega)).2 (by omega)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro z hz; have := mem_odds.1 hz; exact (pat z (by omega) (by omega)).2 (by omega)
    · intro hc; have := mem_odds.1 hc; omega
    · rw [card_odds]; omega
    · intro q hq
      have := mem_evens.1 (mem_of_mem_erase hq)
      exact patR q (by omega) (by omega) (by omega)
    · rw [card_erase_of_mem m1, card_evens]; omega
    · intro y hy
      rcases mem_insert.1 hy with rfl | hy
      · exact hR
      · have := mem_evens.1 hy
        exact patR y (by omega) (by omega) (by omega)
    · rw [card_insert_of_notMem mt, card_evens]; omega
    · rw [sY]; omega
    · rw [sY]; intro hc; have := mem_odds.1 hc; omega
    · rw [sum_odds]; intro hc
      have := mem_evens.1 (mem_of_mem_erase hc); omega
    · rw [sum_odds, sY]; omega

end Cfg

end WeakSchur
