import WeakSchur.Seq

/-! # The setup of the upper bound: `s`, `Δ`, `σ`, `u` and the bounds on the red list (Lemma 8)

`Nat.nth B i`, `Nat.nth R i` are the increasing lists, indexed from `0`. -/

open Finset

namespace WeakSchur

/-- `B` is the class that first reaches `k` elements, and `k + s` is its `k`-th element.
The last two conditions follow from `F k ≤ N + 1`. -/
structure Cfg (k N s : ℕ) (R B : ℕ → Prop) : Prop extends Good k N R B where
  hk : 5 ≤ k
  hs : s < k
  hbk : Nat.nth B (k - 1) = k + s
  hf : k ^ 3 + 4 * k ^ 2 ≤ 2 * N + 5 * k
  hG : G k s ≤ N + 1

/-- Sum of the `k` smallest blue integers. -/
noncomputable def sig (k : ℕ) (B : ℕ → Prop) : ℕ := ∑ i ∈ range k, Nat.nth B i

/-- The defect `Δ`. -/
noncomputable def del (k s : ℕ) (B : ℕ → Prop) : ℕ := ∑ i ∈ range k, (i + 1 + s - Nat.nth B i)

/-- Sum of the `k` smallest red integers. -/
noncomputable def csum (k : ℕ) (R : ℕ → Prop) : ℕ := ∑ i ∈ range k, Nat.nth R i

namespace Cfg

variable {k N s : ℕ} {R B : ℕ → Prop} (h : Cfg k N s R B)
include h

lemma Rr (i : ℕ) : R (Nat.nth R i) := nth_mem h.infR i
lemma Bb (i : ℕ) : B (Nat.nth B i) := nth_mem h.infB i

lemma b_ge (i : ℕ) : i + 1 ≤ Nat.nth B i := by
  have h0 := h.symm.pos (h.Bb 0)
  have := nth_add_le h.infB 0 i
  rw [zero_add] at this; omega

lemma r_ge (i : ℕ) : i + 1 ≤ Nat.nth R i := by
  have h0 := h.pos (h.Rr 0)
  have := nth_add_le h.infR 0 i
  rw [zero_add] at this; omega

lemma b_le {i : ℕ} (hi : i < k) : Nat.nth B i ≤ i + 1 + s := by
  have := nth_add_le h.infB i (k - 1 - i)
  rw [show i + (k - 1 - i) = k - 1 by omega, h.hbk] at this
  omega

lemma b_le' {i : ℕ} (hi : i < k) : Nat.nth B i ≤ k + s := by
  rw [← h.hbk, nth_le h.infB]; omega

lemma r_lt_iff (j : ℕ) : Nat.nth R j < k + s ↔ j < s := by
  classical
  have h1 : Nat.count B (k + s) = k - 1 := by
    rw [← h.hbk]; exact Nat.count_nth_of_infinite h.infB _
  have h2 := h.toGood.count_add (k + s - 1)
  have hk := h.hk
  rw [show k + s - 1 + 1 = k + s by omega, h1] at h2
  rw [nth_lt_iff_count h.infR]
  omega

lemma r_lt {j : ℕ} (hj : j < s) : Nat.nth R j < k + s := (h.r_lt_iff j).2 hj

lemma r_gt {j : ℕ} (hj : s ≤ j) : k + s < Nat.nth R j := by
  have h1 : ¬ Nat.nth R j < k + s := by rw [h.r_lt_iff]; omega
  have h2 : Nat.nth R j ≠ k + s := by
    rw [← h.hbk]; exact h.ne (h.Rr j) (h.Bb _)
  omega

/-- The integers `1, …, k+s` are the first `s` red and the first `k` blue ones. -/
lemma alpha_sig : ∑ i ∈ range s, Nat.nth R i + sig k B = ∑ i ∈ range (k + s + 1), i := by
  classical
  have h1 : Nat.count B (k + s) = k - 1 := by
    rw [← h.hbk]; exact Nat.count_nth_of_infinite h.infB _
  have hk := h.hk
  have hB : B (k + s) := by rw [← h.hbk]; exact h.Bb _
  have h2 : Nat.count B (k + s + 1) = k := by rw [Nat.count_succ, h1]; simp [hB]; omega
  have h3 := h.toGood.count_add (k + s)
  have h4 : Nat.count R (k + s + 1) = s := by omega
  have := h.toGood.sum_add (k + s + 1)
  rw [h2, h4] at this
  exact this

lemma two_alpha_sig : 2 * ∑ i ∈ range s, Nat.nth R i + 2 * sig k B = (k + s) * (k + s + 1) := by
  have h1 := h.alpha_sig
  have h2 := Finset.sum_range_id_mul_two (k + s + 1)
  rw [Nat.add_sub_cancel] at h2
  nlinarith

lemma sig_del : 2 * sig k B + 2 * del k s B = k * (k + 1) + 2 * (k * s) := by
  have h1 : sig k B + del k s B = ∑ i ∈ range k, (i + 1 + s) := by
    unfold sig del
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := h.b_le (mem_range.1 hi)
    omega
  have h2 := Finset.sum_range_id_mul_two k
  have h3 : ∑ i ∈ range k, (i + 1 + s) = ∑ i ∈ range k, i + k * (1 + s) := by
    simp [add_assoc, sum_add_distrib]
  have hk := h.hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h2
  nlinarith

/-- `β = σ - b_k ≥ k(k-1)/2`. -/
lemma beta_ge : k * (k - 1) + 2 * (k + s) ≤ 2 * sig k B := by
  have hk := h.hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  unfold sig
  rw [sum_range_succ]
  have h1 : ∑ i ∈ range m, (i + 1) ≤ ∑ i ∈ range m, Nat.nth B i := sum_le_sum fun i _ => h.b_ge i
  have h2 := Finset.sum_range_id_mul_two (m + 1)
  rw [sum_range_succ'] at h2
  have h3 := h.hbk
  simp only [Nat.add_sub_cancel] at h3 h2 ⊢
  rw [h3]
  nlinarith

/-- Room for the first sums. -/
lemma room : sig k B + 2 * k + 1 ≤ N ∧ 2 * k + 1 < sig k B := by
  have h1 := h.sig_del
  have h2 := h.hf
  have h3 := h.beta_ge
  have hk := h.hk
  have hs := h.hs
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, m + 5 = s + t + 1 := ⟨m + 4 - s, by omega⟩
  have h5 : (m + 5) * s ≤ (m + 5) * (m + 4) := Nat.mul_le_mul_left _ (by omega)
  simp only [show m + 5 - 1 = m + 4 by omega] at h3
  constructor
  · nlinarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
  · nlinarith

lemma sigR : R (sig k B) := by
  have := h.hB ((range k).image (Nat.nth B)) (by rw [card_image_nth h.infB, card_range])
    (by intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.1 hx; exact h.Bb i)
    (by rw [sum_image_nth h.infB]; exact le_trans (by unfold sig; omega) h.room.1)
  rwa [sum_image_nth h.infB] at this

lemma bk_gt : k + s < Nat.nth B k := by
  have := (nth_lt h.infB (i := k - 1) (j := k)).2 (by have := h.hk; omega)
  rwa [h.hbk] at this

/-- Everything strictly between `b_k` and `b_{k+1}` is red. -/
lemma gapR {n : ℕ} (h1 : k + s < n) (h2 : n < Nat.nth B k) : R n := by
  rcases h.or (show 1 ≤ n by omega) with hR | hB
  · exact hR
  · have := nth_succ_le h.infB (i := k - 1) hB (by rw [h.hbk]; exact h1)
    rw [show k - 1 + 1 = k by have := h.hk; omega] at this
    omega

/-- The red integers `b_k+1, …, b_{k+1}-1` are `ℓ_1, …, ℓ_{g-1}`. -/
lemma gap_list (j : ℕ) (hj : k + s + 1 + j < Nat.nth B k) : Nat.nth R (s + j) = k + s + 1 + j := by
  have lo : k + s + 1 + j ≤ Nat.nth R (s + j) := by
    have := nth_add_le h.infR s j
    have := h.r_gt (le_refl s)
    omega
  refine le_antisymm ?_ lo
  induction j with
  | zero =>
    have hR : R (k + s + 1) := h.gapR (by omega) (by omega)
    obtain ⟨i, hi⟩ := exists_nth hR
    have : ¬ i < s := fun hc => by have := h.r_lt hc; omega
    simp only [add_zero]
    rw [← hi, nth_le h.infR]; omega
  | succ j ih =>
    have e := ih (by omega) (by
      have := nth_add_le h.infR s j
      have := h.r_gt (le_refl s)
      omega)
    have hR : R (k + s + 1 + (j + 1)) := h.gapR (by omega) (by omega)
    exact nth_succ_le h.infR (i := s + j) hR (by omega)

/-- `σ + b_{k+1} - b_i` is red. -/
lemma shiftR {i : ℕ} (hi : i < k) (hg : Nat.nth B k ≤ 2 * k + 1) :
    R (sig k B + Nat.nth B k - Nat.nth B i) := by
  have hi' : i ∈ range (k + 1) := mem_range.2 (by omega)
  have e : ∑ x ∈ ((range (k + 1)).erase i).image (Nat.nth B), x
      = sig k B + Nat.nth B k - Nat.nth B i := by
    rw [sum_image_nth h.infB]
    have := add_sum_erase (range (k + 1)) (Nat.nth B) hi'
    rw [sum_range_succ] at this
    unfold sig; omega
  rw [← e]
  refine h.hB _ (by rw [card_image_nth h.infB, card_erase_of_mem hi', card_range]; rfl) ?_ ?_
  · intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.1 hx; exact h.Bb i
  · rw [e]; have := h.room.1; omega

/-- `σ` is in the red list, after the `s` small elements. -/
lemma exists_u : ∃ u, Nat.nth R (s + u) = sig k B := by
  obtain ⟨i, hi⟩ := exists_nth h.sigR
  have : ¬ i < s := fun hc => by
    have h1 := h.r_lt hc
    have h2 := h.beta_ge
    have : 0 < k * (k - 1) := Nat.mul_pos (by have := h.hk; omega) (by have := h.hk; omega)
    omega
  exact ⟨i - s, by rw [show s + (i - s) = i by omega, hi]⟩

variable {u : ℕ} (hu : Nat.nth R (s + u) = sig k B)
include hu

lemma l_le_of_le {j : ℕ} (hj : j ≤ u) : Nat.nth R (s + j) + (u - j) ≤ sig k B := by
  have := nth_add_le h.infR (s + j) (u - j)
  rwa [show s + j + (u - j) = s + u by omega, hu] at this

lemma l_le_of_gt (hg : Nat.nth B k ≤ 2 * k + 1) {i : ℕ} (hi : i < k) :
    Nat.nth R (s + (u + 1 + i)) + Nat.nth B (k - 1 - i) ≤ sig k B + Nat.nth B k := by
  induction i with
  | zero =>
    have h1 := h.shiftR (i := k - 1) (by omega) hg
    have h2 := h.bk_gt
    have h3 := h.hbk
    have := nth_succ_le h.infR (i := s + u) h1 (by omega)
    rw [show s + (u + 1 + 0) = s + u + 1 by omega, Nat.sub_zero]
    omega
  | succ i ih =>
    have ih := ih (by omega)
    have h1 := h.shiftR (i := k - 1 - (i + 1)) (by omega) hg
    have h2 := h.bk_gt
    have h3 := (nth_lt h.infB (i := k - 1 - (i + 1)) (j := k - 1 - i)).2 (by omega)
    have h4 := h.b_le' (i := k - 1 - i) (by omega)
    have := nth_succ_le h.infR (i := s + (u + 1 + i)) h1 (by omega)
    rw [show s + (u + 1 + (i + 1)) = s + (u + 1 + i) + 1 by omega]
    omega

/-- `u ≥ g - 1`. -/
lemma g_le_u (hg : Nat.nth B k ≤ 2 * k + 1) : Nat.nth B k ≤ k + s + u + 1 := by
  by_contra hc
  have h1 := h.gap_list u (by omega)
  have := h.room.2
  omega

/-- Lemma 8 (i): `r_{k+1} ≤ σ + k`. -/
lemma r_k_le (hg : Nat.nth B k ≤ 2 * k + 1) : Nat.nth R k ≤ sig k B + k := by
  have hs := h.hs
  by_cases hq : k - s ≤ u
  · have := h.l_le_of_le hu hq
    rw [show s + (k - s) = k by omega] at this
    omega
  · have h1 := h.l_le_of_gt hu hg (i := k - s - u - 1) (by omega)
    rw [show s + (u + 1 + (k - s - u - 1)) = k by omega,
      show k - 1 - (k - s - u - 1) = s + u by omega] at h1
    have h2 := h.b_ge (s + u)
    have h3 := h.g_le_u hu hg
    omega

/-- Lemma 8 (ii): bound for a tail of the `k` smallest red integers. Here `w = u - g + 1`. -/
lemma tail (hg : Nat.nth B k ≤ 2 * k + 1) {w : ℕ} (hw : w + Nat.nth B k = k + s + u + 1)
    {v m : ℕ} (hv : v + m = k - s) :
    ∑ j ∈ range m, Nat.nth R (s + (v + j)) + m * w
      ≤ ∑ j ∈ range m, (sig k B + v + j) + del k s B := by
  set e : ℕ → ℕ := fun i => i + 1 + s - Nat.nth B i with he
  set ε : ℕ → ℕ := fun J => if J ≤ u then 0 else e (k - 1 - (J - (u + 1))) with hε
  have hbk := h.bk_gt
  have pt : ∀ j ∈ range m, Nat.nth R (s + (v + j)) + w ≤ (sig k B + v + j) + ε (v + j) := by
    intro j hj
    have hj := mem_range.1 hj
    by_cases hc : v + j ≤ u
    · have := h.l_le_of_le hu hc
      simp only [hε, hc, ite_true]; omega
    · have h1 := h.l_le_of_gt hu hg (i := v + j - (u + 1)) (by omega)
      rw [show u + 1 + (v + j - (u + 1)) = v + j by omega] at h1
      have h2 := h.b_le (i := k - 1 - (v + j - (u + 1))) (by omega)
      simp only [hε, hc, ite_false, he]
      omega
  have h1 := sum_le_sum pt
  rw [sum_add_distrib, sum_add_distrib (f := fun j => sig k B + v + j)] at h1
  have h2 : ∑ j ∈ range m, ε (v + j) ≤ del k s B := by
    calc ∑ j ∈ range m, ε (v + j) ≤ ∑ J ∈ range (v + m), ε J := by
          rw [sum_range_add]; exact Nat.le_add_left _ _
      _ ≤ ∑ J ∈ range (u + 1 + k), ε J :=
          sum_le_sum_of_subset (range_mono (by omega))
      _ = ∑ i ∈ range k, e (k - 1 - i) := by
          rw [sum_range_add]
          have : ∑ x ∈ range (u + 1), ε x = 0 :=
            sum_eq_zero fun x hx => by have := mem_range.1 hx; simp [hε]; omega
          rw [this, zero_add]
          refine sum_congr rfl fun i _ => ?_
          simp only [hε]
          rw [ite_eq_right (by omega), show u + 1 + i - (u + 1) = i by omega]
      _ = del k s B := sum_range_reflect e k
  simp only [sum_const, card_range, smul_eq_mul] at h1
  omega

end Cfg

end WeakSchur
