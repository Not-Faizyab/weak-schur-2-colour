import WeakSchur.Config

/-! # Cases 1 and 2 of the paper, and the inequality (5) for Case 3 -/

open Finset

namespace WeakSchur

namespace Cfg

variable {k N s : ℕ} {R B : ℕ → Prop} (h : Cfg k N s R B)
include h

/-- Either two consecutive integers occur among `b_1, …, b_k`, and the last such pair `(p, p+1)`
satisfies `b_k - p - 1 ≤ Δ` (inequality (4) of the paper), or we are in the odd/even case. -/
lemma pair_or_odd :
    (∃ j, j + 1 < k ∧ Nat.nth B (j + 1) = Nat.nth B j + 1 ∧ k + s ≤ Nat.nth B j + 1 + del k s B)
      ∨ (s + 1 = k ∧ ∀ j < k, Nat.nth B j = 2 * j + 1) := by
  classical
  have hk := h.hk
  have step : ∀ j, Nat.nth B (j + 1) ≠ Nat.nth B j + 1 → Nat.nth B j + 2 ≤ Nat.nth B (j + 1) := by
    intro j hj
    have := (nth_lt h.infB (i := j) (j := j + 1)).2 (by omega)
    omega
  have climb : ∀ i d, (∀ j, i ≤ j → j + 1 < k → Nat.nth B (j + 1) ≠ Nat.nth B j + 1) →
      i + d < k → Nat.nth B i + 2 * d ≤ Nat.nth B (i + d) := by
    intro i d hn
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have := ih (by omega)
      have := step (i + d) (hn _ (by omega) (by omega))
      rw [show i + (d + 1) = i + d + 1 by omega]
      omega
  by_cases hp : ∃ j, j + 1 < k ∧ Nat.nth B (j + 1) = Nat.nth B j + 1
  · left
    set J := (range k).filter fun j => j + 1 < k ∧ Nat.nth B (j + 1) = Nat.nth B j + 1 with hJ
    have hne : J.Nonempty := by
      obtain ⟨j, h1, h2⟩ := hp
      exact ⟨j, by simp only [hJ, mem_filter, mem_range]; exact ⟨by omega, h1, h2⟩⟩
    obtain ⟨-, h1, h2⟩ := mem_filter.1 (J.max'_mem hne)
    set j := J.max' hne
    refine ⟨j, h1, h2, ?_⟩
    have h3 := climb (j + 1) (k - 1 - (j + 1)) (by
      intro i hi hik hc
      have : i ∈ J := by simp only [hJ, mem_filter, mem_range]; exact ⟨by omega, hik, hc⟩
      have := J.le_max' i this
      omega) (by omega)
    rw [show j + 1 + (k - 1 - (j + 1)) = k - 1 by omega, h.hbk] at h3
    have h4 : (j + 1 + s - Nat.nth B j) + (j + 1 + 1 + s - Nat.nth B (j + 1)) ≤ del k s B := by
      have hsub : ({j, j + 1} : Finset ℕ) ⊆ range k := by
        intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact mem_range.2 (by omega)
        · rw [mem_singleton.1 hx]; exact mem_range.2 h1
      have := sum_le_sum_of_subset (f := fun i => i + 1 + s - Nat.nth B i) hsub
      rw [sum_pair (by omega)] at this
      exact this
    have h5 := h.b_le (i := j + 1) h1
    omega
  · right
    push Not at hp
    have hs := h.hs
    have hbk := h.hbk
    have h0 := h.b_ge 0
    have key : ∀ j < k, Nat.nth B 0 + 2 * j ≤ Nat.nth B j ∧
        Nat.nth B j + 2 * (k - 1 - j) ≤ Nat.nth B (k - 1) := by
      intro j hj
      constructor
      · have := climb 0 j (fun i _ hi => hp i hi) (by omega)
        rwa [zero_add] at this
      · have := climb j (k - 1 - j) (fun i _ hi => hp i hi) (by omega)
        rwa [show j + (k - 1 - j) = k - 1 by omega] at this
    have h1 := key (k - 1) (by omega)
    refine ⟨by omega, fun j hj => ?_⟩
    have := key j hj
    omega

/-- Inequality (5) of the paper: an exchange with `x` among the `k` smallest red integers. -/
lemma tau (hg : Nat.nth B k ≤ 2 * k + 1) {i : ℕ} (hi : i < k) {Q Y : Finset ℕ}
    (hQ : ∀ q ∈ Q, B q) (cQ : Q.card + 1 = k) (hY : ∀ y ∈ Y, B y) (cY : Y.card = k)
    (hQx : ∀ q ∈ Q, q < Nat.nth R i) (e : Nat.nth R i + ∑ q ∈ Q, q = ∑ y ∈ Y, y) :
    N < csum k R + ∑ q ∈ Q, q ∨ N + Nat.nth R i < csum k R + sig k B + k := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨hc1, hc2⟩ := hc
  have hk := h.hk
  have hpos : 0 < ∑ q ∈ Q, q := by
    obtain ⟨q, hq⟩ : Q.Nonempty := card_pos.1 (by omega)
    exact lt_of_lt_of_le (h.symm.pos (hQ q hq)) (single_le_sum (f := fun x => x) (by simp) hq)
  have hRY : R (∑ y ∈ Y, y) := h.hB Y cY hY (by
    have : Nat.nth R i ≤ csum k R :=
      single_le_sum (f := fun j => Nat.nth R j) (by simp) (mem_range.2 hi)
    omega)
  obtain ⟨m, hm⟩ := exists_nth hRY
  have hmi : i ≠ m := by rintro rfl; omega
  by_cases hmk : m < k
  · -- `ΣY` is among the `k` smallest: use the `(k+1)`-st red integer
    set I := ((range (k + 1)).erase i).erase m with hI
    have hi1 : i ∈ range (k + 1) := mem_range.2 (by omega)
    have hm1 : m ∈ (range (k + 1)).erase i := mem_erase.2 ⟨hmi.symm, mem_range.2 (by omega)⟩
    have cI : I.card + 1 = k := by
      rw [hI, card_erase_of_mem hm1, card_erase_of_mem hi1, card_range]; omega
    have sI : Nat.nth R i + (Nat.nth R m + ∑ j ∈ I, Nat.nth R j) = csum k R + Nat.nth R k := by
      rw [hI, add_sum_erase _ _ hm1, add_sum_erase _ _ hi1, sum_range_succ]; rfl
    obtain ⟨u, hu⟩ := h.exists_u
    have hrk := h.r_k_le hu hg
    refine h.toGood.exchange (x := Nat.nth R i) (Z := I.image (Nat.nth R)) (Q := Q) (Y := Y)
      (h.Rr i) ?_ ?_ (by rw [card_image_nth h.infR, cI]) hQ cQ hY cY e ?_ ?_ ?_
    · intro z hz; obtain ⟨j, _, rfl⟩ := mem_image.1 hz; exact h.Rr j
    · intro hz; obtain ⟨j, hj, e⟩ := mem_image.1 hz
      rw [Nat.nth_injective h.infR e] at hj; simp [hI] at hj
    · intro hz; obtain ⟨j, hj, e⟩ := mem_image.1 hz
      rw [← hm] at e
      rw [Nat.nth_injective h.infR e] at hj; simp [hI] at hj
    · intro hz; have := hQx _ hz; omega
    · rw [sum_image_nth h.infR, ← hm]; omega
  · set I := (range k).erase i with hI
    have hi1 : i ∈ range k := mem_range.2 hi
    have cI : I.card + 1 = k := by rw [hI, card_erase_of_mem hi1, card_range]; omega
    have sI : Nat.nth R i + ∑ j ∈ I, Nat.nth R j = csum k R := by
      rw [hI, add_sum_erase _ _ hi1]; rfl
    refine h.toGood.exchange (x := Nat.nth R i) (Z := I.image (Nat.nth R)) (Q := Q) (Y := Y)
      (h.Rr i) ?_ ?_ (by rw [card_image_nth h.infR, cI]) hQ cQ hY cY e ?_ ?_ ?_
    · intro z hz; obtain ⟨j, _, rfl⟩ := mem_image.1 hz; exact h.Rr j
    · intro hz; obtain ⟨j, hj, e⟩ := mem_image.1 hz
      rw [Nat.nth_injective h.infR e] at hj; simp [hI] at hj
    · intro hz; obtain ⟨j, hj, e⟩ := mem_image.1 hz
      rw [← hm] at e
      rw [Nat.nth_injective h.infR e] at hj; simp [hI] at hj; omega
    · intro hz; have := hQx _ hz; omega
    · rw [sum_image_nth h.infR]; omega

/-- Case 2: `b_k + 1, …, 2k+1` are all red. -/
lemma case2 (hg : 2 * k + 1 < Nat.nth B k) : False := by
  classical
  have hk := h.hk
  have hs := h.hs
  -- the red integers up to `2k+1` are the first `k+1`
  have hB1 : Nat.count B (2 * k + 2) = k := by
    refine le_antisymm ?_ ?_
    · by_contra hc
      have := (nth_lt_iff_count h.infB (i := k) (m := 2 * k + 2)).2 (by omega)
      omega
    · have := (nth_lt_iff_count h.infB (i := k - 1) (m := 2 * k + 2)).1 (by rw [h.hbk]; omega)
      omega
  have hR1 : Nat.count R (2 * k + 2) = k + 1 := by
    have := h.toGood.count_add (2 * k + 1)
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega] at this
    omega
  have htot : ∑ i ∈ range (k + 1), Nat.nth R i + sig k B = (2 * k + 1) * (k + 1) := by
    have h1 := h.toGood.sum_add (2 * k + 2)
    rw [hB1, hR1] at h1
    have h2 := Finset.sum_range_id_mul_two (2 * k + 2)
    rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega] at h2
    have : ∑ i ∈ range k, Nat.nth B i = sig k B := rfl
    rw [this] at h1
    nlinarith
  have hsmall : ∀ i, Nat.nth R i ≤ 2 * k + 1 ↔ i < k + 1 := by
    intro i
    have := nth_lt_iff_count h.infR (i := i) (m := 2 * k + 2)
    rw [hR1] at this
    omega
  have hN : (2 * k + 1) * (k + 1) ≤ N := by
    have := h.hf
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
    nlinarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
  have hroom := h.room
  -- the general exchange
  have ex : ∀ i q y₁ y₂, i < k → R q → R y₁ → R y₂ → q ≤ 2 * k + 1 → y₁ ≤ 2 * k + 1 →
      y₂ ≤ 2 * k + 1 → q ≠ y₁ → q ≠ y₂ → y₁ ≠ y₂ → Nat.nth B i + q = y₁ + y₂ → False := by
    intro i q y₁ y₂ hi hq hy₁ hy₂ lq l₁ l₂ n1 n2 n3 e
    obtain ⟨a, rfl⟩ := exists_nth hq
    obtain ⟨a₁, rfl⟩ := exists_nth hy₁
    obtain ⟨a₂, rfl⟩ := exists_nth hy₂
    rw [hsmall] at lq l₁ l₂
    have m1 : a₁ ≠ a := fun e => n1 (by rw [e])
    have m2 : a₂ ≠ a := fun e => n2 (by rw [e])
    have m3 : a₁ ≠ a₂ := fun e => n3 (by rw [e])
    set I := (range k).erase i with hI
    set IQ := ((range (k + 1)).erase a₁).erase a₂ with hIQ
    set IY := (range (k + 1)).erase a with hIY
    have hi1 : i ∈ range k := mem_range.2 hi
    have ha1 : a₁ ∈ range (k + 1) := mem_range.2 l₁
    have ha2 : a₂ ∈ (range (k + 1)).erase a₁ := mem_erase.2 ⟨m3.symm, mem_range.2 l₂⟩
    have ha : a ∈ range (k + 1) := mem_range.2 lq
    have sI : Nat.nth B i + ∑ j ∈ I, Nat.nth B j = sig k B := add_sum_erase _ _ hi1
    have sQ : Nat.nth R a₂ + ∑ j ∈ IQ, Nat.nth R j = ∑ j ∈ (range (k + 1)).erase a₁, Nat.nth R j :=
      add_sum_erase _ _ ha2
    have sQ' := add_sum_erase _ (Nat.nth R) ha1
    have sY : Nat.nth R a + ∑ j ∈ IY, Nat.nth R j = ∑ j ∈ range (k + 1), Nat.nth R j :=
      add_sum_erase _ _ ha
    have hYbig : 2 * k + 1 < ∑ y ∈ IY.image (Nat.nth R), y := by
      rw [sum_image_nth h.infR]
      have l1 := (hsmall a).2 lq
      have l2 := h.sig_del
      have l3 : (k + k * s : ℕ) ≤ k * k := by nlinarith
      nlinarith
    refine h.toGood.symm.exchange (x := Nat.nth B i) (Z := I.image (Nat.nth B))
      (Q := IQ.image (Nat.nth R)) (Y := IY.image (Nat.nth R)) (h.Bb i) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro z hz; obtain ⟨j, _, rfl⟩ := mem_image.1 hz; exact h.Bb j
    · intro hz; obtain ⟨j, hj, e⟩ := mem_image.1 hz
      rw [Nat.nth_injective h.infB e] at hj; simp [hI] at hj
    · rw [card_image_nth h.infB, card_erase_of_mem hi1, card_range]; omega
    · intro z hz; obtain ⟨j, _, rfl⟩ := mem_image.1 hz; exact h.Rr j
    · rw [card_image_nth h.infR, card_erase_of_mem ha2, card_erase_of_mem ha1, card_range]; omega
    · intro z hz; obtain ⟨j, _, rfl⟩ := mem_image.1 hz; exact h.Rr j
    · rw [card_image_nth h.infR, card_erase_of_mem ha, card_range]; rfl
    · rw [sum_image_nth h.infR, sum_image_nth h.infR]; omega
    · intro hz; obtain ⟨j, hj, e⟩ := mem_image.1 hz
      have := h.b_le' (i := j) (mem_range.1 (mem_of_mem_erase hj))
      omega
    · intro hz; obtain ⟨j, hj, e⟩ := mem_image.1 hz
      have := (hsmall j).2 (mem_range.1 (mem_of_mem_erase (mem_of_mem_erase hj)))
      rw [sum_image_nth h.infB] at e
      omega
    · rw [sum_image_nth h.infB, sum_image_nth h.infR]; omega
  have hbk := h.hbk
  have red : ∀ n, k + s < n → n ≤ 2 * k + 1 → R n := fun n h1 h2 => h.gapR h1 (by omega)
  by_cases hs2 : s + 2 ≤ k
  · exact ex (k - 1) (k + s + 3) (k + s + 1) (k + s + 2) (by omega) (red _ (by omega) (by omega))
      (red _ (by omega) (by omega)) (red _ (by omega) (by omega)) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  · have hs1 : s + 1 = k := by omega
    by_cases hr : ∃ r, 2 ≤ r ∧ r ≤ 2 * k - 2 ∧ R r ∧ B (r - 1)
    · obtain ⟨r, r1, r2, hr, hb⟩ := hr
      obtain ⟨i, hi⟩ := exists_nth hb
      have hik : i < k := by
        by_contra hc
        have := (nth_le h.infB (i := k) (j := i)).2 (by omega)
        omega
      exact ex i (2 * k + 1) r (2 * k) hik (red _ (by omega) (by omega)) hr
        (red _ (by omega) (by omega)) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    · push Not at hr
      -- then `1` and `2` are red
      have up : ∀ n, 1 ≤ n → n + 1 ≤ 2 * k - 2 → B n → B (n + 1) := by
        intro n h1 h2 hb
        rcases h.or (show 1 ≤ n + 1 by omega) with hR | hB
        · exact absurd hb (hr (n + 1) (by omega) h2 hR)
        · exact hB
      have all : ∀ n, 1 ≤ n → n ≤ 2 → ¬ B n := by
        intro n h1 h2 hb
        -- then `n, …, 2k-2` are blue, too many
        have : ∀ d, n + d ≤ 2 * k - 2 → B (n + d) := by
          intro d
          induction d with
          | zero => intro _; exact hb
          | succ d ih => intro hd; exact up (n + d) (by omega) (by omega) (ih (by omega))
        have h3 := this (2 * k - 2 - n) (by omega)
        have h4 : ∀ d, n + d ≤ 2 * k - 2 → ∃ i, Nat.nth B i = n + d ∧ d ≤ i := by
          intro d
          induction d with
          | zero => intro _; obtain ⟨i, hi⟩ := exists_nth hb; exact ⟨i, hi, by omega⟩
          | succ d ih =>
            intro hd
            obtain ⟨i, hi, hdi⟩ := ih (by omega)
            obtain ⟨j, hj⟩ := exists_nth (this (d + 1) hd)
            have := (nth_lt h.infB (i := i) (j := j)).1 (by omega)
            exact ⟨j, hj, by omega⟩
        obtain ⟨i, hi, hdi⟩ := h4 (2 * k - 2 - n) (by omega)
        have := (nth_lt h.infB (i := i) (j := k - 1)).1 (by omega)
        omega
      have r1 : R 1 := (h.or le_rfl).resolve_right (all 1 le_rfl (by omega))
      have r2 : R 2 := (h.or (by omega)).resolve_right (all 2 (by omega) le_rfl)
      exact ex (k - 1) 2 1 (2 * k) (by omega) r2 r1 (red _ (by omega) (by omega)) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end Cfg

end WeakSchur
