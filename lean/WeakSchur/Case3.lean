import WeakSchur.Cases

/-! # Case 3 of the paper: only near-extremal colourings survive -/

open Finset

namespace WeakSchur

namespace Cfg

variable {k N s : ℕ} {R B : ℕ → Prop} (h : Cfg k N s R B)
include h

/-- `c` as the sum of the `s` small red integers and the next `k - s` ones, split after `v`. -/
lemma csum_split {v m : ℕ} (hv : v + m = k - s) :
    csum k R = ∑ i ∈ range s, Nat.nth R i + (∑ j ∈ range v, Nat.nth R (s + j)
      + ∑ j ∈ range m, Nat.nth R (s + (v + j))) := by
  have hs := h.hs
  unfold csum
  rw [← sum_range_add (fun j => Nat.nth R (s + j)), hv, ← sum_range_add, show s + (k - s) = k by omega]

/-- The bound on `c` with the first `v` of the `ℓ_j` kept, over `ℤ`. -/
lemma c_bound {u : ℕ} (hu : Nat.nth R (s + u) = sig k B) (hg : Nat.nth B k ≤ 2 * k + 1) {w : ℕ}
    (hw : w + Nat.nth B k = k + s + u + 1) {v m : ℕ} (hv : v + m = k - s) :
    (2 * csum k R : ℤ) + 2 * m * w ≤ (k + s) * (k + s + 1) - 2 * sig k B
      + 2 * ∑ j ∈ range v, (Nat.nth R (s + j) : ℤ) + 2 * m * (sig k B + v) + m * (m - 1)
      + 2 * del k s B := by
  have h1 := h.tail hu hg hw hv
  have h2 := h.csum_split hv
  have h3 := h.two_alpha_sig
  have h4 : 2 * ∑ j ∈ range m, (sig k B + v + j) = 2 * (m * (sig k B + v)) + m * (m - 1) := by
    rw [sum_add_distrib]
    have := Finset.sum_range_id_mul_two m
    simp only [sum_const, card_range, smul_eq_mul]
    omega
  have h5 : ((m * (m - 1) : ℕ) : ℤ) = m * (m - 1) := by
    rcases m with _ | m
    · simp
    · push_cast [Nat.add_sub_cancel]; ring
  zify at h1 h2 h3 h4
  rw [show ((m : ℤ) * ((m - 1 : ℕ) : ℤ)) = m * (m - 1) by rw [← h5]; push_cast; ring] at h4
  nlinarith

/-- The exchange for `b_{k+1} = b_k + 1`. -/
lemma tau1 (hg : Nat.nth B k = k + s + 1) {j : ℕ} (hj : j + 1 < k)
    (hp : Nat.nth B (j + 1) = Nat.nth B j + 1) :
    N + Nat.nth B j + 1 < csum k R + sig k B ∨ N + Nat.nth R s < csum k R + sig k B + k := by
  classical
  have hs := h.hs
  have hx1 : k + s + 2 ≤ Nat.nth R s := by
    have h1 := h.r_gt le_rfl
    have h2 : Nat.nth R s ≠ k + s + 1 := by rw [← hg]; exact h.ne (h.Rr s) (h.Bb k)
    omega
  have hB : B (Nat.nth R s - 1) := by
    refine (h.or (by omega)).resolve_left fun hR => ?_
    obtain ⟨i, hi⟩ := exists_nth hR
    have h1 := (nth_lt h.infR (i := i) (j := s)).1 (by omega)
    have := h.r_lt h1
    omega
  have mj : j ∈ range k := mem_range.2 (by omega)
  have mj1 : j + 1 ∈ range k := mem_range.2 hj
  have sQ : Nat.nth B (j + 1) + ∑ i ∈ (range k).erase (j + 1), Nat.nth B i = sig k B :=
    add_sum_erase _ _ mj1
  have sY : Nat.nth B j + ∑ i ∈ (range k).erase j, Nat.nth B i = sig k B :=
    add_sum_erase _ _ mj
  have nx : Nat.nth R s - 1 ∉ ((range k).erase j).image (Nat.nth B) := by
    intro hc; obtain ⟨i, hi, e⟩ := mem_image.1 hc
    have := h.b_le' (mem_range.1 (mem_of_mem_erase hi)); omega
  have := h.tau (by omega) hs (Q := ((range k).erase (j + 1)).image (Nat.nth B))
    (Y := insert (Nat.nth R s - 1) (((range k).erase j).image (Nat.nth B))) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [sum_image_nth h.infB] at this; omega
  · intro q hq; obtain ⟨i, _, rfl⟩ := mem_image.1 hq; exact h.Bb i
  · rw [card_image_nth h.infB, card_erase_of_mem mj1, card_range]; omega
  · intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · exact hB
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hy; exact h.Bb i
  · rw [card_insert_of_notMem nx, card_image_nth h.infB, card_erase_of_mem mj, card_range]; omega
  · intro q hq; obtain ⟨i, hi, rfl⟩ := mem_image.1 hq
    have := h.b_le' (mem_range.1 (mem_of_mem_erase hi)); omega
  · rw [sum_insert nx, sum_image_nth h.infB, sum_image_nth h.infB]; omega

/-- The exchange for `b_{k+1} = b_k + g`, `2 ≤ g ≤ k - s + 1`. -/
lemma tau2 (hg2 : k + s + 2 ≤ Nat.nth B k) (hg : Nat.nth B k ≤ 2 * k + 1) {j : ℕ} (hj : j + 1 < k)
    (hp : Nat.nth B (j + 1) = Nat.nth B j + 1) :
    N + Nat.nth B j < csum k R + sig k B ∨ N + Nat.nth B k < csum k R + sig k B + k + 1 := by
  classical
  have hs := h.hs
  obtain ⟨d, hd⟩ : ∃ d, Nat.nth B k = k + s + 2 + d := ⟨_, (Nat.add_sub_of_le hg2).symm⟩
  have hx := h.gap_list d (by omega)
  have mj : j ∈ range k := mem_range.2 (by omega)
  have mj1 : j + 1 ∈ range k := mem_range.2 hj
  have sQ : Nat.nth B j + ∑ i ∈ (range k).erase j, Nat.nth B i = sig k B :=
    add_sum_erase _ _ mj
  have sY : Nat.nth B (j + 1) + ∑ i ∈ (range k).erase (j + 1), Nat.nth B i = sig k B :=
    add_sum_erase _ _ mj1
  have nx : Nat.nth B k ∉ ((range k).erase (j + 1)).image (Nat.nth B) := by
    intro hc; obtain ⟨i, hi, e⟩ := mem_image.1 hc
    have := h.b_le' (mem_range.1 (mem_of_mem_erase hi)); omega
  have := h.tau hg (i := s + d) (by omega) (Q := ((range k).erase j).image (Nat.nth B))
    (Y := insert (Nat.nth B k) (((range k).erase (j + 1)).image (Nat.nth B))) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [sum_image_nth h.infB] at this; omega
  · intro q hq; obtain ⟨i, _, rfl⟩ := mem_image.1 hq; exact h.Bb i
  · rw [card_image_nth h.infB, card_erase_of_mem mj, card_range]; omega
  · intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · exact h.Bb k
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hy; exact h.Bb i
  · rw [card_insert_of_notMem nx, card_image_nth h.infB, card_erase_of_mem mj1, card_range]; omega
  · intro q hq; obtain ⟨i, hi, rfl⟩ := mem_image.1 hq
    have := h.b_le' (mem_range.1 (mem_of_mem_erase hi)); omega
  · rw [sum_insert nx, sum_image_nth h.infB, sum_image_nth h.infB]; omega

end Cfg

/-! ### Pure inequalities -/

section Arith

variable {k s D u c σ l N p : ℤ}

/-- What remains after Case 3, all doubled: (10), (11) of the paper and `c > N - 2σ`. -/
structure Near (k s D u c σ N : ℤ) : Prop where
  s2 : 2 ≤ s
  ks : 2 * s + 3 ≤ k
  c_le : 2 * c + 2 * (k - s) * u + 2 * (k - s - 2) * D
    ≤ k * (k ^ 2 + 2 * k - 1) + (k - 1) * (s * (k - 2 - 2 * s))
  lam2 : s = 2 → 2 * (k - s - 2) * D + 2 * (k - s - 1) * u ≤ (k - 1) * (k - 6)
  lam3 : 3 ≤ s → 2 * (k - s - 2) * D + 2 * (k - s - 1) * u ≤ (k - 1) * (k + 2 * s)
  c_ge : N < c + 2 * σ

/-- Case 3d (`g = 1`), with `s ≤ k - 3`: near-extremal, or `D = u = 0` and `s` is `1` or `(k-2)/2`. -/
lemma arith_g1 (hk : 5 ≤ k) (hs : 0 ≤ s) (hsk : s + 3 ≤ k) (hD : 0 ≤ D) (hu : 0 ≤ u)
    (hf : k ^ 3 + 4 * k ^ 2 ≤ 2 * N + 5 * k)
    (hG : k * (k ^ 2 + 2 * k - 1) + (k - 1) * (s * (k - 2 - 2 * s)) ≤ 2 * N + 2)
    (hσ : 2 * σ + 2 * D = k * (k + 1) + 2 * (k * s)) (hkσ : k * (k - 1) + 2 * (k + s) ≤ 2 * σ)
    (hc : 2 * c + 2 * (k - s - 1) * u ≤ (k + s) * (k + s + 1) - 2 * σ + 2 * l
      + 2 * (k - s - 1) * (σ + 1) + (k - s - 1) * (k - s - 1 - 1) + 2 * D)
    (hl : l + u ≤ σ) (hl0 : 0 ≤ l) (hp : k + s ≤ p + 1 + D)
    (ht : N + p + 1 < c + σ ∨ N + l < c + σ + k) :
    Near k s D u c σ N ∨ (D = 0 ∧ u = 0 ∧
      2 * c ≤ k * (k ^ 2 + 2 * k - 1) + (k - 1) * (s * (k - 2 - 2 * s)) ∧
      ((s = 1 ∧ 2 * N + 2 = k ^ 3 + 4 * k ^ 2 - 5 * k + 2) ∨ 2 * s + 2 = k)) := by
  have key : 2 * c + 2 * (k - s - 1) * u + 2 * (k - s - 2) * D + 2 * (σ - l)
      ≤ k * (k ^ 2 + 2 * k - 1) + (k - 1) * (s * (k - 2 - 2 * s)) := by
    have e : 2 * (k - s - 1) * σ = (k - s - 1) * (k * (k + 1) + 2 * (k * s) - 2 * D) := by
      rw [← hσ]; ring
    nlinarith
  -- (9) of the paper, doubled
  have h8 : 2 * N + 2 - (k * (k ^ 2 + 2 * k - 1) + (k - 1) * (s * (k - 2 - 2 * s)))
      + 2 * ((k - s - 2) * D) + 2 * ((k - s - 1) * u) ≤ (k - 1) * (k + 2 * s) := by
    rcases ht with ht | ht
    · nlinarith
    · nlinarith
  have hA : D ≤ (k - s - 2) * D := le_mul_of_one_le_left hD (by linarith)
  have hU : u ≤ (k - s - 1) * u := le_mul_of_one_le_left hu (by linarith)
  rcases lt_or_ge s 2 with hs2 | hs2
  · have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl
    · exfalso; nlinarith
    · right
      have h1 : 2 * D + 2 * u ≤ 0 := by nlinarith
      have hD0 : D = 0 := by linarith
      have hu0 : u = 0 := by linarith
      subst hD0 hu0
      exact ⟨rfl, rfl, by nlinarith, Or.inl ⟨rfl, by nlinarith⟩⟩
  rcases lt_or_ge k (2 * s + 3) with hks | hks
  · right
    have h1 : 0 ≤ 2 * s - k + 2 := by omega
    have h3 : 2 * s - k + 2 ≤ (k - 1) * ((s - 1) * (2 * s - k + 2)) := by
      have h4 : 1 ≤ (k - 1) * (s - 1) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h4 h1]
    have h2 : (2 * s - k + 2) + 2 * D + 2 * u ≤ 0 := by nlinarith
    exact ⟨by linarith, by linarith, by nlinarith, Or.inr (by linarith)⟩
  · left
    refine ⟨hs2, hks, by nlinarith, ?_, ?_, ?_⟩
    · rintro rfl; nlinarith
    · intro _; nlinarith
    · rcases ht with ht | ht <;> nlinarith

/-- Case 3c (`g = 2`), with `s ≤ k - 3`; here `u ≥ 1`. -/
lemma arith_g2 (hk : 5 ≤ k) (hs : 0 ≤ s) (hsk : s + 3 ≤ k) (hD : 0 ≤ D) (hu : 1 ≤ u)
    (hf : k ^ 3 + 4 * k ^ 2 ≤ 2 * N + 5 * k)
    (hσ : 2 * σ + 2 * D = k * (k + 1) + 2 * (k * s)) (hkσ : k * (k - 1) + 2 * (k + s) ≤ 2 * σ)
    (hc : 2 * c + 2 * (k - s - 1) * (u - 1) ≤ (k + s) * (k + s + 1) - 2 * σ + 2 * (k + s + 1)
      + 2 * (k - s - 1) * (σ + 1) + (k - s - 1) * (k - s - 1 - 1) + 2 * D)
    (hG : k * (k ^ 2 + 2 * k - 1) + (k - 1) * (s * (k - 2 - 2 * s)) ≤ 2 * N + 2)
    (hp : k + s ≤ p + 1 + D)
    (ht : N + p < c + σ ∨ N + (k + s + 1) < c + σ + k) : Near k s D u c σ N := by
  have key : 2 * c + 2 * (k - s - 1) * (u - 1) + 2 * (k - s - 2) * D + 2 * (σ - (k + s + 1))
      ≤ k * (k ^ 2 + 2 * k - 1) + (k - 1) * (s * (k - 2 - 2 * s)) := by
    have e : 2 * (k - s - 1) * σ = (k - s - 1) * (k * (k + 1) + 2 * (k * s) - 2 * D) := by
      rw [← hσ]; ring
    nlinarith
  have hA : 0 ≤ (k - s - 3) * D := mul_nonneg (by linarith) hD
  have hU : 0 ≤ (k - s - 1) * (u - 1) := mul_nonneg (by linarith) (by linarith)
  -- (8) of the paper, doubled
  have h7 : 2 * N + 2 - (k * (k ^ 2 + 2 * k - 1) + (k - 1) * (s * (k - 2 - 2 * s)))
      + 2 * ((k - s - 3) * D) + 2 * ((k - s - 1) * (u - 1)) ≤ 2 * k := by
    rcases ht with ht | ht
    · nlinarith
    · nlinarith
  have hs3 : 3 ≤ s := by
    by_contra hc'
    have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases this with rfl | rfl | rfl <;> nlinarith
  have hks : 2 * s + 3 ≤ k := by
    by_contra hc'
    have h1 : 0 ≤ 2 * s - k + 2 := by omega
    have h2 : 0 ≤ (k - 1) * (s * (2 * s - k + 2)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) h1)
    nlinarith
  have hu2 : u ≤ 2 := by
    by_contra hc'
    have : (k - s - 1) * 2 ≤ (k - s - 1) * (u - 1) :=
      mul_le_mul_of_nonneg_left (by omega) (by linarith)
    nlinarith
  have hD2 : D ≤ 3 := by
    by_contra hc'
    have : (k - s - 3) * 4 ≤ (k - s - 3) * D :=
      mul_le_mul_of_nonneg_left (by omega) (by linarith)
    nlinarith
  refine ⟨by linarith, hks, ?_, by intro h2; omega, ?_, ?_⟩
  · nlinarith
  · intro _
    have h1 : (k - s - 2) * D ≤ (k - s - 2) * 3 := mul_le_mul_of_nonneg_left hD2 (by linarith)
    have h2 : (k - s - 1) * u ≤ (k - s - 1) * 2 := mul_le_mul_of_nonneg_left hu2 (by linarith)
    nlinarith
  · rcases ht with ht | ht <;> nlinarith

end Arith

end WeakSchur
