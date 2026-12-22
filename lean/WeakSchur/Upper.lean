import WeakSchur.Final
import WeakSchur.Odd

/-! # Upper bound: assembly of the cases -/

open Finset

namespace WeakSchur

section Arith

variable {k s D c σ l N p : ℤ}

/-- Case 3b (`g ≥ 3`). -/
lemma arith_g3 (hk : 5 ≤ k) (hsk : s + 2 ≤ k) (hD : 0 ≤ D) (hp : 1 ≤ p)
    (hG : k * (k ^ 2 + 2 * k - 1) + (k - 1) * (s * (k - 2 - 2 * s)) ≤ 2 * N)
    (hσ : 2 * σ + 2 * D = k * (k + 1) + 2 * (k * s)) (hkσ : k * (k - 1) + 2 * (k + s) ≤ 2 * σ)
    (hc : 2 * c ≤ (k + s) * (k + s + 1) - 2 * σ + 2 * (2 * (k + s) + 3)
      + 2 * (k - s - 2) * (σ + 2) + (k - s - 2) * (k - s - 2 - 1) + 2 * D)
    (ht : N + p < c + σ ∨ N + (k + s + 3) < c + σ + k + 1) : False := by
  have key : 2 * c + 2 * (k - s - 2) * D + 4 * (σ - (k + s) - 1)
      ≤ k * (k ^ 2 + 2 * k - 1) + (k - 1) * (s * (k - 2 - 2 * s)) := by
    have e : 2 * (k - s - 2) * σ = (k - s - 2) * (k * (k + 1) + 2 * (k * s) - 2 * D) := by
      rw [← hσ]; ring
    nlinarith
  have hA : 0 ≤ (k - s - 2) * D := mul_nonneg (by linarith) hD
  rcases ht with ht | ht <;> nlinarith

/-- `s = k - 2`. -/
lemma arith_k2 (hk : 5 ≤ k) (hs : s = k - 2) (hD : 0 ≤ D) (hp : 1 ≤ p)
    (hf : k ^ 3 + 4 * k ^ 2 + 2 ≤ 2 * N + 5 * k)
    (hσ : 2 * σ + 2 * D = k * (k + 1) + 2 * (k * s)) (hkσ : k ≤ σ)
    (hc : 2 * c ≤ (k + s) * (k + s + 1) - 2 * σ + 2 * l + 2 * (σ + 1) + 2 * D)
    (hl : l ≤ σ) (ht : N + p < c + σ ∨ N + l < c + σ + k) : False := by
  subst hs
  have h1 : 0 ≤ (k - 5) * (k * k) := mul_nonneg (by linarith) (by positivity)
  rcases ht with ht | ht <;> nlinarith

/-- `s = k - 1`. -/
lemma arith_k1 (hk : 5 ≤ k) (hs : s = k - 1) (hD : 0 ≤ D) (hp : 1 ≤ p)
    (hf : k ^ 3 + 4 * k ^ 2 + 2 ≤ 2 * N + 5 * k)
    (hσ : 2 * σ + 2 * D = k * (k + 1) + 2 * (k * s)) (hkσ : k ≤ σ)
    (hc : 2 * c + 2 * σ = (k + s) * (k + s + 1) + 2 * l)
    (hl : l ≤ σ) (ht : N + p < c + σ ∨ N + l < c + σ + k) : False := by
  subst hs
  have h1 : 0 ≤ (k - 5) * (k * k) := mul_nonneg (by linarith) (by positivity)
  rcases ht with ht | ht <;> nlinarith

end Arith

namespace Cfg

variable {k N s : ℕ} {R B : ℕ → Prop}

/-- No good colouring exists. -/
lemma false (h : Cfg k N s R B) : False := by
  rcases h.pair_or_odd with ⟨j, hj, hp, hΔ⟩ | ⟨hs1, hodd⟩
  swap
  · exact h.case1 hs1 hodd
  by_cases hg : Nat.nth B k ≤ 2 * k + 1
  swap
  · exact h.case2 (by omega)
  obtain ⟨u, hu⟩ := h.exists_u
  have hk := h.hk
  have hs := h.hs
  have hgu := h.g_le_u hu hg
  have hbk := h.bk_gt
  have hbj := h.b_ge j
  have hl1 := h.l_le_of_le hu (j := 0) (by omega)
  rw [add_zero, Nat.sub_zero] at hl1
  have hroom := h.room
  -- integer versions
  have zk : (5 : ℤ) ≤ k := by exact_mod_cast hk
  have zσ : (2 * sig k B + 2 * del k s B : ℤ) = k * (k + 1) + 2 * (k * s) := by
    have := h.sig_del; zify at this; linarith
  have zβ : (k * (k - 1) + 2 * (k + s) : ℤ) ≤ 2 * sig k B := by
    have := h.beta_ge
    zify at this
    rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
  have zf : (k ^ 3 + 4 * k ^ 2 + 2 : ℤ) ≤ 2 * N + 5 * k := by exact_mod_cast h.hf
  have zG : (k * (k ^ 2 + 2 * k - 1) + (k - 1) * (s * (k - 2 - 2 * s)) : ℤ) ≤ 2 * N := by
    rw [← two_G hs]; have : (G k s : ℤ) ≤ N := by exact_mod_cast h.hG
    linarith
  have zD : (0 : ℤ) ≤ del k s B := by positivity
  have zp : (1 : ℤ) ≤ Nat.nth B j := by exact_mod_cast (by omega : 1 ≤ Nat.nth B j)
  -- `s = k - 1`
  by_cases hs1 : s + 1 = k
  · have hc := h.csum_split (v := 1) (m := 0) (by omega)
    simp only [range_one, sum_singleton, range_zero, sum_empty, add_zero] at hc
    have h2 := h.two_alpha_sig
    have zc : (2 * csum k R + 2 * sig k B : ℤ) = (k + s) * (k + s + 1) + 2 * Nat.nth R s := by
      zify at hc h2; rw [hc]; linarith
    have ht : N + Nat.nth B j < csum k R + sig k B ∨ N + Nat.nth R s < csum k R + sig k B + k := by
      rcases Nat.lt_or_ge (k + s + 1) (Nat.nth B k) with h3 | h3
      · have h4 := h.gap_list 0 (by omega)
        rw [add_zero, add_zero] at h4
        rcases h.tau2 (by omega) hg hj hp with h5 | h5 <;> omega
      · rcases h.tau1 (by omega) hj hp with h5 | h5 <;> omega
    exact arith_k1 zk (by omega) zD zp zf zσ (by omega) zc (by omega) (by exact_mod_cast ht)
  -- `g ≥ 3`
  by_cases hg3 : k + s + 3 ≤ Nat.nth B k
  · obtain ⟨w, hw⟩ : ∃ w, w + Nat.nth B k = k + s + u + 1 := ⟨k + s + u + 1 - Nat.nth B k, by omega⟩
    have hc := h.c_bound hu hg hw (v := 2) (m := k - s - 2) (by omega)
    have h3 := h.gap_list 0 (by omega)
    have h4 := h.gap_list 1 (by omega)
    rw [sum_range_succ, sum_range_one, h3, h4] at hc
    have em : ((k - s - 2 : ℕ) : ℤ) = k - s - 2 := by omega
    rw [em] at hc
    push_cast at hc
    have hmw : (0 : ℤ) ≤ (k - s - 2) * w := mul_nonneg (by omega) (by positivity)
    refine arith_g3 (c := csum k R) (p := Nat.nth B j) zk (by omega) zD zp zG zσ zβ
      (by linarith) ?_
    rcases h.tau2 (by omega) hg hj hp with h5 | h5
    · left; exact_mod_cast h5
    · right; zify at h5 hg3; linarith
  -- the bound on `c`, with `v = 1`
  obtain ⟨w, hw⟩ : ∃ w, w + Nat.nth B k = k + s + u + 1 := ⟨k + s + u + 1 - Nat.nth B k, by omega⟩
  have hc := h.c_bound hu hg hw (v := 1) (m := k - s - 1) (by omega)
  rw [sum_range_one, add_zero] at hc
  have em : ((k - s - 1 : ℕ) : ℤ) = k - s - 1 := by omega
  rw [em] at hc
  push_cast at hc
  have zl : (Nat.nth R s + u : ℤ) ≤ sig k B := by exact_mod_cast hl1
  have zΔ : (k + s : ℤ) ≤ Nat.nth B j + 1 + del k s B := by exact_mod_cast hΔ
  by_cases hs2 : s + 2 = k
  · -- `s = k - 2`
    have hmw : (0 : ℤ) ≤ (k - s - 1) * w := mul_nonneg (by omega) (by positivity)
    have e1 : (k - s - 1 : ℤ) = 1 := by omega
    have ht : N + Nat.nth B j < csum k R + sig k B ∨ N + Nat.nth R s < csum k R + sig k B + k := by
      rcases Nat.lt_or_ge (k + s + 1) (Nat.nth B k) with h3 | h3
      · have h4 := h.gap_list 0 (by omega)
        rw [add_zero, add_zero] at h4
        rcases h.tau2 (by omega) hg hj hp with h5 | h5 <;> omega
      · rcases h.tau1 (by omega) hj hp with h5 | h5 <;> omega
    rw [e1] at hc hmw
    exact arith_k2 (l := Nat.nth R s) zk (by omega) zD zp zf zσ (by omega) (by linarith) (by omega)
      (by exact_mod_cast ht)
  have zs : (s + 3 : ℤ) ≤ k := by omega
  rcases Nat.lt_or_ge (k + s + 1) (Nat.nth B k) with h3 | h3
  · -- `g = 2`
    have h4 := h.gap_list 0 (by omega)
    rw [add_zero, add_zero] at h4
    have ew : (w : ℤ) = u - 1 := by omega
    rw [ew, h4] at hc
    push_cast at hc
    refine h.final hu (arith_g2 (p := Nat.nth B j) zk (by positivity) zs zD (by omega) zf zG zσ zβ
      (by linarith) zΔ ?_)
    rcases h.tau2 (by omega) hg hj hp with h5 | h5
    · left; exact_mod_cast h5
    · right; zify at h5 h3; omega
  · -- `g = 1`
    have ew : (w : ℤ) = u := by omega
    rw [ew] at hc
    refine h.final hu (arith_g1 (l := Nat.nth R s) (p := Nat.nth B j) zk (by positivity) zs zD
      (by positivity) zf zG zσ zβ (by linarith) zl (by positivity) zΔ ?_)
    rcases h.tau1 (by omega) hj hp with h5 | h5
    · left; exact_mod_cast h5
    · right; exact_mod_cast h5

end Cfg

/-- A good colouring in which `B` reaches `k` elements first gives a configuration. -/
lemma Good.cfg {k N : ℕ} {R B : ℕ → Prop} (h : Good k N R B) (hk : 5 ≤ k)
    (hf : k ^ 3 + 4 * k ^ 2 + 2 ≤ 2 * N + 5 * k) (hG : ∀ s < k, G k s ≤ N)
    (hlt : Nat.nth B (k - 1) < Nat.nth R (k - 1)) : False := by
  classical
  have h1 := nth_add_le h.infB 0 (k - 1)
  have h0 := h.symm.pos (nth_mem h.infB 0)
  rw [zero_add] at h1
  have h2 := h.count_add (Nat.nth B (k - 1) - 1)
  rw [show Nat.nth B (k - 1) - 1 + 1 = Nat.nth B (k - 1) by omega,
    Nat.count_nth_of_infinite h.infB] at h2
  have h3 := Nat.count_monotone R hlt.le
  rw [Nat.count_nth_of_infinite h.infR] at h3
  have hs : Nat.nth B (k - 1) - k < k := by omega
  exact Cfg.false (s := Nat.nth B (k - 1) - k)
    { toGood := h, hk := hk, hs := hs, hbk := by omega, hf := hf, hG := hG _ hs }

/-- Every colouring has a monochromatic solution up to `F k`. -/
theorem upper_bound {k : ℕ} (hk : 5 ≤ k) (χ : ℕ → Bool) : Mono k (F k) χ := by
  by_contra hχ
  set N := F k with hN
  have mk : ∀ (c : Bool) (S : Finset ℕ), S.card = k → (∀ x ∈ S, 1 ≤ x) → (∀ x ∈ S, χ x = c) →
      ∑ x ∈ S, x ≤ N → χ (∑ x ∈ S, x) = !c := by
    intro c S h1 h2 h3 h4
    by_contra hc
    refine hχ ⟨S, h1, fun h0 => absurd (h2 0 h0) (by omega), h4, fun x hx => ?_⟩
    rw [h3 x hx]
    cases hh : χ (∑ x ∈ S, x) <;> cases c <;> simp_all
  -- outside `[1, N]` use the parity, so that both classes are infinite
  let R : ℕ → Prop := fun n => 1 ≤ n ∧ ((n ≤ N ∧ χ n = true) ∨ (N < n ∧ n % 2 = 0))
  let B : ℕ → Prop := fun n => 1 ≤ n ∧ ((n ≤ N ∧ χ n = false) ∨ (N < n ∧ n % 2 = 1))
  have hle : ∀ S : Finset ℕ, ∑ x ∈ S, x ≤ N → ∀ x ∈ S, x ≤ N := fun S hS x hx =>
    (single_le_sum (f := fun x => x) (by simp) hx).trans hS
  have hpos : ∀ S : Finset ℕ, S.card = k → (∀ x ∈ S, 1 ≤ x) → 1 ≤ ∑ x ∈ S, x := by
    intro S hS h1
    obtain ⟨x, hx⟩ : S.Nonempty := card_pos.1 (by omega)
    exact (h1 x hx).trans (single_le_sum (f := fun x => x) (by simp) hx)
  have good : Good k N R B :=
    { zR := fun h => absurd h.1 (by omega)
      zB := fun h => absurd h.1 (by omega)
      part := by
        intro n hn
        simp only [R, B, hn, true_and]
        rcases le_or_gt n N with h | h
        · cases hh : χ n <;> simp [h, not_lt.2 h]
        · simp [h, not_le.2 h]
      infR := Set.infinite_of_forall_exists_gt fun a =>
        ⟨2 * (a + N + 1), ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩, by omega⟩
      infB := Set.infinite_of_forall_exists_gt fun a =>
        ⟨2 * (a + N + 1) + 1, ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩, by omega⟩
      hR := by
        intro S hS h1 h2
        refine ⟨hpos S hS fun x hx => (h1 x hx).1, Or.inl ⟨h2, ?_⟩⟩
        refine mk true S hS (fun x hx => (h1 x hx).1) (fun x hx => ?_) h2
        rcases (h1 x hx).2 with h | h
        · exact h.2
        · exact absurd (hle S h2 x hx) (by omega)
      hB := by
        intro S hS h1 h2
        refine ⟨hpos S hS fun x hx => (h1 x hx).1, Or.inl ⟨h2, ?_⟩⟩
        refine mk false S hS (fun x hx => (h1 x hx).1) (fun x hx => ?_) h2
        rcases (h1 x hx).2 with h | h
        · exact h.2
        · exact absurd (hle S h2 x hx) (by omega) }
  have hf : k ^ 3 + 4 * k ^ 2 + 2 ≤ 2 * N + 5 * k := by
    have := four_le_F hk
    zify; rw [hN]; linarith
  have hG : ∀ s < k, G k s ≤ N := fun s hs => G_le_F hk hs
  rcases lt_trichotomy (Nat.nth B (k - 1)) (Nat.nth R (k - 1)) with h | h | h
  · exact good.cfg hk hf hG h
  · exact good.ne (nth_mem good.infR (k - 1)) (nth_mem good.infB (k - 1)) h.symm
  · exact good.symm.cfg hk hf hG h

end WeakSchur
