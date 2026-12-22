import WeakSchur.Final
import WeakSchur.Odd

/-! # Upper bound and optimal colourings: assembly of the cases (Section 6 of the paper) -/

open Finset

namespace WeakSchur

section Arith

variable {k s D c σ l N p : ℤ}

/-- Case 3b (`g ≥ 3`). -/
lemma arith_g3 (hk : 5 ≤ k) (hsk : s + 2 ≤ k) (hD : 0 ≤ D) (hp : 1 ≤ p)
    (hG : k * (k ^ 2 + 2 * k - 1) + (k - 1) * (s * (k - 2 - 2 * s)) ≤ 2 * N + 2)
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
    (hf : k ^ 3 + 4 * k ^ 2 ≤ 2 * N + 5 * k)
    (hσ : 2 * σ + 2 * D = k * (k + 1) + 2 * (k * s)) (hkσ : k ≤ σ)
    (hc : 2 * c ≤ (k + s) * (k + s + 1) - 2 * σ + 2 * l + 2 * (σ + 1) + 2 * D)
    (hl : l ≤ σ) (ht : N + p < c + σ ∨ N + l < c + σ + k) : False := by
  subst hs
  have h1 : 0 ≤ (k - 5) * (k * k) := mul_nonneg (by linarith) (by positivity)
  rcases ht with ht | ht <;> nlinarith

/-- `s = k - 1`. -/
lemma arith_k1 (hk : 5 ≤ k) (hs : s = k - 1) (hD : 0 ≤ D) (hp : 1 ≤ p)
    (hf : k ^ 3 + 4 * k ^ 2 ≤ 2 * N + 5 * k)
    (hσ : 2 * σ + 2 * D = k * (k + 1) + 2 * (k * s)) (hkσ : k ≤ σ)
    (hc : 2 * c + 2 * σ = (k + s) * (k + s + 1) + 2 * l)
    (hl : l ≤ σ) (ht : N + p < c + σ ∨ N + l < c + σ + k) : False := by
  subst hs
  have h1 : 0 ≤ (k - 5) * (k * k) := mul_nonneg (by linarith) (by positivity)
  rcases ht with ht | ht <;> nlinarith

/-- In the near-extremal case `c > N` forces equality everywhere. -/
lemma Near.eq {u : ℤ} (h : Near k s D u c σ N) (hD : 0 ≤ D) (hu : 0 ≤ u) (hc : N + 1 ≤ c)
    (hG : k * (k ^ 2 + 2 * k - 1) + (k - 1) * (s * (k - 2 - 2 * s)) ≤ 2 * N + 2) :
    u = 0 ∧ D = 0 ∧ k * (k ^ 2 + 2 * k - 1) + (k - 1) * (s * (k - 2 - 2 * s)) = 2 * N + 2 := by
  have h1 := h.c_le
  have h2 := h.s2
  have h3 := h.ks
  have h4 : u ≤ (k - s) * u := le_mul_of_one_le_left hu (by linarith)
  have h5 : D ≤ (k - s - 2) * D := le_mul_of_one_le_left hD (by linarith)
  have e1 : 2 * (k - s) * u = 2 * ((k - s) * u) := by ring
  have e2 : 2 * (k - s - 2) * D = 2 * ((k - s - 2) * D) := by ring
  rw [e1, e2] at h1
  exact ⟨by linarith, by linarith, by linarith⟩

end Arith

/-- Lemma 9 of the paper. Every integer between the least and the largest sum of `k` distinct elements of `[a, b]` is
such a sum. -/
lemma interval_sum (k : ℕ) : ∀ a b t : ℕ, 2 * k * a + k * (k - 1) ≤ 2 * t →
    2 * t + k * (k - 1) ≤ 2 * k * b → ∃ S ⊆ Icc a b, S.card = k ∧ ∑ x ∈ S, x = t := by
  induction k with
  | zero => intro a b t _ h2; exact ⟨∅, by simp, by simp, by simp; omega⟩
  | succ k ih =>
    intro a b t h1 h2
    simp only [Nat.add_sub_cancel] at h1 h2
    have hT := two_tri' k
    set m := k * a + k * (k - 1) / 2 with hm
    have h2m : 2 * m = 2 * k * a + k * (k - 1) := by rw [hm, mul_add, hT]; ring
    have hkk : k * (k - 1) + 2 * k = (k + 1) * k := by
      rcases k with _ | k
      · rfl
      · simp only [Nat.add_sub_cancel]; ring
    have hmt : m + a + k ≤ t := by nlinarith
    -- the largest summand
    obtain ⟨x, hx⟩ : ∃ x, x = min b (t - m) := ⟨_, rfl⟩
    have hxb : x ≤ b := by omega
    have hxt : x ≤ t - m := by omega
    have hab : a + k ≤ b := by
      by_contra hc
      have : (k + 1) * (b + 1) ≤ (k + 1) * (a + k) := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    have hxa : a + k ≤ x := by omega
    obtain ⟨y, hy⟩ : ∃ y, x = y + 1 ∨ (x = 0 ∧ y = 0) := ⟨x - 1, by omega⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · refine ⟨{t}, by simp; omega, by simp, by simp⟩
    have hy : x = y + 1 := by omega
    obtain ⟨S, hS1, hS2, hS3⟩ := ih a y (t - x) (by omega) (by
      rcases le_total b (t - m) with h | h
      · have e : x = b := by omega
        have : t = (t - x) + (y + 1) := by omega
        have hb : b = y + 1 := by omega
        rw [hb] at h2
        nlinarith
      · have e : t - x = m := by omega
        rw [e, h2m]
        have : k * (a + k) ≤ k * (y + 1) := Nat.mul_le_mul_left _ (by omega)
        nlinarith)
    have hxS : x ∉ S := fun hc => by have := mem_Icc.1 (hS1 hc); omega
    refine ⟨insert x S, ?_, by rw [card_insert_of_notMem hxS, hS2], by
      rw [sum_insert hxS, hS3]; omega⟩
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact mem_Icc.2 ⟨by omega, hxb⟩
    · have := mem_Icc.1 (hS1 hz); exact mem_Icc.2 ⟨this.1, by omega⟩

namespace Cfg

variable {k N s : ℕ} {R B : ℕ → Prop}

/-- If `Δ = 0` and `ℓ_1 = σ`, then exactly `1, …, s` are red below `σ`. -/
lemma shape (h : Cfg k N s R B) (hD : del k s B = 0) (hl : Nat.nth R s = sig k B) {n : ℕ}
    (h1 : 1 ≤ n) (h2 : n < sig k B) : R n ↔ n ≤ s := by
  have hb : ∀ i < k, Nat.nth B i = i + 1 + s := by
    intro i hi
    have h3 := (sum_eq_zero_iff.1 hD) i (mem_range.2 hi)
    have h4 := h.b_le hi
    omega
  have hk := h.hk
  constructor
  · intro hR
    by_contra hc
    obtain ⟨j, hj⟩ := exists_nth hR
    have hjs : j < s := by rw [← nth_lt h.infR, hj, hl]; exact h2
    have h3 := h.r_lt hjs
    have h4 := hb (n - s - 1) (by omega)
    exact h.disj hR (by rw [show n = Nat.nth B (n - s - 1) by omega]; exact h.Bb _)
  · intro hn
    refine (h.or h1).resolve_right fun hB => ?_
    obtain ⟨i, hi⟩ := exists_nth hB
    rcases lt_or_ge i k with hik | hik
    · have := hb i hik; omega
    · have h3 := (nth_le h.infB (i := k) (j := i)).2 hik
      have := h.bk_gt; omega

/-- If `Δ = 0` and `ℓ_1 = σ`, then the sums of `k` blue integers below `σ` fill an interval. -/
lemma fill (h : Cfg k N s R B) (hD : del k s B = 0) (hl : Nat.nth R s = sig k B) {t : ℕ}
    (h1 : sig k B ≤ t) (h2 : 2 * t + k * (k - 1) ≤ 2 * k * (sig k B - 1)) (h3 : t ≤ N) : R t := by
  have hσ := h.sig_del
  rw [hD] at hσ
  have hk := h.hk
  have hr := h.room
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨S, hS1, hS2, hS3⟩ := interval_sum k (s + 1) (sig k B - 1) t (by
    rw [hm] at hσ h1 ⊢; simp only [Nat.add_sub_cancel]; nlinarith) h2
  rw [← hS3]
  refine h.hB S hS2 (fun x hx => ?_) (by rw [hS3]; exact h3)
  have hx := mem_Icc.1 (hS1 hx)
  have h4 := h.shape hD hl (n := x) (by omega) (by omega)
  refine (h.or (by omega)).resolve_left fun hR => ?_
  have := h4.1 hR; omega

set_option maxHeartbeats 1000000 in
-- one long case analysis
/-- A good colouring of `[1, N]` with `F k ≤ N + 1` starts like an optimal one, and `N + 1 = F k`. -/
lemma extremal (h : Cfg k N s R B) : del k s B = 0 ∧ Nat.nth R s = sig k B ∧
    ((s = 1 ∧ (2 * N + 2 : ℤ) = k ^ 3 + 4 * k ^ 2 - 5 * k + 2) ∨
      (2 ≤ s ∧ 2 * s + 3 ≤ k ∧ G k s = N + 1)) := by
  rcases h.pair_or_odd with ⟨j, hj, hp, hΔ⟩ | ⟨hs1, hodd⟩
  swap
  · exact (h.case1 hs1 hodd).elim
  by_cases hg : Nat.nth B k ≤ 2 * k + 1
  swap
  · exact (h.case2 (by omega)).elim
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
  have zf : (k ^ 3 + 4 * k ^ 2 : ℤ) ≤ 2 * N + 5 * k := by exact_mod_cast h.hf
  have zG : (k * (k ^ 2 + 2 * k - 1) + (k - 1) * (s * (k - 2 - 2 * s)) : ℤ) ≤ 2 * N + 2 := by
    rw [← two_G hs]; have : (G k s : ℤ) ≤ N + 1 := by exact_mod_cast h.hG
    linarith
  -- a near-extremal colouring has `c = G_s = N + 1`, `u = 0` and `Δ = 0`
  have near : Near (k : ℤ) s (del k s B) u (csum k R) (sig k B) N →
      del k s B = 0 ∧ Nat.nth R s = sig k B ∧
      ((s = 1 ∧ (2 * N + 2 : ℤ) = k ^ 3 + 4 * k ^ 2 - 5 * k + 2) ∨
        (2 ≤ s ∧ 2 * s + 3 ≤ k ∧ G k s = N + 1)) := by
    intro hn
    have hcN : N + 1 ≤ csum k R := by
      by_contra hc'
      exact h.final hu hn (by omega)
    have h7 := two_G hs
    obtain ⟨e1, e2, e3⟩ := hn.eq (by positivity) (by positivity) (by exact_mod_cast hcN) zG
    have hu0 : u = 0 := by exact_mod_cast e1
    rw [← h7] at e3
    have e4 : (G k s : ℤ) = N + 1 := by linarith
    have h2 := hn.s2
    have h3 := hn.ks
    exact ⟨by exact_mod_cast e2, by rw [hu0, add_zero] at hu; exact hu,
      Or.inr ⟨by omega, by omega, by exact_mod_cast e4⟩⟩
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
    exact (arith_k1 zk (by omega) zD zp zf zσ (by omega) zc (by omega) (by exact_mod_cast ht)).elim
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
    refine (arith_g3 (c := csum k R) (p := Nat.nth B j) zk (by omega) zD zp zG zσ zβ
      (by linarith) ?_).elim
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
    exact (arith_k2 (l := Nat.nth R s) zk (by omega) zD zp zf zσ (by omega) (by linarith) (by omega)
      (by exact_mod_cast ht)).elim
  have zs : (s + 3 : ℤ) ≤ k := by omega
  rcases Nat.lt_or_ge (k + s + 1) (Nat.nth B k) with h3 | h3
  · -- `g = 2`
    have h4 := h.gap_list 0 (by omega)
    rw [add_zero, add_zero] at h4
    have ew : (w : ℤ) = u - 1 := by omega
    rw [ew, h4] at hc
    push_cast at hc
    refine near (arith_g2 (p := Nat.nth B j) zk (by positivity) zs zD (by omega) zf zσ zβ
      (by linarith) zG zΔ ?_)
    rcases h.tau2 (by omega) hg hj hp with h5 | h5
    · left; exact_mod_cast h5
    · right; zify at h5 h3; omega
  · -- `g = 1`
    have ew : (w : ℤ) = u := by omega
    rw [ew] at hc
    have ht : (N + Nat.nth B j + 1 : ℤ) < csum k R + sig k B
        ∨ (N + Nat.nth R s : ℤ) < csum k R + sig k B + k := by
      rcases h.tau1 (by omega) hj hp with h5 | h5
      · left; exact_mod_cast h5
      · right; exact_mod_cast h5
    rcases arith_g1 (l := Nat.nth R s) (p := Nat.nth B j) zk (by positivity) zs zD
      (by positivity) zf zG zσ zβ (by linarith) zl (by positivity) zΔ ht with hn | ⟨e1, e2, e3, e4⟩
    · exact near hn
    · have hD0 : del k s B = 0 := by exact_mod_cast e1
      have hu0 : u = 0 := by exact_mod_cast e2
      have hl : Nat.nth R s = sig k B := by rw [hu0, add_zero] at hu; exact hu
      rcases e4 with ⟨e4, e5⟩ | e4
      · exact ⟨hD0, hl, Or.inl ⟨by exact_mod_cast e4, e5⟩⟩
      · -- `s = (k-2)/2`: then `c ≤ N` is also a sum of `k` blue integers
        exfalso
        have e6 : (k : ℤ) = 2 * s + 2 := e4.symm
        have e7 : (k : ℤ) - 2 - 2 * s = 0 := by linarith
        rw [e7, mul_zero, mul_zero, add_zero] at e3
        rw [e1] at zσ
        have hcN : csum k R ≤ N := by zify; nlinarith
        have hc1 : sig k B ≤ csum k R := by
          rw [← hl]
          exact single_le_sum (f := fun j => Nat.nth R j) (by simp) (mem_range.2 hs)
        have hks : (2 * (k * s) : ℤ) = k * (k - 2) := by rw [e6]; ring
        have r1 : R (csum k R) := h.fill hD0 hl hc1 (by
          zify [show 1 ≤ k by omega, show 1 ≤ sig k B by omega]
          have h8 : (0 : ℤ) ≤ (k - 5) * (k * k) := mul_nonneg (by linarith) (by positivity)
          have h9 : (2 * k * sig k B : ℤ) = k * (k * (k + 1) + k * (k - 2)) := by
            rw [← hks, ← zσ]; ring
          nlinarith) hcN
        have hs' : ∑ x ∈ (range k).image (Nat.nth R), x = csum k R := by
          rw [sum_image_nth h.infR]; rfl
        have r2 : B (csum k R) := by
          rw [← hs']
          refine h.hR _ (by rw [card_image_nth h.infR, card_range]) ?_ (by rw [hs']; exact hcN)
          intro x hx; obtain ⟨j, _, rfl⟩ := mem_image.1 hx; exact h.Rr j
        exact h.disj r1 r2

set_option maxHeartbeats 1000000 in
-- one long case analysis
/-- **The optimal colourings.** A good colouring of `[1, N]` with `F k ≤ N + 1` is the four-block
or a three-block colouring, and `N + 1` is `G_1 + k(k+1)/2 - 1` or `G_s`. -/
lemma classify (h : Cfg k N s R B) :
    (N + 2 = G k 1 + k * (k + 1) / 2 ∧ ∀ n, 1 ≤ n → n ≤ N →
      (R n ↔ n = 1 ∨ (k * (k + 1) / 2 + k ≤ n ∧ n < G k 1))) ∨
    (2 ≤ s ∧ N + 1 = G k s ∧ ∀ n, 1 ≤ n → n ≤ N →
      (R n ↔ n ≤ s ∨ k * (k + 1) / 2 + k * s ≤ n)) := by
  classical
  obtain ⟨hD, hl, hcase⟩ := h.extremal
  have hk := h.hk
  have hr := h.room
  have hσ := h.sig_del
  have hT := two_tri k
  rw [hD] at hσ
  have hsig : sig k B = k * (k + 1) / 2 + k * s := by omega
  have zk : (5 : ℤ) ≤ k := by exact_mod_cast hk
  have zT : (2 * (k * (k + 1) / 2 : ℕ) : ℤ) = k * (k + 1) := by exact_mod_cast hT
  rcases hcase with ⟨rfl, hN⟩ | ⟨hs2, hks, hN⟩
  · -- four blocks
    left
    set T := k * (k + 1) / 2 with hTdef
    rw [mul_one] at hsig
    have hG := two_G (show 1 < k by omega)
    set c := G k 1 with hc
    push_cast at hG
    have hN' : N + 2 = c + T := by zify; nlinarith
    refine ⟨hN', fun n h1 h2 => ?_⟩
    have R1 : R 1 := (h.shape hD hl le_rfl (by omega)).2 le_rfl
    -- `[T + k, k (T + k) - T]` is red
    have step1 : ∀ t, T + k ≤ t → t + T ≤ k * (T + k) → R t := by
      intro t h3 h4
      refine h.fill hD hl (by omega) ?_ ?_
      · rw [hsig]
        zify [show 1 ≤ k by omega, show 1 ≤ T + k by omega]
        zify at h4
        nlinarith
      · zify; zify at h4; nlinarith
    -- `[c, N]` is blue
    have step2 : ∀ t, c ≤ t → t ≤ N → B t := by
      intro t h3 h4
      have hbig : T + k ≤ k * (T + k) - T := by
        have : 5 * (T + k) ≤ k * (T + k) := Nat.mul_le_mul_right _ hk
        omega
      have hle : T ≤ k * (T + k) := by
        have : 1 * (T + k) ≤ k * (T + k) := Nat.mul_le_mul_right _ (by omega)
        omega
      obtain ⟨S, hS1, hS2, hS3⟩ := interval_sum (k - 1) (T + k) (k * (T + k) - T) (t - 1) (by
        have h5 : 1 ≤ t := by omega
        zify [show 1 ≤ k by omega, show 1 ≤ k - 1 by omega, h5]
        zify at h3
        nlinarith) (by
        have h5 : 1 ≤ t := by omega
        zify [show 1 ≤ k by omega, show 1 ≤ k - 1 by omega, h5, hle]
        zify at h4 hN'
        have hT2 : (2 * k : ℤ) ≤ T := by nlinarith
        have h6 : (4 * (k * (T + k) - T) : ℤ) ≤ (k - 1) * (k * (T + k) - T) :=
          mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
        nlinarith)
      have hS4 : 1 ∉ S := fun hc' => by have := mem_Icc.1 (hS1 hc'); omega
      have hS5 : ∑ x ∈ insert 1 S, x = t := by rw [sum_insert hS4, hS3]; omega
      rw [← hS5]
      refine h.hR _ (by rw [card_insert_of_notMem hS4, hS2]; omega) ?_ (by rw [hS5]; exact h4)
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact R1
      · have := mem_Icc.1 (hS1 hx)
        exact step1 x this.1 (by omega)
    -- the rest of `[T + k, c - 1]` is red
    have step3 : ∀ t, T + k ≤ t → t < c → R t := by
      intro t h3 h4
      by_cases h5 : t + T ≤ k * (T + k)
      · exact step1 t h3 h5
      · refine (h.or (by omega)).resolve_right fun hB => ?_
        have hS4 : t ∉ Icc 2 k := fun hc' => by have := mem_Icc.1 hc'; omega
        have hs2 : ∑ x ∈ Icc 2 k, x + 1 = T := by
          have h6 : ∑ x ∈ range (k + 1), x = 0 + (1 + ∑ x ∈ Icc 2 k, x) := by
            rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), sum_eq_sum_Ico_succ_bot (by omega)]
            rfl
          have h7 := Finset.sum_range_id_mul_two (k + 1)
          rw [Nat.add_sub_cancel] at h7
          nlinarith
        have hS5 : ∑ x ∈ insert t (Icc 2 k), x = t + (T - 1) := by
          rw [sum_insert hS4]; omega
        have r1 : R (t + (T - 1)) := by
          rw [← hS5]
          refine h.hB _ (by rw [card_insert_of_notMem hS4, Nat.card_Icc]; omega) ?_
            (by rw [hS5]; omega)
          intro x hx
          rcases mem_insert.1 hx with rfl | hx
          · exact hB
          · have := mem_Icc.1 hx
            refine (h.or (by omega)).resolve_left fun hR => ?_
            have := (h.shape hD hl (n := x) (by omega) (by omega)).1 hR
            omega
        refine h.disj r1 (step2 _ ?_ (by omega))
        zify at h5 ⊢
        push_cast [Nat.cast_sub (show 1 ≤ T by nlinarith)]
        nlinarith
    rcases lt_or_ge n (T + k) with h3 | h3
    · rw [h.shape hD hl h1 (by omega)]; omega
    · rcases lt_or_ge n c with h4 | h4
      · exact ⟨fun _ => Or.inr ⟨h3, h4⟩, fun _ => step3 n h3 h4⟩
      · refine ⟨fun hR => (h.disj hR (step2 n h4 h2)).elim, fun h5 => ?_⟩
        omega
  · -- three blocks
    right
    refine ⟨hs2, hN.symm, fun n h1 h2 => ?_⟩
    rcases lt_or_ge n (sig k B) with h3 | h3
    · rw [h.shape hD hl h1 h3, ← hsig]; omega
    · refine ⟨fun _ => Or.inr (by rw [← hsig]; exact h3), fun _ => h.fill hD hl h3 ?_ h2⟩
      have hG := two_G h.hs
      have h4 : (n + 1 : ℤ) ≤ G k s := by exact_mod_cast (by omega : n + 1 ≤ G k s)
      have h5 : (2 * sig k B : ℤ) = k * (k + 1) + 2 * (k * s) := by exact_mod_cast hσ
      zify [show 1 ≤ k by omega, show 1 ≤ sig k B by omega]
      have h6 : (2 * k * sig k B : ℤ) = k * (k * (k + 1) + 2 * (k * s)) := by rw [← h5]; ring
      obtain ⟨a, ha⟩ : ∃ a, s = 2 + a := ⟨s - 2, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, k = 2 * s + 3 + b := ⟨k - (2 * s + 3), by omega⟩
      have h7 : (0 : ℤ) ≤ 2 * k * sig k B - 2 * k - k * (k - 1) - 2 * G k s := by
        rw [h6, hG, hb, ha]; push_cast; ring_nf; positivity
      nlinarith

end Cfg

/-- The shape of an optimal colouring, for a class `R`. -/
def Shape (k N : ℕ) (R : ℕ → Prop) : Prop :=
  (N + 2 = G k 1 + k * (k + 1) / 2 ∧ ∀ n, 1 ≤ n → n ≤ N →
      (R n ↔ n = 1 ∨ (k * (k + 1) / 2 + k ≤ n ∧ n < G k 1))) ∨
    ∃ s, 2 ≤ s ∧ s < k ∧ N + 1 = G k s ∧ ∀ n, 1 ≤ n → n ≤ N →
      (R n ↔ n ≤ s ∨ k * (k + 1) / 2 + k * s ≤ n)

/-- A good colouring in which `B` reaches `k` elements first has optimal shape. -/
lemma Good.shape {k N : ℕ} {R B : ℕ → Prop} (h : Good k N R B) (hk : 5 ≤ k)
    (hf : k ^ 3 + 4 * k ^ 2 ≤ 2 * N + 5 * k) (hG : ∀ s < k, G k s ≤ N + 1)
    (hlt : Nat.nth B (k - 1) < Nat.nth R (k - 1)) : Shape k N R := by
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
  have hcfg : Cfg k N (Nat.nth B (k - 1) - k) R B :=
    { toGood := h, hk := hk, hs := hs, hbk := by omega, hf := hf, hG := hG _ hs }
  rcases hcfg.classify with h4 | ⟨h4, h5, h6⟩
  · exact Or.inl h4
  · exact Or.inr ⟨_, h4, hs, h5, h6⟩

/-- The class of colour `c` in `[1, N]`, continued by parity so that both classes are infinite. -/
def cls (N : ℕ) (χ : ℕ → Bool) (c : Bool) (n : ℕ) : Prop :=
  1 ≤ n ∧ ((n ≤ N ∧ χ n = c) ∨ (N < n ∧ n % 2 = if c then 0 else 1))

/-- A colouring without a monochromatic solution gives a good colouring. -/
lemma good_of_not_mono {k N : ℕ} (hk : 5 ≤ k) {χ : ℕ → Bool} (hχ : ¬ Mono k N χ) :
    Good k N (cls N χ true) (cls N χ false) := by
  have mk : ∀ (c : Bool) (S : Finset ℕ), S.card = k → (∀ x ∈ S, 1 ≤ x) → (∀ x ∈ S, χ x = c) →
      ∑ x ∈ S, x ≤ N → χ (∑ x ∈ S, x) = !c := by
    intro c S h1 h2 h3 h4
    by_contra hc
    refine hχ ⟨S, h1, fun h0 => absurd (h2 0 h0) (by omega), h4, fun x hx => ?_⟩
    rw [h3 x hx]
    cases hh : χ (∑ x ∈ S, x) <;> cases c <;> simp_all
  have hle : ∀ S : Finset ℕ, ∑ x ∈ S, x ≤ N → ∀ x ∈ S, x ≤ N := fun S hS x hx =>
    (single_le_sum (f := fun x => x) (by simp) hx).trans hS
  have hpos : ∀ S : Finset ℕ, S.card = k → (∀ x ∈ S, 1 ≤ x) → 1 ≤ ∑ x ∈ S, x := by
    intro S hS h1
    obtain ⟨x, hx⟩ : S.Nonempty := card_pos.1 (by omega)
    exact (h1 x hx).trans (single_le_sum (f := fun x => x) (by simp) hx)
  have main : ∀ (c : Bool) (S : Finset ℕ), S.card = k → (∀ x ∈ S, cls N χ c x) →
      ∑ x ∈ S, x ≤ N → cls N χ (!c) (∑ x ∈ S, x) := by
    intro c S hS h1 h2
    refine ⟨hpos S hS fun x hx => (h1 x hx).1, Or.inl ⟨h2, ?_⟩⟩
    refine mk c S hS (fun x hx => (h1 x hx).1) (fun x hx => ?_) h2
    rcases (h1 x hx).2 with h | h
    · exact h.2
    · exact absurd (hle S h2 x hx) (by omega)
  exact
    { zR := fun h => absurd h.1 (by omega)
      zB := fun h => absurd h.1 (by omega)
      part := by
        intro n hn
        simp only [cls, hn, true_and]
        rcases le_or_gt n N with h | h
        · cases hh : χ n <;> simp [h, not_lt.2 h]
        · simp [h, not_le.2 h]
      infR := Set.infinite_of_forall_exists_gt fun a =>
        ⟨2 * (a + N + 1), ⟨by omega, Or.inr ⟨by omega, by simp⟩⟩, by omega⟩
      infB := Set.infinite_of_forall_exists_gt fun a =>
        ⟨2 * (a + N + 1) + 1, ⟨by omega, Or.inr ⟨by omega, by simp⟩⟩, by omega⟩
      hR := main true
      hB := main false }

/-- If `F k ≤ N + 1`, a colouring without a monochromatic solution up to `N` has optimal shape. -/
theorem shape_of_not_mono {k N : ℕ} (hk : 5 ≤ k) (hN : F k ≤ N + 1) {χ : ℕ → Bool}
    (hχ : ¬ Mono k N χ) : ∃ c : Bool, Shape k N (fun n => χ n = c) := by
  have good := good_of_not_mono hk hχ
  have hf : k ^ 3 + 4 * k ^ 2 ≤ 2 * N + 5 * k := by
    have h1 := four_le_F hk
    have h2 : (F k : ℤ) ≤ N + 1 := by exact_mod_cast hN
    zify; linarith
  have hG : ∀ s < k, G k s ≤ N + 1 := fun s hs => (G_le_F hk hs).trans hN
  have conv : ∀ c, Shape k N (cls N χ c) → Shape k N (fun n => χ n = c) := by
    intro c hs
    have e : ∀ n, 1 ≤ n → n ≤ N → (cls N χ c n ↔ χ n = c) := by
      intro n h1 h2; simp [cls, h1, h2, not_lt.2 h2]
    rcases hs with ⟨h1, h2⟩ | ⟨s, h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1, fun n hn hn' => (e n hn hn').symm.trans (h2 n hn hn')⟩
    · exact Or.inr ⟨s, h1, h2, h3, fun n hn hn' => (e n hn hn').symm.trans (h4 n hn hn')⟩
  rcases lt_trichotomy (Nat.nth (cls N χ false) (k - 1)) (Nat.nth (cls N χ true) (k - 1))
    with h | h | h
  · exact ⟨true, conv _ (good.shape hk hf hG h)⟩
  · exact (good.ne (nth_mem good.infR (k - 1)) (nth_mem good.infB (k - 1)) h.symm).elim
  · exact ⟨false, conv _ (good.symm.shape hk hf hG h)⟩

/-- Every colouring has a monochromatic solution up to `F k`. -/
theorem upper_bound {k : ℕ} (hk : 5 ≤ k) (χ : ℕ → Bool) : Mono k (F k) χ := by
  by_contra hχ
  obtain ⟨c, h | ⟨s, -, hs, h, -⟩⟩ := shape_of_not_mono hk (Nat.le_succ _) hχ
  · have h1 := four_le_F hk
    have h2 := two_G (show 1 < k by omega)
    have h3 := two_tri k
    have h4 : (F k + 2 : ℤ) = G k 1 + (k * (k + 1) / 2 : ℕ) := by exact_mod_cast h.1
    have h5 : (2 * (k * (k + 1) / 2 : ℕ) : ℤ) = k * (k + 1) := by exact_mod_cast h3
    push_cast at h2
    nlinarith
  · have := G_le_F hk hs; omega

end WeakSchur
