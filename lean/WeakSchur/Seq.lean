import WeakSchur.Defs

/-! # Good colourings, the exchange lemma, and the increasing lists of the two classes -/

open Finset

namespace WeakSchur

/-- A colouring of the positive integers with classes `R`, `B`, both infinite, without a
monochromatic solution up to `N`. -/
structure Good (k N : ℕ) (R B : ℕ → Prop) : Prop where
  zR : ¬ R 0
  zB : ¬ B 0
  part : ∀ n, 1 ≤ n → (R n ↔ ¬ B n)
  infR : {n | R n}.Infinite
  infB : {n | B n}.Infinite
  hR : ∀ S : Finset ℕ, S.card = k → (∀ x ∈ S, R x) → ∑ x ∈ S, x ≤ N → B (∑ x ∈ S, x)
  hB : ∀ S : Finset ℕ, S.card = k → (∀ x ∈ S, B x) → ∑ x ∈ S, x ≤ N → R (∑ x ∈ S, x)

namespace Good

variable {k N : ℕ} {R B : ℕ → Prop}

lemma symm (h : Good k N R B) : Good k N B R where
  zR := h.zB
  zB := h.zR
  part n hn := by have := h.part n hn; tauto
  infR := h.infB
  infB := h.infR
  hR := h.hB
  hB := h.hR

lemma pos (h : Good k N R B) {n : ℕ} (hn : R n) : 1 ≤ n :=
  Nat.one_le_iff_ne_zero.2 fun e => h.zR (e ▸ hn)

lemma disj (h : Good k N R B) {n : ℕ} (hn : R n) (hb : B n) : False :=
  (h.part n (h.pos hn)).1 hn hb

lemma ne (h : Good k N R B) {m n : ℕ} (hm : R m) (hn : B n) : m ≠ n :=
  fun e => h.disj hm (e ▸ hn)

lemma or (h : Good k N R B) {n : ℕ} (hn : 1 ≤ n) : R n ∨ B n := by
  have := h.part n hn; tauto

/-- The exchange lemma (Lemma 4 of the paper). -/
lemma exchange (h : Good k N R B) {x : ℕ} {Z Q Y : Finset ℕ} (hx : R x)
    (hZ : ∀ z ∈ Z, R z) (hxZ : x ∉ Z) (cZ : Z.card + 1 = k)
    (hQ : ∀ q ∈ Q, B q) (cQ : Q.card + 1 = k) (hY : ∀ y ∈ Y, B y) (cY : Y.card = k)
    (e : x + ∑ q ∈ Q, q = ∑ y ∈ Y, y) (h1 : ∑ y ∈ Y, y ∉ Z) (h2 : x + ∑ z ∈ Z, z ∉ Q)
    (hN : ∑ z ∈ Z, z + ∑ y ∈ Y, y ≤ N) : False := by
  have a1 : R (∑ y ∈ Y, y) := h.hB Y cY hY (by omega)
  have s1 := sum_insert (f := fun x => x) hxZ
  have a2 : B (∑ z ∈ insert x Z, z) := by
    refine h.hR _ (by rw [card_insert_of_notMem hxZ, cZ]) ?_ (by rw [s1]; omega)
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact hx
    · exact hZ z hz
  rw [s1] at a2
  have s2 := sum_insert (f := fun x => x) h2
  have a3 : R (∑ q ∈ insert (x + ∑ z ∈ Z, z) Q, q) := by
    refine h.hB _ (by rw [card_insert_of_notMem h2, cQ]) ?_ (by rw [s2]; omega)
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact a2
    · exact hQ z hz
  have s3 := sum_insert (f := fun x => x) h1
  have a4 : B (∑ z ∈ insert (∑ y ∈ Y, y) Z, z) := by
    refine h.hR _ (by rw [card_insert_of_notMem h1, cZ]) ?_ (by rw [s3]; omega)
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact a1
    · exact hZ z hz
  rw [s2] at a3
  rw [s3] at a4
  refine h.ne a3 a4 ?_
  omega

end Good

/-! ### The increasing list of an infinite class -/

section List

variable {P : ℕ → Prop} (hP : {n | P n}.Infinite)
include hP

lemma nth_lt {i j : ℕ} : Nat.nth P i < Nat.nth P j ↔ i < j := Nat.nth_lt_nth hP

lemma nth_le {i j : ℕ} : Nat.nth P i ≤ Nat.nth P j ↔ i ≤ j := Nat.nth_le_nth hP

lemma nth_mem (i : ℕ) : P (Nat.nth P i) := Nat.nth_mem_of_infinite hP i

lemma nth_add_le (i d : ℕ) : Nat.nth P i + d ≤ Nat.nth P (i + d) := by
  have : d + Nat.nth P i ≤ Nat.nth P (d + i) := (Nat.nth_strictMono hP).add_le_nat d i
  rw [add_comm d i] at this
  omega

lemma nth_succ_le {i y : ℕ} (hy : P y) (h : Nat.nth P i < y) : Nat.nth P (i + 1) ≤ y := by
  classical
  rw [← Nat.nth_count hy] at h ⊢
  rw [nth_lt hP] at h
  rw [nth_le hP]
  exact h

omit hP in
lemma exists_nth {y : ℕ} (hy : P y) : ∃ i, Nat.nth P i = y := by
  classical
  exact ⟨_, Nat.nth_count hy⟩

lemma nth_injOn (s : Set ℕ) : Set.InjOn (Nat.nth P) s :=
  (Nat.nth_injective hP).injOn

lemma sum_image_nth (s : Finset ℕ) : ∑ x ∈ s.image (Nat.nth P), x = ∑ i ∈ s, Nat.nth P i :=
  sum_image fun _ _ _ _ h => Nat.nth_injective hP h

lemma card_image_nth (s : Finset ℕ) : (s.image (Nat.nth P)).card = s.card :=
  card_image_of_injective _ (Nat.nth_injective hP)

lemma nth_lt_iff_count [DecidablePred P] {i m : ℕ} : Nat.nth P i < m ↔ i < Nat.count P m :=
  ⟨fun h => by
    have := Nat.count_monotone P (show Nat.nth P i + 1 ≤ m from h)
    rw [Nat.count_nth_succ_of_infinite hP] at this
    exact this, Nat.nth_lt_of_lt_count⟩

end List

section Two

variable {k N : ℕ} {R B : ℕ → Prop} [DecidablePred R] [DecidablePred B]

/-- Among `1, …, m-1` the two classes partition the integers: count. -/
lemma Good.count_add (h : Good k N R B) (m : ℕ) : Nat.count R (m + 1) + Nat.count B (m + 1) = m := by
  induction m with
  | zero => simp [Nat.count_succ, h.zR, h.zB]
  | succ m ih =>
    rw [Nat.count_succ R, Nat.count_succ B]
    have := h.part (m + 1) (by omega)
    by_cases hB : B (m + 1)
    · have : ¬ R (m + 1) := by tauto
      simp [hB, this]; omega
    · have : R (m + 1) := by tauto
      simp [hB, this]; omega

/-- Among `1, …, m-1` the two classes partition the integers: sum. -/
lemma Good.sum_add (h : Good k N R B) (m : ℕ) :
    ∑ i ∈ range (Nat.count R m), Nat.nth R i + ∑ i ∈ range (Nat.count B m), Nat.nth B i
      = ∑ i ∈ range m, i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ (fun i => i) m, ← ih, Nat.count_succ R, Nat.count_succ B]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [h.zR, h.zB]
    · have := h.part m hm
      by_cases hB : B m
      · have : ¬ R m := by tauto
        simp [hB, this, sum_range_succ, Nat.nth_count hB]; omega
      · have hR : R m := by tauto
        simp [hB, hR, sum_range_succ, Nat.nth_count hR]; omega

end Two

end WeakSchur
