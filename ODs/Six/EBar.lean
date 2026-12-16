import ODs.Six.EFacts

/-!
# (5,3)-families: the idempotent `e` and part (a) of the lemma on the maps `X̄`

`e = q_1 q_2 q_3` with `q_k = (1 + Π_k)/2`.  The conjugations by `A_4`, `A_2`, `A_1` (our
`A 3, A 1, A 0`) change the sign of only `Π_1`, only `Π_2`, only `Π_3`; so the eight conjugates
of `e` are the eight products `(1 ± Π_1)(1 ± Π_2)(1 ± Π_3)/8`, whose sum is `1`.  This gives the
lifting lemma (an equivariant `X` with `X e = 0` is `0`) and `tr X = 8 tr(X e)`.
-/

open Matrix Finset

namespace ODs

section RingLemmas

variable {R : Type*} [Ring R]

lemma left_comm' {x y : R} (h : x * y = y * x) (z : R) : x * (y * z) = y * (x * z) := by
  rw [← mul_assoc, h, mul_assoc]

lemma prod3_sq {a b c : R} (hab : a * b = b * a) (hac : a * c = c * a) (hbc : b * c = c * b) :
    (a * b * c) * (a * b * c) = (a * a) * (b * b) * (c * c) := by
  simp only [mul_assoc]
  rw [left_comm' hac.symm, left_comm' hab.symm, left_comm' hbc.symm]

lemma prod3_rev {a b c : R} (hab : a * b = b * a) (hac : a * c = c * a) (hbc : b * c = c * b) :
    c * b * a = a * b * c := by
  rw [mul_assoc, ← hab, ← mul_assoc, hac.symm, mul_assoc, ← hbc, ← mul_assoc]

lemma one_add_comm {x y : R} (h : x * y = y * x) : (1 + x) * (1 + y) = (1 + y) * (1 + x) := by
  simp only [add_mul, mul_add, one_mul, mul_one, h]; abel

end RingLemmas

/-! ### Dyadic numbers -/

lemma isDy_int (m : ℤ) : IsDy (m : ℚ) := ⟨m, 0, by simp⟩

lemma isDy_zero : IsDy 0 := ⟨0, 0, by simp⟩

lemma isDy_add {x y : ℚ} (hx : IsDy x) (hy : IsDy y) : IsDy (x + y) := by
  obtain ⟨m, k, rfl⟩ := hx
  obtain ⟨m', k', rfl⟩ := hy
  refine ⟨m * 2 ^ k' + m' * 2 ^ k, k + k', ?_⟩
  push_cast
  field_simp
  ring

lemma isDy_mul {x y : ℚ} (hx : IsDy x) (hy : IsDy y) : IsDy (x * y) := by
  obtain ⟨m, k, rfl⟩ := hx
  obtain ⟨m', k', rfl⟩ := hy
  refine ⟨m * m', k + k', ?_⟩
  push_cast
  field_simp
  ring

lemma isDy_neg {x : ℚ} (hx : IsDy x) : IsDy (-x) := by
  obtain ⟨m, k, rfl⟩ := hx
  exact ⟨-m, k, by push_cast; ring⟩

lemma isDy_sum {α : Type*} (s : Finset α) (f : α → ℚ) (h : ∀ a ∈ s, IsDy (f a)) :
    IsDy (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDy_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isDy_add (h a (Finset.mem_insert_self a s))
      (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

lemma isDy_inv_two_pow (k : ℕ) : IsDy (1 / 2 ^ k) := ⟨1, k, by simp⟩

section DyMat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- a matrix with entries in `ℤ[1/2]` -/
def DyMat (M : Matrix ι ι ℚ) : Prop := ∀ j k, IsDy (M j k)

lemma dyMat_qz (X : Matrix ι ι ℤ) : DyMat (qz X) := fun j k => isDy_int _
lemma dyMat_one : DyMat (1 : Matrix ι ι ℚ) := by
  intro j k; rw [one_apply]; split_ifs
  · exact isDy_int 1 |>.elim (fun m h => ⟨m, h⟩)
  · exact isDy_zero
lemma dyMat_add {M N : Matrix ι ι ℚ} (hM : DyMat M) (hN : DyMat N) : DyMat (M + N) :=
  fun j k => isDy_add (hM j k) (hN j k)
lemma dyMat_sub {M N : Matrix ι ι ℚ} (hM : DyMat M) (hN : DyMat N) : DyMat (M - N) := by
  intro j k; rw [Matrix.sub_apply, sub_eq_add_neg]; exact isDy_add (hM j k) (isDy_neg (hN j k))
lemma dyMat_mul {M N : Matrix ι ι ℚ} (hM : DyMat M) (hN : DyMat N) : DyMat (M * N) := by
  intro j k; rw [mul_apply]; exact isDy_sum _ _ (fun m _ => isDy_mul (hM j m) (hN m k))
lemma dyMat_smul {c : ℚ} (hc : IsDy c) {M : Matrix ι ι ℚ} (hM : DyMat M) : DyMat (c • M) :=
  fun j k => by rw [Matrix.smul_apply, smul_eq_mul]; exact isDy_mul hc (hM j k)

end DyMat

namespace Set53

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

/-! ### The factors `q_k` -/

lemma e_eq : S.e = (1 / 8 : ℚ) • ((1 + S.P1) * (1 + S.P2) * (1 + S.P3)) := rfl

lemma u_sq {P : Matrix ι ι ℚ} (hP : P * P = 1) : (1 + P) * (1 + P) = (2 : ℚ) • (1 + P) := by
  simp only [add_mul, mul_add, one_mul, mul_one, hP]
  module

theorem e_symm : S.eᵀ = S.e := by
  rw [S.e_eq, transpose_smul, transpose_mul, transpose_mul, transpose_add, transpose_add,
    transpose_add, transpose_one, S.P1_facts.1, S.P2_facts.1, S.P3_facts.1, ← mul_assoc,
    prod3_rev (one_add_comm S.P12) (one_add_comm S.P13) (one_add_comm S.P23)]

theorem e_idem : S.e * S.e = S.e := by
  rw [S.e_eq, smul_mul_smul_comm,
    prod3_sq (one_add_comm S.P12) (one_add_comm S.P13) (one_add_comm S.P23),
    u_sq S.P1_facts.2, u_sq S.P2_facts.2, u_sq S.P3_facts.2]
  simp only [smul_mul_smul_comm, smul_smul]
  norm_num

theorem e_dy (j k : ι) : IsDy (S.e j k) := by
  have hBp : DyMat S.Bp :=
    dyMat_smul ⟨1, 1, by norm_num⟩ (dyMat_sub (dyMat_qz _) (dyMat_qz _))
  have h1 : DyMat (1 + S.P1) := dyMat_add dyMat_one (dyMat_qz _)
  have h2 : DyMat (1 + S.P2) := dyMat_add dyMat_one (dyMat_qz _)
  have h3 : DyMat (1 + S.P3) := dyMat_add dyMat_one (dyMat_mul (dyMat_mul (dyMat_qz _)
    (dyMat_qz _)) hBp)
  exact dyMat_smul ⟨1, 3, by norm_num⟩ (dyMat_mul (dyMat_mul h1 h2) h3) j k

/-! ### Commutation with equivariant matrices -/

section Comm

variable {S}
variable {X : Matrix ι ι ℚ} (hX : S.IsEquiv X)
include hX

lemma ec_A (i : Fin 5) : Commute X (S.QA i) := (hX.1 i).symm
lemma ec_B : Commute X (qz S.B) := hX.2.symm
lemma ec_J : Commute X (qz S.J) := by
  unfold J
  simp only [qz_mul]
  exact ((((ec_A hX 0).mul_right (ec_A hX 1)).mul_right (ec_A hX 2)).mul_right
    (ec_A hX 3)).mul_right (ec_A hX 4)
lemma ec_H : Commute X (qz S.H) := by
  unfold H; rw [qz_mul]; exact (ec_J hX).mul_right (ec_B hX)
lemma ec_Bp : Commute X S.Bp := ((ec_B hX).sub_right (ec_H hX)).smul_right _
lemma ec_P1 : Commute X S.P1 := by
  rw [S.P1_eq]; exact ((ec_A hX 0).mul_right (ec_A hX 1)).mul_right (ec_A hX 2)
lemma ec_P2 : Commute X S.P2 := by
  rw [S.P2_eq]; exact ((ec_A hX 0).mul_right (ec_A hX 3)).mul_right (ec_A hX 4)
lemma ec_P3 : Commute X S.P3 := by
  unfold P3; exact ((ec_A hX 1).mul_right (ec_A hX 3)).mul_right (ec_Bp hX)
lemma ec_e : Commute X S.e := by
  rw [S.e_eq]
  exact (((((Commute.one_right X).add_right (ec_P1 hX)).mul_right
    ((Commute.one_right X).add_right (ec_P2 hX))).mul_right
    ((Commute.one_right X).add_right (ec_P3 hX)))).smul_right _

end Comm

theorem e_comm {X : Matrix ι ι ℚ} (hX : S.IsEquiv X) : S.e * X = X * S.e := (ec_e hX).eq.symm

/-! ### Block-diagonal matrices -/

/-- the nonzero entries are inside blocks -/
def BD (M : Matrix ι ι ℚ) : Prop := ∀ j k, M j k ≠ 0 → S.blk k = S.blk j

lemma bd_add {M N : Matrix ι ι ℚ} (hM : S.BD M) (hN : S.BD N) : S.BD (M + N) := by
  intro j k h
  rw [Matrix.add_apply] at h
  by_cases hm : M j k = 0
  · rw [hm, zero_add] at h; exact hN j k h
  · exact hM j k hm

lemma bd_mul {M N : Matrix ι ι ℚ} (hM : S.BD M) (hN : S.BD N) : S.BD (M * N) := by
  intro j k h
  rw [mul_apply] at h
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [hN m k (right_ne_zero_of_mul hm), hM j m (left_ne_zero_of_mul hm)]

lemma bd_smul (c : ℚ) {M : Matrix ι ι ℚ} (hM : S.BD M) : S.BD (c • M) := by
  intro j k h
  rw [Matrix.smul_apply, smul_eq_mul] at h
  exact hM j k (right_ne_zero_of_mul h)

lemma bd_neg {M : Matrix ι ι ℚ} (hM : S.BD M) : S.BD (-M) := by
  intro j k h; rw [Matrix.neg_apply, neg_ne_zero] at h; exact hM j k h

lemma bd_one : S.BD (1 : Matrix ι ι ℚ) := by
  intro j k h
  rw [one_apply] at h
  split_ifs at h with hjk
  · rw [hjk]
  · exact absurd rfl h

lemma bd_A (i : Fin 5) : S.BD (S.QA i) := by
  intro j k h
  change (S.A i j k : ℚ) ≠ 0 at h
  rw [Int.cast_ne_zero] at h
  exact S.blk_of_A h

lemma bd_B : S.BD (qz S.B) := by
  intro j k h
  rw [qz_apply, Int.cast_ne_zero] at h
  exact S.blk_of_B h

lemma bd_J : S.BD (qz S.J) := by
  unfold J; simp only [qz_mul]
  exact S.bd_mul (S.bd_mul (S.bd_mul (S.bd_mul (S.bd_A 0) (S.bd_A 1)) (S.bd_A 2)) (S.bd_A 3))
    (S.bd_A 4)

lemma bd_H : S.BD (qz S.H) := by unfold H; rw [qz_mul]; exact S.bd_mul S.bd_J S.bd_B

theorem H_blk {j k : ι} (h : S.H j k ≠ 0) : S.blk k = S.blk j :=
  S.bd_H j k (by rw [qz_apply, Int.cast_ne_zero]; exact h)

lemma bd_e : S.BD S.e := by
  have hBp : S.BD S.Bp := S.bd_smul _ (by
    rw [sub_eq_add_neg]; exact S.bd_add S.bd_B (S.bd_neg S.bd_H))
  rw [S.e_eq]
  refine S.bd_smul _ (S.bd_mul (S.bd_mul (S.bd_add S.bd_one ?_) (S.bd_add S.bd_one ?_))
    (S.bd_add S.bd_one ?_))
  · rw [S.P1_eq]; exact S.bd_mul (S.bd_mul (S.bd_A 0) (S.bd_A 1)) (S.bd_A 2)
  · rw [S.P2_eq]; exact S.bd_mul (S.bd_mul (S.bd_A 0) (S.bd_A 3)) (S.bd_A 4)
  · unfold P3; exact S.bd_mul (S.bd_mul (S.bd_A 1) (S.bd_A 3)) hBp

theorem e_blk {j k : ι} (h : S.e j k ≠ 0) : S.blk k = S.blk j := S.bd_e j k h

/-! ### The eight conjugates of `e` -/

/-- `(1 + s_1 Π_1)(1 + s_2 Π_2)(1 + s_3 Π_3)/8` -/
def Ec (s1 s2 s3 : ℚ) : Matrix ι ι ℚ :=
  (1 / 8 : ℚ) • ((1 + s1 • S.P1) * (1 + s2 • S.P2) * (1 + s3 • S.P3))

lemma Ec_one : S.Ec 1 1 1 = S.e := by unfold Ec; rw [one_smul, one_smul, one_smul]; rfl

lemma Ec_sum : S.Ec 1 1 1 + S.Ec (-1) 1 1 + S.Ec 1 (-1) 1 + S.Ec (-1) (-1) 1 +
    S.Ec 1 1 (-1) + S.Ec (-1) 1 (-1) + S.Ec 1 (-1) (-1) + S.Ec (-1) (-1) (-1) = 1 := by
  unfold Ec
  simp only [one_smul, neg_smul, ← smul_add]
  have h : ∀ (P M N : Matrix ι ι ℚ), (1 + P) * M * N + (1 + -P) * M * N = (2 : ℚ) • (M * N) := by
    intro P M N; simp only [add_mul, one_mul, neg_mul]; module
  have h' : ∀ (P N : Matrix ι ι ℚ), (1 + P) * N + (1 + -P) * N = (2 : ℚ) • N := by
    intro P N; simp only [add_mul, one_mul, neg_mul]; module
  have e1 : (1 + S.P1) * (1 + S.P2) * (1 + S.P3) + (1 + -S.P1) * (1 + S.P2) * (1 + S.P3) +
      (1 + S.P1) * (1 + -S.P2) * (1 + S.P3) + (1 + -S.P1) * (1 + -S.P2) * (1 + S.P3) +
      (1 + S.P1) * (1 + S.P2) * (1 + -S.P3) + (1 + -S.P1) * (1 + S.P2) * (1 + -S.P3) +
      (1 + S.P1) * (1 + -S.P2) * (1 + -S.P3) + (1 + -S.P1) * (1 + -S.P2) * (1 + -S.P3)
      = (8 : ℚ) • (1 : Matrix ι ι ℚ) := by
    have a1 := h S.P1 (1 + S.P2) (1 + S.P3)
    have a2 := h S.P1 (1 + -S.P2) (1 + S.P3)
    have a3 := h S.P1 (1 + S.P2) (1 + -S.P3)
    have a4 := h S.P1 (1 + -S.P2) (1 + -S.P3)
    have b1 := h' S.P2 (1 + S.P3)
    have b2 := h' S.P2 (1 + -S.P3)
    have c1 : (1 + S.P3) + (1 + -S.P3) = (2 : ℚ) • (1 : Matrix ι ι ℚ) := by module
    calc _ = ((1 + S.P1) * (1 + S.P2) * (1 + S.P3) + (1 + -S.P1) * (1 + S.P2) * (1 + S.P3)) +
          ((1 + S.P1) * (1 + -S.P2) * (1 + S.P3) + (1 + -S.P1) * (1 + -S.P2) * (1 + S.P3)) +
          (((1 + S.P1) * (1 + S.P2) * (1 + -S.P3) + (1 + -S.P1) * (1 + S.P2) * (1 + -S.P3)) +
          ((1 + S.P1) * (1 + -S.P2) * (1 + -S.P3) + (1 + -S.P1) * (1 + -S.P2) * (1 + -S.P3))) := by
          abel
      _ = (2 : ℚ) • ((1 + S.P2) * (1 + S.P3) + (1 + -S.P2) * (1 + S.P3)) +
          (2 : ℚ) • ((1 + S.P2) * (1 + -S.P3) + (1 + -S.P2) * (1 + -S.P3)) := by
          rw [a1, a2, a3, a4]; module
      _ = (4 : ℚ) • ((1 + S.P3) + (1 + -S.P3)) := by rw [b1, b2]; module
      _ = (8 : ℚ) • (1 : Matrix ι ι ℚ) := by rw [c1, smul_smul]; norm_num
  rw [e1, smul_smul]
  norm_num

/-- conjugation by an element `x` with `x^2 = -1` and known signs with `Π_1, Π_2, Π_3` -/
lemma conj_Ec {x : Matrix ι ι ℚ} (hx : x * x = -1) {σ1 σ2 σ3 : ℤ} (h1 : SC σ1 x S.P1)
    (h2 : SC σ2 x S.P2) (h3 : SC σ3 x S.P3) (s1 s2 s3 : ℚ) :
    x * S.Ec s1 s2 s3 * (-x) = S.Ec (σ1 * s1) (σ2 * s2) (σ3 * s3) := by
  have key : ∀ (σ : ℤ) (s : ℚ) (P : Matrix ι ι ℚ), SC σ x P →
      x * (1 + s • P) = (1 + ((σ : ℚ) * s) • P) * x := by
    intro σ s P h
    unfold SC at h
    rw [mul_add, mul_one, add_mul, one_mul, mul_smul_comm, h, smul_mul_assoc,
      ← Int.cast_smul_eq_zsmul ℚ σ (P * x), smul_smul, mul_comm s]
  have hxM : x * ((1 + s1 • S.P1) * (1 + s2 • S.P2) * (1 + s3 • S.P3)) =
      ((1 + ((σ1 : ℚ) * s1) • S.P1) * (1 + ((σ2 : ℚ) * s2) • S.P2) *
        (1 + ((σ3 : ℚ) * s3) • S.P3)) * x := by
    rw [← mul_assoc, ← mul_assoc, key σ1 s1 _ h1, mul_assoc _ x, key σ2 s2 _ h2, ← mul_assoc,
      mul_assoc _ x, key σ3 s3 _ h3, ← mul_assoc]
  unfold Ec
  rw [mul_smul_comm, smul_mul_assoc, hxM, mul_assoc _ x, mul_neg, hx, neg_neg, mul_one]

lemma Ec_conj_a (s1 s2 s3 : ℚ) : S.QA 3 * S.Ec s1 s2 s3 * (-S.QA 3) = S.Ec (-s1) s2 s3 := by
  have h1 : SC (sP1 3) (S.QA 3) S.P1 := S.SC_A_P1 3
  have h2 : SC (sP2 3) (S.QA 3) S.P2 := S.SC_A_P2 3
  have h3 : SC (sP3 3) (S.QA 3) S.P3 := S.SC_A_P3 3
  have e1 : sP1 3 = -1 := by decide
  have e2 : sP2 3 = 1 := by decide
  have e3 : sP3 3 = 1 := by decide
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  rw [S.conj_Ec (S.QA_sq 3) h1 h2 h3]
  norm_num

lemma Ec_conj_b (s1 s2 s3 : ℚ) : S.QA 1 * S.Ec s1 s2 s3 * (-S.QA 1) = S.Ec s1 (-s2) s3 := by
  have h1 : SC (sP1 1) (S.QA 1) S.P1 := S.SC_A_P1 1
  have h2 : SC (sP2 1) (S.QA 1) S.P2 := S.SC_A_P2 1
  have h3 : SC (sP3 1) (S.QA 1) S.P3 := S.SC_A_P3 1
  have e1 : sP1 1 = 1 := by decide
  have e2 : sP2 1 = -1 := by decide
  have e3 : sP3 1 = 1 := by decide
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  rw [S.conj_Ec (S.QA_sq 1) h1 h2 h3]
  norm_num

lemma Ec_conj_c (s1 s2 s3 : ℚ) : S.QA 0 * S.Ec s1 s2 s3 * (-S.QA 0) = S.Ec s1 s2 (-s3) := by
  have h1 : SC (sP1 0) (S.QA 0) S.P1 := S.SC_A_P1 0
  have h2 : SC (sP2 0) (S.QA 0) S.P2 := S.SC_A_P2 0
  have h3 : SC (sP3 0) (S.QA 0) S.P3 := S.SC_A_P3 0
  have e1 : sP1 0 = 1 := by decide
  have e2 : sP2 0 = 1 := by decide
  have e3 : sP3 0 = -1 := by decide
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  rw [S.conj_Ec (S.QA_sq 0) h1 h2 h3]
  norm_num

/-- a property of `M` that is preserved by the conjugations by `A 3`, `A 1`, `A 0` holds for
all eight conjugates of `e` -/
lemma Ec_all (p : Matrix ι ι ℚ → Prop) (h0 : p S.e)
    (hc : ∀ (i : Fin 5) (M : Matrix ι ι ℚ), p M → p (S.QA i * M * (-S.QA i))) :
    p (S.Ec 1 1 1) ∧ p (S.Ec (-1) 1 1) ∧ p (S.Ec 1 (-1) 1) ∧ p (S.Ec (-1) (-1) 1) ∧
      p (S.Ec 1 1 (-1)) ∧ p (S.Ec (-1) 1 (-1)) ∧ p (S.Ec 1 (-1) (-1)) ∧
      p (S.Ec (-1) (-1) (-1)) := by
  have p111 : p (S.Ec 1 1 1) := by rw [S.Ec_one]; exact h0
  have pm11 : p (S.Ec (-1) 1 1) := by rw [← S.Ec_conj_a]; exact hc 3 _ p111
  have p1m1 : p (S.Ec 1 (-1) 1) := by rw [← S.Ec_conj_b]; exact hc 1 _ p111
  have pmm1 : p (S.Ec (-1) (-1) 1) := by rw [← S.Ec_conj_a]; exact hc 3 _ p1m1
  have p11m : p (S.Ec 1 1 (-1)) := by rw [← S.Ec_conj_c]; exact hc 0 _ p111
  have pm1m : p (S.Ec (-1) 1 (-1)) := by rw [← S.Ec_conj_a]; exact hc 3 _ p11m
  have p1mm : p (S.Ec 1 (-1) (-1)) := by rw [← S.Ec_conj_b]; exact hc 1 _ p11m
  have pmmm : p (S.Ec (-1) (-1) (-1)) := by rw [← S.Ec_conj_a]; exact hc 3 _ p1mm
  exact ⟨p111, pm11, p1m1, pmm1, p11m, pm1m, p1mm, pmmm⟩

/-- `X = 0` for an equivariant `X` that vanishes on `F` (part (a) of the lemma on the maps `X̄`) -/
theorem lift {X : Matrix ι ι ℚ} (hX : S.IsEquiv X) (h0 : X * S.e = 0) : X = 0 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := S.Ec_all (fun M => X * M = 0) h0 (by
    intro i M hM
    show X * (S.QA i * M * -S.QA i) = 0
    rw [← mul_assoc, ← mul_assoc, (ec_A hX i).eq, mul_assoc _ X, hM, mul_zero, zero_mul])
  calc X = X * 1 := (mul_one X).symm
    _ = 0 := by
      rw [← S.Ec_sum]
      simp only [mul_add, a1, a2, a3, a4, a5, a6, a7, a8, add_zero]

/-- part (a) of the lemma on the maps `X̄`: `tr X = 8 tr(X e)` -/
theorem trace_mul_e {X : Matrix ι ι ℚ} (hX : S.IsEquiv X) : (X * S.e).trace = X.trace / 8 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ :=
    S.Ec_all (fun M => (X * M).trace = (X * S.e).trace) rfl (by
      intro i M hM
      show (X * (S.QA i * M * -S.QA i)).trace = (X * S.e).trace
      have e1 : X * (S.QA i * M * -S.QA i) = S.QA i * (X * M) * -S.QA i := by
        rw [← mul_assoc, ← mul_assoc, (ec_A hX i).eq, mul_assoc (S.QA i) X M]
      rw [e1, trace_mul_comm, ← mul_assoc, neg_mul, S.QA_sq i, neg_neg, one_mul]
      exact hM)
  have h : X.trace = 8 * (X * S.e).trace := by
    calc X.trace = (X * 1).trace := by rw [mul_one]
      _ = 8 * (X * S.e).trace := by
        rw [← S.Ec_sum]
        simp only [mul_add, trace_add, a1, a2, a3, a4, a5, a6, a7, a8]
        ring
  rw [h]; ring

end

end Set53

end ODs
