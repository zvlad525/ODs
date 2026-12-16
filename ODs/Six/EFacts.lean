import ODs.Six.Signs

/-!
# (5,3)-families: the matrices `B'`, `Π_1, Π_2, Π_3` and the idempotent `e`

`e = q_1 q_2 q_3` with the commuting symmetric idempotents `q_k = (1 + Π_k)/2`.  It is
symmetric, idempotent, has entries in `ℤ[1/2]`, has its nonzero entries inside blocks, and
commutes with every equivariant matrix.
-/

open Matrix Finset

namespace ODs

section QZ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma qz_mul (X Y : Matrix ι ι ℤ) : qz (X * Y) = qz X * qz Y := Matrix.map_mul
lemma qz_add (X Y : Matrix ι ι ℤ) : qz (X + Y) = qz X + qz Y := Matrix.map_add _ (by simp) _ _
lemma qz_neg (X : Matrix ι ι ℤ) : qz (-X) = -qz X := by ext; simp [qz]
lemma qz_sub (X Y : Matrix ι ι ℤ) : qz (X - Y) = qz X - qz Y := by ext; simp [qz]
lemma qz_one : qz (1 : Matrix ι ι ℤ) = 1 := by ext i j; simp [qz, one_apply]
lemma qz_transpose (X : Matrix ι ι ℤ) : qz Xᵀ = (qz X)ᵀ := by ext; simp [qz]
lemma qz_smul (c : ℤ) (X : Matrix ι ι ℤ) : qz (c • X) = (c : ℚ) • qz X := by
  ext i j
  simp only [qz, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, eq_intCast, Int.cast_mul]
lemma qz_apply (X : Matrix ι ι ℤ) (j k : ι) : qz X j k = (X j k : ℚ) := rfl

/-- `SC` over `ℤ` gives `SC` over `ℚ` -/
lemma SC.qz {s : ℤ} {x a : Matrix ι ι ℤ} (h : SC s x a) : SC s (qz x) (qz a) := by
  unfold SC at *
  rw [← qz_mul, h, qz_smul, qz_mul, ← Int.cast_smul_eq_zsmul ℚ]

/-- the transpose of a product of rational matrices -/
lemma trq_of_SC {s σ τ : ℤ} {x y : Matrix ι ι ℚ} (hx : xᵀ = σ • x) (hy : yᵀ = τ • y)
    (h : SC s y x) : (x * y)ᵀ = (σ * τ * s) • (x * y) := by
  unfold SC at h
  rw [transpose_mul, hx, hy, smul_mul_assoc, mul_smul_comm, h, smul_smul, smul_smul]
  congr 1
  ring

end QZ

namespace Set53

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

/-- `A_i` over `ℚ` -/
abbrev QA (i : Fin 5) : Matrix ι ι ℚ := qz (S.A i)

lemma QA_skew (i : Fin 5) : (S.QA i)ᵀ = (-1 : ℤ) • S.QA i := by
  rw [← qz_transpose, S.skA i, qz_neg, neg_smul, one_smul]

lemma QA_sq (i : Fin 5) : S.QA i * S.QA i = -1 := by
  rw [← qz_mul, S.sqA i, qz_neg, qz_one]

lemma SC_QAA {i l : Fin 5} (h : i ≠ l) : SC (-1) (S.QA i) (S.QA l) := (S.SC_AA' h).qz

/-! ### `B'` -/

lemma Bp_skew : S.Bpᵀ = -S.Bp := by
  unfold Bp
  rw [transpose_smul, transpose_sub, ← qz_transpose, ← qz_transpose, S.skB, S.H_skew, qz_neg,
    qz_neg, ← smul_neg]
  congr 1
  abel

lemma Bp_skew' : S.Bpᵀ = (-1 : ℤ) • S.Bp := by rw [S.Bp_skew, neg_smul, one_smul]

lemma A_Bp (i : Fin 5) : S.QA i * S.Bp = -(S.Bp * S.QA i) := by
  unfold Bp
  rw [mul_smul_comm, smul_mul_assoc, ← smul_neg, mul_sub, sub_mul, ← qz_mul, ← qz_mul, ← qz_mul,
    ← qz_mul, S.acAB i, S.H_anti_A i, qz_neg, qz_neg]
  congr 1
  abel

lemma SC_Bp_A (i : Fin 5) : SC (-1) S.Bp (S.QA i) := by
  unfold SC
  rw [neg_smul, one_smul, S.A_Bp i, neg_neg]

lemma SC_A_Bp (i : Fin 5) : SC (-1) (S.QA i) S.Bp := by
  unfold SC
  rw [neg_smul, one_smul, S.A_Bp i]

lemma Bp_sq : S.Bp * S.Bp = -1 := by
  have hBH : S.B * S.H + S.H * S.B = 0 := by rw [S.H_anti_B, neg_add_cancel]
  have hBH' : qz S.B * qz S.H + qz S.H * qz S.B = 0 := by
    rw [← qz_mul, ← qz_mul, ← qz_add, hBH]; ext; simp [qz]
  have hB2 : qz S.B * qz S.B = (-2 : ℚ) • 1 := by
    rw [← qz_mul, S.sqB, qz_smul, qz_one]; norm_num
  have hH2 : qz S.H * qz S.H = (-2 : ℚ) • 1 := by
    rw [← qz_mul, S.H_sq, qz_smul, qz_one]; norm_num
  unfold Bp
  rw [smul_mul_smul_comm, sub_mul, mul_sub, mul_sub, hB2, hH2]
  have : (-2 : ℚ) • (1 : Matrix ι ι ℚ) - qz S.B * qz S.H - (qz S.H * qz S.B - (-2 : ℚ) • 1)
      = (-4 : ℚ) • 1 - (qz S.B * qz S.H + qz S.H * qz S.B) := by
    module
  rw [this, hBH', sub_zero, smul_smul]
  norm_num

/-! ### `Π_1, Π_2, Π_3` -/

lemma P1_eq : S.P1 = S.QA 0 * S.QA 1 * S.QA 2 := by unfold P1; rw [qz_mul, qz_mul]
lemma P2_eq : S.P2 = S.QA 0 * S.QA 3 * S.QA 4 := by unfold P2; rw [qz_mul, qz_mul]

/-- a product `x y z` of three skew elements with `x^2 = y^2 = z^2 = -1` that pairwise
anticommute is symmetric with square `1` -/
lemma triple_facts {x y z : Matrix ι ι ℚ} (hx : xᵀ = (-1 : ℤ) • x) (hy : yᵀ = (-1 : ℤ) • y)
    (hz : zᵀ = (-1 : ℤ) • z) (hx2 : x * x = -1) (hy2 : y * y = -1) (hz2 : z * z = -1)
    (hyx : SC (-1) y x) (hzx : SC (-1) z x) (hzy : SC (-1) z y) :
    (x * y * z)ᵀ = x * y * z ∧ (x * y * z) * (x * y * z) = 1 := by
  constructor
  · have h1 := trq_of_SC hx hy hyx
    have h2 := trq_of_SC h1 hz (hzx.mul hzy)
    rw [h2]; norm_num
  · have h1 := sq_of_SC hyx
    rw [hx2, hy2] at h1
    have h2 := sq_of_SC (hzx.mul hzy)
    rw [h1, hz2] at h2
    rw [h2]; norm_num

lemma P1_facts : S.P1ᵀ = S.P1 ∧ S.P1 * S.P1 = 1 := by
  rw [S.P1_eq]
  exact triple_facts (S.QA_skew 0) (S.QA_skew 1) (S.QA_skew 2) (S.QA_sq 0) (S.QA_sq 1)
    (S.QA_sq 2) (S.SC_QAA (by decide)) (S.SC_QAA (by decide)) (S.SC_QAA (by decide))

lemma P2_facts : S.P2ᵀ = S.P2 ∧ S.P2 * S.P2 = 1 := by
  rw [S.P2_eq]
  exact triple_facts (S.QA_skew 0) (S.QA_skew 3) (S.QA_skew 4) (S.QA_sq 0) (S.QA_sq 3)
    (S.QA_sq 4) (S.SC_QAA (by decide)) (S.SC_QAA (by decide)) (S.SC_QAA (by decide))

lemma P3_facts : S.P3ᵀ = S.P3 ∧ S.P3 * S.P3 = 1 := by
  unfold P3
  exact triple_facts (S.QA_skew 1) (S.QA_skew 3) S.Bp_skew' (S.QA_sq 1) (S.QA_sq 3) S.Bp_sq
    (S.SC_QAA (by decide)) (S.SC_Bp_A 1) (S.SC_Bp_A 3)

/-- the commutation signs of `A_i` with `Π_1, Π_2, Π_3` -/
lemma SC_A_P1 (i : Fin 5) : SC (if i = 3 ∨ i = 4 then -1 else 1) (S.QA i) S.P1 := by
  rw [S.P1_eq]
  have hAA : ∀ l, SC (if i = l then 1 else -1) (S.QA i) (S.QA l) := fun l => (S.SC_AA i l).qz
  have h := ((hAA 0).mul (hAA 1)).mul (hAA 2)
  have hs : ((if i = 0 then (1 : ℤ) else -1) * (if i = 1 then 1 else -1)) *
      (if i = 2 then 1 else -1) = (if i = 3 ∨ i = 4 then -1 else 1) := by
    fin_cases i <;> decide
  rw [hs] at h
  exact h

lemma SC_A_P2 (i : Fin 5) : SC (if i = 1 ∨ i = 2 then -1 else 1) (S.QA i) S.P2 := by
  rw [S.P2_eq]
  have hAA : ∀ l, SC (if i = l then 1 else -1) (S.QA i) (S.QA l) := fun l => (S.SC_AA i l).qz
  have h := ((hAA 0).mul (hAA 3)).mul (hAA 4)
  have hs : ((if i = 0 then (1 : ℤ) else -1) * (if i = 3 then 1 else -1)) *
      (if i = 4 then 1 else -1) = (if i = 1 ∨ i = 2 then -1 else 1) := by
    fin_cases i <;> decide
  rw [hs] at h
  exact h

lemma SC_A_P3 (i : Fin 5) : SC (if i = 0 ∨ i = 2 ∨ i = 4 then -1 else 1) (S.QA i) S.P3 := by
  unfold P3
  have hAA : ∀ l, SC (if i = l then 1 else -1) (S.QA i) (S.QA l) := fun l => (S.SC_AA i l).qz
  have h := ((hAA 1).mul (hAA 3)).mul (S.SC_A_Bp i)
  have hs : ((if i = 1 then (1 : ℤ) else -1) * (if i = 3 then 1 else -1)) * (-1) =
      (if i = 0 ∨ i = 2 ∨ i = 4 then -1 else 1) := by
    fin_cases i <;> decide
  rw [hs] at h
  exact h

lemma SC_Bp_P1 : SC (-1) S.Bp S.P1 := by
  rw [S.P1_eq]
  have h := ((S.SC_Bp_A 0).mul (S.SC_Bp_A 1)).mul (S.SC_Bp_A 2)
  norm_num at h; exact h

lemma SC_Bp_P2 : SC (-1) S.Bp S.P2 := by
  rw [S.P2_eq]
  have h := ((S.SC_Bp_A 0).mul (S.SC_Bp_A 3)).mul (S.SC_Bp_A 4)
  norm_num at h; exact h

lemma comm_of_SC1 {x a : Matrix ι ι ℚ} (h : SC 1 x a) : x * a = a * x := by
  unfold SC at h; rw [h, one_smul]

lemma SC_symm' {s : ℤ} {x a : Matrix ι ι ℚ} (hs : s * s = 1) (h : SC s x a) : SC s a x := by
  unfold SC at *
  rw [h, smul_smul, hs, one_smul]

/-- the signs of `Π_k` with `A_i` -/
def sP1 (i : Fin 5) : ℤ := if i = 3 ∨ i = 4 then -1 else 1
def sP2 (i : Fin 5) : ℤ := if i = 1 ∨ i = 2 then -1 else 1
def sP3 (i : Fin 5) : ℤ := if i = 0 ∨ i = 2 ∨ i = 4 then -1 else 1

lemma SC_P1_A (i : Fin 5) : SC (sP1 i) S.P1 (S.QA i) :=
  SC_symm' (by unfold sP1; split_ifs <;> norm_num) (S.SC_A_P1 i)
lemma SC_P2_A (i : Fin 5) : SC (sP2 i) S.P2 (S.QA i) :=
  SC_symm' (by unfold sP2; split_ifs <;> norm_num) (S.SC_A_P2 i)
lemma SC_P3_A (i : Fin 5) : SC (sP3 i) S.P3 (S.QA i) :=
  SC_symm' (by unfold sP3; split_ifs <;> norm_num) (S.SC_A_P3 i)

lemma P12 : S.P1 * S.P2 = S.P2 * S.P1 := by
  rw [S.P1_eq]
  have h := ((S.SC_P2_A 0).mul (S.SC_P2_A 1)).mul (S.SC_P2_A 2)
  have hs : sP2 0 * sP2 1 * sP2 2 = 1 := by decide
  rw [hs] at h
  exact (comm_of_SC1 h).symm

lemma P13 : S.P1 * S.P3 = S.P3 * S.P1 := by
  rw [S.P1_eq]
  have h := ((S.SC_P3_A 0).mul (S.SC_P3_A 1)).mul (S.SC_P3_A 2)
  have hs : sP3 0 * sP3 1 * sP3 2 = 1 := by decide
  rw [hs] at h
  exact (comm_of_SC1 h).symm

lemma P23 : S.P2 * S.P3 = S.P3 * S.P2 := by
  rw [S.P2_eq]
  have h := ((S.SC_P3_A 0).mul (S.SC_P3_A 3)).mul (S.SC_P3_A 4)
  have hs : sP3 0 * sP3 3 * sP3 4 = 1 := by decide
  rw [hs] at h
  exact (comm_of_SC1 h).symm

end

end Set53

end ODs
