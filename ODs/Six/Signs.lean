import ODs.Six.Lat

/-!
# The sign lemma for products of anticommuting maps: the matrices `J = A_1...A_5`, `H = JB`, `Z = HC`

A small algebra of signs in a ring: `SC s x a` says `x * a = s • (a * x)`; it is multiplicative
in `a`.  Products of skew (or symmetric) elements with known commutation signs have known
transposes and squares.
-/

open Matrix Finset

namespace ODs

section SignAlg

variable {R : Type*} [Ring R]

/-- `x * a = s • (a * x)` -/
def SC (s : ℤ) (x a : R) : Prop := x * a = s • (a * x)

lemma SC.mul {s t : ℤ} {x a b : R} (h1 : SC s x a) (h2 : SC t x b) : SC (s * t) x (a * b) := by
  unfold SC at *
  rw [← mul_assoc, h1, smul_mul_assoc, mul_assoc, h2, mul_smul_comm, smul_smul, mul_assoc,
    mul_comm s t]

lemma SC.self (x : R) : SC 1 x x := by unfold SC; rw [one_smul]

/-- the square of a product -/
lemma sq_of_SC {s : ℤ} {x y : R} (h : SC s y x) : (x * y) * (x * y) = s • ((x * x) * (y * y)) := by
  unfold SC at h
  rw [mul_assoc, ← mul_assoc y x y, h, smul_mul_assoc, mul_smul_comm]
  simp only [mul_assoc]

end SignAlg

section SignMat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the transpose of a product -/
lemma tr_of_SC {s σ τ : ℤ} {x y : Matrix ι ι ℤ} (hx : xᵀ = σ • x) (hy : yᵀ = τ • y)
    (h : SC s y x) : (x * y)ᵀ = (σ * τ * s) • (x * y) := by
  unfold SC at h
  rw [transpose_mul, hx, hy, smul_mul_assoc, mul_smul_comm, h, smul_smul, smul_smul]
  congr 1
  ring

end SignMat

namespace Set53

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

lemma SC_AA (i l : Fin 5) : SC (if i = l then 1 else -1) (S.A i) (S.A l) := by
  unfold SC
  split_ifs with h
  · rw [h, one_smul]
  · rw [S.acAA i l h, neg_smul, one_smul]

lemma SC_AA' {i l : Fin 5} (h : i ≠ l) : SC (-1) (S.A i) (S.A l) := by
  unfold SC
  rw [S.acAA i l h, neg_smul, one_smul]

lemma SC_BA (l : Fin 5) : SC (-1) S.B (S.A l) := by
  unfold SC
  rw [neg_smul, one_smul, S.acAB l, neg_neg]

lemma SC_CA (l : Fin 5) : SC (-1) S.C (S.A l) := by
  unfold SC
  rw [neg_smul, one_smul, S.acAC l, neg_neg]

lemma SC_CB : SC (-1) S.C S.B := by
  unfold SC
  rw [neg_smul, one_smul, S.acBC, neg_neg]

lemma SC_AB (i : Fin 5) : SC (-1) (S.A i) S.B := by
  unfold SC; rw [neg_smul, one_smul]; exact S.acAB i

lemma SC_AC (i : Fin 5) : SC (-1) (S.A i) S.C := by
  unfold SC; rw [neg_smul, one_smul]; exact S.acAC i

lemma SC_BC : SC (-1) S.B S.C := by
  unfold SC; rw [neg_smul, one_smul]; exact S.acBC

lemma SC_A_J (i : Fin 5) : SC 1 (S.A i) S.J := by
  have h := ((((S.SC_AA i 0).mul (S.SC_AA i 1)).mul (S.SC_AA i 2)).mul (S.SC_AA i 3)).mul
    (S.SC_AA i 4)
  have hs : ((((if i = 0 then (1 : ℤ) else -1) * (if i = 1 then 1 else -1)) *
      (if i = 2 then 1 else -1)) * (if i = 3 then 1 else -1)) * (if i = 4 then 1 else -1) = 1 := by
    fin_cases i <;> decide
  rw [hs] at h
  exact h

lemma SC_B_J : SC (-1) S.B S.J := by
  have h := ((((S.SC_BA 0).mul (S.SC_BA 1)).mul (S.SC_BA 2)).mul (S.SC_BA 3)).mul (S.SC_BA 4)
  norm_num at h
  exact h

lemma SC_C_J : SC (-1) S.C S.J := by
  have h := ((((S.SC_CA 0).mul (S.SC_CA 1)).mul (S.SC_CA 2)).mul (S.SC_CA 3)).mul (S.SC_CA 4)
  norm_num at h
  exact h

lemma SC_A_H (i : Fin 5) : SC (-1) (S.A i) S.H := by
  have h := (S.SC_A_J i).mul (S.SC_AB i)
  rw [one_mul] at h
  exact h

lemma SC_B_H : SC (-1) S.B S.H := by
  have h := S.SC_B_J.mul (SC.self S.B)
  rw [mul_one] at h
  exact h

lemma SC_C_H : SC 1 S.C S.H := by
  have h := S.SC_C_J.mul S.SC_CB
  norm_num at h
  exact h

lemma SC_A_Z (i : Fin 5) : SC 1 (S.A i) S.Z := by
  have h := (S.SC_A_H i).mul (S.SC_AC i)
  norm_num at h
  exact h

lemma SC_B_Z : SC 1 S.B S.Z := by
  have h := S.SC_B_H.mul S.SC_BC
  norm_num at h
  exact h

lemma SC_one_eq {x a : Matrix ι ι ℤ} (h : SC 1 x a) : x * a = a * x := by
  unfold SC at h; rw [h, one_smul]

lemma SC_neg_eq {x a : Matrix ι ι ℤ} (h : SC (-1) x a) : x * a = -(a * x) := by
  unfold SC at h; rw [h, neg_smul, one_smul]

theorem J_comm_A (i : Fin 5) : S.A i * S.J = S.J * S.A i := SC_one_eq (S.SC_A_J i)
theorem J_anti_B : S.B * S.J = -(S.J * S.B) := SC_neg_eq S.SC_B_J
theorem J_anti_C : S.C * S.J = -(S.J * S.C) := SC_neg_eq S.SC_C_J
theorem H_anti_A (i : Fin 5) : S.A i * S.H = -(S.H * S.A i) := SC_neg_eq (S.SC_A_H i)
theorem H_anti_B : S.B * S.H = -(S.H * S.B) := SC_neg_eq S.SC_B_H
theorem H_comm_C : S.C * S.H = S.H * S.C := SC_one_eq S.SC_C_H
theorem Z_comm_A (i : Fin 5) : S.A i * S.Z = S.Z * S.A i := SC_one_eq (S.SC_A_Z i)
theorem Z_comm_B : S.B * S.Z = S.Z * S.B := SC_one_eq S.SC_B_Z

lemma skA' (i : Fin 5) : (S.A i)ᵀ = (-1 : ℤ) • S.A i := by rw [S.skA i, neg_smul, one_smul]
lemma skB' : S.Bᵀ = (-1 : ℤ) • S.B := by rw [S.skB, neg_smul, one_smul]
lemma skC' : S.Cᵀ = (-1 : ℤ) • S.C := by rw [S.skC, neg_smul, one_smul]

lemma sqA'' (i : Fin 5) : S.A i * S.A i = (-1 : ℤ) • (1 : Matrix ι ι ℤ) := by
  rw [S.sqA i, neg_smul, one_smul]

/-- `J` is skew -/
theorem J_skew : S.Jᵀ = -S.J := by
  have h01 := tr_of_SC (S.skA' 0) (S.skA' 1) (S.SC_AA' (by decide : (1 : Fin 5) ≠ 0))
  have h012 := tr_of_SC h01 (S.skA' 2)
    ((S.SC_AA' (by decide : (2 : Fin 5) ≠ 0)).mul (S.SC_AA' (by decide : (2 : Fin 5) ≠ 1)))
  have h0123 := tr_of_SC h012 (S.skA' 3)
    (((S.SC_AA' (by decide : (3 : Fin 5) ≠ 0)).mul (S.SC_AA' (by decide : (3 : Fin 5) ≠ 1))).mul
      (S.SC_AA' (by decide : (3 : Fin 5) ≠ 2)))
  have hJ := tr_of_SC h0123 (S.skA' 4)
    ((((S.SC_AA' (by decide : (4 : Fin 5) ≠ 0)).mul (S.SC_AA' (by decide : (4 : Fin 5) ≠ 1))).mul
      (S.SC_AA' (by decide : (4 : Fin 5) ≠ 2))).mul (S.SC_AA' (by decide : (4 : Fin 5) ≠ 3)))
  unfold J
  rw [hJ]
  norm_num

/-- `J^2 = -1` -/
theorem J_sq : S.J * S.J = -1 := by
  have h01 := sq_of_SC (S.SC_AA' (by decide : (1 : Fin 5) ≠ 0))
  rw [S.sqA'' 0, S.sqA'' 1] at h01
  have h012 := sq_of_SC
    ((S.SC_AA' (by decide : (2 : Fin 5) ≠ 0)).mul (S.SC_AA' (by decide : (2 : Fin 5) ≠ 1)))
  rw [h01, S.sqA'' 2] at h012
  have h0123 := sq_of_SC
    (((S.SC_AA' (by decide : (3 : Fin 5) ≠ 0)).mul (S.SC_AA' (by decide : (3 : Fin 5) ≠ 1))).mul
      (S.SC_AA' (by decide : (3 : Fin 5) ≠ 2)))
  rw [h012, S.sqA'' 3] at h0123
  have hJ := sq_of_SC
    ((((S.SC_AA' (by decide : (4 : Fin 5) ≠ 0)).mul (S.SC_AA' (by decide : (4 : Fin 5) ≠ 1))).mul
      (S.SC_AA' (by decide : (4 : Fin 5) ≠ 2))).mul (S.SC_AA' (by decide : (4 : Fin 5) ≠ 3)))
  rw [h0123, S.sqA'' 4] at hJ
  unfold J
  rw [hJ]
  simp [smul_smul]

theorem H_skew : S.Hᵀ = -S.H := by
  have h := tr_of_SC (x := S.J) (y := S.B) (σ := -1) (τ := -1)
    (by rw [S.J_skew, neg_smul, one_smul]) S.skB' S.SC_B_J
  unfold H
  rw [h]
  norm_num

theorem H_sq : S.H * S.H = (-2 : ℤ) • (1 : Matrix ι ι ℤ) := by
  have h := sq_of_SC S.SC_B_J
  unfold H
  rw [h, S.J_sq, S.sqB]
  simp [smul_smul]

theorem Z_symm : S.Zᵀ = S.Z := by
  have h := tr_of_SC (x := S.H) (y := S.C) (σ := -1) (τ := -1)
    (by rw [S.H_skew, neg_smul, one_smul]) S.skC' S.SC_C_H
  unfold Z
  rw [h]
  norm_num

theorem Z_sq : S.Z * S.Z = (6 : ℤ) • (1 : Matrix ι ι ℤ) := by
  have h := sq_of_SC S.SC_C_H
  unfold Z
  rw [h, S.H_sq, S.sqC]
  simp [smul_smul]
  norm_num

end Set53

end ODs
