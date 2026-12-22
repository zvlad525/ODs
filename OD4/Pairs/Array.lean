import Mathlib

/-!
# The Goethals and Seidel array

For four commuting matrices `A j` (also with the transposes) and a symmetric `R` with `R² = I` and
`R (A j) R = (A j)ᵀ`, the array `H` satisfies `H Hᵀ = (∑ j, A j (A j)ᵀ) ⊗ I₄`.
-/

open Matrix

namespace OD4.Pairs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the array, as a `4 × 4` table of blocks -/
def gs (R : Matrix ι ι ℤ) (A : Fin 4 → Matrix ι ι ℤ) : Fin 4 → Fin 4 → Matrix ι ι ℤ :=
  ![![A 0, A 1 * R, A 2 * R, A 3 * R],
    ![-(A 1 * R), A 0, (A 3)ᵀ * R, -((A 2)ᵀ * R)],
    ![-(A 2 * R), -((A 3)ᵀ * R), A 0, (A 1)ᵀ * R],
    ![-(A 3 * R), (A 2)ᵀ * R, -((A 1)ᵀ * R), A 0]]

/-- the array is additive -/
lemma gs_add (R : Matrix ι ι ℤ) (A B : Fin 4 → Matrix ι ι ℤ) (a c : Fin 4) :
    gs R (fun j => A j + B j) a c = gs R A a c + gs R B a c := by
  fin_cases a <;> fin_cases c <;> simp [gs, Matrix.add_mul, transpose_add] <;> abel

/-- The hypotheses of the array. -/
structure Good (R : Matrix ι ι ℤ) (A : Fin 4 → Matrix ι ι ℤ) : Prop where
  sym : Rᵀ = R
  sq : R * R = 1
  comm : ∀ i j, A i * A j = A j * A i
  commT : ∀ i j, A i * (A j)ᵀ = (A j)ᵀ * A i
  refl : ∀ i, R * A i = (A i)ᵀ * R

variable {R : Matrix ι ι ℤ} {A : Fin 4 → Matrix ι ι ℤ}

theorem gs_mul (h : Good R A) (i l : Fin 4) :
    ∑ j, gs R A i j * (gs R A l j)ᵀ = if i = l then ∑ j, A j * (A j)ᵀ else 0 := by
  have commTT : ∀ i j, (A i)ᵀ * (A j)ᵀ = (A j)ᵀ * (A i)ᵀ := fun i j => by
    rw [← transpose_mul, ← transpose_mul, h.comm]
  have reflT : ∀ i, R * (A i)ᵀ = A i * R := fun i => by
    calc R * (A i)ᵀ = R * ((A i)ᵀ * R) * R := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, h.sq, Matrix.mul_one]
      _ = (R * R) * A i * R := by rw [← h.refl]; simp only [Matrix.mul_assoc]
      _ = A i * R := by rw [h.sq, Matrix.one_mul]
  -- the transposes of the blocks
  have T1 : ∀ i, (A i * R)ᵀ = A i * R := fun i => by
    rw [transpose_mul, h.sym, reflT]
  have T2 : ∀ i, ((A i)ᵀ * R)ᵀ = (A i)ᵀ * R := fun i => by
    rw [transpose_mul, h.sym, transpose_transpose, h.refl]
  -- the products of two blocks
  have P11 : ∀ i j, (A i * R) * (A j * R) = A i * (A j)ᵀ := fun i j => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, h.refl, Matrix.mul_assoc, h.sq, Matrix.mul_one]
  have P12 : ∀ i j, (A i * R) * ((A j)ᵀ * R) = A i * A j := fun i j => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, reflT, Matrix.mul_assoc, h.sq, Matrix.mul_one]
  have P21 : ∀ i j, ((A i)ᵀ * R) * (A j * R) = (A i)ᵀ * (A j)ᵀ := fun i j => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, h.refl, Matrix.mul_assoc, h.sq, Matrix.mul_one]
  have P22 : ∀ i j, ((A i)ᵀ * R) * ((A j)ᵀ * R) = (A i)ᵀ * A j := fun i j => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, reflT, Matrix.mul_assoc, h.sq, Matrix.mul_one]
  have Q1 : ∀ i j, A i * (A j * R) = (A i * A j) * R := fun i j => (Matrix.mul_assoc _ _ _).symm
  have Q2 : ∀ i j, A i * ((A j)ᵀ * R) = (A i * (A j)ᵀ) * R :=
    fun i j => (Matrix.mul_assoc _ _ _).symm
  have Q3 : ∀ i j, (A i * R) * (A j)ᵀ = (A i * A j) * R := fun i j => by
    rw [Matrix.mul_assoc, reflT, Matrix.mul_assoc]
  have Q4 : ∀ i j, ((A i)ᵀ * R) * (A j)ᵀ = ((A i)ᵀ * A j) * R := fun i j => by
    rw [Matrix.mul_assoc, reflT, Matrix.mul_assoc]
  have c10 := h.comm 1 0
  have c20 := h.comm 2 0
  have c30 := h.comm 3 0
  have c21 := h.comm 2 1
  have c31 := h.comm 3 1
  have c32 := h.comm 3 2
  have d10 := commTT 1 0
  have d20 := commTT 2 0
  have d30 := commTT 3 0
  have d21 := commTT 2 1
  have d31 := commTT 3 1
  have d32 := commTT 3 2
  have e := fun i j => (h.commT i j).symm
  fin_cases i <;> fin_cases l <;>
    simp [gs, Fin.sum_univ_four, transpose_neg, T1, T2, P11, P12, P21, P22, Q1, Q2, Q3, Q4,
      c10, c20, c30, c21, c31, c32, d10, d20, d30, d21, d31, d32, e] <;>
    abel

end OD4.Pairs
