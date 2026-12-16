import Mathlib

/-!
# The internal form of a (4,t)-family

`Fam ι t` is a (4,t)-family on a finite index type `ι` (the coordinates). The statement file
`OD2/Statement.lean` uses `Fin n`; the proofs work for any finite type with decidable equality.
The disjointness of the supports with the identity matrix is not a field here: it follows from
skewness (the diagonal of a skew integer matrix is zero).
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace OD2

structure Fam (ι : Type*) [Fintype ι] [DecidableEq ι] (t : ℕ) where
  A : Fin 4 → Matrix ι ι ℤ
  B : Matrix ι ι ℤ
  C : Matrix ι ι ℤ
  entA : ∀ i j k, A i j k = 0 ∨ A i j k = 1 ∨ A i j k = -1
  entB : ∀ j k, B j k = 0 ∨ B j k = 1 ∨ B j k = -1
  entC : ∀ j k, C j k = 0 ∨ C j k = 1 ∨ C j k = -1
  skewA : ∀ i, (A i)ᵀ = -A i
  skewB : Bᵀ = -B
  skewC : Cᵀ = -C
  sqA : ∀ i, A i * A i = -1
  sqB : B * B = (-2 : ℤ) • (1 : Matrix ι ι ℤ)
  sqC : C * C = (-(t : ℤ)) • (1 : Matrix ι ι ℤ)
  antiAA : ∀ i i', i ≠ i' → A i * A i' = -(A i' * A i)
  antiAB : ∀ i, A i * B = -(B * A i)
  antiAC : ∀ i, A i * C = -(C * A i)
  antiBC : B * C = -(C * B)
  disjAA : ∀ i i', i ≠ i' → ∀ j k, A i j k = 0 ∨ A i' j k = 0
  disjAB : ∀ i j k, A i j k = 0 ∨ B j k = 0
  disjAC : ∀ i j k, A i j k = 0 ∨ C j k = 0
  disjBC : ∀ j k, B j k = 0 ∨ C j k = 0

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An integer in {0,1,-1} squares to 0 or 1. -/
lemma sq_ent {x : ℤ} (h : x = 0 ∨ x = 1 ∨ x = -1) : x * x = if x = 0 then 0 else 1 := by
  rcases h with rfl | rfl | rfl <;> simp

lemma ent_pm {x : ℤ} (h : x = 0 ∨ x = 1 ∨ x = -1) (hx : x ≠ 0) : x = 1 ∨ x = -1 := by
  omega

/-- For a matrix with entries in {0,1,-1}, the diagonal entry `(M Mᵀ) j j` is the number of
nonzero entries of the row `j`. -/
lemma diag_mul_transpose (M : Matrix ι ι ℤ) (h : ∀ j k, M j k = 0 ∨ M j k = 1 ∨ M j k = -1)
    (j : ι) : (M * Mᵀ) j j = ((univ.filter fun k => M j k ≠ 0).card : ℤ) := by
  rw [mul_apply, natCast_card_filter]
  refine sum_congr rfl fun k _ => ?_
  rw [transpose_apply, sq_ent (h j k)]
  by_cases hk : M j k = 0 <;> simp [hk]

/-- The diagonal of a skew integer matrix is zero. -/
lemma diag_zero_of_skew {M : Matrix ι ι ℤ} (h : Mᵀ = -M) (j : ι) : M j j = 0 := by
  have := congrFun (congrFun h j) j
  simp only [transpose_apply, neg_apply] at this
  omega

lemma skew_apply {M : Matrix ι ι ℤ} (h : Mᵀ = -M) (j k : ι) : M k j = -M j k := by
  have := congrFun (congrFun h j) k
  simpa [transpose_apply] using this

lemma skew_ne_zero {M : Matrix ι ι ℤ} (h : Mᵀ = -M) {j k : ι} : M k j ≠ 0 ↔ M j k ≠ 0 := by
  rw [skew_apply h]; simp

namespace Fam

variable {t : ℕ} (F : Fam ι t)

lemma A_mul_transpose (i : Fin 4) : F.A i * (F.A i)ᵀ = 1 := by
  rw [F.skewA i, Matrix.mul_neg, F.sqA i, neg_neg]

lemma B_mul_transpose : F.B * F.Bᵀ = (2 : ℤ) • (1 : Matrix ι ι ℤ) := by
  rw [F.skewB, Matrix.mul_neg, F.sqB, neg_smul, neg_neg]

lemma B_transpose_mul : F.Bᵀ * F.B = (2 : ℤ) • (1 : Matrix ι ι ℤ) := by
  rw [F.skewB, Matrix.neg_mul, F.sqB, neg_smul, neg_neg]

lemma C_mul_transpose : F.C * F.Cᵀ = (t : ℤ) • (1 : Matrix ι ι ℤ) := by
  rw [F.skewC, Matrix.mul_neg, F.sqC, neg_smul, neg_neg]

lemma card_row_A (i : Fin 4) (j : ι) : (univ.filter fun k => F.A i j k ≠ 0).card = 1 := by
  have h := diag_mul_transpose (F.A i) (F.entA i) j
  rw [F.A_mul_transpose i, one_apply_eq] at h
  exact_mod_cast h.symm

lemma card_row_B (j : ι) : (univ.filter fun k => F.B j k ≠ 0).card = 2 := by
  have h := diag_mul_transpose F.B F.entB j
  rw [F.B_mul_transpose, Matrix.smul_apply, one_apply_eq] at h
  simp at h
  exact_mod_cast h.symm

lemma card_row_C (j : ι) : (univ.filter fun k => F.C j k ≠ 0).card = t := by
  have h := diag_mul_transpose F.C F.entC j
  rw [F.C_mul_transpose, Matrix.smul_apply, one_apply_eq] at h
  simp at h
  exact_mod_cast h.symm

end Fam

end OD2
