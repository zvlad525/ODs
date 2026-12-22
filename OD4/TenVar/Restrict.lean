import OD4.TenVar.ColBasis

/-!
# Restriction of a bilinear form to the image of a self-adjoint idempotent

`exists_restrict`: `f` idempotent with `fᵀ G = G f` and trace `m`. Then there are `V`, `X` with
`X V = 1`, `V X = f`, and the Gram matrix `Vᵀ G V` has a unit determinant if `G` has.
-/

open Matrix

namespace OD4.TenVar

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [CharZero R]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_restrict (G f : Matrix ι ι R) (hG : Gᵀ = G) (hGu : IsUnit G.det)
    (hf : f * f = f) (hfG : fᵀ * G = G * f) (m : ℕ) (htr : f.trace = (m : R)) :
    ∃ (V : Matrix ι (Fin m) R) (X : Matrix (Fin m) ι R),
      X * V = 1 ∧ V * X = f ∧ (Vᵀ * G * V)ᵀ = Vᵀ * G * V ∧ IsUnit (Vᵀ * G * V).det := by
  obtain ⟨r, V, X, Y, h1, h2, h3⟩ := exists_col_basis f
  have hXV : X * V = 1 := by
    have := (col_basis_mul h1 h2 h3 (1 : R) (by rw [one_smul, hf])).2
    rwa [one_smul] at this
  have hrm : r = m := by
    have h : (X * V).trace = (V * X).trace := Matrix.trace_mul_comm X V
    rw [hXV, ← h1, htr, Matrix.trace_one, Fintype.card_fin] at h
    exact_mod_cast h
  subst hrm
  have hfV : f * V = V := by
    conv_lhs => rw [h1]
    rw [Matrix.mul_assoc, hXV, Matrix.mul_one]
  refine ⟨V, X, hXV, h1.symm, ?_, ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, hG, Matrix.mul_assoc]
  · have key : (Vᵀ * G * V) * (X * G⁻¹ * Xᵀ) = 1 := by
      calc (Vᵀ * G * V) * (X * G⁻¹ * Xᵀ)
          = Vᵀ * G * (V * X) * G⁻¹ * Xᵀ := by simp only [Matrix.mul_assoc]
        _ = Vᵀ * (G * f) * G⁻¹ * Xᵀ := by rw [← h1]; simp only [Matrix.mul_assoc]
        _ = Vᵀ * fᵀ * (G * G⁻¹) * Xᵀ := by rw [← hfG]; simp only [Matrix.mul_assoc]
        _ = (f * V)ᵀ * Xᵀ := by rw [Matrix.mul_nonsing_inv _ hGu, Matrix.mul_one, transpose_mul]
        _ = (X * V)ᵀ := by rw [hfV, transpose_mul]
        _ = 1 := by rw [hXV, transpose_one]
    exact IsUnit.of_mul_eq_one (X * G⁻¹ * Xᵀ).det (by rw [← Matrix.det_mul, key, Matrix.det_one])

/-- `A` commutes with `f = V X`: the restriction `X A V` of `A`. -/
lemma restrict_spec {κ : Type*} [Fintype κ] [DecidableEq κ] {V : Matrix ι κ R}
    {X : Matrix κ ι R} {f A : Matrix ι ι R} (hXV : X * V = 1) (hVX : V * X = f)
    (hA : f * A = A * f) : V * (X * A * V) = A * V := by
  have hfV : f * V = V := by rw [← hVX, Matrix.mul_assoc, hXV, Matrix.mul_one]
  calc V * (X * A * V) = (V * X) * A * V := by simp only [Matrix.mul_assoc]
    _ = A * (f * V) := by rw [hVX, hA, Matrix.mul_assoc]
    _ = A * V := by rw [hfV]

lemma restrict_mul {κ : Type*} [Fintype κ] [DecidableEq κ] {V : Matrix ι κ R}
    {X : Matrix κ ι R} {f A B : Matrix ι ι R} (hXV : X * V = 1) (hVX : V * X = f)
    (hB : f * B = B * f) : (X * A * V) * (X * B * V) = X * (A * B) * V := by
  calc (X * A * V) * (X * B * V) = X * A * (V * (X * B * V)) := by simp only [Matrix.mul_assoc]
    _ = X * (A * B) * V := by rw [restrict_spec hXV hVX hB]; simp only [Matrix.mul_assoc]

/-- The Gram matrix times a restriction. -/
lemma gram_restrict {κ : Type*} [Fintype κ] [DecidableEq κ] {V : Matrix ι κ R}
    {X : Matrix κ ι R} {f A G : Matrix ι ι R} (hXV : X * V = 1) (hVX : V * X = f)
    (hA : f * A = A * f) : (Vᵀ * G * V) * (X * A * V) = Vᵀ * (G * A) * V := by
  calc (Vᵀ * G * V) * (X * A * V) = Vᵀ * G * (V * (X * A * V)) := by
        simp only [Matrix.mul_assoc]
    _ = Vᵀ * (G * A) * V := by rw [restrict_spec hXV hVX hA]; simp only [Matrix.mul_assoc]

end OD4.TenVar
