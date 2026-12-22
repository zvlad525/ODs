import Mathlib

/-!
# A basis of the column module of a square matrix over a principal ideal domain

`exists_col_basis`: a matrix `F` can be written `F = V X`, where the columns of `V` are linearly
independent and are combinations of the columns of `F` (`V = F Y`).
-/

open Matrix

namespace OD4.TenVar

theorem exists_col_basis {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι R) :
    ∃ (r : ℕ) (V : Matrix ι (Fin r) R) (X : Matrix (Fin r) ι R) (Y : Matrix ι (Fin r) R),
      F = V * X ∧ V = F * Y ∧ ∀ w : Fin r → R, V *ᵥ w = 0 → w = 0 := by
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun R ι) (LinearMap.range F.mulVecLin)
  choose y hy using fun j => (b j).2
  have hmem : ∀ c : ι, (fun i => F i c) ∈ LinearMap.range F.mulVecLin := fun c =>
    ⟨Pi.single c 1, by ext i; simp⟩
  refine ⟨r, Matrix.of fun i j => (b j : ι → R) i,
    Matrix.of fun j c => b.repr ⟨fun i => F i c, hmem c⟩ j, Matrix.of fun i j => y j i, ?_, ?_, ?_⟩
  · ext i c
    have h := congrArg (fun v : LinearMap.range F.mulVecLin => (v : ι → R) i)
      (b.sum_repr ⟨fun i => F i c, hmem c⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    rw [Matrix.mul_apply, ← h]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · ext i j
    have h := congrFun (hy j) i
    rw [Matrix.mulVecLin_apply] at h
    show (b j : ι → R) i = _
    rw [← h]
    rfl
  · intro w hw
    have h : ∑ j, w j • b j = 0 := by
      apply Subtype.ext
      ext i
      have h0 : (∑ j, (b j : ι → R) i * w j) = 0 := congrFun hw i
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h0
    funext j
    exact Fintype.linearIndependent_iff.1 b.linearIndependent w h j

/-- If moreover `F * F = c F`, then `X V = c I`. -/
theorem col_basis_mul {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι R} {r : ℕ} {V : Matrix ι (Fin r) R} {X : Matrix (Fin r) ι R}
    {Y : Matrix ι (Fin r) R} (h1 : F = V * X) (h2 : V = F * Y)
    (h3 : ∀ w : Fin r → R, V *ᵥ w = 0 → w = 0) (c : R) (hF : F * F = c • F) :
    F * V = c • V ∧ X * V = c • (1 : Matrix (Fin r) (Fin r) R) := by
  have hFV : F * V = c • V := by
    calc F * V = F * F * Y := by rw [Matrix.mul_assoc, ← h2]
      _ = c • V := by rw [hF, Matrix.smul_mul, ← h2]
  refine ⟨hFV, ?_⟩
  have h0 : V * (X * V - c • 1) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← h1, hFV, Matrix.mul_smul, Matrix.mul_one, sub_self]
  rw [← sub_eq_zero]
  ext j l
  exact congrFun (h3 (fun j => (X * V - c • (1 : Matrix (Fin r) (Fin r) R)) j l) (by
    ext i; exact congrFun (congrFun h0 i) l)) j

end OD4.TenVar
