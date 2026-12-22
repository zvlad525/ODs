import OD4.FiveQ.Exist

/-!
# The product step for any number of variables, and the shift for the types `(1_m, t)`

* `exists_family`: for all `z_1, ..., z_u` there are commuting symmetric matrices `U_1, ..., U_u` of one odd order with
  entries 0, 1, -1 and `U_i² = z_i² I`.
* `exists_prod`: from an `OD(n;s_1,...,s_u)` we get, for some odd `v`, an `OD(nv;s')`, where the variables with the weights
  `s_i z_i²` have been set equal to each other in groups (`f i` is the group of the variable number `i`). With `z_i = 0`
  a variable is left out.
* `ones_shift`: from an `OD(n;1_{m+1},t)` we get an `OD(16^q n;1_{8q+m+1},t)`.
-/

open Matrix
open scoped Kronecker

namespace OD4.FiveQ

open OD3 OD3.Statement

lemma exists_family : ∀ (u : ℕ) (z : Fin u → ℕ), ∃ (v : ℕ) (U : Fin u → Matrix (Fin v) (Fin v) ℤ), Odd v ∧
    (∀ i a b, U i a b = 0 ∨ U i a b = 1 ∨ U i a b = -1) ∧ (∀ i, (U i)ᵀ = U i) ∧
    (∀ i j, U i * U j = U j * U i) ∧ ∀ i, U i * U i = ((z i ^ 2 : ℕ) : ℤ) • 1
  | 0, _ => ⟨1, fun _ => 0, odd_one, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  | u + 1, z => by
    obtain ⟨a, S, ha, hS1, hS2, hS3⟩ := hasW (z 0)
    obtain ⟨v, U, hv, hU1, hU2, hU3, hU4⟩ := exists_family u (fun i => z i.succ)
    let e : Fin (a * v) ≃ Fin a × Fin v := finProdFinEquiv.symm
    let A : Fin (u + 1) → Matrix (Fin a × Fin v) (Fin a × Fin v) ℤ :=
      Fin.cons (S ⊗ₖ 1) (fun i => 1 ⊗ₖ U i)
    have A0 : A 0 = S ⊗ₖ 1 := rfl
    have As : ∀ i, A (Fin.succ i) = 1 ⊗ₖ U i := fun _ => rfl
    have h01 : ∀ (m : ℕ) (i j : Fin m), (1 : Matrix (Fin m) (Fin m) ℤ) i j = 0 ∨
        (1 : Matrix (Fin m) (Fin m) ℤ) i j = 1 ∨ (1 : Matrix (Fin m) (Fin m) ℤ) i j = -1 := by
      intro m i j
      rw [Matrix.one_apply]
      split_ifs <;> simp
    have B1 : ∀ i x y, A i x y = 0 ∨ A i x y = 1 ∨ A i x y = -1 := by
      intro i x y
      refine Fin.cases ?_ (fun i => ?_) i
      · exact E01_mul (hS1 _ _) (h01 v _ _)
      · exact E01_mul (h01 a _ _) (hU1 i _ _)
    have B2 : ∀ i, (A i)ᵀ = A i := by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [A0, ← kroneckerMap_transpose, hS2, transpose_one]
      · rw [As, ← kroneckerMap_transpose, hU2, transpose_one]
    have B3 : ∀ i j, A i * A j = A j * A i := by
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · rfl
      · rw [A0, As, ← mul_kronecker_mul, ← mul_kronecker_mul]
        simp only [Matrix.mul_one, Matrix.one_mul]
      · rw [A0, As, ← mul_kronecker_mul, ← mul_kronecker_mul]
        simp only [Matrix.mul_one, Matrix.one_mul]
      · rw [As, As, ← mul_kronecker_mul, ← mul_kronecker_mul, hU3 i j]
    have B4 : ∀ i, A i * A i = ((z i ^ 2 : ℕ) : ℤ) • 1 := by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [A0, ← mul_kronecker_mul, hS3, Matrix.one_mul, smul_kronecker, one_kronecker_one]
        push_cast
        rfl
      · rw [As, ← mul_kronecker_mul, hU4, Matrix.one_mul, kronecker_smul, one_kronecker_one]
    refine ⟨a * v, fun i => (A i).submatrix e e, ha.mul hv, fun i x y => B1 i _ _, fun i => ?_,
      fun i j => ?_, fun i => ?_⟩
    · rw [transpose_submatrix, B2]
    · rw [submatrix_mul_equiv, submatrix_mul_equiv, B3]
    · rw [submatrix_mul_equiv, B4]
      ext x y
      show ((z i ^ 2 : ℕ) : ℤ) * (1 : Matrix (Fin a × Fin v) (Fin a × Fin v) ℤ) (e x) (e y) =
        ((z i ^ 2 : ℕ) : ℤ) * (1 : Matrix _ _ ℤ) x y
      rw [Matrix.one_apply, Matrix.one_apply]
      simp only [EmbeddingLike.apply_eq_iff_eq]

/-- The product step with a merging of the variables. -/
theorem exists_prod {n u u' : ℕ} {s : Fin u → ℕ} (h : ∃ M, IsOD n u s M) (z : Fin u → ℕ)
    (f : Fin u → Fin u') (s' : Fin u' → ℕ)
    (hs : ∀ a, s' a = ∑ i ∈ Finset.univ.filter (fun i => f i = a), s i * z i ^ 2) :
    ∃ v, Odd v ∧ ∃ M, IsOD (n * v) u' s' M := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨v, U, hv, h1, h2, h3, h4⟩ := exists_family u z
  exact ⟨v, hv, _, IsOD.merge (IsOD.kron hM U (fun i => z i ^ 2) h1 h2 h3 h4) f s' hs⟩

/-- From an `OD(n;1_{m+1},t)` we get an `OD(16^q n;1_{8q+m+1},t)`. -/
theorem ones_shift (m n t : ℕ) (h : ∃ M, IsOD n (m + 2) (fun i => if (i : ℕ) < m + 1 then 1 else t) M)
    (q : ℕ) :
    ∃ M, IsOD (16 ^ q * n) (8 * q + m + 2) (fun i => if (i : ℕ) < 8 * q + m + 1 then 1 else t) M := by
  induction q with
  | zero =>
    have e : 8 * 0 + m = m := by omega
    rw [pow_zero, one_mul, e]
    exact h
  | succ q ih =>
    refine shift_exists (u := 8 * q + m + 1) _ ih (by rw [pow_succ]; ring) (by omega) _ (fun i => ?_)
    have := i.isLt
    simp only [Fin.val_zero]
    split_ifs <;> first | rfl | omega

end OD4.FiveQ
