import OD4.FiveQ.Shift
import OD4.FiveQ.StatementForm
import OD4.FiveQ.Weigh
import OD4.FiveQ.Base24

/-!
# Existence for `t = x² + 8y²`, and the full statement

* `IsOD.kron`: the product step. From a design with the coefficient matrices `M_i` and symmetric commuting matrices
  `U_i` with entries 0, 1, -1 and `U_i² = l_i I` we get the design with the coefficient matrices `M_i ⊗ U_i`.
* `exists_five`: for all `x, y` there are an odd `k` and an `OD(8k;1_5,2,x²+8y²)`.
* `five_two_t_iff`: for every `q`, an `OD(8 * 16^q * k;1_{8q+5},2,t)` exists for some odd `k` if and only if
  `t = x² + 8y²`.
-/

open Matrix
open scoped Kronecker

namespace OD4.FiveQ

open OD3 OD3.Statement

/-- The product step. -/
theorem IsOD.kron {n u v : ℕ} {s : Fin u → ℕ} {M : Fin u → Matrix (Fin n) (Fin n) ℤ}
    (h : IsOD n u s M) (U : Fin u → Matrix (Fin v) (Fin v) ℤ) (l : Fin u → ℕ)
    (hent : ∀ i a b, U i a b = 0 ∨ U i a b = 1 ∨ U i a b = -1) (hsym : ∀ i, (U i)ᵀ = U i)
    (hcomm : ∀ i j, U i * U j = U j * U i) (hsq : ∀ i, U i * U i = ((l i : ℕ) : ℤ) • 1) :
    IsOD (n * v) u (fun i => s i * l i)
      (fun i => Matrix.reindex finProdFinEquiv finProdFinEquiv (M i ⊗ₖ U i)) := by
  refine ⟨fun i x y => ?_, fun i i' hne x y => ?_, fun i => ?_, fun i i' hne => ?_⟩
  · exact E01_mul (h.entries i _ _) (hent i _ _)
  · show M i _ _ * U i _ _ = 0 ∨ M i' _ _ * U i' _ _ = 0
    rcases h.disjoint i i' hne (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1 with h0 | h0
    · exact Or.inl (mul_eq_zero_of_left h0 _)
    · exact Or.inr (mul_eq_zero_of_left h0 _)
  · rw [transpose_reindex, reindex_mul', ← kroneckerMap_transpose, ← mul_kronecker_mul, h.orth i,
      hsym i, hsq i, smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul]
    ext x y
    show ((s i : ℕ) : ℤ) * ((l i : ℕ) : ℤ) * (1 : Matrix (Fin n × Fin v) (Fin n × Fin v) ℤ)
      (finProdFinEquiv.symm x) (finProdFinEquiv.symm y) =
        ((s i * l i : ℕ) : ℤ) * (1 : Matrix (Fin (n * v)) (Fin (n * v)) ℤ) x y
    rw [Matrix.one_apply, Matrix.one_apply]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    push_cast
    rfl
  · rw [transpose_reindex, transpose_reindex, reindex_mul', reindex_mul', ← kroneckerMap_transpose,
      ← kroneckerMap_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul, hsym i, hsym i',
      hcomm i' i]
    have h0 : (M i * (M i')ᵀ) ⊗ₖ (U i * U i') + (M i' * (M i)ᵀ) ⊗ₖ (U i * U i') = 0 := by
      rw [← add_kronecker, h.anti i i' hne, zero_kronecker]
    ext x y
    exact congrFun (congrFun h0 (finProdFinEquiv.symm x)) (finProdFinEquiv.symm y)

/-- For every pair `x, y` there are two commuting symmetric matrices of the same odd order with entries 0, 1, -1
and the squares `x² I`, `y² I`. -/
lemma exists_pair (x y : ℕ) : ∃ (v : ℕ) (U U' : Matrix (Fin v) (Fin v) ℤ), Odd v ∧
    (∀ a b, U a b = 0 ∨ U a b = 1 ∨ U a b = -1) ∧ (∀ a b, U' a b = 0 ∨ U' a b = 1 ∨ U' a b = -1) ∧
    Uᵀ = U ∧ U'ᵀ = U' ∧ U * U' = U' * U ∧ U * U = ((x : ℤ) ^ 2) • 1 ∧ U' * U' = ((y : ℤ) ^ 2) • 1 := by
  obtain ⟨a, S, ha, hS1, hS2, hS3⟩ := hasW x
  obtain ⟨b, T, hb, hT1, hT2, hT3⟩ := hasW y
  let e : Fin (a * b) ≃ Fin a × Fin b := finProdFinEquiv.symm
  have hone : ∀ c : ℤ, (c • (1 : Matrix (Fin a × Fin b) (Fin a × Fin b) ℤ)).submatrix e e = c • 1 := by
    intro c
    ext i j
    show c * (1 : Matrix (Fin a × Fin b) (Fin a × Fin b) ℤ) (e i) (e j) = c * (1 : Matrix _ _ ℤ) i j
    rw [Matrix.one_apply, Matrix.one_apply]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  have h01 : ∀ (m : ℕ) (i j : Fin m), (1 : Matrix (Fin m) (Fin m) ℤ) i j = 0 ∨
      (1 : Matrix (Fin m) (Fin m) ℤ) i j = 1 ∨ (1 : Matrix (Fin m) (Fin m) ℤ) i j = -1 := by
    intro m i j
    rw [Matrix.one_apply]
    split_ifs <;> simp
  refine ⟨a * b, (S ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℤ)).submatrix e e,
    ((1 : Matrix (Fin a) (Fin a) ℤ) ⊗ₖ T).submatrix e e, ha.mul hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; exact E01_mul (hS1 _ _) (h01 b _ _)
  · intro i j; exact E01_mul (h01 a _ _) (hT1 _ _)
  · rw [transpose_submatrix, ← kroneckerMap_transpose, hS2, transpose_one]
  · rw [transpose_submatrix, ← kroneckerMap_transpose, hT2, transpose_one]
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
  · rw [submatrix_mul_equiv, ← mul_kronecker_mul, hS3, Matrix.one_mul, smul_kronecker,
      one_kronecker_one, hone]
  · rw [submatrix_mul_equiv, ← mul_kronecker_mul, hT3, Matrix.one_mul, kronecker_smul,
      one_kronecker_one, hone]

/-- For all `x, y` there are an odd `k` and an `OD(8k;1_5,2,x²+8y²)`. -/
theorem exists_five (x y : ℕ) : ∃ k, Odd k ∧ ∃ M, IsOD (8 * k) (8 * 0 + 7)
    (fun i => if (i : ℕ) < 8 * 0 + 5 then 1 else if (i : ℕ) = 8 * 0 + 5 then 2 else x ^ 2 + 8 * y ^ 2)
    M := by
  obtain ⟨v, U, U', hv, h1, h2, h3, h4, h5, h6, h7⟩ := exists_pair x y
  have h01 : ∀ i j : Fin v, (1 : Matrix (Fin v) (Fin v) ℤ) i j = 0 ∨
      (1 : Matrix (Fin v) (Fin v) ℤ) i j = 1 ∨ (1 : Matrix (Fin v) (Fin v) ℤ) i j = -1 := by
    intro i j
    rw [Matrix.one_apply]
    split_ifs <;> simp
  -- `U_i = 1` for the first six variables
  let V : Fin 8 → Matrix (Fin v) (Fin v) ℤ := fun i =>
    if i = 6 then U else if i = 7 then U' else 1
  let l : Fin 8 → ℕ := ![1, 1, 1, 1, 1, 1, x ^ 2, y ^ 2]
  have hV : ∀ i, V i = 1 ∨ V i = U ∨ V i = U' := by
    intro i
    simp only [V]
    split_ifs <;> simp
  have hk := IsOD.kron base24 V l
    (fun i a b => by rcases hV i with e | e | e <;> rw [e]; exacts [h01 a b, h1 a b, h2 a b])
    (fun i => by rcases hV i with e | e | e <;> rw [e]; exacts [transpose_one, h3, h4])
    (fun i j => by
      rcases hV i with e | e | e <;> rcases hV j with e' | e' | e' <;> rw [e, e'] <;>
        simp only [Matrix.mul_one, Matrix.one_mul, h5])
    (fun i => by
      fin_cases i
      case «6» =>
        show U * U = _
        rw [h6]; simp [l]
      case «7» =>
        show U' * U' = _
        rw [h7]; simp [l]
      all_goals
        show (1 : Matrix (Fin v) (Fin v) ℤ) * 1 = _
        simp [l])
  obtain ⟨m, hm⟩ := hv
  refine ⟨3 * v, ⟨3 * m + 1, by rw [hm]; ring⟩, ?_⟩
  have hmerge := IsOD.merge hk (![0, 1, 2, 3, 4, 5, 6, 6] : Fin 8 → Fin (8 * 0 + 7))
    (fun i => if (i : ℕ) < 8 * 0 + 5 then 1 else if (i : ℕ) = 8 * 0 + 5 then 2 else x ^ 2 + 8 * y ^ 2)
    (fun a => by
      rw [Finset.sum_filter]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      fin_cases a <;> simp [l, w24, Fin.ext_iff])
  rw [show 8 * (3 * v) = 24 * v by ring]
  exact ⟨_, hmerge⟩

/-- **The types `(1_{8q+5}, 2, t)` in the orders `8 * 16^q * k`, `k` odd.** Such a design exists for some odd `k` if
and only if `t = x² + 8y²` for some integers `x, y`. -/
theorem five_two_t_iff (q t : ℕ) :
    (∃ k, Odd k ∧ ∃ M, IsOD (8 * 16 ^ q * k) (8 * q + 7)
      (fun i => if (i : ℕ) < 8 * q + 5 then 1 else if (i : ℕ) = 8 * q + 5 then 2 else t) M) ↔
    ∃ x y : ℤ, (t : ℤ) = x ^ 2 + 8 * y ^ 2 := by
  constructor
  · rintro ⟨k, hk, M, h⟩
    exact od_five_two_t_form q k _ t rfl hk M h
  · rintro ⟨x, y, hxy⟩
    have ht : t = x.natAbs ^ 2 + 8 * y.natAbs ^ 2 := by
      zify
      rw [sq_abs, sq_abs]
      exact hxy
    obtain ⟨k, hk, h⟩ := exists_five x.natAbs y.natAbs
    rw [← ht] at h
    refine ⟨k, hk, ?_⟩
    have h2 := od_five_shift (8 * k) t h q
    rwa [show 16 ^ q * (8 * k) = 8 * 16 ^ q * k by ring] at h2

end OD4.FiveQ
