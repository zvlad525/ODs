import Mathlib

/-!
# Rational matrices `P` with `P Pᵀ = diag(1, …, 1, d)`

`rows_exist`: the rows `e_1, …, e_m` and `w` rows on `c` further columns.
-/

open Matrix

namespace OD4.Eades

/-- Let `R` be a rational `w × c` matrix with `R Rᵀ = diag d` and let `m + c ≤ n`. Then there is a
rational matrix `P` with `u = m + w` rows and `n` columns such that `P Pᵀ` is the diagonal matrix
with the entries `1` (`m` times) and `d 0, …, d (w-1)`. -/
theorem rows_exist (m w n u : ℕ) (hu : m + w = u) {c : ℕ} (hn : m + c ≤ n)
    (R : Matrix (Fin w) (Fin c) ℚ) (d : Fin w → ℚ) (hR : R * Rᵀ = Matrix.diagonal d) (s : Fin u → ℕ)
    (h1 : ∀ i : Fin u, (i : ℕ) < m → s i = 1)
    (h2 : ∀ (i : Fin u) (j : Fin w), (i : ℕ) = m + j → (s i : ℚ) = d j) :
    ∃ P : Matrix (Fin u) (Fin n) ℚ, P * Pᵀ = Matrix.diagonal (fun i => ((s i : ℕ) : ℚ)) := by
  let g : Fin m ⊕ Fin w ≃ Fin u := finSumFinEquiv.trans (finCongr hu)
  let f : Fin m ⊕ Fin c → Fin n := fun x => Fin.castLE hn (finSumFinEquiv x)
  have hf : Function.Injective f :=
    (Fin.castLE_injective hn).comp finSumFinEquiv.injective
  let E : Matrix (Fin m ⊕ Fin c) (Fin n) ℚ := (1 : Matrix (Fin n) (Fin n) ℚ).submatrix f id
  have hE : E * Eᵀ = 1 := by
    show (1 : Matrix (Fin n) (Fin n) ℚ).submatrix f id *
      ((1 : Matrix (Fin n) (Fin n) ℚ).submatrix f id)ᵀ = 1
    rw [transpose_submatrix, transpose_one, ← Matrix.submatrix_mul _ _ f id f Function.bijective_id,
      Matrix.one_mul, Matrix.submatrix_one f hf]
  let P0 : Matrix (Fin m ⊕ Fin w) (Fin m ⊕ Fin c) ℚ := fromBlocks 1 0 0 R
  have hP0 : P0 * P0ᵀ = Matrix.diagonal (Sum.elim (fun _ => 1) d) := by
    show fromBlocks 1 0 0 R * (fromBlocks 1 0 0 R)ᵀ = _
    rw [fromBlocks_transpose, fromBlocks_multiply]
    simp only [transpose_one, transpose_zero, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, hR]
    rw [← Matrix.fromBlocks_diagonal]
    congr 1
  refine ⟨(P0 * E).submatrix g.symm id, ?_⟩
  rw [transpose_submatrix, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, transpose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc E, hE, Matrix.one_mul, hP0,
    Matrix.submatrix_diagonal _ _ g.symm.injective]
  congr 1
  funext i
  obtain ⟨x, rfl⟩ := g.surjective i
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  rcases x with x | x
  · rw [h1 _ (by simp [g])]; simp
  · rw [h2 _ x (by simp [g])]; rfl

/-- the row `(1, 1, 1, 0)` of squared length `3` -/
lemma row_three : (!![1, 1, 1, 0] : Matrix (Fin 1) (Fin 4) ℚ) *
    (!![1, 1, 1, 0] : Matrix (Fin 1) (Fin 4) ℚ)ᵀ =
    Matrix.diagonal (fun _ => 3) := by
  ext i j
  fin_cases i; fin_cases j
  norm_num [Matrix.mul_apply, Fin.sum_univ_succ]

/-- the row `(2, 1, 1, 1)` of squared length `7` -/
lemma row_seven : (!![2, 1, 1, 1] : Matrix (Fin 1) (Fin 4) ℚ) *
    (!![2, 1, 1, 1] : Matrix (Fin 1) (Fin 4) ℚ)ᵀ =
    Matrix.diagonal (fun _ => 7) := by
  ext i j
  fin_cases i; fin_cases j
  norm_num [Matrix.mul_apply, Fin.sum_univ_succ]

/-- the rows `(1, 1, 0)` and `(1, -1, 1)` of squared lengths `2` and `3` -/
lemma row_two_three : (!![1, 1, 0; 1, -1, 1] : Matrix (Fin 2) (Fin 3) ℚ) *
    (!![1, 1, 0; 1, -1, 1] : Matrix (Fin 2) (Fin 3) ℚ)ᵀ = Matrix.diagonal ![2, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]

/-- a row of four integers with the squared length `s` (four squares theorem) -/
lemma row_four_squares (s : ℕ) :
    ∃ R : Matrix (Fin 1) (Fin 4) ℚ, R * Rᵀ = Matrix.diagonal (fun _ => (s : ℚ)) := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares s
  refine ⟨!![(a : ℚ), b, c, d], ?_⟩
  ext i j
  fin_cases i; fin_cases j
  have h' : (s : ℚ) = (a : ℚ) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by exact_mod_cast h.symm
  simp [Matrix.mul_apply, Fin.sum_univ_succ, h']
  ring

end OD4.Eades
