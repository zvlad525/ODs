import Mathlib

/-!
# Linear algebra over a field

Used in the proof of the proposition on the types `(1_{8q+7}, t)` to `(1_{8q+9}, t)`, part (c).

* `card_le_of_zero_block`: if `det T ≠ 0` and `T` vanishes on `C × C`, then `|C| ≤ m - |C|`.
* `det_zero_block`: if `T` is symmetric, vanishes on `C × C`, and `C` and its complement both
  have `k` elements, then `det T = (-1)^k x²` for some `x`.
-/

open Matrix

namespace OD3

variable {K : Type*} [Field K]

/-- The rows of `T` with indices in `C` are independent and vanish on `C`, so `|C| ≤ m - |C|`. -/
lemma card_le_of_zero_block {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι K)
    (hdet : T.det ≠ 0) (C : Finset ι) (hzero : ∀ i ∈ C, ∀ l ∈ C, T i l = 0) :
    C.card ≤ Fintype.card ι - C.card := by
  classical
  let u : C → ({l // l ∉ C} → K) := fun i l => T i l
  have hli : LinearIndependent K u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let v : ι → K := fun i => if h : i ∈ C then c ⟨i, h⟩ else 0
    have hsum : ∀ l, ∑ i, v i * T i l = ∑ x : C, c x * T x l := by
      intro l
      rw [← Finset.sum_subset (Finset.subset_univ C) (fun i _ hi => by simp [v, hi])]
      rw [← Finset.sum_coe_sort C]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [v, x.2]
    have h0 : v ᵥ* T = 0 := by
      ext l
      change ∑ i, v i * T i l = 0
      rw [hsum]
      by_cases hl : l ∈ C
      · exact Finset.sum_eq_zero fun x _ => by rw [hzero x x.2 l hl, mul_zero]
      · have := congrFun hc ⟨l, hl⟩
        simpa [u, Finset.sum_apply] using this
    have hv := Matrix.eq_zero_of_vecMul_eq_zero hdet h0
    intro x
    have := congrFun hv x
    simpa [v, x.2] using this
  have := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_subtype_compl,
    Fintype.card_coe] at this
  exact this

/-- `det [[0, B], [C, D]] = (-1)^k det B det C` for `k × k` blocks. -/
lemma det_fromBlocks_zero11 {k : ℕ} (B C D : Matrix (Fin k) (Fin k) K) :
    (Matrix.fromBlocks 0 B C D).det = (-1) ^ k * B.det * C.det := by
  let I : Matrix (Fin k) (Fin k) K := 1
  let O : Matrix (Fin k) (Fin k) K := 0
  have h1 : Matrix.fromBlocks O B C D = Matrix.fromBlocks B O D C * Matrix.fromBlocks O I I O := by
    rw [Matrix.fromBlocks_multiply]; simp [I, O]
  have hP : Matrix.fromBlocks O I I O =
      Matrix.fromBlocks I I O I * Matrix.fromBlocks I O (-I) I * Matrix.fromBlocks I I O I *
        Matrix.fromBlocks (-I) O O I := by
    simp only [Matrix.fromBlocks_multiply]
    simp [I, O]
  have hdP : (Matrix.fromBlocks O I I O).det = (-1) ^ k := by
    rw [hP, det_mul, det_mul, det_mul]
    simp [I, O, det_neg]
  have h1' : Matrix.fromBlocks 0 B C D = Matrix.fromBlocks B O D C * Matrix.fromBlocks O I I O := h1
  rw [h1', det_mul, det_fromBlocks_zero₁₂, hdP]
  ring

/-- A symmetric matrix that vanishes on `C × C`, where `C` and its complement both have `k`
elements, has the determinant `(-1)^k x²`. -/
lemma det_zero_block {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι K)
    (hsym : Tᵀ = T) (C : Finset ι) (hzero : ∀ i ∈ C, ∀ l ∈ C, T i l = 0) (k : ℕ)
    (hC : C.card = k) (hC' : Fintype.card ι - C.card = k) :
    ∃ x : K, T.det = (-1) ^ k * x ^ 2 := by
  classical
  have e1 : {i // i ∈ C} ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hC])
  have e2 : {i // i ∉ C} ≃ Fin k := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hC'])
  let e : ι ≃ Fin k ⊕ Fin k := (Equiv.sumCompl (fun i => i ∈ C)).symm.trans (Equiv.sumCongr e1 e2)
  let T' := reindex e e T
  have hdet : T.det = T'.det := (det_reindex_self e T).symm
  have hT' : T' = fromBlocks (toBlocks₁₁ T') (toBlocks₁₂ T') (toBlocks₂₁ T') (toBlocks₂₂ T') :=
    (fromBlocks_toBlocks T').symm
  have h11 : toBlocks₁₁ T' = 0 := by
    ext a b
    simp only [toBlocks₁₁, of_apply, T', reindex_apply, submatrix_apply, Matrix.zero_apply]
    apply hzero
    · simp [e]
    · simp [e]
  have h21 : toBlocks₂₁ T' = (toBlocks₁₂ T')ᵀ := by
    ext a b
    simp only [toBlocks₂₁, toBlocks₁₂, of_apply, transpose_apply, T', reindex_apply,
      submatrix_apply]
    have h := congrFun (congrFun hsym (e.symm (Sum.inl b))) (e.symm (Sum.inr a))
    rw [transpose_apply] at h
    exact h
  refine ⟨(toBlocks₁₂ T').det, ?_⟩
  rw [hdet]
  conv_lhs => rw [hT', h11, h21]
  rw [det_fromBlocks_zero11, det_transpose]
  ring

end OD3
