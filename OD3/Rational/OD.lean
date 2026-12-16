import OD3.Rational.Kron
import OD3.Statement

/-!
# The lemma on the classical designs `OD(8;1_8)` and `OD(16;1_9)`

`supp_disjoint_of_anti` is the support argument: two skew anticommuting matrices
with entries in `{0, ±1}`, the first with the square `-1`, have disjoint supports.
`isOD_of_cliff` is the converse direction of the normalization lemma for weights `1`.
-/

open Matrix
open scoped Kronecker
open OD3.Statement (IsOD Entries01 SuppDisjoint)

set_option linter.unusedSectionVars false

namespace OD3

/-- the support argument of the lemma on the classical designs `OD(8;1_8)` and `OD(16;1_9)` -/
lemma supp_disjoint_of_anti {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℤ) (hX : Entries01 X)
    (hXs : Xᵀ = -X) (hYs : Yᵀ = -Y) (hX2 : X * X = -1) (hXY : X * Y = -(Y * X)) :
    SuppDisjoint X Y := by
  intro a k
  have hrow : ∑ j, X a j * X a j = 1 := by
    have h : X * Xᵀ = 1 := by rw [hXs, Matrix.mul_neg, hX2, neg_neg]
    have := congrFun (congrFun h a) a
    simpa [Matrix.mul_apply] using this
  have hdiag : ∑ j, X a j * Y a j = 0 := by
    have hZ : (X * Yᵀ)ᵀ = -(X * Yᵀ) := by
      rw [transpose_mul, transpose_transpose, hXs, hYs, Matrix.mul_neg, Matrix.mul_neg, neg_neg,
        hXY]
    have h := congrFun (congrFun hZ a) a
    rw [transpose_apply, Matrix.neg_apply] at h
    have h2 : (X * Yᵀ) a a = 0 := by omega
    simpa [Matrix.mul_apply] using h2
  by_cases hk : X a k = 0
  · exact Or.inl hk
  · right
    have hk1 : X a k * X a k = 1 := by rcases hX a k with h | h | h <;> simp_all
    have hother : ∀ j, j ≠ k → X a j = 0 := by
      intro j hj
      have hsplit := Finset.add_sum_erase Finset.univ (fun j => X a j * X a j) (Finset.mem_univ k)
      rw [hrow, hk1] at hsplit
      have hz : ∑ j ∈ Finset.univ.erase k, X a j * X a j = 0 := by linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (X a j))).1 hz j
        (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
      exact mul_self_eq_zero.1 this
    have hs : ∑ j, X a j * Y a j = X a k * Y a k :=
      Finset.sum_eq_single k (fun j _ hj => by rw [hother j hj, zero_mul])
        (fun h => absurd (Finset.mem_univ k) h)
    rw [hs] at hdiag
    exact (mul_eq_zero.1 hdiag).resolve_left hk

/-- The normalization lemma (converse direction) for the weights `1`: `I, N 0, …, N (v-1)` are the
coefficient matrices of an `OD(n;1_{v+1})`. -/
theorem isOD_of_cliff {n v : ℕ} (N : Fin v → Matrix (Fin n) (Fin n) ℤ)
    (hent : ∀ i, Entries01 (N i)) (hskew : ∀ i, (N i)ᵀ = -N i) (hsq : ∀ i, N i * N i = -1)
    (hanti : ∀ i j, i ≠ j → N i * N j = -(N j * N i)) :
    IsOD n (v + 1) (fun _ => 1) (Fin.cons 1 N : Fin (v + 1) → Matrix (Fin n) (Fin n) ℤ) := by
  have hdiag0 : ∀ j a, N j a a = 0 := by
    intro j a
    have := congrFun (congrFun (hskew j) a) a
    rw [transpose_apply, Matrix.neg_apply] at this
    omega
  refine ⟨fun i => ?_, fun i i' hii => ?_, fun i => ?_, fun i i' hii => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · intro a b
      simp only [Fin.cons_zero, Matrix.one_apply]
      split_ifs <;> simp
    · simpa using hent j
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨j', rfl⟩
    · exact absurd rfl hii
    · intro a b
      simp only [Fin.cons_zero, Fin.cons_succ, Matrix.one_apply]
      by_cases hab : a = b
      · right; subst hab; exact hdiag0 j' a
      · left; simp [hab]
    · intro a b
      simp only [Fin.cons_zero, Fin.cons_succ, Matrix.one_apply]
      by_cases hab : a = b
      · left; subst hab; exact hdiag0 j a
      · right; simp [hab]
    · simp only [Fin.cons_succ]
      exact supp_disjoint_of_anti _ _ (hent j) (hskew j) (hskew j') (hsq j)
        (hanti j j' fun h => hii (by rw [h]))
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.cons_succ]
      rw [hskew j, Matrix.mul_neg, hsq j, neg_neg]
      simp
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨j', rfl⟩
    · exact absurd rfl hii
    · simp [hskew]
    · simp [hskew]
    · simp only [Fin.cons_succ, hskew, Matrix.mul_neg]
      rw [hanti j j' fun h => hii (by rw [h])]
      simp

section Reindex

variable {R : Type*} [CommRing R] {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι']

lemma reindex_mul' (e : ι ≃ ι') (X Y : Matrix ι ι R) :
    Matrix.reindex e e X * Matrix.reindex e e Y = Matrix.reindex e e (X * Y) := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

lemma reindex_neg' (e : ι ≃ ι') (X : Matrix ι ι R) :
    Matrix.reindex e e (-X) = -Matrix.reindex e e X := by
  ext a b; simp [Matrix.reindex_apply]

lemma reindex_one' (e : ι ≃ ι') : Matrix.reindex e e (1 : Matrix ι ι R) = 1 := by
  ext a b; simp [Matrix.reindex_apply, Matrix.one_apply]

end Reindex

/-- `I₈, ω₁, …, ω₇` (numbered by `e8`) are the coefficient matrices of an `OD(8;1_8)`. -/
theorem od8_int : IsOD 8 (7 + 1) (fun _ => 1)
    (Fin.cons 1 (fun j : Fin 7 => Matrix.reindex e8 e8 (omegaW ℤ ((j : ℕ) + 1))) :
      Fin (7 + 1) → Matrix (Fin 8) (Fin 8) ℤ) := by
  apply isOD_of_cliff
  · intro j a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, omegaW]
    exact E01_W3 _ _ _ _ _
  · intro j
    rw [transpose_reindex, omegaW_skew ℤ _ (by omega) (by omega), reindex_neg']
  · intro j
    rw [reindex_mul', omegaW_sq ℤ _ (by omega) (by omega), reindex_neg', reindex_one']
  · intro j l hjl
    rw [reindex_mul', reindex_mul', omegaW_anti ℤ _ _ (by omega) (by omega) (by omega)
      (by omega) (fun h => hjl (Fin.ext (by omega))), reindex_neg']

/-- `I₁₆` and the eight matrices `ωᵢ ⊗ K`, `I₈ ⊗ L` (numbered by `e16`) are the coefficient
matrices of an `OD(16;1_9)`. -/
theorem od16_int : IsOD 16 (8 + 1) (fun _ => 1)
    (Fin.cons 1 (fun j : Fin 8 => Matrix.reindex e16 e16 (OmegaW ℤ ((j : ℕ) + 1))) :
      Fin (8 + 1) → Matrix (Fin 16) (Fin 16) ℤ) := by
  apply isOD_of_cliff
  · intro j a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, OmegaW]
    exact E01_W4 _ _ _ _ _ _
  · intro j
    rw [transpose_reindex, OmegaW_skew ℤ _ (by omega) (by omega), reindex_neg']
  · intro j
    rw [reindex_mul', OmegaW_sq ℤ _ (by omega) (by omega), reindex_neg', reindex_one']
  · intro j l hjl
    rw [reindex_mul', reindex_mul', OmegaW_anti ℤ _ _ (by omega) (by omega) (by omega)
      (by omega) (fun h => hjl (Fin.ext (by omega))), reindex_neg']

end OD3
