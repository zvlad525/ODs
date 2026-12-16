import Mathlib

/-!
# Submatrices on finsets of coordinates

`sub X P Q` is the submatrix `X_{PQ}` (rows in `P`, columns in `Q`), indexed by the
subtypes of the finsets `P` and `Q`.
-/

open Matrix Finset

namespace ODs

section Sub

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the submatrix `X_{PQ}` -/
def sub (X : Matrix ι ι ℤ) (P Q : Finset ι) : Matrix P Q ℤ := fun j k => X j.1 k.1

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma sub_apply (X : Matrix ι ι ℤ) (P Q : Finset ι) (j : P) (k : Q) :
    sub X P Q j k = X j.1 k.1 := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma sub_transpose (X : Matrix ι ι ℤ) (P Q : Finset ι) : (sub X P Q)ᵀ = sub Xᵀ Q P := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma sub_neg (X : Matrix ι ι ℤ) (P Q : Finset ι) : sub (-X) P Q = -sub X P Q := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma sub_add (X Y : Matrix ι ι ℤ) (P Q : Finset ι) : sub (X + Y) P Q = sub X P Q + sub Y P Q :=
  rfl

omit [Fintype ι] in
lemma sub_smul_one (c : ℤ) (P : Finset ι) :
    sub (c • (1 : Matrix ι ι ℤ)) P P = c • (1 : Matrix P P ℤ) := by
  ext j k
  simp only [sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul, Subtype.ext_iff]

omit [Fintype ι] in
lemma sub_one (P : Finset ι) : sub (1 : Matrix ι ι ℤ) P P = 1 := by
  ext j k
  simp only [sub_apply, one_apply, Subtype.ext_iff]

omit [Fintype ι] in
lemma sub_smul_one_of_disjoint (c : ℤ) {P Q : Finset ι} (h : Disjoint P Q) :
    sub (c • (1 : Matrix ι ι ℤ)) P Q = 0 := by
  ext j k
  have : j.1 ≠ k.1 := by
    intro he; exact Finset.disjoint_left.mp h j.2 (he ▸ k.2)
  rw [sub_apply, Matrix.smul_apply, one_apply_ne this, smul_zero, Matrix.zero_apply]

omit [Fintype ι] [DecidableEq ι] in
lemma sub_transpose_of_skew {X : Matrix ι ι ℤ} (hX : Xᵀ = -X) (P Q : Finset ι) :
    (sub X P Q)ᵀ = -sub X Q P := by
  rw [sub_transpose, hX, sub_neg]

omit [DecidableEq ι] in
/-- a product restricted to `P × Q` when only the middle indices in `R` contribute -/
lemma sub_mul_eq (X Y : Matrix ι ι ℤ) (P R Q : Finset ι)
    (h : ∀ j ∈ P, ∀ k ∈ Q, ∀ m ∉ R, X j m * Y m k = 0) :
    sub (X * Y) P Q = sub X P R * sub Y R Q := by
  ext ⟨j, hj⟩ ⟨k, hk⟩
  simp only [sub_apply, mul_apply]
  have h1 : ∑ m ∈ R, X j m * Y m k = ∑ m, X j m * Y m k :=
    Finset.sum_subset (Finset.subset_univ R) (fun m _ hm => h j hj k hk m hm)
  rw [← h1, ← Finset.sum_coe_sort R]

/-- the same with two disjoint sets of middle indices -/
lemma sub_mul_eq₂ (X Y : Matrix ι ι ℤ) (P R₁ R₂ Q : Finset ι) (hd : Disjoint R₁ R₂)
    (h : ∀ j ∈ P, ∀ k ∈ Q, ∀ m, m ∉ R₁ → m ∉ R₂ → X j m * Y m k = 0) :
    sub (X * Y) P Q = sub X P R₁ * sub Y R₁ Q + sub X P R₂ * sub Y R₂ Q := by
  ext ⟨j, hj⟩ ⟨k, hk⟩
  simp only [sub_apply, mul_apply, Matrix.add_apply]
  have h1 : ∑ m ∈ R₁ ∪ R₂, X j m * Y m k = ∑ m, X j m * Y m k :=
    Finset.sum_subset (Finset.subset_univ _) (fun m _ hm => by
      rw [Finset.mem_union, not_or] at hm; exact h j hj k hk m hm.1 hm.2)
  rw [← h1, Finset.sum_union hd, ← Finset.sum_coe_sort R₁, ← Finset.sum_coe_sort R₂]

end Sub

/-- if `J X = -(X K)` with `J, K` skew, then `X Xᵀ` commutes with `J` -/
lemma comm_of_anti {R : Type*} [CommRing R] {P Q : Type*} [Fintype P] [Fintype Q]
    {J : Matrix P P R} {K : Matrix Q Q R} {X : Matrix P Q R}
    (hJ : Jᵀ = -J) (hK : Kᵀ = -K) (h : J * X = -(X * K)) :
    J * (X * Xᵀ) = (X * Xᵀ) * J := by
  have ht : K * Xᵀ = -(Xᵀ * J) := by
    have := congrArg Matrix.transpose h
    rw [transpose_mul, transpose_neg, transpose_mul, hJ, hK, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg] at this
    exact this.symm
  calc J * (X * Xᵀ) = (J * X) * Xᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = -(X * K) * Xᵀ := by rw [h]
    _ = -(X * (K * Xᵀ)) := by rw [Matrix.neg_mul, Matrix.mul_assoc]
    _ = X * (Xᵀ * J) := by rw [ht, Matrix.mul_neg, neg_neg]
    _ = (X * Xᵀ) * J := (Matrix.mul_assoc _ _ _).symm

end ODs
