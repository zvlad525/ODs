import OD4.TwoQ.LatBasis

/-!
# Rational matrices with integer entries

`IsInt X`: the rational matrix `X` is the image `toQ X'` of an integer matrix. Two criteria: `isInt_inv_mul` (`B⁻¹ X` is integral
if `X z` is in the lattice `B ℤⁿ` for all integer vectors `z`) and `isInt_transpose_mul` (`Aᵀ B'` is integral if
`(A z) · (B' z')` is an integer for all integer vectors `z`, `z'`). The rules for `toQ` are those of a ring homomorphism.
-/

open Matrix

namespace OD4.TwoQ.Z

variable {n : ℕ}

/-- an integer matrix as a rational matrix -/
def toQ (X : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ := X.map fun z => (z : ℚ)

/-- the rational number is an integer -/
def IsZ (q : ℚ) : Prop := ∃ z : ℤ, (z : ℚ) = q

/-- the rational matrix has integer entries -/
def IsInt (X : Matrix (Fin n) (Fin n) ℚ) : Prop := ∃ X' : Matrix (Fin n) (Fin n) ℤ, toQ X' = X

lemma isInt_of_entries {X : Matrix (Fin n) (Fin n) ℚ} (h : ∀ i j, IsZ (X i j)) : IsInt X := by
  choose f hf using h
  exact ⟨Matrix.of f, by ext i j; exact hf i j⟩

lemma mulVec_cst_single (M : Matrix (Fin n) (Fin n) ℚ) (j : Fin n) :
    M *ᵥ cst (Pi.single j 1) = fun i => M i j := by
  funext i
  simp [Matrix.mulVec, dotProduct, cst, Pi.single_apply]

/-- `B⁻¹ X` is integral if `X` maps integer vectors into the lattice `B ℤⁿ` -/
lemma isInt_inv_mul {B X : Matrix (Fin n) (Fin n) ℚ} (hB : IsUnit B.det)
    (h : ∀ z : Fin n → ℤ, ∃ w : Fin n → ℤ, B *ᵥ cst w = X *ᵥ cst z) : IsInt (B⁻¹ * X) := by
  apply isInt_of_entries
  intro i j
  obtain ⟨w, hw⟩ := h (Pi.single j 1)
  refine ⟨w i, ?_⟩
  have h1 : (B⁻¹ * X) *ᵥ cst (Pi.single j 1) = cst w := by
    rw [← mulVec_mulVec, ← hw, mulVec_mulVec, nonsing_inv_mul B hB, one_mulVec]
  have h2 := congrFun h1 i
  rw [mulVec_cst_single] at h2
  exact h2.symm

/-- `Aᵀ B'` is integral if `(A z) · (B' z')` is an integer for all integer vectors -/
lemma isInt_transpose_mul {A B' : Matrix (Fin n) (Fin n) ℚ}
    (h : ∀ z z' : Fin n → ℤ, IsZ ((A *ᵥ cst z) ⬝ᵥ (B' *ᵥ cst z'))) : IsInt (Aᵀ * B') := by
  apply isInt_of_entries
  intro i j
  have h1 := h (Pi.single i 1) (Pi.single j 1)
  rw [mulVec_cst_single, mulVec_cst_single] at h1
  have e : (Aᵀ * B') i j = (fun k => A k i) ⬝ᵥ (fun k => B' k j) := by
    simp [Matrix.mul_apply, dotProduct]
  rw [e]
  exact h1

lemma toQ_inj {X Y : Matrix (Fin n) (Fin n) ℤ} (h : toQ X = toQ Y) : X = Y := by
  ext i j
  have h1 := congrFun (congrFun h i) j
  exact Int.cast_injective (α := ℚ) h1

lemma toQ_mul (X Y : Matrix (Fin n) (Fin n) ℤ) : toQ (X * Y) = toQ X * toQ Y :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

lemma toQ_transpose (X : Matrix (Fin n) (Fin n) ℤ) : toQ Xᵀ = (toQ X)ᵀ := rfl

lemma toQ_neg (X : Matrix (Fin n) (Fin n) ℤ) : toQ (-X) = -toQ X := by
  ext i j
  simp [toQ]

lemma toQ_smul (z : ℤ) (X : Matrix (Fin n) (Fin n) ℤ) : toQ (z • X) = (z : ℚ) • toQ X := by
  ext i j
  show (((z • X) i j : ℤ) : ℚ) = (z : ℚ) • ((X i j : ℤ) : ℚ)
  rw [Matrix.smul_apply, smul_eq_mul, smul_eq_mul, Int.cast_mul]

lemma toQ_one : toQ (1 : Matrix (Fin n) (Fin n) ℤ) = 1 := by
  ext i j
  simp [toQ, Matrix.one_apply]

lemma toQ_mulVec (X : Matrix (Fin n) (Fin n) ℤ) (z : Fin n → ℤ) : toQ X *ᵥ cst z = cst (X *ᵥ z) := by
  funext i
  simp [toQ, cst, Matrix.mulVec, dotProduct]

lemma IsInt.transpose {X : Matrix (Fin n) (Fin n) ℚ} (h : IsInt X) : IsInt Xᵀ := by
  obtain ⟨X', rfl⟩ := h
  exact ⟨X'ᵀ, rfl⟩

lemma IsZ.add {a b : ℚ} (ha : IsZ a) (hb : IsZ b) : IsZ (a + b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x + y, by push_cast; rfl⟩

lemma IsZ.zmul {a : ℚ} (ha : IsZ a) (c : ℤ) : IsZ (c • a) := by
  obtain ⟨x, rfl⟩ := ha
  exact ⟨c * x, by push_cast; rw [zsmul_eq_mul]⟩

lemma cst_add (z w : Fin n → ℤ) : cst (z + w) = cst z + cst w := by
  funext i
  simp [cst]

lemma cst_zsmul (c : ℤ) (z : Fin n → ℤ) : cst (c • z) = c • cst z := by
  funext i
  simp [cst]

end OD4.TwoQ.Z
