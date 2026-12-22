import Mathlib

/-!
# Shift matrices on `Z_5` and the matrix of an involution
-/

open Matrix Finset

namespace OD4.Pairs

abbrev G := ZMod 5

/-- the matrix of the shift by `h` -/
def Sh (h : G) : Matrix G G ℤ := Matrix.of fun p q => if q = p + h then 1 else 0

lemma Sh_mul (h h' : G) : Sh h * Sh h' = Sh (h + h') := by
  ext p q
  rw [Matrix.mul_apply, sum_eq_single (p + h)]
  · simp [Sh, add_assoc]
  · intro r _ hr
    simp [Sh, hr]
  · simp

lemma Sh_zero : Sh 0 = 1 := by
  ext p q
  simp [Sh, Matrix.one_apply, eq_comm]

lemma Sh_transpose (h : G) : (Sh h)ᵀ = Sh (-h) := by
  ext p q
  have e : p = q + h ↔ q = p + -h := by
    constructor
    · intro e; rw [e, add_neg_cancel_right]
    · intro e; rw [e, neg_add_cancel_right]
  simp only [Sh, transpose_apply, of_apply, e]

section Inv

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (ρ : Equiv.Perm κ)

/-- the matrix of the permutation `ρ` -/
def Rm : Matrix κ κ ℤ := Matrix.of fun x y => if y = ρ x then 1 else 0

variable (hρ : ∀ x, ρ (ρ x) = x)
include hρ

lemma inv_iff (x y : κ) : x = ρ y ↔ y = ρ x := by
  constructor
  · intro h; rw [h, hρ]
  · intro h; rw [h, hρ]

lemma Rm_transpose : (Rm ρ)ᵀ = Rm ρ := by
  ext x y
  simp only [Rm, transpose_apply, of_apply, inv_iff ρ hρ x y]

lemma mul_Rm (M : Matrix κ κ ℤ) (x y : κ) : (M * Rm ρ) x y = M x (ρ y) := by
  have e : ∀ z, (y = ρ z) = (z = ρ y) := fun z => propext (inv_iff ρ hρ y z)
  simp [Matrix.mul_apply, Rm, e]

omit hρ in
lemma Rm_mul (M : Matrix κ κ ℤ) (x y : κ) : (Rm ρ * M) x y = M (ρ x) y := by
  simp [Matrix.mul_apply, Rm]

lemma Rm_sq : Rm ρ * Rm ρ = 1 := by
  ext x y
  rw [mul_Rm ρ hρ]
  have e : (ρ y = ρ x) = (x = y) := propext ⟨fun h => (ρ.injective h).symm, fun h => by rw [h]⟩
  simp [Rm, Matrix.one_apply, e]

/-- `R M = Mᵀ R` if the entries of `M` are reversed by `ρ`. -/
lemma Rm_refl (M : Matrix κ κ ℤ) (h : ∀ x y, M (ρ x) (ρ y) = M y x) :
    Rm ρ * M = Mᵀ * Rm ρ := by
  ext x y
  rw [Rm_mul, mul_Rm ρ hρ, transpose_apply]
  have := h x (ρ y)
  rwa [hρ] at this

end Inv

end OD4.Pairs
