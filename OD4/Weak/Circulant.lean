import OD4.Weak.Defs

/-!
# Weak solutions from plain elements of the group ring `Z[Z_n]`

`ofCirculant`: functions `y i j : ZMod n → ℤ` with values `0, 1, -1`; the conditions are sums over
`Z_n`, so that `decide` checks them.
-/

open Matrix Finset

namespace OD4.Weak

variable {n u : ℕ} [NeZero n] {s : Fin u → ℕ}

/-- `(a bᵀ)` for circulants: the entry depends on the difference `g` only. -/
lemma circulant_mul_transpose (a b : ZMod n → ℤ) (x z : ZMod n) :
    (circulant a * (circulant b)ᵀ) x z = ∑ h, a h * b (h - (x - z)) := by
  rw [Matrix.mul_apply]
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun t => ?_
  have e : z - t = x - t - (x - z) := by abel
  simp only [transpose_apply, circulant_apply, Equiv.subLeft_apply, e]

/-- The constructor. -/
def ofCirculant (y : Fin u → Fin 4 → ZMod n → ℤ)
    (ent : ∀ i j g, y i j g = 0 ∨ y i j g = 1 ∨ y i j g = -1)
    (disj : ∀ i l j, i ≠ l → ∀ g, y i j g = 0 ∨ y l j g = 0)
    (sq : ∀ i g, ∑ j, ∑ h, y i j h * y i j (h - g) = if g = 0 then (s i : ℤ) else 0)
    (anti : ∀ i l, i ≠ l → ∀ g,
      ∑ j, ∑ h, y i j h * y l j (h - g) + ∑ j, ∑ h, y l j h * y i j (h - g) = 0) :
    WeakSol (ZMod n) s where
  Y i j := circulant (y i j)
  ρ := Equiv.neg (ZMod n)
  inv x := neg_neg x
  ent i j a b := ent i j _
  comm i j k l := circulant_mul_comm _ _
  commT i j k l := by rw [transpose_circulant, circulant_mul_comm]
  refl i j a b := by
    show y i j (-a - -b) = y i j (b - a)
    rw [neg_sub_neg]
  disj i l j h a b := disj i l j h _
  sq i := by
    ext x z
    simp only [Matrix.sum_apply, circulant_mul_transpose, Matrix.smul_apply, Matrix.one_apply,
      sq, sub_eq_zero, smul_eq_mul, mul_ite, mul_one, mul_zero]
  anti i l h := by
    ext x z
    simp only [Matrix.add_apply, Matrix.sum_apply, circulant_mul_transpose, Matrix.zero_apply]
    exact anti i l h _

end OD4.Weak
