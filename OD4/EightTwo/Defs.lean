import OD3.Statement

/-!
# The type `(1_{8q+8}, s, t)` and the property that is proved
-/

open Matrix OD3.Statement

namespace OD4.EightTwo

/-- the type `(1_{8q+8}, s, t)` -/
def ty (q s t : ℕ) : Fin (8 * q + 10) → ℕ :=
  fun i => if (i : ℕ) < 8 * q + 8 then 1 else if (i : ℕ) = 8 * q + 8 then s else t

/-- for some odd `k` there is an orthogonal design `OD(2 * 16^(q+1) * k; 1_{8q+8}, s, t)` -/
def HasEight (q s t : ℕ) : Prop :=
  ∃ k, Odd k ∧ ∃ M : Fin (8 * q + 10) → Matrix (Fin (2 * 16 ^ (q + 1) * k)) (Fin (2 * 16 ^ (q + 1) * k)) ℤ,
    IsOD (2 * 16 ^ (q + 1) * k) (8 * q + 10) (ty q s t) M

end OD4.EightTwo
