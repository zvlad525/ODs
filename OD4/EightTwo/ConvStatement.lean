import OD4.EightTwo.Converse

/-!
# The converse for eight ones and two weights, and the complete answer
-/

open Matrix OD3.Statement

namespace OD4.EightTwo

/-- the condition on the two weights -/
def Cond (s t : ℕ) : Prop :=
  ((∃ z : ℕ, s * t = z ^ 2) ∧ ∃ x y : ℕ, s = x ^ 2 + y ^ 2) ∨
    ((∃ z : ℕ, s * t = 2 * z ^ 2) ∧ ∃ x y : ℕ, s = x ^ 2 + 2 * y ^ 2)

/-- If an `OD(2 * 16^(q+1) * k; 1_{8q+8}, s, t)` with `k` odd and `s, t > 0` exists, then `s t` is a square and `s` is a
sum of two squares, or `s t` is twice a square and `s = x² + 2y²`. -/
theorem cond_of_hasEight (q s t : ℕ) (hs : 0 < s) (ht : 0 < t) (h : HasEight q s t) : Cond s t := by
  exact cond_of_hasEight' q s t hs ht h

/-- the existence half, from `Final.lean` -/
lemma exists_of_weights' (q s t : ℕ) (hs : 0 < s) (ht : 0 < t) (h : Cond s t) : HasEight q s t :=
  exists_weights q s t hs ht h

/-- The complete answer for `(1_{8q+8}, s, t)` in the orders `2 * 16^(q+1) * k`, `k` odd. -/
theorem eight_two_iff (q s t : ℕ) (hs : 0 < s) (ht : 0 < t) :
    (∃ k, Odd k ∧ ∃ M : Fin (8 * q + 10) → Matrix (Fin (2 * 16 ^ (q + 1) * k)) (Fin (2 * 16 ^ (q + 1) * k)) ℤ,
      IsOD (2 * 16 ^ (q + 1) * k) (8 * q + 10)
        (fun i => if (i : ℕ) < 8 * q + 8 then 1 else if (i : ℕ) = 8 * q + 8 then s else t) M) ↔
    ((∃ z : ℕ, s * t = z ^ 2) ∧ ∃ x y : ℕ, s = x ^ 2 + y ^ 2) ∨
      ((∃ z : ℕ, s * t = 2 * z ^ 2) ∧ ∃ x y : ℕ, s = x ^ 2 + 2 * y ^ 2) := by
  exact ⟨fun h => cond_of_hasEight q s t hs ht h, fun h => exists_of_weights' q s t hs ht h⟩

end OD4.EightTwo
