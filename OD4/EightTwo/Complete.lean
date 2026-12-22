import OD4.EightTwo.ConvStatement
import OD4.FiveQ.Large

/-!
# Complete answer: the row for `(1_{8q+8}, s, t)`

| type | orders, `k` odd | an orthogonal design exists for some odd `k` if and only if |
| --- | --- | --- |
| `(1_{8q+8}, s, t)`, `s, t > 0` | `2 * 16^(q+1) * k` | `s t` is a square and `s = x² + y²`, or `s t` is twice a square and `s = x² + 2y²` |

"For some odd `k`" can be replaced by "for all large `k`" (`eights_two_large`).
-/

open Matrix OD3.Statement

namespace OD4.EightTwo.Complete

open OD4.EightTwo

/-- `(1_{8q+8}, s, t)` in the orders `2 * 16^(q+1) * k`. -/
theorem eights_two (q s t : ℕ) (hs : 0 < s) (ht : 0 < t) :
    (∃ k, Odd k ∧ ∃ M : Fin (8 * q + 10) → Matrix (Fin (2 * 16 ^ (q + 1) * k)) (Fin (2 * 16 ^ (q + 1) * k)) ℤ,
      IsOD (2 * 16 ^ (q + 1) * k) (8 * q + 10)
        (fun i => if (i : ℕ) < 8 * q + 8 then 1 else if (i : ℕ) = 8 * q + 8 then s else t) M) ↔
    ((∃ z : ℕ, s * t = z ^ 2) ∧ ∃ x y : ℕ, s = x ^ 2 + y ^ 2) ∨
      ((∃ z : ℕ, s * t = 2 * z ^ 2) ∧ ∃ x y : ℕ, s = x ^ 2 + 2 * y ^ 2) :=
  eight_two_iff q s t hs ht

/-- The same for all large `k`. -/
theorem eights_two_large (q s t : ℕ) (hs : 0 < s) (ht : 0 < t) :
    (∃ N, ∀ k, N ≤ k →
      ∃ M : Fin (8 * q + 10) → Matrix (Fin (2 * 16 ^ (q + 1) * k)) (Fin (2 * 16 ^ (q + 1) * k)) ℤ,
        IsOD (2 * 16 ^ (q + 1) * k) (8 * q + 10)
          (fun i => if (i : ℕ) < 8 * q + 8 then 1 else if (i : ℕ) = 8 * q + 8 then s else t) M) ↔
    ((∃ z : ℕ, s * t = z ^ 2) ∧ ∃ x y : ℕ, s = x ^ 2 + y ^ 2) ∨
      ((∃ z : ℕ, s * t = 2 * z ^ 2) ∧ ∃ x y : ℕ, s = x ^ 2 + 2 * y ^ 2) := by
  have e : 2 * 16 ^ (q + 1) = 2 ^ (4 * q + 5) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, show 4 * q + 5 = 4 * (q + 1) + 1 by ring, pow_succ, mul_comm]
  have h := eights_two q s t hs ht
  rw [e] at h ⊢
  exact (OD4.FiveQ.odd_iff_large _ _).symm.trans h

end OD4.EightTwo.Complete
