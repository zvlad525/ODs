import Mathlib

/-!
# The criterion for two weights

`Excl p s`: exactly two of the ten weights `s 0, …, s 9` are divisible by `p`, both are not divisible by `p ^ 2`, and minus
the product of their quotients by `p` is not a square modulo `p`. This is a finite condition (`Decidable`).
-/

namespace OD4.TwoP

/-- Exactly two of the ten weights are divisible by `p`, both exactly once, and minus the product of their quotients by `p` is
not a square modulo `p`. -/
def Excl (p : ℕ) (s : Fin 10 → ℕ) : Prop :=
  ∃ i j : Fin 10, i ≠ j ∧ (∀ l, p ∣ s l ↔ l = i ∨ l = j) ∧ ¬ p ^ 2 ∣ s i ∧ ¬ p ^ 2 ∣ s j ∧
    ∀ x : ℕ, x < p → ¬ p ∣ x ^ 2 + (s i / p) * (s j / p)

instance (p : ℕ) (s : Fin 10 → ℕ) : Decidable (Excl p s) := by
  unfold Excl
  infer_instance

end OD4.TwoP
