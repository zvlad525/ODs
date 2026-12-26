import Mathlib

/-!
# The criteria for three weights

* `ExclA p s`: exactly three of the ten weights are divisible by `p`; two of them exactly once and the third exactly twice; and
  minus the product of the quotients by `p` of the first two is not a square modulo `p`.
* `ExclB p s`: exactly three of the ten weights are divisible by `p`; one of them exactly once and the two others exactly
  twice; and minus the product of the quotients by `p ^ 2` of these two is not a square modulo `p`.

Both are finite conditions (`Decidable`).
-/

namespace OD4.TwoQ

/-- Exactly three weights are divisible by `p`: `s i` and `s j` exactly once, `s m` exactly twice, and minus the product of
`s i / p` and `s j / p` is not a square modulo `p`. -/
def ExclA (p : ℕ) (s : Fin 10 → ℕ) : Prop :=
  ∃ i j m : Fin 10, i ≠ j ∧ i ≠ m ∧ j ≠ m ∧ (∀ l, p ∣ s l ↔ l = i ∨ l = j ∨ l = m) ∧
    ¬ p ^ 2 ∣ s i ∧ ¬ p ^ 2 ∣ s j ∧ p ^ 2 ∣ s m ∧ ¬ p ^ 3 ∣ s m ∧
    ∀ x : ℕ, x < p → ¬ p ∣ x ^ 2 + (s i / p) * (s j / p)

/-- Exactly three weights are divisible by `p`: `s i` exactly once, `s j` and `s m` exactly twice, and minus the product of
`s j / p ^ 2` and `s m / p ^ 2` is not a square modulo `p`. -/
def ExclB (p : ℕ) (s : Fin 10 → ℕ) : Prop :=
  ∃ i j m : Fin 10, i ≠ j ∧ i ≠ m ∧ j ≠ m ∧ (∀ l, p ∣ s l ↔ l = i ∨ l = j ∨ l = m) ∧
    ¬ p ^ 2 ∣ s i ∧ p ^ 2 ∣ s j ∧ ¬ p ^ 3 ∣ s j ∧ p ^ 2 ∣ s m ∧ ¬ p ^ 3 ∣ s m ∧
    ∀ x : ℕ, x < p → ¬ p ∣ x ^ 2 + (s j / p ^ 2) * (s m / p ^ 2)

instance (p : ℕ) (s : Fin 10 → ℕ) : Decidable (ExclA p s) := by
  unfold ExclA
  infer_instance

instance (p : ℕ) (s : Fin 10 → ℕ) : Decidable (ExclB p s) := by
  unfold ExclB
  infer_instance

end OD4.TwoQ
