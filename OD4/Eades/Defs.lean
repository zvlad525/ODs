import OD3.Statement
import OD3.StatementRat

/-!
# The Asymptotic Sufficiency Conjecture of Eades: definitions

A type is a function `s : Fin u → ℕ` with positive values. The definitions `IsOD` (an orthogonal
design, given by its coefficient matrices) and `IsRatFamily` (a rational family: the equations of
the coefficient matrices only) are those of `OD3/Statement.lean` and `OD3/StatementRat.lean`.
-/

open Matrix
open OD3.Statement (IsOD)
open OD3.StatementRat (IsRatFamily)

namespace OD4.Eades

/-- The Radon number `ρ(2^a)`: for `a = 4c + d` with `0 ≤ d ≤ 3` it is `8c + 2^d`. (The Radon
number of `2^a b` with `b` odd is the same number.) -/
def radon (a : ℕ) : ℕ := 8 * (a / 4) + 2 ^ (a % 4)

/-- The two algebraic conditions for a type `s` and the orders `2^a k`, `k` odd: (i) the number of
variables is at most the Radon number, and (ii) there is a rational matrix `P` with `u` rows and
`2^a` columns such that `P Pᵀ = diag(s 0, …, s (u-1))`. -/
def AlgConditions (a u : ℕ) (s : Fin u → ℕ) : Prop :=
  u ≤ radon a ∧
  ∃ P : Matrix (Fin u) (Fin (2 ^ a)) ℚ, P * Pᵀ = Matrix.diagonal (fun i => ((s i : ℕ) : ℚ))

/-- The Asymptotic Sufficiency Conjecture of Eades for the number `a`: for every type that
satisfies the two algebraic conditions there is a number `K` such that an orthogonal design of
this type and of order `2^a k` exists for every `k ≥ K`. -/
def AsymptoticSufficiency (a : ℕ) : Prop :=
  ∀ (u : ℕ) (s : Fin u → ℕ), (∀ i, 0 < s i) → AlgConditions a u s →
    ∃ K : ℕ, ∀ k, K ≤ k → ∃ M : Fin u → Matrix (Fin (2 ^ a * k)) (Fin (2 ^ a * k)) ℤ,
      IsOD (2 ^ a * k) u s M

/-- The conjecture is false in the strong sense for the number `a`: there is a type (positive
weights `s 0, …, s (u-1)`) such that
(1) the two algebraic conditions hold,
(2) a rational family of this type and of order `2^a` exists,
(3) for every odd `k` there is no orthogonal design of this type and of order `2^a k`. -/
def StrongFalse (a : ℕ) : Prop :=
  ∃ (u : ℕ) (s : Fin u → ℕ), (∀ i, 0 < s i) ∧
    AlgConditions a u s ∧
    (∃ M : Fin u → Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℚ, IsRatFamily (2 ^ a) u s M) ∧
    ∀ k, Odd k → ¬ ∃ M : Fin u → Matrix (Fin (2 ^ a * k)) (Fin (2 ^ a * k)) ℤ,
      IsOD (2 ^ a * k) u s M

/-- If the conjecture is false in the strong sense for `a`, then it is false for `a`. -/
theorem StrongFalse.not_asymptoticSufficiency {a : ℕ} (h : StrongFalse a) :
    ¬ AsymptoticSufficiency a := by
  obtain ⟨u, s, hs, halg, -, hno⟩ := h
  intro hc
  obtain ⟨K, hK⟩ := hc u s hs halg
  exact hno (2 * K + 1) ⟨K, rfl⟩ (hK (2 * K + 1) (by omega))

example : radon 0 = 1 ∧ radon 1 = 2 ∧ radon 2 = 4 ∧ radon 3 = 8 ∧ radon 4 = 9 ∧ radon 5 = 10 ∧
    radon 6 = 12 ∧ radon 7 = 16 ∧ radon 8 = 17 := by decide

end OD4.Eades
