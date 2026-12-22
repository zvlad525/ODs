import OD3.Statement
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Full orthogonal designs: the definitions

`IsOD n u s M` (from `OD3/Statement.lean`) says that `M 0, ..., M (u-1)` are the coefficient matrices of an orthogonal
design `OD(n; s 0, ..., s (u-1))`: the design is the matrix `x_0 M_0 + ... + x_{u-1} M_{u-1}`.
-/

open Matrix OD3.Statement

namespace OD4.Full

/-- A design is full if every entry is nonzero, that is, at every position one of the coefficient matrices has a nonzero
entry. For a design of order `n > 0` this says that the weights add up to `n` (`isFull_iff` in
`OD4/Full/Statement.lean`). -/
def IsFull {n u : ℕ} (M : Fin u → Matrix (Fin n) (Fin n) ℤ) : Prop := ∀ a b, ∃ i, M i a b ≠ 0

/-- There is an orthogonal design of order `n` and type `s`. -/
def HasOD (n : ℕ) {u : ℕ} (s : Fin u → ℕ) : Prop :=
  ∃ M : Fin u → Matrix (Fin n) (Fin n) ℤ, IsOD n u s M

/-- There is a full orthogonal design of order `n` and type `s`. -/
def HasFullOD (n : ℕ) {u : ℕ} (s : Fin u → ℕ) : Prop :=
  ∃ M : Fin u → Matrix (Fin n) (Fin n) ℤ, IsOD n u s M ∧ IsFull M

/-- The function `y` of the variables `x_0, ..., x_{u-1}` is `0`, or a variable `x_p`, or `-x_p`. -/
def IsCoord {u : ℕ} (y : (Fin u → ℤ) → ℤ) : Prop :=
  (∀ x, y x = 0) ∨ ∃ p, (∀ x, y x = x p) ∨ ∀ x, y x = -x p

/-- one of the four numbers `1, -1, i, -i` -/
def IsQuarter (c : GaussianInt) : Prop := c = 1 ∨ c = -1 ∨ c = ⟨0, 1⟩ ∨ c = ⟨0, -1⟩

/-- A quaternary Golay pair of length `g`: two sequences `A_0, ..., A_{g-1}` and `B_0, ..., B_{g-1}` with entries
`1, -1, i, -i`, such that for every shift `s > 0` the aperiodic autocorrelations of `A` and `B` add up to zero. (Only the
values with an index less than `g` are used.) -/
structure IsGolay (g : ℕ) (A B : ℕ → GaussianInt) : Prop where
  entryA : ∀ j < g, IsQuarter (A j)
  entryB : ∀ j < g, IsQuarter (B j)
  corr : ∀ s, 0 < s → ∑ j ∈ Finset.range (g - s), (A j * star (A (j + s)) + B j * star (B (j + s))) = 0

end OD4.Full
