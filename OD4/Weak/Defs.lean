import OD4.Merge

/-!
# Weak solutions: four blocks per variable
-/

open Matrix

namespace OD4.Weak

open OD3 OD3.Statement

/-- A weak solution of type `s` on the index set `κ`: blocks `Y i j` (variable `i`, block `j`) with
entries `0, 1, -1` that commute with each other and with the transposes, whose entries are reversed
by the involution `ρ` (take `ρ = 1` for symmetric blocks), with
(a) for each `j` the `Y i j` have disjoint supports, (b) `∑ j, Y i j (Y i j)ᵀ = s i I`,
(c) `C i l + (C i l)ᵀ = 0` for `i ≠ l`, where `C i l = ∑ j, Y i j (Y l j)ᵀ`. -/
structure WeakSol (κ : Type) [Fintype κ] [DecidableEq κ] {u : ℕ} (s : Fin u → ℕ) where
  Y : Fin u → Fin 4 → Matrix κ κ ℤ
  ρ : Equiv.Perm κ
  inv : ∀ x, ρ (ρ x) = x
  ent : ∀ i j a b, Y i j a b = 0 ∨ Y i j a b = 1 ∨ Y i j a b = -1
  comm : ∀ i j k l, Y i j * Y k l = Y k l * Y i j
  commT : ∀ i j k l, Y i j * (Y k l)ᵀ = (Y k l)ᵀ * Y i j
  refl : ∀ i j x y, Y i j (ρ x) (ρ y) = Y i j y x
  disj : ∀ i l j, i ≠ l → ∀ a b, Y i j a b = 0 ∨ Y l j a b = 0
  sq : ∀ i, ∑ j, Y i j * (Y i j)ᵀ = ((s i : ℕ) : ℤ) • 1
  anti : ∀ i l, i ≠ l → ∑ j, Y i j * (Y l j)ᵀ + ∑ j, Y l j * (Y i j)ᵀ = 0

/-- There is a weak solution of type `s` on an index set of odd size. -/
def HasWeak {u : ℕ} (s : Fin u → ℕ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ), Odd (Fintype.card κ) ∧ Nonempty (WeakSol κ s)

end OD4.Weak
