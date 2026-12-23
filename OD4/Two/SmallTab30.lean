import OD4.Two.SmallList

/-! A table with 2 rows over `Z_7`: type `(7, 10)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows30 : Fin 4 → Fin 4 → List (ZMod 7 × ℤ) :=
  ![![[(2, 1), (3, 1)], [(6, 1)], [(2, -1), (3, 1), (6, 1)], [(0, 1)]],
    ![[(0, -1), (1, 1), (4, -1), (5, -1)], [(0, 1), (1, -1), (3, 1)], [(1, 1)], [(4, 1), (5, 1)]],
    ![[], [], [], []],
    ![[], [], [], []]]

lemma ent30 : ∀ i j g, ofList (rows30 i j) g = 0 ∨ ofList (rows30 i j) g = 1
    ∨ ofList (rows30 i j) g = -1 := by
  decide +kernel

lemma disj30 : ∀ i l j, i ≠ l → ∀ g, ofList (rows30 i j) g = 0 ∨ ofList (rows30 l j) g = 0 := by
  decide +kernel

lemma sq30_0_0 : ∀ g : ZMod 7, g.val / 8 = 0 →
    corr rows30 0 0 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq30_0 : ∀ g : ZMod 7, corr rows30 0 0 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 1 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq30_0_0 g h

lemma sq30_1_0 : ∀ g : ZMod 7, g.val / 8 = 0 →
    corr rows30 1 1 g = if g = 0 then ((10 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq30_1 : ∀ g : ZMod 7, corr rows30 1 1 g = if g = 0 then ((10 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 1 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq30_1_0 g h

lemma sq30_2 : ∀ g : ZMod 7, corr rows30 2 2 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq30_3 : ∀ g : ZMod 7, corr rows30 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti30_01_0 : ∀ g : ZMod 7, g.val / 8 = 0 →
    corr rows30 0 1 g + corr rows30 1 0 g = 0 := by
  decide +kernel

lemma anti30_01 : ∀ g : ZMod 7, corr rows30 0 1 g + corr rows30 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 1 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti30_01_0 g h

lemma anti30_02 : ∀ g : ZMod 7, corr rows30 0 2 g + corr rows30 2 0 g = 0 := by
  decide +kernel

lemma anti30_03 : ∀ g : ZMod 7, corr rows30 0 3 g + corr rows30 3 0 g = 0 := by
  decide +kernel

lemma anti30_12 : ∀ g : ZMod 7, corr rows30 1 2 g + corr rows30 2 1 g = 0 := by
  decide +kernel

lemma anti30_13 : ∀ g : ZMod 7, corr rows30 1 3 g + corr rows30 3 1 g = 0 := by
  decide +kernel

lemma anti30_23 : ∀ g : ZMod 7, corr rows30 2 3 g + corr rows30 3 2 g = 0 := by
  decide +kernel

lemma sq30 : ∀ i g, corr rows30 i i g = if g = 0 then (((![7, 10, 0, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq30_0 g
  · exact sq30_1 g
  · exact sq30_2 g
  · exact sq30_3 g

lemma anti30 : ∀ i l, i < l → ∀ g, corr rows30 i l g + corr rows30 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti30_01 g
  · exact anti30_02 g
  · exact anti30_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti30_12 g
  · exact anti30_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti30_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table30 : HasWeak ![7, 10, 0, 0] :=
  ⟨ZMod 7, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows30 ![7, 10, 0, 0] ent30 disj30 sq30 anti30⟩⟩

end OD4.Two
