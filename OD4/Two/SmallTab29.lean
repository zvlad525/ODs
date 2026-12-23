import OD4.Two.SmallList

/-! A table with 2 rows over `Z_13`: type `(15, 23)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows29 : Fin 4 → Fin 4 → List (ZMod 13 × ℤ) :=
  ![![[(2, 1), (3, -1), (5, 1), (6, 1), (12, 1)], [(3, 1), (7, 1), (8, 1), (9, -1)], [(11, 1)], [(4, -1), (6, -1), (7, 1), (9, 1), (10, 1)]],
    ![[(0, -1), (7, 1), (8, -1), (9, -1), (11, -1)], [(0, 1), (1, 1), (2, 1), (4, 1), (5, -1), (11, -1), (12, 1)], [(1, 1), (3, -1), (5, 1), (8, 1), (9, -1), (10, 1)], [(1, -1), (3, 1), (8, -1), (11, 1), (12, 1)]],
    ![[], [], [], []],
    ![[], [], [], []]]

lemma ent29 : ∀ i j g, ofList (rows29 i j) g = 0 ∨ ofList (rows29 i j) g = 1
    ∨ ofList (rows29 i j) g = -1 := by
  decide +kernel

lemma disj29 : ∀ i l j, i ≠ l → ∀ g, ofList (rows29 i j) g = 0 ∨ ofList (rows29 l j) g = 0 := by
  decide +kernel

lemma sq29_0_0 : ∀ g : ZMod 13, g.val / 8 = 0 →
    corr rows29 0 0 g = if g = 0 then ((15 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq29_0_1 : ∀ g : ZMod 13, g.val / 8 = 1 →
    corr rows29 0 0 g = if g = 0 then ((15 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq29_0 : ∀ g : ZMod 13, corr rows29 0 0 g = if g = 0 then ((15 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq29_0_0 g h
  · exact sq29_0_1 g h

lemma sq29_1_0 : ∀ g : ZMod 13, g.val / 8 = 0 →
    corr rows29 1 1 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq29_1_1 : ∀ g : ZMod 13, g.val / 8 = 1 →
    corr rows29 1 1 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq29_1 : ∀ g : ZMod 13, corr rows29 1 1 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq29_1_0 g h
  · exact sq29_1_1 g h

lemma sq29_2 : ∀ g : ZMod 13, corr rows29 2 2 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq29_3 : ∀ g : ZMod 13, corr rows29 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti29_01_0 : ∀ g : ZMod 13, g.val / 8 = 0 →
    corr rows29 0 1 g + corr rows29 1 0 g = 0 := by
  decide +kernel

lemma anti29_01_1 : ∀ g : ZMod 13, g.val / 8 = 1 →
    corr rows29 0 1 g + corr rows29 1 0 g = 0 := by
  decide +kernel

lemma anti29_01 : ∀ g : ZMod 13, corr rows29 0 1 g + corr rows29 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti29_01_0 g h
  · exact anti29_01_1 g h

lemma anti29_02 : ∀ g : ZMod 13, corr rows29 0 2 g + corr rows29 2 0 g = 0 := by
  decide +kernel

lemma anti29_03 : ∀ g : ZMod 13, corr rows29 0 3 g + corr rows29 3 0 g = 0 := by
  decide +kernel

lemma anti29_12 : ∀ g : ZMod 13, corr rows29 1 2 g + corr rows29 2 1 g = 0 := by
  decide +kernel

lemma anti29_13 : ∀ g : ZMod 13, corr rows29 1 3 g + corr rows29 3 1 g = 0 := by
  decide +kernel

lemma anti29_23 : ∀ g : ZMod 13, corr rows29 2 3 g + corr rows29 3 2 g = 0 := by
  decide +kernel

lemma sq29 : ∀ i g, corr rows29 i i g = if g = 0 then (((![15, 23, 0, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq29_0 g
  · exact sq29_1 g
  · exact sq29_2 g
  · exact sq29_3 g

lemma anti29 : ∀ i l, i < l → ∀ g, corr rows29 i l g + corr rows29 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti29_01 g
  · exact anti29_02 g
  · exact anti29_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti29_12 g
  · exact anti29_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti29_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table29 : HasWeak ![15, 23, 0, 0] :=
  ⟨ZMod 13, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows29 ![15, 23, 0, 0] ent29 disj29 sq29 anti29⟩⟩

end OD4.Two
