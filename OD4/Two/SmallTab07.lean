import OD4.Two.SmallList

/-! A table with 2 rows over `Z_31`: type `(23, 35)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows07 : Fin 4 → Fin 4 → List (ZMod 31 × ℤ) :=
  ![![[(4, -1), (6, -1), (7, -1), (16, 1), (18, 1), (20, -1), (26, -1), (28, 1), (30, -1)], [(11, -1), (24, -1), (27, -1)], [(0, 1), (2, -1), (10, -1), (19, -1)], [(0, 1), (3, -1), (13, -1), (15, -1), (16, 1), (18, 1), (28, 1)]],
    ![[(0, -1), (1, -1), (2, 1), (5, -1), (10, 1), (17, -1), (19, 1), (22, -1), (23, -1), (25, -1)], [(0, 1), (1, 1), (4, -1), (5, 1), (7, -1), (20, -1), (25, 1)], [(3, 1), (8, -1), (9, -1), (13, 1), (14, -1), (15, 1), (17, 1), (22, 1), (23, 1)], [(2, -1), (10, -1), (11, 1), (17, -1), (19, -1), (22, -1), (23, -1), (24, 1), (27, 1)]],
    ![[], [], [], []],
    ![[], [], [], []]]

lemma ent07 : ∀ i j g, ofList (rows07 i j) g = 0 ∨ ofList (rows07 i j) g = 1
    ∨ ofList (rows07 i j) g = -1 := by
  decide +kernel

lemma disj07 : ∀ i l j, i ≠ l → ∀ g, ofList (rows07 i j) g = 0 ∨ ofList (rows07 l j) g = 0 := by
  decide +kernel

lemma sq07_0_0 : ∀ g : ZMod 31, g.val / 8 = 0 →
    corr rows07 0 0 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq07_0_1 : ∀ g : ZMod 31, g.val / 8 = 1 →
    corr rows07 0 0 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq07_0_2 : ∀ g : ZMod 31, g.val / 8 = 2 →
    corr rows07 0 0 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq07_0_3 : ∀ g : ZMod 31, g.val / 8 = 3 →
    corr rows07 0 0 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq07_0 : ∀ g : ZMod 31, corr rows07 0 0 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 4 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq07_0_0 g h
  · exact sq07_0_1 g h
  · exact sq07_0_2 g h
  · exact sq07_0_3 g h

lemma sq07_1_0 : ∀ g : ZMod 31, g.val / 8 = 0 →
    corr rows07 1 1 g = if g = 0 then ((35 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq07_1_1 : ∀ g : ZMod 31, g.val / 8 = 1 →
    corr rows07 1 1 g = if g = 0 then ((35 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq07_1_2 : ∀ g : ZMod 31, g.val / 8 = 2 →
    corr rows07 1 1 g = if g = 0 then ((35 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq07_1_3 : ∀ g : ZMod 31, g.val / 8 = 3 →
    corr rows07 1 1 g = if g = 0 then ((35 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq07_1 : ∀ g : ZMod 31, corr rows07 1 1 g = if g = 0 then ((35 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 4 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq07_1_0 g h
  · exact sq07_1_1 g h
  · exact sq07_1_2 g h
  · exact sq07_1_3 g h

lemma sq07_2 : ∀ g : ZMod 31, corr rows07 2 2 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq07_3 : ∀ g : ZMod 31, corr rows07 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti07_01_0 : ∀ g : ZMod 31, g.val / 8 = 0 →
    corr rows07 0 1 g + corr rows07 1 0 g = 0 := by
  decide +kernel

lemma anti07_01_1 : ∀ g : ZMod 31, g.val / 8 = 1 →
    corr rows07 0 1 g + corr rows07 1 0 g = 0 := by
  decide +kernel

lemma anti07_01_2 : ∀ g : ZMod 31, g.val / 8 = 2 →
    corr rows07 0 1 g + corr rows07 1 0 g = 0 := by
  decide +kernel

lemma anti07_01_3 : ∀ g : ZMod 31, g.val / 8 = 3 →
    corr rows07 0 1 g + corr rows07 1 0 g = 0 := by
  decide +kernel

lemma anti07_01 : ∀ g : ZMod 31, corr rows07 0 1 g + corr rows07 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 4 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti07_01_0 g h
  · exact anti07_01_1 g h
  · exact anti07_01_2 g h
  · exact anti07_01_3 g h

lemma anti07_02 : ∀ g : ZMod 31, corr rows07 0 2 g + corr rows07 2 0 g = 0 := by
  decide +kernel

lemma anti07_03 : ∀ g : ZMod 31, corr rows07 0 3 g + corr rows07 3 0 g = 0 := by
  decide +kernel

lemma anti07_12 : ∀ g : ZMod 31, corr rows07 1 2 g + corr rows07 2 1 g = 0 := by
  decide +kernel

lemma anti07_13 : ∀ g : ZMod 31, corr rows07 1 3 g + corr rows07 3 1 g = 0 := by
  decide +kernel

lemma anti07_23 : ∀ g : ZMod 31, corr rows07 2 3 g + corr rows07 3 2 g = 0 := by
  decide +kernel

lemma sq07 : ∀ i g, corr rows07 i i g = if g = 0 then (((![23, 35, 0, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq07_0 g
  · exact sq07_1 g
  · exact sq07_2 g
  · exact sq07_3 g

lemma anti07 : ∀ i l, i < l → ∀ g, corr rows07 i l g + corr rows07 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti07_01 g
  · exact anti07_02 g
  · exact anti07_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti07_12 g
  · exact anti07_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti07_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table07 : HasWeak ![23, 35, 0, 0] :=
  ⟨ZMod 31, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows07 ![23, 35, 0, 0] ent07 disj07 sq07 anti07⟩⟩

end OD4.Two
