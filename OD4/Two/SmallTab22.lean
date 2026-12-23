import OD4.Two.SmallList

/-! A table with 2 rows over `Z_31`: type `(35, 47)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows22 : Fin 4 → Fin 4 → List (ZMod 31 × ℤ) :=
  ![![[(2, -1), (3, 1), (8, 1), (9, 1), (10, -1), (13, 1), (14, 1), (15, 1), (19, -1)], [(1, 1), (2, 1), (5, 1), (10, 1), (11, -1), (19, 1), (24, -1), (25, 1), (27, -1)], [(0, 1), (2, 1), (3, 1), (6, -1), (10, 1), (13, 1), (15, 1), (19, 1), (26, -1), (30, -1)], [(0, -1), (1, 1), (5, 1), (17, -1), (22, -1), (23, -1), (25, 1)]],
    ![[(0, -1), (6, -1), (11, 1), (16, 1), (18, 1), (24, 1), (26, -1), (27, 1), (28, 1), (30, -1)], [(0, 1), (3, -1), (12, -1), (13, -1), (15, -1), (16, 1), (17, -1), (18, 1), (21, -1), (22, -1), (23, -1), (28, 1), (29, -1)], [(4, -1), (7, -1), (8, 1), (9, 1), (12, 1), (14, 1), (20, -1), (21, 1), (29, 1)], [(2, 1), (4, -1), (7, -1), (8, -1), (9, -1), (10, 1), (12, 1), (14, -1), (16, 1), (18, 1), (19, 1), (20, -1), (21, 1), (28, 1), (29, 1)]],
    ![[], [], [], []],
    ![[], [], [], []]]

lemma ent22 : ∀ i j g, ofList (rows22 i j) g = 0 ∨ ofList (rows22 i j) g = 1
    ∨ ofList (rows22 i j) g = -1 := by
  decide +kernel

lemma disj22 : ∀ i l j, i ≠ l → ∀ g, ofList (rows22 i j) g = 0 ∨ ofList (rows22 l j) g = 0 := by
  decide +kernel

lemma sq22_0_0 : ∀ g : ZMod 31, g.val / 8 = 0 →
    corr rows22 0 0 g = if g = 0 then ((35 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq22_0_1 : ∀ g : ZMod 31, g.val / 8 = 1 →
    corr rows22 0 0 g = if g = 0 then ((35 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq22_0_2 : ∀ g : ZMod 31, g.val / 8 = 2 →
    corr rows22 0 0 g = if g = 0 then ((35 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq22_0_3 : ∀ g : ZMod 31, g.val / 8 = 3 →
    corr rows22 0 0 g = if g = 0 then ((35 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq22_0 : ∀ g : ZMod 31, corr rows22 0 0 g = if g = 0 then ((35 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 4 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq22_0_0 g h
  · exact sq22_0_1 g h
  · exact sq22_0_2 g h
  · exact sq22_0_3 g h

lemma sq22_1_0 : ∀ g : ZMod 31, g.val / 8 = 0 →
    corr rows22 1 1 g = if g = 0 then ((47 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq22_1_1 : ∀ g : ZMod 31, g.val / 8 = 1 →
    corr rows22 1 1 g = if g = 0 then ((47 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq22_1_2 : ∀ g : ZMod 31, g.val / 8 = 2 →
    corr rows22 1 1 g = if g = 0 then ((47 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq22_1_3 : ∀ g : ZMod 31, g.val / 8 = 3 →
    corr rows22 1 1 g = if g = 0 then ((47 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq22_1 : ∀ g : ZMod 31, corr rows22 1 1 g = if g = 0 then ((47 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 4 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq22_1_0 g h
  · exact sq22_1_1 g h
  · exact sq22_1_2 g h
  · exact sq22_1_3 g h

lemma sq22_2 : ∀ g : ZMod 31, corr rows22 2 2 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq22_3 : ∀ g : ZMod 31, corr rows22 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti22_01_0 : ∀ g : ZMod 31, g.val / 8 = 0 →
    corr rows22 0 1 g + corr rows22 1 0 g = 0 := by
  decide +kernel

lemma anti22_01_1 : ∀ g : ZMod 31, g.val / 8 = 1 →
    corr rows22 0 1 g + corr rows22 1 0 g = 0 := by
  decide +kernel

lemma anti22_01_2 : ∀ g : ZMod 31, g.val / 8 = 2 →
    corr rows22 0 1 g + corr rows22 1 0 g = 0 := by
  decide +kernel

lemma anti22_01_3 : ∀ g : ZMod 31, g.val / 8 = 3 →
    corr rows22 0 1 g + corr rows22 1 0 g = 0 := by
  decide +kernel

lemma anti22_01 : ∀ g : ZMod 31, corr rows22 0 1 g + corr rows22 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 4 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti22_01_0 g h
  · exact anti22_01_1 g h
  · exact anti22_01_2 g h
  · exact anti22_01_3 g h

lemma anti22_02 : ∀ g : ZMod 31, corr rows22 0 2 g + corr rows22 2 0 g = 0 := by
  decide +kernel

lemma anti22_03 : ∀ g : ZMod 31, corr rows22 0 3 g + corr rows22 3 0 g = 0 := by
  decide +kernel

lemma anti22_12 : ∀ g : ZMod 31, corr rows22 1 2 g + corr rows22 2 1 g = 0 := by
  decide +kernel

lemma anti22_13 : ∀ g : ZMod 31, corr rows22 1 3 g + corr rows22 3 1 g = 0 := by
  decide +kernel

lemma anti22_23 : ∀ g : ZMod 31, corr rows22 2 3 g + corr rows22 3 2 g = 0 := by
  decide +kernel

lemma sq22 : ∀ i g, corr rows22 i i g = if g = 0 then (((![35, 47, 0, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq22_0 g
  · exact sq22_1 g
  · exact sq22_2 g
  · exact sq22_3 g

lemma anti22 : ∀ i l, i < l → ∀ g, corr rows22 i l g + corr rows22 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti22_01 g
  · exact anti22_02 g
  · exact anti22_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti22_12 g
  · exact anti22_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti22_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table22 : HasWeak ![35, 47, 0, 0] :=
  ⟨ZMod 31, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows22 ![35, 47, 0, 0] ent22 disj22 sq22 anti22⟩⟩

end OD4.Two
