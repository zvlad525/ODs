import OD4.Two.SmallList

/-! A table with 3 rows over `Z_21`: type `(2, 10, 35)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows13 : Fin 4 → Fin 4 → List (ZMod 21 × ℤ) :=
  ![![[(14, 1)], [], [], [(0, -1)]],
    ![[(0, -1)], [(1, -1), (4, -1), (7, 1), (16, -1)], [(5, -1), (14, 1), (17, -1), (20, -1)], [(7, -1)]],
    ![[(1, 1), (2, -1), (3, -1), (4, 1), (6, -1), (8, -1), (9, 1), (10, -1), (11, -1), (12, -1), (13, -1), (15, 1), (16, 1), (18, 1), (19, -1)], [(0, -1)], [(1, 1), (4, 1), (7, 1), (16, 1)], [(1, -1), (2, -1), (3, -1), (4, -1), (5, 1), (6, -1), (8, -1), (10, 1), (11, -1), (12, -1), (13, 1), (16, -1), (17, 1), (19, 1), (20, 1)]],
    ![[], [], [], []]]

lemma ent13 : ∀ i j g, ofList (rows13 i j) g = 0 ∨ ofList (rows13 i j) g = 1
    ∨ ofList (rows13 i j) g = -1 := by
  decide +kernel

lemma disj13 : ∀ i l j, i ≠ l → ∀ g, ofList (rows13 i j) g = 0 ∨ ofList (rows13 l j) g = 0 := by
  decide +kernel

lemma sq13_0_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows13 0 0 g = if g = 0 then ((2 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq13_0_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows13 0 0 g = if g = 0 then ((2 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq13_0_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows13 0 0 g = if g = 0 then ((2 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq13_0 : ∀ g : ZMod 21, corr rows13 0 0 g = if g = 0 then ((2 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq13_0_0 g h
  · exact sq13_0_1 g h
  · exact sq13_0_2 g h

lemma sq13_1_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows13 1 1 g = if g = 0 then ((10 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq13_1_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows13 1 1 g = if g = 0 then ((10 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq13_1_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows13 1 1 g = if g = 0 then ((10 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq13_1 : ∀ g : ZMod 21, corr rows13 1 1 g = if g = 0 then ((10 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq13_1_0 g h
  · exact sq13_1_1 g h
  · exact sq13_1_2 g h

lemma sq13_2_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows13 2 2 g = if g = 0 then ((35 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq13_2_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows13 2 2 g = if g = 0 then ((35 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq13_2_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows13 2 2 g = if g = 0 then ((35 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq13_2 : ∀ g : ZMod 21, corr rows13 2 2 g = if g = 0 then ((35 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq13_2_0 g h
  · exact sq13_2_1 g h
  · exact sq13_2_2 g h

lemma sq13_3 : ∀ g : ZMod 21, corr rows13 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti13_01_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows13 0 1 g + corr rows13 1 0 g = 0 := by
  decide +kernel

lemma anti13_01_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows13 0 1 g + corr rows13 1 0 g = 0 := by
  decide +kernel

lemma anti13_01_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows13 0 1 g + corr rows13 1 0 g = 0 := by
  decide +kernel

lemma anti13_01 : ∀ g : ZMod 21, corr rows13 0 1 g + corr rows13 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti13_01_0 g h
  · exact anti13_01_1 g h
  · exact anti13_01_2 g h

lemma anti13_02_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows13 0 2 g + corr rows13 2 0 g = 0 := by
  decide +kernel

lemma anti13_02_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows13 0 2 g + corr rows13 2 0 g = 0 := by
  decide +kernel

lemma anti13_02_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows13 0 2 g + corr rows13 2 0 g = 0 := by
  decide +kernel

lemma anti13_02 : ∀ g : ZMod 21, corr rows13 0 2 g + corr rows13 2 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti13_02_0 g h
  · exact anti13_02_1 g h
  · exact anti13_02_2 g h

lemma anti13_03 : ∀ g : ZMod 21, corr rows13 0 3 g + corr rows13 3 0 g = 0 := by
  decide +kernel

lemma anti13_12_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows13 1 2 g + corr rows13 2 1 g = 0 := by
  decide +kernel

lemma anti13_12_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows13 1 2 g + corr rows13 2 1 g = 0 := by
  decide +kernel

lemma anti13_12_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows13 1 2 g + corr rows13 2 1 g = 0 := by
  decide +kernel

lemma anti13_12 : ∀ g : ZMod 21, corr rows13 1 2 g + corr rows13 2 1 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti13_12_0 g h
  · exact anti13_12_1 g h
  · exact anti13_12_2 g h

lemma anti13_13 : ∀ g : ZMod 21, corr rows13 1 3 g + corr rows13 3 1 g = 0 := by
  decide +kernel

lemma anti13_23 : ∀ g : ZMod 21, corr rows13 2 3 g + corr rows13 3 2 g = 0 := by
  decide +kernel

lemma sq13 : ∀ i g, corr rows13 i i g = if g = 0 then (((![2, 10, 35, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq13_0 g
  · exact sq13_1 g
  · exact sq13_2 g
  · exact sq13_3 g

lemma anti13 : ∀ i l, i < l → ∀ g, corr rows13 i l g + corr rows13 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti13_01 g
  · exact anti13_02 g
  · exact anti13_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti13_12 g
  · exact anti13_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti13_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table13 : HasWeak ![2, 10, 35, 0] :=
  ⟨ZMod 21, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows13 ![2, 10, 35, 0] ent13 disj13 sq13 anti13⟩⟩

end OD4.Two
