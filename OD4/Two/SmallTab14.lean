import OD4.Two.SmallList

/-! A table with 3 rows over `Z_21`: type `(2, 22, 23)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows14 : Fin 4 → Fin 4 → List (ZMod 21 × ℤ) :=
  ![![[], [], [(0, -1)], [(0, -1)]],
    ![[(1, -1), (2, -1), (4, -1), (7, 1), (8, -1), (10, 1), (11, -1), (13, 1), (16, -1), (19, 1)], [(2, -1), (5, 1), (8, -1), (10, -1), (11, -1), (13, -1), (14, -1), (17, 1), (19, -1), (20, 1)], [(7, 1)], [(7, -1)]],
    ![[(0, 1)], [(0, 1), (3, -1), (6, -1), (12, -1)], [(1, 1), (4, 1), (5, -1), (10, -1), (13, -1), (16, 1), (17, -1), (19, -1), (20, -1)], [(2, 1), (3, 1), (6, 1), (8, 1), (9, -1), (11, 1), (12, 1), (15, -1), (18, -1)]],
    ![[], [], [], []]]

lemma ent14 : ∀ i j g, ofList (rows14 i j) g = 0 ∨ ofList (rows14 i j) g = 1
    ∨ ofList (rows14 i j) g = -1 := by
  decide +kernel

lemma disj14 : ∀ i l j, i ≠ l → ∀ g, ofList (rows14 i j) g = 0 ∨ ofList (rows14 l j) g = 0 := by
  decide +kernel

lemma sq14_0_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows14 0 0 g = if g = 0 then ((2 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq14_0_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows14 0 0 g = if g = 0 then ((2 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq14_0_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows14 0 0 g = if g = 0 then ((2 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq14_0 : ∀ g : ZMod 21, corr rows14 0 0 g = if g = 0 then ((2 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq14_0_0 g h
  · exact sq14_0_1 g h
  · exact sq14_0_2 g h

lemma sq14_1_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows14 1 1 g = if g = 0 then ((22 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq14_1_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows14 1 1 g = if g = 0 then ((22 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq14_1_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows14 1 1 g = if g = 0 then ((22 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq14_1 : ∀ g : ZMod 21, corr rows14 1 1 g = if g = 0 then ((22 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq14_1_0 g h
  · exact sq14_1_1 g h
  · exact sq14_1_2 g h

lemma sq14_2_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows14 2 2 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq14_2_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows14 2 2 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq14_2_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows14 2 2 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq14_2 : ∀ g : ZMod 21, corr rows14 2 2 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq14_2_0 g h
  · exact sq14_2_1 g h
  · exact sq14_2_2 g h

lemma sq14_3 : ∀ g : ZMod 21, corr rows14 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti14_01_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows14 0 1 g + corr rows14 1 0 g = 0 := by
  decide +kernel

lemma anti14_01_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows14 0 1 g + corr rows14 1 0 g = 0 := by
  decide +kernel

lemma anti14_01_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows14 0 1 g + corr rows14 1 0 g = 0 := by
  decide +kernel

lemma anti14_01 : ∀ g : ZMod 21, corr rows14 0 1 g + corr rows14 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti14_01_0 g h
  · exact anti14_01_1 g h
  · exact anti14_01_2 g h

lemma anti14_02_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows14 0 2 g + corr rows14 2 0 g = 0 := by
  decide +kernel

lemma anti14_02_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows14 0 2 g + corr rows14 2 0 g = 0 := by
  decide +kernel

lemma anti14_02_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows14 0 2 g + corr rows14 2 0 g = 0 := by
  decide +kernel

lemma anti14_02 : ∀ g : ZMod 21, corr rows14 0 2 g + corr rows14 2 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti14_02_0 g h
  · exact anti14_02_1 g h
  · exact anti14_02_2 g h

lemma anti14_03 : ∀ g : ZMod 21, corr rows14 0 3 g + corr rows14 3 0 g = 0 := by
  decide +kernel

lemma anti14_12_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows14 1 2 g + corr rows14 2 1 g = 0 := by
  decide +kernel

lemma anti14_12_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows14 1 2 g + corr rows14 2 1 g = 0 := by
  decide +kernel

lemma anti14_12_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows14 1 2 g + corr rows14 2 1 g = 0 := by
  decide +kernel

lemma anti14_12 : ∀ g : ZMod 21, corr rows14 1 2 g + corr rows14 2 1 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti14_12_0 g h
  · exact anti14_12_1 g h
  · exact anti14_12_2 g h

lemma anti14_13 : ∀ g : ZMod 21, corr rows14 1 3 g + corr rows14 3 1 g = 0 := by
  decide +kernel

lemma anti14_23 : ∀ g : ZMod 21, corr rows14 2 3 g + corr rows14 3 2 g = 0 := by
  decide +kernel

lemma sq14 : ∀ i g, corr rows14 i i g = if g = 0 then (((![2, 22, 23, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq14_0 g
  · exact sq14_1 g
  · exact sq14_2 g
  · exact sq14_3 g

lemma anti14 : ∀ i l, i < l → ∀ g, corr rows14 i l g + corr rows14 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti14_01 g
  · exact anti14_02 g
  · exact anti14_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti14_12 g
  · exact anti14_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti14_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table14 : HasWeak ![2, 22, 23, 0] :=
  ⟨ZMod 21, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows14 ![2, 22, 23, 0] ent14 disj14 sq14 anti14⟩⟩

end OD4.Two
