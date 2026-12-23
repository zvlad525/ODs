import OD4.Two.SmallList

/-! A table with 2 rows over `Z_31`: type `(23, 59)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows10 : Fin 4 → Fin 4 → List (ZMod 31 × ℤ) :=
  ![![[(0, -1), (3, -1), (6, 1), (13, -1), (15, -1), (26, 1), (30, 1)], [(11, 1), (24, 1), (27, 1)], [(0, 1), (6, -1), (8, 1), (9, 1), (11, -1), (14, 1), (24, -1), (26, -1), (27, -1), (30, -1)], [(12, -1), (21, -1), (29, -1)]],
    ![[(1, 1), (5, 1), (8, 1), (9, 1), (14, 1), (17, -1), (22, -1), (23, -1), (25, 1)], [(0, 1), (2, 1), (3, -1), (8, 1), (9, 1), (10, 1), (12, 1), (13, -1), (14, 1), (15, -1), (17, -1), (19, 1), (21, 1), (22, -1), (23, -1), (29, 1)], [(1, -1), (2, -1), (3, 1), (4, -1), (5, -1), (7, -1), (10, -1), (12, 1), (13, 1), (15, 1), (19, -1), (20, -1), (21, 1), (25, -1), (29, 1)], [(0, -1), (1, -1), (2, 1), (3, 1), (5, -1), (6, 1), (10, 1), (11, 1), (13, 1), (15, 1), (17, -1), (19, 1), (22, -1), (23, -1), (24, 1), (25, -1), (26, 1), (27, 1), (30, 1)]],
    ![[], [], [], []],
    ![[], [], [], []]]

lemma ent10 : ∀ i j g, ofList (rows10 i j) g = 0 ∨ ofList (rows10 i j) g = 1
    ∨ ofList (rows10 i j) g = -1 := by
  decide +kernel

lemma disj10 : ∀ i l j, i ≠ l → ∀ g, ofList (rows10 i j) g = 0 ∨ ofList (rows10 l j) g = 0 := by
  decide +kernel

lemma sq10_0_0 : ∀ g : ZMod 31, g.val / 8 = 0 →
    corr rows10 0 0 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq10_0_1 : ∀ g : ZMod 31, g.val / 8 = 1 →
    corr rows10 0 0 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq10_0_2 : ∀ g : ZMod 31, g.val / 8 = 2 →
    corr rows10 0 0 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq10_0_3 : ∀ g : ZMod 31, g.val / 8 = 3 →
    corr rows10 0 0 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq10_0 : ∀ g : ZMod 31, corr rows10 0 0 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 4 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq10_0_0 g h
  · exact sq10_0_1 g h
  · exact sq10_0_2 g h
  · exact sq10_0_3 g h

lemma sq10_1_0 : ∀ g : ZMod 31, g.val / 8 = 0 →
    corr rows10 1 1 g = if g = 0 then ((59 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq10_1_1 : ∀ g : ZMod 31, g.val / 8 = 1 →
    corr rows10 1 1 g = if g = 0 then ((59 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq10_1_2 : ∀ g : ZMod 31, g.val / 8 = 2 →
    corr rows10 1 1 g = if g = 0 then ((59 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq10_1_3 : ∀ g : ZMod 31, g.val / 8 = 3 →
    corr rows10 1 1 g = if g = 0 then ((59 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq10_1 : ∀ g : ZMod 31, corr rows10 1 1 g = if g = 0 then ((59 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 4 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq10_1_0 g h
  · exact sq10_1_1 g h
  · exact sq10_1_2 g h
  · exact sq10_1_3 g h

lemma sq10_2 : ∀ g : ZMod 31, corr rows10 2 2 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq10_3 : ∀ g : ZMod 31, corr rows10 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti10_01_0 : ∀ g : ZMod 31, g.val / 8 = 0 →
    corr rows10 0 1 g + corr rows10 1 0 g = 0 := by
  decide +kernel

lemma anti10_01_1 : ∀ g : ZMod 31, g.val / 8 = 1 →
    corr rows10 0 1 g + corr rows10 1 0 g = 0 := by
  decide +kernel

lemma anti10_01_2 : ∀ g : ZMod 31, g.val / 8 = 2 →
    corr rows10 0 1 g + corr rows10 1 0 g = 0 := by
  decide +kernel

lemma anti10_01_3 : ∀ g : ZMod 31, g.val / 8 = 3 →
    corr rows10 0 1 g + corr rows10 1 0 g = 0 := by
  decide +kernel

lemma anti10_01 : ∀ g : ZMod 31, corr rows10 0 1 g + corr rows10 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 4 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti10_01_0 g h
  · exact anti10_01_1 g h
  · exact anti10_01_2 g h
  · exact anti10_01_3 g h

lemma anti10_02 : ∀ g : ZMod 31, corr rows10 0 2 g + corr rows10 2 0 g = 0 := by
  decide +kernel

lemma anti10_03 : ∀ g : ZMod 31, corr rows10 0 3 g + corr rows10 3 0 g = 0 := by
  decide +kernel

lemma anti10_12 : ∀ g : ZMod 31, corr rows10 1 2 g + corr rows10 2 1 g = 0 := by
  decide +kernel

lemma anti10_13 : ∀ g : ZMod 31, corr rows10 1 3 g + corr rows10 3 1 g = 0 := by
  decide +kernel

lemma anti10_23 : ∀ g : ZMod 31, corr rows10 2 3 g + corr rows10 3 2 g = 0 := by
  decide +kernel

lemma sq10 : ∀ i g, corr rows10 i i g = if g = 0 then (((![23, 59, 0, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq10_0 g
  · exact sq10_1 g
  · exact sq10_2 g
  · exact sq10_3 g

lemma anti10 : ∀ i l, i < l → ∀ g, corr rows10 i l g + corr rows10 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti10_01 g
  · exact anti10_02 g
  · exact anti10_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti10_12 g
  · exact anti10_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti10_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table10 : HasWeak ![23, 59, 0, 0] :=
  ⟨ZMod 31, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows10 ![23, 59, 0, 0] ent10 disj10 sq10 anti10⟩⟩

end OD4.Two
