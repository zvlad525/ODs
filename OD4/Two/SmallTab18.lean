import OD4.Two.SmallList

/-! A table with 3 rows over `Z_21`: type `(2, 7, 35)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows18 : Fin 4 → Fin 4 → List (ZMod 21 × ℤ) :=
  ![![[], [], [(0, -1)], [(14, -1)]],
    ![[(7, 1)], [(2, 1), (8, 1), (11, 1), (14, -1)], [(7, 1)], [(0, -1)]],
    ![[(0, -1), (1, -1), (2, 1), (3, -1), (4, -1), (5, -1), (6, -1), (8, 1), (10, 1), (11, 1), (12, -1), (13, 1), (16, -1), (17, -1), (19, 1), (20, -1)], [(0, -1)], [(1, -1), (4, -1), (5, 1), (10, 1), (13, 1), (16, -1), (17, 1), (19, 1), (20, 1)], [(3, -1), (6, -1), (9, 1), (10, -1), (12, -1), (13, -1), (15, 1), (18, 1), (19, -1)]],
    ![[], [], [], []]]

lemma ent18 : ∀ i j g, ofList (rows18 i j) g = 0 ∨ ofList (rows18 i j) g = 1
    ∨ ofList (rows18 i j) g = -1 := by
  decide +kernel

lemma disj18 : ∀ i l j, i ≠ l → ∀ g, ofList (rows18 i j) g = 0 ∨ ofList (rows18 l j) g = 0 := by
  decide +kernel

lemma sq18_0_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows18 0 0 g = if g = 0 then ((2 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq18_0_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows18 0 0 g = if g = 0 then ((2 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq18_0_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows18 0 0 g = if g = 0 then ((2 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq18_0 : ∀ g : ZMod 21, corr rows18 0 0 g = if g = 0 then ((2 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq18_0_0 g h
  · exact sq18_0_1 g h
  · exact sq18_0_2 g h

lemma sq18_1_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows18 1 1 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq18_1_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows18 1 1 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq18_1_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows18 1 1 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq18_1 : ∀ g : ZMod 21, corr rows18 1 1 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq18_1_0 g h
  · exact sq18_1_1 g h
  · exact sq18_1_2 g h

lemma sq18_2_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows18 2 2 g = if g = 0 then ((35 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq18_2_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows18 2 2 g = if g = 0 then ((35 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq18_2_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows18 2 2 g = if g = 0 then ((35 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq18_2 : ∀ g : ZMod 21, corr rows18 2 2 g = if g = 0 then ((35 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq18_2_0 g h
  · exact sq18_2_1 g h
  · exact sq18_2_2 g h

lemma sq18_3 : ∀ g : ZMod 21, corr rows18 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti18_01_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows18 0 1 g + corr rows18 1 0 g = 0 := by
  decide +kernel

lemma anti18_01_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows18 0 1 g + corr rows18 1 0 g = 0 := by
  decide +kernel

lemma anti18_01_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows18 0 1 g + corr rows18 1 0 g = 0 := by
  decide +kernel

lemma anti18_01 : ∀ g : ZMod 21, corr rows18 0 1 g + corr rows18 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti18_01_0 g h
  · exact anti18_01_1 g h
  · exact anti18_01_2 g h

lemma anti18_02_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows18 0 2 g + corr rows18 2 0 g = 0 := by
  decide +kernel

lemma anti18_02_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows18 0 2 g + corr rows18 2 0 g = 0 := by
  decide +kernel

lemma anti18_02_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows18 0 2 g + corr rows18 2 0 g = 0 := by
  decide +kernel

lemma anti18_02 : ∀ g : ZMod 21, corr rows18 0 2 g + corr rows18 2 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti18_02_0 g h
  · exact anti18_02_1 g h
  · exact anti18_02_2 g h

lemma anti18_03 : ∀ g : ZMod 21, corr rows18 0 3 g + corr rows18 3 0 g = 0 := by
  decide +kernel

lemma anti18_12_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows18 1 2 g + corr rows18 2 1 g = 0 := by
  decide +kernel

lemma anti18_12_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows18 1 2 g + corr rows18 2 1 g = 0 := by
  decide +kernel

lemma anti18_12_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows18 1 2 g + corr rows18 2 1 g = 0 := by
  decide +kernel

lemma anti18_12 : ∀ g : ZMod 21, corr rows18 1 2 g + corr rows18 2 1 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti18_12_0 g h
  · exact anti18_12_1 g h
  · exact anti18_12_2 g h

lemma anti18_13 : ∀ g : ZMod 21, corr rows18 1 3 g + corr rows18 3 1 g = 0 := by
  decide +kernel

lemma anti18_23 : ∀ g : ZMod 21, corr rows18 2 3 g + corr rows18 3 2 g = 0 := by
  decide +kernel

lemma sq18 : ∀ i g, corr rows18 i i g = if g = 0 then (((![2, 7, 35, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq18_0 g
  · exact sq18_1 g
  · exact sq18_2 g
  · exact sq18_3 g

lemma anti18 : ∀ i l, i < l → ∀ g, corr rows18 i l g + corr rows18 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti18_01 g
  · exact anti18_02 g
  · exact anti18_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti18_12 g
  · exact anti18_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti18_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table18 : HasWeak ![2, 7, 35, 0] :=
  ⟨ZMod 21, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows18 ![2, 7, 35, 0] ent18 disj18 sq18 anti18⟩⟩

end OD4.Two
