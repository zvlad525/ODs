import OD4.Two.SmallList

/-! A table with 3 rows over `Z_9`: type `(2, 7, 13)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows15 : Fin 4 → Fin 4 → List (ZMod 9 × ℤ) :=
  ![![[(4, 1)], [(6, -1)], [], []],
    ![[(8, -1)], [(2, -1)], [(2, -1), (5, -1)], [(0, -1), (3, 1), (6, -1)]],
    ![[(0, -1), (3, -1)], [(1, -1), (4, 1), (5, -1), (8, -1)], [(0, 1), (1, 1), (3, -1), (7, -1), (8, 1)], [(5, 1), (8, 1)]],
    ![[], [], [], []]]

lemma ent15 : ∀ i j g, ofList (rows15 i j) g = 0 ∨ ofList (rows15 i j) g = 1
    ∨ ofList (rows15 i j) g = -1 := by
  decide +kernel

lemma disj15 : ∀ i l j, i ≠ l → ∀ g, ofList (rows15 i j) g = 0 ∨ ofList (rows15 l j) g = 0 := by
  decide +kernel

lemma sq15_0_0 : ∀ g : ZMod 9, g.val / 8 = 0 →
    corr rows15 0 0 g = if g = 0 then ((2 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq15_0_1 : ∀ g : ZMod 9, g.val / 8 = 1 →
    corr rows15 0 0 g = if g = 0 then ((2 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq15_0 : ∀ g : ZMod 9, corr rows15 0 0 g = if g = 0 then ((2 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq15_0_0 g h
  · exact sq15_0_1 g h

lemma sq15_1_0 : ∀ g : ZMod 9, g.val / 8 = 0 →
    corr rows15 1 1 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq15_1_1 : ∀ g : ZMod 9, g.val / 8 = 1 →
    corr rows15 1 1 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq15_1 : ∀ g : ZMod 9, corr rows15 1 1 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq15_1_0 g h
  · exact sq15_1_1 g h

lemma sq15_2_0 : ∀ g : ZMod 9, g.val / 8 = 0 →
    corr rows15 2 2 g = if g = 0 then ((13 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq15_2_1 : ∀ g : ZMod 9, g.val / 8 = 1 →
    corr rows15 2 2 g = if g = 0 then ((13 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq15_2 : ∀ g : ZMod 9, corr rows15 2 2 g = if g = 0 then ((13 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq15_2_0 g h
  · exact sq15_2_1 g h

lemma sq15_3 : ∀ g : ZMod 9, corr rows15 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti15_01_0 : ∀ g : ZMod 9, g.val / 8 = 0 →
    corr rows15 0 1 g + corr rows15 1 0 g = 0 := by
  decide +kernel

lemma anti15_01_1 : ∀ g : ZMod 9, g.val / 8 = 1 →
    corr rows15 0 1 g + corr rows15 1 0 g = 0 := by
  decide +kernel

lemma anti15_01 : ∀ g : ZMod 9, corr rows15 0 1 g + corr rows15 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti15_01_0 g h
  · exact anti15_01_1 g h

lemma anti15_02_0 : ∀ g : ZMod 9, g.val / 8 = 0 →
    corr rows15 0 2 g + corr rows15 2 0 g = 0 := by
  decide +kernel

lemma anti15_02_1 : ∀ g : ZMod 9, g.val / 8 = 1 →
    corr rows15 0 2 g + corr rows15 2 0 g = 0 := by
  decide +kernel

lemma anti15_02 : ∀ g : ZMod 9, corr rows15 0 2 g + corr rows15 2 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti15_02_0 g h
  · exact anti15_02_1 g h

lemma anti15_03 : ∀ g : ZMod 9, corr rows15 0 3 g + corr rows15 3 0 g = 0 := by
  decide +kernel

lemma anti15_12_0 : ∀ g : ZMod 9, g.val / 8 = 0 →
    corr rows15 1 2 g + corr rows15 2 1 g = 0 := by
  decide +kernel

lemma anti15_12_1 : ∀ g : ZMod 9, g.val / 8 = 1 →
    corr rows15 1 2 g + corr rows15 2 1 g = 0 := by
  decide +kernel

lemma anti15_12 : ∀ g : ZMod 9, corr rows15 1 2 g + corr rows15 2 1 g = 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti15_12_0 g h
  · exact anti15_12_1 g h

lemma anti15_13 : ∀ g : ZMod 9, corr rows15 1 3 g + corr rows15 3 1 g = 0 := by
  decide +kernel

lemma anti15_23 : ∀ g : ZMod 9, corr rows15 2 3 g + corr rows15 3 2 g = 0 := by
  decide +kernel

lemma sq15 : ∀ i g, corr rows15 i i g = if g = 0 then (((![2, 7, 13, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq15_0 g
  · exact sq15_1 g
  · exact sq15_2 g
  · exact sq15_3 g

lemma anti15 : ∀ i l, i < l → ∀ g, corr rows15 i l g + corr rows15 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti15_01 g
  · exact anti15_02 g
  · exact anti15_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti15_12 g
  · exact anti15_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti15_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table15 : HasWeak ![2, 7, 13, 0] :=
  ⟨ZMod 9, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows15 ![2, 7, 13, 0] ent15 disj15 sq15 anti15⟩⟩

end OD4.Two
