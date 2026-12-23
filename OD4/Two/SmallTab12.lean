import OD4.Two.SmallList

/-! A table with 3 rows over `Z_11`: type `(2, 10, 23)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows12 : Fin 4 → Fin 4 → List (ZMod 11 × ℤ) :=
  ![![[], [], [(8, 1)], [(2, -1)]],
    ![[(1, 1), (3, -1), (5, -1), (9, -1)], [(0, -1), (1, 1), (7, -1), (8, -1)], [(1, 1)], [(9, 1)]],
    ![[(0, 1), (2, -1), (6, 1), (7, -1), (10, 1)], [(2, 1), (3, -1), (5, -1), (6, 1), (9, 1), (10, 1)], [(2, 1), (3, 1), (6, 1), (7, 1), (9, -1)], [(1, 1), (3, -1), (4, 1), (5, -1), (7, 1), (8, 1), (10, 1)]],
    ![[], [], [], []]]

lemma ent12 : ∀ i j g, ofList (rows12 i j) g = 0 ∨ ofList (rows12 i j) g = 1
    ∨ ofList (rows12 i j) g = -1 := by
  decide +kernel

lemma disj12 : ∀ i l j, i ≠ l → ∀ g, ofList (rows12 i j) g = 0 ∨ ofList (rows12 l j) g = 0 := by
  decide +kernel

lemma sq12_0_0 : ∀ g : ZMod 11, g.val / 8 = 0 →
    corr rows12 0 0 g = if g = 0 then ((2 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq12_0_1 : ∀ g : ZMod 11, g.val / 8 = 1 →
    corr rows12 0 0 g = if g = 0 then ((2 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq12_0 : ∀ g : ZMod 11, corr rows12 0 0 g = if g = 0 then ((2 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq12_0_0 g h
  · exact sq12_0_1 g h

lemma sq12_1_0 : ∀ g : ZMod 11, g.val / 8 = 0 →
    corr rows12 1 1 g = if g = 0 then ((10 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq12_1_1 : ∀ g : ZMod 11, g.val / 8 = 1 →
    corr rows12 1 1 g = if g = 0 then ((10 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq12_1 : ∀ g : ZMod 11, corr rows12 1 1 g = if g = 0 then ((10 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq12_1_0 g h
  · exact sq12_1_1 g h

lemma sq12_2_0 : ∀ g : ZMod 11, g.val / 8 = 0 →
    corr rows12 2 2 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq12_2_1 : ∀ g : ZMod 11, g.val / 8 = 1 →
    corr rows12 2 2 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq12_2 : ∀ g : ZMod 11, corr rows12 2 2 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq12_2_0 g h
  · exact sq12_2_1 g h

lemma sq12_3 : ∀ g : ZMod 11, corr rows12 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti12_01_0 : ∀ g : ZMod 11, g.val / 8 = 0 →
    corr rows12 0 1 g + corr rows12 1 0 g = 0 := by
  decide +kernel

lemma anti12_01_1 : ∀ g : ZMod 11, g.val / 8 = 1 →
    corr rows12 0 1 g + corr rows12 1 0 g = 0 := by
  decide +kernel

lemma anti12_01 : ∀ g : ZMod 11, corr rows12 0 1 g + corr rows12 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti12_01_0 g h
  · exact anti12_01_1 g h

lemma anti12_02_0 : ∀ g : ZMod 11, g.val / 8 = 0 →
    corr rows12 0 2 g + corr rows12 2 0 g = 0 := by
  decide +kernel

lemma anti12_02_1 : ∀ g : ZMod 11, g.val / 8 = 1 →
    corr rows12 0 2 g + corr rows12 2 0 g = 0 := by
  decide +kernel

lemma anti12_02 : ∀ g : ZMod 11, corr rows12 0 2 g + corr rows12 2 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti12_02_0 g h
  · exact anti12_02_1 g h

lemma anti12_03 : ∀ g : ZMod 11, corr rows12 0 3 g + corr rows12 3 0 g = 0 := by
  decide +kernel

lemma anti12_12_0 : ∀ g : ZMod 11, g.val / 8 = 0 →
    corr rows12 1 2 g + corr rows12 2 1 g = 0 := by
  decide +kernel

lemma anti12_12_1 : ∀ g : ZMod 11, g.val / 8 = 1 →
    corr rows12 1 2 g + corr rows12 2 1 g = 0 := by
  decide +kernel

lemma anti12_12 : ∀ g : ZMod 11, corr rows12 1 2 g + corr rows12 2 1 g = 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti12_12_0 g h
  · exact anti12_12_1 g h

lemma anti12_13 : ∀ g : ZMod 11, corr rows12 1 3 g + corr rows12 3 1 g = 0 := by
  decide +kernel

lemma anti12_23 : ∀ g : ZMod 11, corr rows12 2 3 g + corr rows12 3 2 g = 0 := by
  decide +kernel

lemma sq12 : ∀ i g, corr rows12 i i g = if g = 0 then (((![2, 10, 23, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq12_0 g
  · exact sq12_1 g
  · exact sq12_2 g
  · exact sq12_3 g

lemma anti12 : ∀ i l, i < l → ∀ g, corr rows12 i l g + corr rows12 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti12_01 g
  · exact anti12_02 g
  · exact anti12_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti12_12 g
  · exact anti12_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti12_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table12 : HasWeak ![2, 10, 23, 0] :=
  ⟨ZMod 11, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows12 ![2, 10, 23, 0] ent12 disj12 sq12 anti12⟩⟩

end OD4.Two
