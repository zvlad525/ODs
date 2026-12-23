import OD4.Two.SmallList

/-! A table with 2 rows over `Z_11`: type `(14, 23)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows28 : Fin 4 → Fin 4 → List (ZMod 11 × ℤ) :=
  ![![[(3, 1), (7, 1), (8, 1), (9, 1), (10, -1)], [(5, 1), (8, 1)], [(3, -1), (7, 1), (9, 1)], [(0, -1), (1, 1), (3, -1), (8, 1)]],
    ![[(0, -1), (1, -1), (4, -1), (5, 1), (6, 1)], [(0, 1), (1, -1), (2, 1), (3, 1), (4, 1), (9, 1), (10, -1)], [(1, -1), (2, -1), (4, 1), (6, -1), (8, -1)], [(2, 1), (4, -1), (5, 1), (7, -1), (9, -1), (10, -1)]],
    ![[], [], [], []],
    ![[], [], [], []]]

lemma ent28 : ∀ i j g, ofList (rows28 i j) g = 0 ∨ ofList (rows28 i j) g = 1
    ∨ ofList (rows28 i j) g = -1 := by
  decide +kernel

lemma disj28 : ∀ i l j, i ≠ l → ∀ g, ofList (rows28 i j) g = 0 ∨ ofList (rows28 l j) g = 0 := by
  decide +kernel

lemma sq28_0_0 : ∀ g : ZMod 11, g.val / 8 = 0 →
    corr rows28 0 0 g = if g = 0 then ((14 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq28_0_1 : ∀ g : ZMod 11, g.val / 8 = 1 →
    corr rows28 0 0 g = if g = 0 then ((14 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq28_0 : ∀ g : ZMod 11, corr rows28 0 0 g = if g = 0 then ((14 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq28_0_0 g h
  · exact sq28_0_1 g h

lemma sq28_1_0 : ∀ g : ZMod 11, g.val / 8 = 0 →
    corr rows28 1 1 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq28_1_1 : ∀ g : ZMod 11, g.val / 8 = 1 →
    corr rows28 1 1 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq28_1 : ∀ g : ZMod 11, corr rows28 1 1 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq28_1_0 g h
  · exact sq28_1_1 g h

lemma sq28_2 : ∀ g : ZMod 11, corr rows28 2 2 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq28_3 : ∀ g : ZMod 11, corr rows28 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti28_01_0 : ∀ g : ZMod 11, g.val / 8 = 0 →
    corr rows28 0 1 g + corr rows28 1 0 g = 0 := by
  decide +kernel

lemma anti28_01_1 : ∀ g : ZMod 11, g.val / 8 = 1 →
    corr rows28 0 1 g + corr rows28 1 0 g = 0 := by
  decide +kernel

lemma anti28_01 : ∀ g : ZMod 11, corr rows28 0 1 g + corr rows28 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti28_01_0 g h
  · exact anti28_01_1 g h

lemma anti28_02 : ∀ g : ZMod 11, corr rows28 0 2 g + corr rows28 2 0 g = 0 := by
  decide +kernel

lemma anti28_03 : ∀ g : ZMod 11, corr rows28 0 3 g + corr rows28 3 0 g = 0 := by
  decide +kernel

lemma anti28_12 : ∀ g : ZMod 11, corr rows28 1 2 g + corr rows28 2 1 g = 0 := by
  decide +kernel

lemma anti28_13 : ∀ g : ZMod 11, corr rows28 1 3 g + corr rows28 3 1 g = 0 := by
  decide +kernel

lemma anti28_23 : ∀ g : ZMod 11, corr rows28 2 3 g + corr rows28 3 2 g = 0 := by
  decide +kernel

lemma sq28 : ∀ i g, corr rows28 i i g = if g = 0 then (((![14, 23, 0, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq28_0 g
  · exact sq28_1 g
  · exact sq28_2 g
  · exact sq28_3 g

lemma anti28 : ∀ i l, i < l → ∀ g, corr rows28 i l g + corr rows28 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti28_01 g
  · exact anti28_02 g
  · exact anti28_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti28_12 g
  · exact anti28_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti28_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table28 : HasWeak ![14, 23, 0, 0] :=
  ⟨ZMod 11, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows28 ![14, 23, 0, 0] ent28 disj28 sq28 anti28⟩⟩

end OD4.Two
