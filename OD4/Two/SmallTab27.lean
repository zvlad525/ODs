import OD4.Two.SmallList

/-! A table with 2 rows over `Z_21`: type `(7, 61)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows27 : Fin 4 → Fin 4 → List (ZMod 21 × ℤ) :=
  ![![[(14, -1)], [(0, 1)], [(0, 1)], [(1, -1), (4, -1), (7, 1), (16, -1)]],
    ![[(1, 1), (2, -1), (4, 1), (5, 1), (7, 1), (8, -1), (9, -1), (10, -1), (11, -1), (13, -1), (15, -1), (16, 1), (17, 1), (18, -1), (19, -1), (20, 1)], [(1, -1), (3, 1), (4, -1), (5, 1), (6, 1), (7, 1), (9, -1), (10, 1), (12, 1), (13, 1), (15, -1), (16, -1), (17, 1), (18, -1), (19, 1), (20, 1)], [(1, 1), (2, 1), (3, 1), (4, 1), (5, -1), (6, 1), (7, 1), (8, 1), (9, -1), (11, 1), (12, 1), (15, -1), (16, 1), (17, -1), (18, -1), (20, -1)], [(0, -1), (2, -1), (3, 1), (5, 1), (6, 1), (8, -1), (9, 1), (11, -1), (12, 1), (15, 1), (17, 1), (18, 1), (20, 1)]],
    ![[], [], [], []],
    ![[], [], [], []]]

lemma ent27 : ∀ i j g, ofList (rows27 i j) g = 0 ∨ ofList (rows27 i j) g = 1
    ∨ ofList (rows27 i j) g = -1 := by
  decide +kernel

lemma disj27 : ∀ i l j, i ≠ l → ∀ g, ofList (rows27 i j) g = 0 ∨ ofList (rows27 l j) g = 0 := by
  decide +kernel

lemma sq27_0_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows27 0 0 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq27_0_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows27 0 0 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq27_0_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows27 0 0 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq27_0 : ∀ g : ZMod 21, corr rows27 0 0 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq27_0_0 g h
  · exact sq27_0_1 g h
  · exact sq27_0_2 g h

lemma sq27_1_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows27 1 1 g = if g = 0 then ((61 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq27_1_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows27 1 1 g = if g = 0 then ((61 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq27_1_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows27 1 1 g = if g = 0 then ((61 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq27_1 : ∀ g : ZMod 21, corr rows27 1 1 g = if g = 0 then ((61 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq27_1_0 g h
  · exact sq27_1_1 g h
  · exact sq27_1_2 g h

lemma sq27_2 : ∀ g : ZMod 21, corr rows27 2 2 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq27_3 : ∀ g : ZMod 21, corr rows27 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti27_01_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows27 0 1 g + corr rows27 1 0 g = 0 := by
  decide +kernel

lemma anti27_01_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows27 0 1 g + corr rows27 1 0 g = 0 := by
  decide +kernel

lemma anti27_01_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows27 0 1 g + corr rows27 1 0 g = 0 := by
  decide +kernel

lemma anti27_01 : ∀ g : ZMod 21, corr rows27 0 1 g + corr rows27 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti27_01_0 g h
  · exact anti27_01_1 g h
  · exact anti27_01_2 g h

lemma anti27_02 : ∀ g : ZMod 21, corr rows27 0 2 g + corr rows27 2 0 g = 0 := by
  decide +kernel

lemma anti27_03 : ∀ g : ZMod 21, corr rows27 0 3 g + corr rows27 3 0 g = 0 := by
  decide +kernel

lemma anti27_12 : ∀ g : ZMod 21, corr rows27 1 2 g + corr rows27 2 1 g = 0 := by
  decide +kernel

lemma anti27_13 : ∀ g : ZMod 21, corr rows27 1 3 g + corr rows27 3 1 g = 0 := by
  decide +kernel

lemma anti27_23 : ∀ g : ZMod 21, corr rows27 2 3 g + corr rows27 3 2 g = 0 := by
  decide +kernel

lemma sq27 : ∀ i g, corr rows27 i i g = if g = 0 then (((![7, 61, 0, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq27_0 g
  · exact sq27_1 g
  · exact sq27_2 g
  · exact sq27_3 g

lemma anti27 : ∀ i l, i < l → ∀ g, corr rows27 i l g + corr rows27 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti27_01 g
  · exact anti27_02 g
  · exact anti27_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti27_12 g
  · exact anti27_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti27_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table27 : HasWeak ![7, 61, 0, 0] :=
  ⟨ZMod 21, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows27 ![7, 61, 0, 0] ent27 disj27 sq27 anti27⟩⟩

end OD4.Two
