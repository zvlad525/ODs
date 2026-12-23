import OD4.Two.SmallList

/-! A table with 2 rows over `Z_21`: type `(23, 39)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows08 : Fin 4 → Fin 4 → List (ZMod 21 × ℤ) :=
  ![![[(2, 1), (5, -1), (8, 1), (9, 1), (11, 1), (15, 1), (17, -1), (18, 1), (20, -1)], [(7, -1), (10, 1), (13, 1), (19, 1)], [(0, -1)], [(2, -1), (5, 1), (8, -1), (9, 1), (11, -1), (15, 1), (17, 1), (18, 1), (20, 1)]],
    ![[(0, -1), (14, -1)], [(2, 1), (3, 1), (5, -1), (6, 1), (8, 1), (9, -1), (11, 1), (12, 1), (14, 1), (15, -1), (17, -1), (18, -1), (20, -1)], [(1, -1), (2, 1), (3, 1), (4, -1), (5, 1), (6, 1), (8, 1), (9, -1), (10, 1), (11, 1), (12, 1), (13, 1), (14, -1), (15, -1), (16, -1), (17, 1), (18, -1), (19, 1), (20, 1)], [(0, 1), (1, 1), (4, 1), (14, -1), (16, 1)]],
    ![[], [], [], []],
    ![[], [], [], []]]

lemma ent08 : ∀ i j g, ofList (rows08 i j) g = 0 ∨ ofList (rows08 i j) g = 1
    ∨ ofList (rows08 i j) g = -1 := by
  decide +kernel

lemma disj08 : ∀ i l j, i ≠ l → ∀ g, ofList (rows08 i j) g = 0 ∨ ofList (rows08 l j) g = 0 := by
  decide +kernel

lemma sq08_0_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows08 0 0 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq08_0_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows08 0 0 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq08_0_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows08 0 0 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq08_0 : ∀ g : ZMod 21, corr rows08 0 0 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq08_0_0 g h
  · exact sq08_0_1 g h
  · exact sq08_0_2 g h

lemma sq08_1_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows08 1 1 g = if g = 0 then ((39 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq08_1_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows08 1 1 g = if g = 0 then ((39 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq08_1_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows08 1 1 g = if g = 0 then ((39 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq08_1 : ∀ g : ZMod 21, corr rows08 1 1 g = if g = 0 then ((39 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq08_1_0 g h
  · exact sq08_1_1 g h
  · exact sq08_1_2 g h

lemma sq08_2 : ∀ g : ZMod 21, corr rows08 2 2 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq08_3 : ∀ g : ZMod 21, corr rows08 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti08_01_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows08 0 1 g + corr rows08 1 0 g = 0 := by
  decide +kernel

lemma anti08_01_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows08 0 1 g + corr rows08 1 0 g = 0 := by
  decide +kernel

lemma anti08_01_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows08 0 1 g + corr rows08 1 0 g = 0 := by
  decide +kernel

lemma anti08_01 : ∀ g : ZMod 21, corr rows08 0 1 g + corr rows08 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti08_01_0 g h
  · exact anti08_01_1 g h
  · exact anti08_01_2 g h

lemma anti08_02 : ∀ g : ZMod 21, corr rows08 0 2 g + corr rows08 2 0 g = 0 := by
  decide +kernel

lemma anti08_03 : ∀ g : ZMod 21, corr rows08 0 3 g + corr rows08 3 0 g = 0 := by
  decide +kernel

lemma anti08_12 : ∀ g : ZMod 21, corr rows08 1 2 g + corr rows08 2 1 g = 0 := by
  decide +kernel

lemma anti08_13 : ∀ g : ZMod 21, corr rows08 1 3 g + corr rows08 3 1 g = 0 := by
  decide +kernel

lemma anti08_23 : ∀ g : ZMod 21, corr rows08 2 3 g + corr rows08 3 2 g = 0 := by
  decide +kernel

lemma sq08 : ∀ i g, corr rows08 i i g = if g = 0 then (((![23, 39, 0, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq08_0 g
  · exact sq08_1 g
  · exact sq08_2 g
  · exact sq08_3 g

lemma anti08 : ∀ i l, i < l → ∀ g, corr rows08 i l g + corr rows08 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti08_01 g
  · exact anti08_02 g
  · exact anti08_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti08_12 g
  · exact anti08_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti08_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table08 : HasWeak ![23, 39, 0, 0] :=
  ⟨ZMod 21, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows08 ![23, 39, 0, 0] ent08 disj08 sq08 anti08⟩⟩

end OD4.Two
