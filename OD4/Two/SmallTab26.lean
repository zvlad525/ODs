import OD4.Two.SmallList

/-! A table with 2 rows over `Z_21`: type `(7, 46)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows26 : Fin 4 → Fin 4 → List (ZMod 21 × ℤ) :=
  ![![[(5, 1), (14, -1), (17, 1), (20, 1)], [(7, -1)], [(14, 1)], [(14, 1)]],
    ![[(0, -1), (3, 1), (6, 1), (9, -1), (10, -1), (12, 1), (13, -1), (15, -1), (18, -1), (19, -1)], [(1, 1), (2, 1), (4, 1), (5, -1), (8, 1), (10, -1), (11, 1), (13, -1), (14, -1), (16, 1), (17, -1), (19, -1), (20, -1)], [(0, -1), (1, 1), (4, 1), (5, 1), (9, 1), (10, -1), (13, -1), (15, 1), (16, 1), (17, 1), (18, 1), (19, -1), (20, 1)], [(1, 1), (2, -1), (4, 1), (7, -1), (8, -1), (9, 1), (11, -1), (15, 1), (16, 1), (18, 1)]],
    ![[], [], [], []],
    ![[], [], [], []]]

lemma ent26 : ∀ i j g, ofList (rows26 i j) g = 0 ∨ ofList (rows26 i j) g = 1
    ∨ ofList (rows26 i j) g = -1 := by
  decide +kernel

lemma disj26 : ∀ i l j, i ≠ l → ∀ g, ofList (rows26 i j) g = 0 ∨ ofList (rows26 l j) g = 0 := by
  decide +kernel

lemma sq26_0_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows26 0 0 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq26_0_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows26 0 0 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq26_0_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows26 0 0 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq26_0 : ∀ g : ZMod 21, corr rows26 0 0 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq26_0_0 g h
  · exact sq26_0_1 g h
  · exact sq26_0_2 g h

lemma sq26_1_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows26 1 1 g = if g = 0 then ((46 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq26_1_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows26 1 1 g = if g = 0 then ((46 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq26_1_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows26 1 1 g = if g = 0 then ((46 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq26_1 : ∀ g : ZMod 21, corr rows26 1 1 g = if g = 0 then ((46 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq26_1_0 g h
  · exact sq26_1_1 g h
  · exact sq26_1_2 g h

lemma sq26_2 : ∀ g : ZMod 21, corr rows26 2 2 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq26_3 : ∀ g : ZMod 21, corr rows26 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti26_01_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows26 0 1 g + corr rows26 1 0 g = 0 := by
  decide +kernel

lemma anti26_01_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows26 0 1 g + corr rows26 1 0 g = 0 := by
  decide +kernel

lemma anti26_01_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows26 0 1 g + corr rows26 1 0 g = 0 := by
  decide +kernel

lemma anti26_01 : ∀ g : ZMod 21, corr rows26 0 1 g + corr rows26 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti26_01_0 g h
  · exact anti26_01_1 g h
  · exact anti26_01_2 g h

lemma anti26_02 : ∀ g : ZMod 21, corr rows26 0 2 g + corr rows26 2 0 g = 0 := by
  decide +kernel

lemma anti26_03 : ∀ g : ZMod 21, corr rows26 0 3 g + corr rows26 3 0 g = 0 := by
  decide +kernel

lemma anti26_12 : ∀ g : ZMod 21, corr rows26 1 2 g + corr rows26 2 1 g = 0 := by
  decide +kernel

lemma anti26_13 : ∀ g : ZMod 21, corr rows26 1 3 g + corr rows26 3 1 g = 0 := by
  decide +kernel

lemma anti26_23 : ∀ g : ZMod 21, corr rows26 2 3 g + corr rows26 3 2 g = 0 := by
  decide +kernel

lemma sq26 : ∀ i g, corr rows26 i i g = if g = 0 then (((![7, 46, 0, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq26_0 g
  · exact sq26_1 g
  · exact sq26_2 g
  · exact sq26_3 g

lemma anti26 : ∀ i l, i < l → ∀ g, corr rows26 i l g + corr rows26 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti26_01 g
  · exact anti26_02 g
  · exact anti26_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti26_12 g
  · exact anti26_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti26_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table26 : HasWeak ![7, 46, 0, 0] :=
  ⟨ZMod 21, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows26 ![7, 46, 0, 0] ent26 disj26 sq26 anti26⟩⟩

end OD4.Two
