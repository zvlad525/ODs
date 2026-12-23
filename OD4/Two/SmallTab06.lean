import OD4.Two.SmallList

/-! A table with 2 rows over `Z_21`: type `(23, 26)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows06 : Fin 4 → Fin 4 → List (ZMod 21 × ℤ) :=
  ![![[(0, -1), (1, 1), (4, 1), (14, 1), (16, 1)], [(1, -1), (4, -1), (7, -1), (10, 1), (13, 1), (16, -1), (19, 1)], [(9, -1), (15, -1), (18, -1)], [(0, -1), (3, -1), (6, -1), (7, -1), (9, 1), (12, -1), (15, 1), (18, 1)]],
    ![[(3, -1), (6, -1), (9, 1), (12, -1), (15, 1), (18, 1)], [(0, 1)], [(2, 1), (5, -1), (8, 1), (10, -1), (11, 1), (13, -1), (17, -1), (19, -1), (20, -1)], [(1, 1), (4, 1), (5, 1), (10, -1), (13, -1), (14, 1), (16, 1), (17, 1), (19, -1), (20, 1)]],
    ![[], [], [], []],
    ![[], [], [], []]]

lemma ent06 : ∀ i j g, ofList (rows06 i j) g = 0 ∨ ofList (rows06 i j) g = 1
    ∨ ofList (rows06 i j) g = -1 := by
  decide +kernel

lemma disj06 : ∀ i l j, i ≠ l → ∀ g, ofList (rows06 i j) g = 0 ∨ ofList (rows06 l j) g = 0 := by
  decide +kernel

lemma sq06_0_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows06 0 0 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq06_0_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows06 0 0 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq06_0_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows06 0 0 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq06_0 : ∀ g : ZMod 21, corr rows06 0 0 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq06_0_0 g h
  · exact sq06_0_1 g h
  · exact sq06_0_2 g h

lemma sq06_1_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows06 1 1 g = if g = 0 then ((26 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq06_1_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows06 1 1 g = if g = 0 then ((26 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq06_1_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows06 1 1 g = if g = 0 then ((26 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq06_1 : ∀ g : ZMod 21, corr rows06 1 1 g = if g = 0 then ((26 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq06_1_0 g h
  · exact sq06_1_1 g h
  · exact sq06_1_2 g h

lemma sq06_2 : ∀ g : ZMod 21, corr rows06 2 2 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq06_3 : ∀ g : ZMod 21, corr rows06 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti06_01_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows06 0 1 g + corr rows06 1 0 g = 0 := by
  decide +kernel

lemma anti06_01_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows06 0 1 g + corr rows06 1 0 g = 0 := by
  decide +kernel

lemma anti06_01_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows06 0 1 g + corr rows06 1 0 g = 0 := by
  decide +kernel

lemma anti06_01 : ∀ g : ZMod 21, corr rows06 0 1 g + corr rows06 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti06_01_0 g h
  · exact anti06_01_1 g h
  · exact anti06_01_2 g h

lemma anti06_02 : ∀ g : ZMod 21, corr rows06 0 2 g + corr rows06 2 0 g = 0 := by
  decide +kernel

lemma anti06_03 : ∀ g : ZMod 21, corr rows06 0 3 g + corr rows06 3 0 g = 0 := by
  decide +kernel

lemma anti06_12 : ∀ g : ZMod 21, corr rows06 1 2 g + corr rows06 2 1 g = 0 := by
  decide +kernel

lemma anti06_13 : ∀ g : ZMod 21, corr rows06 1 3 g + corr rows06 3 1 g = 0 := by
  decide +kernel

lemma anti06_23 : ∀ g : ZMod 21, corr rows06 2 3 g + corr rows06 3 2 g = 0 := by
  decide +kernel

lemma sq06 : ∀ i g, corr rows06 i i g = if g = 0 then (((![23, 26, 0, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq06_0 g
  · exact sq06_1 g
  · exact sq06_2 g
  · exact sq06_3 g

lemma anti06 : ∀ i l, i < l → ∀ g, corr rows06 i l g + corr rows06 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti06_01 g
  · exact anti06_02 g
  · exact anti06_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti06_12 g
  · exact anti06_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti06_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table06 : HasWeak ![23, 26, 0, 0] :=
  ⟨ZMod 21, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows06 ![23, 26, 0, 0] ent06 disj06 sq06 anti06⟩⟩

end OD4.Two
