import OD4.Two.SmallList

/-! A table with 2 rows over `Z_21`: type `(30, 37)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows19 : Fin 4 → Fin 4 → List (ZMod 21 × ℤ) :=
  ![![[(2, 1), (8, 1), (11, 1), (14, -1)], [(2, -1), (3, 1), (6, 1), (8, -1), (9, -1), (11, -1), (12, 1), (15, -1), (18, -1)], [(1, -1), (4, -1), (7, 1), (10, 1), (13, 1), (16, -1), (19, 1)], [(2, -1), (5, 1), (7, -1), (8, -1), (10, -1), (11, -1), (13, -1), (17, 1), (19, -1), (20, 1)]],
    ![[(0, -1), (3, 1), (5, -1), (6, 1), (9, -1), (10, 1), (12, 1), (13, 1), (15, -1), (17, -1), (18, -1), (19, 1), (20, -1)], [(0, 1), (5, 1), (7, 1), (14, -1), (17, 1), (20, 1)], [(0, -1), (3, -1), (6, -1), (9, 1), (12, -1), (14, -1), (15, 1), (18, 1)], [(0, -1), (1, -1), (3, 1), (4, -1), (6, 1), (9, -1), (12, 1), (15, -1), (16, -1), (18, -1)]],
    ![[], [], [], []],
    ![[], [], [], []]]

lemma ent19 : ∀ i j g, ofList (rows19 i j) g = 0 ∨ ofList (rows19 i j) g = 1
    ∨ ofList (rows19 i j) g = -1 := by
  decide +kernel

lemma disj19 : ∀ i l j, i ≠ l → ∀ g, ofList (rows19 i j) g = 0 ∨ ofList (rows19 l j) g = 0 := by
  decide +kernel

lemma sq19_0_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows19 0 0 g = if g = 0 then ((30 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq19_0_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows19 0 0 g = if g = 0 then ((30 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq19_0_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows19 0 0 g = if g = 0 then ((30 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq19_0 : ∀ g : ZMod 21, corr rows19 0 0 g = if g = 0 then ((30 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq19_0_0 g h
  · exact sq19_0_1 g h
  · exact sq19_0_2 g h

lemma sq19_1_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows19 1 1 g = if g = 0 then ((37 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq19_1_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows19 1 1 g = if g = 0 then ((37 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq19_1_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows19 1 1 g = if g = 0 then ((37 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq19_1 : ∀ g : ZMod 21, corr rows19 1 1 g = if g = 0 then ((37 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq19_1_0 g h
  · exact sq19_1_1 g h
  · exact sq19_1_2 g h

lemma sq19_2 : ∀ g : ZMod 21, corr rows19 2 2 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq19_3 : ∀ g : ZMod 21, corr rows19 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti19_01_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows19 0 1 g + corr rows19 1 0 g = 0 := by
  decide +kernel

lemma anti19_01_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows19 0 1 g + corr rows19 1 0 g = 0 := by
  decide +kernel

lemma anti19_01_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows19 0 1 g + corr rows19 1 0 g = 0 := by
  decide +kernel

lemma anti19_01 : ∀ g : ZMod 21, corr rows19 0 1 g + corr rows19 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti19_01_0 g h
  · exact anti19_01_1 g h
  · exact anti19_01_2 g h

lemma anti19_02 : ∀ g : ZMod 21, corr rows19 0 2 g + corr rows19 2 0 g = 0 := by
  decide +kernel

lemma anti19_03 : ∀ g : ZMod 21, corr rows19 0 3 g + corr rows19 3 0 g = 0 := by
  decide +kernel

lemma anti19_12 : ∀ g : ZMod 21, corr rows19 1 2 g + corr rows19 2 1 g = 0 := by
  decide +kernel

lemma anti19_13 : ∀ g : ZMod 21, corr rows19 1 3 g + corr rows19 3 1 g = 0 := by
  decide +kernel

lemma anti19_23 : ∀ g : ZMod 21, corr rows19 2 3 g + corr rows19 3 2 g = 0 := by
  decide +kernel

lemma sq19 : ∀ i g, corr rows19 i i g = if g = 0 then (((![30, 37, 0, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq19_0 g
  · exact sq19_1 g
  · exact sq19_2 g
  · exact sq19_3 g

lemma anti19 : ∀ i l, i < l → ∀ g, corr rows19 i l g + corr rows19 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti19_01 g
  · exact anti19_02 g
  · exact anti19_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti19_12 g
  · exact anti19_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti19_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table19 : HasWeak ![30, 37, 0, 0] :=
  ⟨ZMod 21, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows19 ![30, 37, 0, 0] ent19 disj19 sq19 anti19⟩⟩

end OD4.Two
