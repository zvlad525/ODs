import OD4.Two.SmallList

/-! A table with 2 rows over `Z_31`: type `(39, 43)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows23 : Fin 4 → Fin 4 → List (ZMod 31 × ℤ) :=
  ![![[(8, 1), (9, 1), (14, 1)], [(0, -1), (1, 1), (5, 1), (6, -1), (11, 1), (17, -1), (22, -1), (23, -1), (24, 1), (25, 1), (26, -1), (27, 1), (30, -1)], [(0, -1), (4, 1), (7, 1), (12, -1), (16, 1), (18, 1), (20, 1), (21, -1), (28, 1), (29, -1)], [(0, 1), (1, 1), (4, -1), (5, 1), (7, -1), (8, -1), (9, -1), (14, -1), (17, -1), (20, -1), (22, -1), (23, -1), (25, 1)]],
    ![[(0, -1), (12, -1), (16, -1), (17, 1), (18, -1), (21, -1), (22, 1), (23, 1), (28, -1), (29, -1)], [(2, -1), (8, -1), (9, -1), (10, -1), (12, 1), (14, -1), (19, -1), (21, 1), (29, 1)], [(1, 1), (2, -1), (5, 1), (6, -1), (8, -1), (9, -1), (10, -1), (14, -1), (17, 1), (19, -1), (22, 1), (23, 1), (25, 1), (26, -1), (30, -1)], [(11, 1), (12, -1), (16, -1), (18, -1), (21, -1), (24, 1), (27, 1), (28, -1), (29, -1)]],
    ![[], [], [], []],
    ![[], [], [], []]]

lemma ent23 : ∀ i j g, ofList (rows23 i j) g = 0 ∨ ofList (rows23 i j) g = 1
    ∨ ofList (rows23 i j) g = -1 := by
  decide +kernel

lemma disj23 : ∀ i l j, i ≠ l → ∀ g, ofList (rows23 i j) g = 0 ∨ ofList (rows23 l j) g = 0 := by
  decide +kernel

lemma sq23_0_0 : ∀ g : ZMod 31, g.val / 8 = 0 →
    corr rows23 0 0 g = if g = 0 then ((39 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq23_0_1 : ∀ g : ZMod 31, g.val / 8 = 1 →
    corr rows23 0 0 g = if g = 0 then ((39 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq23_0_2 : ∀ g : ZMod 31, g.val / 8 = 2 →
    corr rows23 0 0 g = if g = 0 then ((39 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq23_0_3 : ∀ g : ZMod 31, g.val / 8 = 3 →
    corr rows23 0 0 g = if g = 0 then ((39 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq23_0 : ∀ g : ZMod 31, corr rows23 0 0 g = if g = 0 then ((39 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 4 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq23_0_0 g h
  · exact sq23_0_1 g h
  · exact sq23_0_2 g h
  · exact sq23_0_3 g h

lemma sq23_1_0 : ∀ g : ZMod 31, g.val / 8 = 0 →
    corr rows23 1 1 g = if g = 0 then ((43 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq23_1_1 : ∀ g : ZMod 31, g.val / 8 = 1 →
    corr rows23 1 1 g = if g = 0 then ((43 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq23_1_2 : ∀ g : ZMod 31, g.val / 8 = 2 →
    corr rows23 1 1 g = if g = 0 then ((43 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq23_1_3 : ∀ g : ZMod 31, g.val / 8 = 3 →
    corr rows23 1 1 g = if g = 0 then ((43 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq23_1 : ∀ g : ZMod 31, corr rows23 1 1 g = if g = 0 then ((43 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 4 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq23_1_0 g h
  · exact sq23_1_1 g h
  · exact sq23_1_2 g h
  · exact sq23_1_3 g h

lemma sq23_2 : ∀ g : ZMod 31, corr rows23 2 2 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq23_3 : ∀ g : ZMod 31, corr rows23 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti23_01_0 : ∀ g : ZMod 31, g.val / 8 = 0 →
    corr rows23 0 1 g + corr rows23 1 0 g = 0 := by
  decide +kernel

lemma anti23_01_1 : ∀ g : ZMod 31, g.val / 8 = 1 →
    corr rows23 0 1 g + corr rows23 1 0 g = 0 := by
  decide +kernel

lemma anti23_01_2 : ∀ g : ZMod 31, g.val / 8 = 2 →
    corr rows23 0 1 g + corr rows23 1 0 g = 0 := by
  decide +kernel

lemma anti23_01_3 : ∀ g : ZMod 31, g.val / 8 = 3 →
    corr rows23 0 1 g + corr rows23 1 0 g = 0 := by
  decide +kernel

lemma anti23_01 : ∀ g : ZMod 31, corr rows23 0 1 g + corr rows23 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 4 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti23_01_0 g h
  · exact anti23_01_1 g h
  · exact anti23_01_2 g h
  · exact anti23_01_3 g h

lemma anti23_02 : ∀ g : ZMod 31, corr rows23 0 2 g + corr rows23 2 0 g = 0 := by
  decide +kernel

lemma anti23_03 : ∀ g : ZMod 31, corr rows23 0 3 g + corr rows23 3 0 g = 0 := by
  decide +kernel

lemma anti23_12 : ∀ g : ZMod 31, corr rows23 1 2 g + corr rows23 2 1 g = 0 := by
  decide +kernel

lemma anti23_13 : ∀ g : ZMod 31, corr rows23 1 3 g + corr rows23 3 1 g = 0 := by
  decide +kernel

lemma anti23_23 : ∀ g : ZMod 31, corr rows23 2 3 g + corr rows23 3 2 g = 0 := by
  decide +kernel

lemma sq23 : ∀ i g, corr rows23 i i g = if g = 0 then (((![39, 43, 0, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq23_0 g
  · exact sq23_1 g
  · exact sq23_2 g
  · exact sq23_3 g

lemma anti23 : ∀ i l, i < l → ∀ g, corr rows23 i l g + corr rows23 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti23_01 g
  · exact anti23_02 g
  · exact anti23_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti23_12 g
  · exact anti23_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti23_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table23 : HasWeak ![39, 43, 0, 0] :=
  ⟨ZMod 31, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows23 ![39, 43, 0, 0] ent23 disj23 sq23 anti23⟩⟩

end OD4.Two
