import OD4.Two.SmallList

/-! A table with 3 rows over `Z_19`: type `(1, 11, 46)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows02 : Fin 4 → Fin 4 → List (ZMod 19 × ℤ) :=
  ![![[(0, 1)], [], [], []],
    ![[], [(10, 1), (13, 1), (15, 1)], [(0, -1), (8, -1), (10, 1), (12, -1), (13, 1), (15, 1), (18, -1)], [(0, -1)]],
    ![[(1, 1), (2, -1), (3, -1), (4, 1), (5, 1), (6, 1), (7, 1), (8, -1), (9, 1), (10, -1), (11, 1), (12, -1), (13, -1), (14, -1), (15, -1), (16, 1), (17, 1), (18, -1)], [(0, 1), (5, -1), (8, 1), (12, 1), (16, -1), (17, -1), (18, 1)], [(1, 1), (2, 1), (3, 1), (7, 1), (11, 1), (14, 1)], [(1, 1), (2, -1), (3, -1), (4, 1), (6, 1), (7, 1), (8, -1), (9, 1), (10, -1), (11, 1), (12, -1), (13, -1), (14, -1), (15, -1), (18, -1)]],
    ![[], [], [], []]]

lemma ent02 : ∀ i j g, ofList (rows02 i j) g = 0 ∨ ofList (rows02 i j) g = 1
    ∨ ofList (rows02 i j) g = -1 := by
  decide +kernel

lemma disj02 : ∀ i l j, i ≠ l → ∀ g, ofList (rows02 i j) g = 0 ∨ ofList (rows02 l j) g = 0 := by
  decide +kernel

lemma sq02_0_0 : ∀ g : ZMod 19, g.val / 8 = 0 →
    corr rows02 0 0 g = if g = 0 then ((1 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq02_0_1 : ∀ g : ZMod 19, g.val / 8 = 1 →
    corr rows02 0 0 g = if g = 0 then ((1 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq02_0_2 : ∀ g : ZMod 19, g.val / 8 = 2 →
    corr rows02 0 0 g = if g = 0 then ((1 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq02_0 : ∀ g : ZMod 19, corr rows02 0 0 g = if g = 0 then ((1 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq02_0_0 g h
  · exact sq02_0_1 g h
  · exact sq02_0_2 g h

lemma sq02_1_0 : ∀ g : ZMod 19, g.val / 8 = 0 →
    corr rows02 1 1 g = if g = 0 then ((11 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq02_1_1 : ∀ g : ZMod 19, g.val / 8 = 1 →
    corr rows02 1 1 g = if g = 0 then ((11 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq02_1_2 : ∀ g : ZMod 19, g.val / 8 = 2 →
    corr rows02 1 1 g = if g = 0 then ((11 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq02_1 : ∀ g : ZMod 19, corr rows02 1 1 g = if g = 0 then ((11 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq02_1_0 g h
  · exact sq02_1_1 g h
  · exact sq02_1_2 g h

lemma sq02_2_0 : ∀ g : ZMod 19, g.val / 8 = 0 →
    corr rows02 2 2 g = if g = 0 then ((46 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq02_2_1 : ∀ g : ZMod 19, g.val / 8 = 1 →
    corr rows02 2 2 g = if g = 0 then ((46 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq02_2_2 : ∀ g : ZMod 19, g.val / 8 = 2 →
    corr rows02 2 2 g = if g = 0 then ((46 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq02_2 : ∀ g : ZMod 19, corr rows02 2 2 g = if g = 0 then ((46 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq02_2_0 g h
  · exact sq02_2_1 g h
  · exact sq02_2_2 g h

lemma sq02_3 : ∀ g : ZMod 19, corr rows02 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti02_01_0 : ∀ g : ZMod 19, g.val / 8 = 0 →
    corr rows02 0 1 g + corr rows02 1 0 g = 0 := by
  decide +kernel

lemma anti02_01_1 : ∀ g : ZMod 19, g.val / 8 = 1 →
    corr rows02 0 1 g + corr rows02 1 0 g = 0 := by
  decide +kernel

lemma anti02_01_2 : ∀ g : ZMod 19, g.val / 8 = 2 →
    corr rows02 0 1 g + corr rows02 1 0 g = 0 := by
  decide +kernel

lemma anti02_01 : ∀ g : ZMod 19, corr rows02 0 1 g + corr rows02 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti02_01_0 g h
  · exact anti02_01_1 g h
  · exact anti02_01_2 g h

lemma anti02_02_0 : ∀ g : ZMod 19, g.val / 8 = 0 →
    corr rows02 0 2 g + corr rows02 2 0 g = 0 := by
  decide +kernel

lemma anti02_02_1 : ∀ g : ZMod 19, g.val / 8 = 1 →
    corr rows02 0 2 g + corr rows02 2 0 g = 0 := by
  decide +kernel

lemma anti02_02_2 : ∀ g : ZMod 19, g.val / 8 = 2 →
    corr rows02 0 2 g + corr rows02 2 0 g = 0 := by
  decide +kernel

lemma anti02_02 : ∀ g : ZMod 19, corr rows02 0 2 g + corr rows02 2 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti02_02_0 g h
  · exact anti02_02_1 g h
  · exact anti02_02_2 g h

lemma anti02_03 : ∀ g : ZMod 19, corr rows02 0 3 g + corr rows02 3 0 g = 0 := by
  decide +kernel

lemma anti02_12_0 : ∀ g : ZMod 19, g.val / 8 = 0 →
    corr rows02 1 2 g + corr rows02 2 1 g = 0 := by
  decide +kernel

lemma anti02_12_1 : ∀ g : ZMod 19, g.val / 8 = 1 →
    corr rows02 1 2 g + corr rows02 2 1 g = 0 := by
  decide +kernel

lemma anti02_12_2 : ∀ g : ZMod 19, g.val / 8 = 2 →
    corr rows02 1 2 g + corr rows02 2 1 g = 0 := by
  decide +kernel

lemma anti02_12 : ∀ g : ZMod 19, corr rows02 1 2 g + corr rows02 2 1 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti02_12_0 g h
  · exact anti02_12_1 g h
  · exact anti02_12_2 g h

lemma anti02_13 : ∀ g : ZMod 19, corr rows02 1 3 g + corr rows02 3 1 g = 0 := by
  decide +kernel

lemma anti02_23 : ∀ g : ZMod 19, corr rows02 2 3 g + corr rows02 3 2 g = 0 := by
  decide +kernel

lemma sq02 : ∀ i g, corr rows02 i i g = if g = 0 then (((![1, 11, 46, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq02_0 g
  · exact sq02_1 g
  · exact sq02_2 g
  · exact sq02_3 g

lemma anti02 : ∀ i l, i < l → ∀ g, corr rows02 i l g + corr rows02 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti02_01 g
  · exact anti02_02 g
  · exact anti02_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti02_12 g
  · exact anti02_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti02_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table02 : HasWeak ![1, 11, 46, 0] :=
  ⟨ZMod 19, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows02 ![1, 11, 46, 0] ent02 disj02 sq02 anti02⟩⟩

end OD4.Two
