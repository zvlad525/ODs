import OD4.Two.SmallList

/-! A table with 2 rows over `Z_31`: type `(26, 47)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows11 : Fin 4 → Fin 4 → List (ZMod 31 × ℤ) :=
  ![![[(8, -1), (9, -1), (14, -1)], [(0, 1), (4, -1), (7, -1), (12, 1), (17, 1), (20, -1), (21, 1), (22, 1), (23, 1), (29, 1)], [(0, 1), (2, -1), (3, 1), (10, -1), (13, 1), (15, 1), (19, -1)], [(1, -1), (5, -1), (11, 1), (24, 1), (25, -1), (27, 1)]],
    ![[(0, 1), (2, -1), (6, -1), (10, -1), (12, -1), (17, 1), (19, -1), (21, -1), (22, 1), (23, 1), (26, -1), (29, -1), (30, -1)], [(6, 1), (8, -1), (9, -1), (11, -1), (14, -1), (24, -1), (26, 1), (27, -1), (30, 1)], [(8, -1), (9, -1), (11, -1), (14, -1), (17, 1), (22, 1), (23, 1), (24, -1), (27, -1)], [(0, 1), (3, 1), (6, -1), (12, 1), (13, 1), (15, 1), (16, -1), (17, -1), (18, -1), (21, 1), (22, -1), (23, -1), (26, -1), (28, -1), (29, 1), (30, -1)]],
    ![[], [], [], []],
    ![[], [], [], []]]

lemma ent11 : ∀ i j g, ofList (rows11 i j) g = 0 ∨ ofList (rows11 i j) g = 1
    ∨ ofList (rows11 i j) g = -1 := by
  decide +kernel

lemma disj11 : ∀ i l j, i ≠ l → ∀ g, ofList (rows11 i j) g = 0 ∨ ofList (rows11 l j) g = 0 := by
  decide +kernel

lemma sq11_0_0 : ∀ g : ZMod 31, g.val / 8 = 0 →
    corr rows11 0 0 g = if g = 0 then ((26 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq11_0_1 : ∀ g : ZMod 31, g.val / 8 = 1 →
    corr rows11 0 0 g = if g = 0 then ((26 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq11_0_2 : ∀ g : ZMod 31, g.val / 8 = 2 →
    corr rows11 0 0 g = if g = 0 then ((26 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq11_0_3 : ∀ g : ZMod 31, g.val / 8 = 3 →
    corr rows11 0 0 g = if g = 0 then ((26 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq11_0 : ∀ g : ZMod 31, corr rows11 0 0 g = if g = 0 then ((26 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 4 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq11_0_0 g h
  · exact sq11_0_1 g h
  · exact sq11_0_2 g h
  · exact sq11_0_3 g h

lemma sq11_1_0 : ∀ g : ZMod 31, g.val / 8 = 0 →
    corr rows11 1 1 g = if g = 0 then ((47 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq11_1_1 : ∀ g : ZMod 31, g.val / 8 = 1 →
    corr rows11 1 1 g = if g = 0 then ((47 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq11_1_2 : ∀ g : ZMod 31, g.val / 8 = 2 →
    corr rows11 1 1 g = if g = 0 then ((47 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq11_1_3 : ∀ g : ZMod 31, g.val / 8 = 3 →
    corr rows11 1 1 g = if g = 0 then ((47 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq11_1 : ∀ g : ZMod 31, corr rows11 1 1 g = if g = 0 then ((47 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 4 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq11_1_0 g h
  · exact sq11_1_1 g h
  · exact sq11_1_2 g h
  · exact sq11_1_3 g h

lemma sq11_2 : ∀ g : ZMod 31, corr rows11 2 2 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq11_3 : ∀ g : ZMod 31, corr rows11 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti11_01_0 : ∀ g : ZMod 31, g.val / 8 = 0 →
    corr rows11 0 1 g + corr rows11 1 0 g = 0 := by
  decide +kernel

lemma anti11_01_1 : ∀ g : ZMod 31, g.val / 8 = 1 →
    corr rows11 0 1 g + corr rows11 1 0 g = 0 := by
  decide +kernel

lemma anti11_01_2 : ∀ g : ZMod 31, g.val / 8 = 2 →
    corr rows11 0 1 g + corr rows11 1 0 g = 0 := by
  decide +kernel

lemma anti11_01_3 : ∀ g : ZMod 31, g.val / 8 = 3 →
    corr rows11 0 1 g + corr rows11 1 0 g = 0 := by
  decide +kernel

lemma anti11_01 : ∀ g : ZMod 31, corr rows11 0 1 g + corr rows11 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 4 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti11_01_0 g h
  · exact anti11_01_1 g h
  · exact anti11_01_2 g h
  · exact anti11_01_3 g h

lemma anti11_02 : ∀ g : ZMod 31, corr rows11 0 2 g + corr rows11 2 0 g = 0 := by
  decide +kernel

lemma anti11_03 : ∀ g : ZMod 31, corr rows11 0 3 g + corr rows11 3 0 g = 0 := by
  decide +kernel

lemma anti11_12 : ∀ g : ZMod 31, corr rows11 1 2 g + corr rows11 2 1 g = 0 := by
  decide +kernel

lemma anti11_13 : ∀ g : ZMod 31, corr rows11 1 3 g + corr rows11 3 1 g = 0 := by
  decide +kernel

lemma anti11_23 : ∀ g : ZMod 31, corr rows11 2 3 g + corr rows11 3 2 g = 0 := by
  decide +kernel

lemma sq11 : ∀ i g, corr rows11 i i g = if g = 0 then (((![26, 47, 0, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq11_0 g
  · exact sq11_1 g
  · exact sq11_2 g
  · exact sq11_3 g

lemma anti11 : ∀ i l, i < l → ∀ g, corr rows11 i l g + corr rows11 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti11_01 g
  · exact anti11_02 g
  · exact anti11_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti11_12 g
  · exact anti11_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti11_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table11 : HasWeak ![26, 47, 0, 0] :=
  ⟨ZMod 31, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows11 ![26, 47, 0, 0] ent11 disj11 sq11 anti11⟩⟩

end OD4.Two
