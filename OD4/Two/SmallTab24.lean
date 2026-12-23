import OD4.Two.SmallList

/-! A table with 2 rows over `Z_31`: type `(39, 46)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows24 : Fin 4 → Fin 4 → List (ZMod 31 × ℤ) :=
  ![![[(0, 1), (3, -1), (4, 1), (7, 1), (13, -1), (15, -1), (20, 1)], [(2, 1), (8, -1), (9, -1), (10, 1), (11, 1), (14, -1), (19, 1), (24, 1), (27, 1)], [(0, 1), (1, -1), (2, 1), (4, -1), (5, -1), (7, -1), (10, 1), (17, -1), (19, 1), (20, -1), (22, -1), (23, -1), (25, -1)], [(0, -1), (1, 1), (5, 1), (8, 1), (9, 1), (14, 1), (17, -1), (22, -1), (23, -1), (25, 1)]],
    ![[(6, -1), (8, 1), (9, 1), (11, -1), (12, 1), (14, 1), (21, 1), (24, -1), (26, -1), (27, -1), (29, 1), (30, -1)], [(0, 1), (1, 1), (5, 1), (6, -1), (25, 1), (26, -1), (30, -1)], [(3, 1), (8, -1), (9, -1), (12, 1), (13, 1), (14, -1), (15, 1), (21, 1), (29, 1)], [(2, 1), (3, 1), (4, 1), (6, -1), (7, 1), (10, 1), (11, -1), (12, 1), (13, 1), (15, 1), (19, 1), (20, 1), (21, 1), (24, -1), (26, -1), (27, -1), (29, 1), (30, -1)]],
    ![[], [], [], []],
    ![[], [], [], []]]

lemma ent24 : ∀ i j g, ofList (rows24 i j) g = 0 ∨ ofList (rows24 i j) g = 1
    ∨ ofList (rows24 i j) g = -1 := by
  decide +kernel

lemma disj24 : ∀ i l j, i ≠ l → ∀ g, ofList (rows24 i j) g = 0 ∨ ofList (rows24 l j) g = 0 := by
  decide +kernel

lemma sq24_0_0 : ∀ g : ZMod 31, g.val / 8 = 0 →
    corr rows24 0 0 g = if g = 0 then ((39 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq24_0_1 : ∀ g : ZMod 31, g.val / 8 = 1 →
    corr rows24 0 0 g = if g = 0 then ((39 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq24_0_2 : ∀ g : ZMod 31, g.val / 8 = 2 →
    corr rows24 0 0 g = if g = 0 then ((39 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq24_0_3 : ∀ g : ZMod 31, g.val / 8 = 3 →
    corr rows24 0 0 g = if g = 0 then ((39 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq24_0 : ∀ g : ZMod 31, corr rows24 0 0 g = if g = 0 then ((39 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 4 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq24_0_0 g h
  · exact sq24_0_1 g h
  · exact sq24_0_2 g h
  · exact sq24_0_3 g h

lemma sq24_1_0 : ∀ g : ZMod 31, g.val / 8 = 0 →
    corr rows24 1 1 g = if g = 0 then ((46 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq24_1_1 : ∀ g : ZMod 31, g.val / 8 = 1 →
    corr rows24 1 1 g = if g = 0 then ((46 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq24_1_2 : ∀ g : ZMod 31, g.val / 8 = 2 →
    corr rows24 1 1 g = if g = 0 then ((46 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq24_1_3 : ∀ g : ZMod 31, g.val / 8 = 3 →
    corr rows24 1 1 g = if g = 0 then ((46 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq24_1 : ∀ g : ZMod 31, corr rows24 1 1 g = if g = 0 then ((46 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 4 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq24_1_0 g h
  · exact sq24_1_1 g h
  · exact sq24_1_2 g h
  · exact sq24_1_3 g h

lemma sq24_2 : ∀ g : ZMod 31, corr rows24 2 2 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq24_3 : ∀ g : ZMod 31, corr rows24 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti24_01_0 : ∀ g : ZMod 31, g.val / 8 = 0 →
    corr rows24 0 1 g + corr rows24 1 0 g = 0 := by
  decide +kernel

lemma anti24_01_1 : ∀ g : ZMod 31, g.val / 8 = 1 →
    corr rows24 0 1 g + corr rows24 1 0 g = 0 := by
  decide +kernel

lemma anti24_01_2 : ∀ g : ZMod 31, g.val / 8 = 2 →
    corr rows24 0 1 g + corr rows24 1 0 g = 0 := by
  decide +kernel

lemma anti24_01_3 : ∀ g : ZMod 31, g.val / 8 = 3 →
    corr rows24 0 1 g + corr rows24 1 0 g = 0 := by
  decide +kernel

lemma anti24_01 : ∀ g : ZMod 31, corr rows24 0 1 g + corr rows24 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 4 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti24_01_0 g h
  · exact anti24_01_1 g h
  · exact anti24_01_2 g h
  · exact anti24_01_3 g h

lemma anti24_02 : ∀ g : ZMod 31, corr rows24 0 2 g + corr rows24 2 0 g = 0 := by
  decide +kernel

lemma anti24_03 : ∀ g : ZMod 31, corr rows24 0 3 g + corr rows24 3 0 g = 0 := by
  decide +kernel

lemma anti24_12 : ∀ g : ZMod 31, corr rows24 1 2 g + corr rows24 2 1 g = 0 := by
  decide +kernel

lemma anti24_13 : ∀ g : ZMod 31, corr rows24 1 3 g + corr rows24 3 1 g = 0 := by
  decide +kernel

lemma anti24_23 : ∀ g : ZMod 31, corr rows24 2 3 g + corr rows24 3 2 g = 0 := by
  decide +kernel

lemma sq24 : ∀ i g, corr rows24 i i g = if g = 0 then (((![39, 46, 0, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq24_0 g
  · exact sq24_1 g
  · exact sq24_2 g
  · exact sq24_3 g

lemma anti24 : ∀ i l, i < l → ∀ g, corr rows24 i l g + corr rows24 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti24_01 g
  · exact anti24_02 g
  · exact anti24_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti24_12 g
  · exact anti24_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti24_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table24 : HasWeak ![39, 46, 0, 0] :=
  ⟨ZMod 31, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows24 ![39, 46, 0, 0] ent24 disj24 sq24 anti24⟩⟩

end OD4.Two
