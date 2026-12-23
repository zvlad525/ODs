import OD4.Two.SmallList

/-! A table with 2 rows over `Z_21`: type `(22, 39)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows05 : Fin 4 → Fin 4 → List (ZMod 21 × ℤ) :=
  ![![[(7, 1), (10, 1), (13, 1), (19, 1)], [(2, -1), (5, 1), (7, 1), (8, -1), (11, -1), (17, 1), (20, 1)], [(1, 1), (4, 1), (10, -1), (13, -1), (14, -1), (16, 1), (19, -1)], [(5, -1), (14, 1), (17, -1), (20, -1)]],
    ![[(3, 1), (5, 1), (6, 1), (9, -1), (12, 1), (14, -1), (15, -1), (17, 1), (18, -1), (20, 1)], [(1, 1), (4, 1), (10, -1), (13, -1), (14, -1), (16, 1), (19, -1)], [(2, 1), (5, -1), (8, 1), (9, -1), (11, 1), (15, -1), (17, -1), (18, -1), (20, -1)], [(0, -1), (1, 1), (3, 1), (4, 1), (6, 1), (9, 1), (10, -1), (12, 1), (13, -1), (15, 1), (16, 1), (18, 1), (19, -1)]],
    ![[], [], [], []],
    ![[], [], [], []]]

lemma ent05 : ∀ i j g, ofList (rows05 i j) g = 0 ∨ ofList (rows05 i j) g = 1
    ∨ ofList (rows05 i j) g = -1 := by
  decide +kernel

lemma disj05 : ∀ i l j, i ≠ l → ∀ g, ofList (rows05 i j) g = 0 ∨ ofList (rows05 l j) g = 0 := by
  decide +kernel

lemma sq05_0_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows05 0 0 g = if g = 0 then ((22 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq05_0_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows05 0 0 g = if g = 0 then ((22 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq05_0_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows05 0 0 g = if g = 0 then ((22 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq05_0 : ∀ g : ZMod 21, corr rows05 0 0 g = if g = 0 then ((22 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq05_0_0 g h
  · exact sq05_0_1 g h
  · exact sq05_0_2 g h

lemma sq05_1_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows05 1 1 g = if g = 0 then ((39 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq05_1_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows05 1 1 g = if g = 0 then ((39 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq05_1_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows05 1 1 g = if g = 0 then ((39 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq05_1 : ∀ g : ZMod 21, corr rows05 1 1 g = if g = 0 then ((39 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq05_1_0 g h
  · exact sq05_1_1 g h
  · exact sq05_1_2 g h

lemma sq05_2 : ∀ g : ZMod 21, corr rows05 2 2 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq05_3 : ∀ g : ZMod 21, corr rows05 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti05_01_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows05 0 1 g + corr rows05 1 0 g = 0 := by
  decide +kernel

lemma anti05_01_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows05 0 1 g + corr rows05 1 0 g = 0 := by
  decide +kernel

lemma anti05_01_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows05 0 1 g + corr rows05 1 0 g = 0 := by
  decide +kernel

lemma anti05_01 : ∀ g : ZMod 21, corr rows05 0 1 g + corr rows05 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti05_01_0 g h
  · exact anti05_01_1 g h
  · exact anti05_01_2 g h

lemma anti05_02 : ∀ g : ZMod 21, corr rows05 0 2 g + corr rows05 2 0 g = 0 := by
  decide +kernel

lemma anti05_03 : ∀ g : ZMod 21, corr rows05 0 3 g + corr rows05 3 0 g = 0 := by
  decide +kernel

lemma anti05_12 : ∀ g : ZMod 21, corr rows05 1 2 g + corr rows05 2 1 g = 0 := by
  decide +kernel

lemma anti05_13 : ∀ g : ZMod 21, corr rows05 1 3 g + corr rows05 3 1 g = 0 := by
  decide +kernel

lemma anti05_23 : ∀ g : ZMod 21, corr rows05 2 3 g + corr rows05 3 2 g = 0 := by
  decide +kernel

lemma sq05 : ∀ i g, corr rows05 i i g = if g = 0 then (((![22, 39, 0, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq05_0 g
  · exact sq05_1 g
  · exact sq05_2 g
  · exact sq05_3 g

lemma anti05 : ∀ i l, i < l → ∀ g, corr rows05 i l g + corr rows05 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti05_01 g
  · exact anti05_02 g
  · exact anti05_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti05_12 g
  · exact anti05_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti05_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table05 : HasWeak ![22, 39, 0, 0] :=
  ⟨ZMod 21, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows05 ![22, 39, 0, 0] ent05 disj05 sq05 anti05⟩⟩

end OD4.Two
