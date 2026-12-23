import OD4.Two.SmallList

/-! A table with 2 rows over `Z_21`: type `(31, 34)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows21 : Fin 4 → Fin 4 → List (ZMod 21 × ℤ) :=
  ![![[(1, -1), (4, -1), (7, -1), (10, 1), (13, 1), (16, -1), (19, 1)], [(3, -1), (6, -1), (7, 1), (12, -1)], [(1, -1), (2, 1), (3, 1), (4, -1), (6, 1), (7, -1), (8, 1), (10, 1), (11, 1), (12, 1), (13, 1), (16, -1), (19, 1)], [(2, 1), (5, -1), (7, 1), (8, 1), (11, 1), (17, -1), (20, -1)]],
    ![[(2, -1), (5, 1), (8, -1), (11, -1), (14, 1), (17, 1), (20, 1)], [(0, 1), (1, -1), (2, 1), (4, -1), (8, 1), (10, 1), (11, 1), (13, 1), (16, -1), (19, 1)], [(0, 1), (5, 1), (9, -1), (15, -1), (17, 1), (18, -1), (20, 1)], [(1, -1), (3, 1), (4, -1), (6, 1), (10, 1), (12, 1), (13, 1), (14, 1), (16, -1), (19, 1)]],
    ![[], [], [], []],
    ![[], [], [], []]]

lemma ent21 : ∀ i j g, ofList (rows21 i j) g = 0 ∨ ofList (rows21 i j) g = 1
    ∨ ofList (rows21 i j) g = -1 := by
  decide +kernel

lemma disj21 : ∀ i l j, i ≠ l → ∀ g, ofList (rows21 i j) g = 0 ∨ ofList (rows21 l j) g = 0 := by
  decide +kernel

lemma sq21_0_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows21 0 0 g = if g = 0 then ((31 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq21_0_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows21 0 0 g = if g = 0 then ((31 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq21_0_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows21 0 0 g = if g = 0 then ((31 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq21_0 : ∀ g : ZMod 21, corr rows21 0 0 g = if g = 0 then ((31 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq21_0_0 g h
  · exact sq21_0_1 g h
  · exact sq21_0_2 g h

lemma sq21_1_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows21 1 1 g = if g = 0 then ((34 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq21_1_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows21 1 1 g = if g = 0 then ((34 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq21_1_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows21 1 1 g = if g = 0 then ((34 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq21_1 : ∀ g : ZMod 21, corr rows21 1 1 g = if g = 0 then ((34 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq21_1_0 g h
  · exact sq21_1_1 g h
  · exact sq21_1_2 g h

lemma sq21_2 : ∀ g : ZMod 21, corr rows21 2 2 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq21_3 : ∀ g : ZMod 21, corr rows21 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti21_01_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows21 0 1 g + corr rows21 1 0 g = 0 := by
  decide +kernel

lemma anti21_01_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows21 0 1 g + corr rows21 1 0 g = 0 := by
  decide +kernel

lemma anti21_01_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows21 0 1 g + corr rows21 1 0 g = 0 := by
  decide +kernel

lemma anti21_01 : ∀ g : ZMod 21, corr rows21 0 1 g + corr rows21 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti21_01_0 g h
  · exact anti21_01_1 g h
  · exact anti21_01_2 g h

lemma anti21_02 : ∀ g : ZMod 21, corr rows21 0 2 g + corr rows21 2 0 g = 0 := by
  decide +kernel

lemma anti21_03 : ∀ g : ZMod 21, corr rows21 0 3 g + corr rows21 3 0 g = 0 := by
  decide +kernel

lemma anti21_12 : ∀ g : ZMod 21, corr rows21 1 2 g + corr rows21 2 1 g = 0 := by
  decide +kernel

lemma anti21_13 : ∀ g : ZMod 21, corr rows21 1 3 g + corr rows21 3 1 g = 0 := by
  decide +kernel

lemma anti21_23 : ∀ g : ZMod 21, corr rows21 2 3 g + corr rows21 3 2 g = 0 := by
  decide +kernel

lemma sq21 : ∀ i g, corr rows21 i i g = if g = 0 then (((![31, 34, 0, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq21_0 g
  · exact sq21_1 g
  · exact sq21_2 g
  · exact sq21_3 g

lemma anti21 : ∀ i l, i < l → ∀ g, corr rows21 i l g + corr rows21 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti21_01 g
  · exact anti21_02 g
  · exact anti21_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti21_12 g
  · exact anti21_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti21_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table21 : HasWeak ![31, 34, 0, 0] :=
  ⟨ZMod 21, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows21 ![31, 34, 0, 0] ent21 disj21 sq21 anti21⟩⟩

end OD4.Two
