import OD4.Two.SmallList

/-! A table with 2 rows over `Z_21`: type `(23, 51)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows09 : Fin 4 → Fin 4 → List (ZMod 21 × ℤ) :=
  ![![[(2, -1), (5, 1), (7, 1), (8, -1), (11, -1), (14, 1), (17, 1), (20, 1)], [(9, -1), (15, -1), (18, -1)], [(2, 1), (5, -1), (8, 1), (11, 1), (14, 1), (17, -1), (20, -1)], [(0, 1), (2, -1), (7, -1), (8, -1), (11, -1)]],
    ![[(0, 1), (1, -1), (3, -1), (4, -1), (6, -1), (9, 1), (10, 1), (12, -1), (13, 1), (15, 1), (16, -1), (18, 1), (19, 1)], [(0, 1), (2, -1), (3, 1), (5, 1), (6, 1), (8, -1), (11, -1), (12, 1), (14, -1), (17, 1), (20, 1)], [(0, -1), (1, -1), (3, 1), (4, -1), (6, 1), (7, -1), (9, -1), (12, 1), (15, -1), (16, -1), (18, -1)], [(1, -1), (3, 1), (4, -1), (5, -1), (6, 1), (9, -1), (10, 1), (12, 1), (13, 1), (14, -1), (15, -1), (16, -1), (17, -1), (18, -1), (19, 1), (20, -1)]],
    ![[], [], [], []],
    ![[], [], [], []]]

lemma ent09 : ∀ i j g, ofList (rows09 i j) g = 0 ∨ ofList (rows09 i j) g = 1
    ∨ ofList (rows09 i j) g = -1 := by
  decide +kernel

lemma disj09 : ∀ i l j, i ≠ l → ∀ g, ofList (rows09 i j) g = 0 ∨ ofList (rows09 l j) g = 0 := by
  decide +kernel

lemma sq09_0_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows09 0 0 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq09_0_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows09 0 0 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq09_0_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows09 0 0 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq09_0 : ∀ g : ZMod 21, corr rows09 0 0 g = if g = 0 then ((23 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq09_0_0 g h
  · exact sq09_0_1 g h
  · exact sq09_0_2 g h

lemma sq09_1_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows09 1 1 g = if g = 0 then ((51 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq09_1_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows09 1 1 g = if g = 0 then ((51 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq09_1_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows09 1 1 g = if g = 0 then ((51 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq09_1 : ∀ g : ZMod 21, corr rows09 1 1 g = if g = 0 then ((51 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq09_1_0 g h
  · exact sq09_1_1 g h
  · exact sq09_1_2 g h

lemma sq09_2 : ∀ g : ZMod 21, corr rows09 2 2 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq09_3 : ∀ g : ZMod 21, corr rows09 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti09_01_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows09 0 1 g + corr rows09 1 0 g = 0 := by
  decide +kernel

lemma anti09_01_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows09 0 1 g + corr rows09 1 0 g = 0 := by
  decide +kernel

lemma anti09_01_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows09 0 1 g + corr rows09 1 0 g = 0 := by
  decide +kernel

lemma anti09_01 : ∀ g : ZMod 21, corr rows09 0 1 g + corr rows09 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti09_01_0 g h
  · exact anti09_01_1 g h
  · exact anti09_01_2 g h

lemma anti09_02 : ∀ g : ZMod 21, corr rows09 0 2 g + corr rows09 2 0 g = 0 := by
  decide +kernel

lemma anti09_03 : ∀ g : ZMod 21, corr rows09 0 3 g + corr rows09 3 0 g = 0 := by
  decide +kernel

lemma anti09_12 : ∀ g : ZMod 21, corr rows09 1 2 g + corr rows09 2 1 g = 0 := by
  decide +kernel

lemma anti09_13 : ∀ g : ZMod 21, corr rows09 1 3 g + corr rows09 3 1 g = 0 := by
  decide +kernel

lemma anti09_23 : ∀ g : ZMod 21, corr rows09 2 3 g + corr rows09 3 2 g = 0 := by
  decide +kernel

lemma sq09 : ∀ i g, corr rows09 i i g = if g = 0 then (((![23, 51, 0, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq09_0 g
  · exact sq09_1 g
  · exact sq09_2 g
  · exact sq09_3 g

lemma anti09 : ∀ i l, i < l → ∀ g, corr rows09 i l g + corr rows09 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti09_01 g
  · exact anti09_02 g
  · exact anti09_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti09_12 g
  · exact anti09_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti09_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table09 : HasWeak ![23, 51, 0, 0] :=
  ⟨ZMod 21, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows09 ![23, 51, 0, 0] ent09 disj09 sq09 anti09⟩⟩

end OD4.Two
