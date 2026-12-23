import OD4.Two.SmallList

/-! A table with 2 rows over `Z_21`: type `(15, 47)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows01 : Fin 4 → Fin 4 → List (ZMod 21 × ℤ) :=
  ![![[(5, 1), (14, -1), (17, 1), (20, 1)], [(0, 1), (9, -1), (14, -1), (15, -1), (18, -1)], [(0, -1)], [(7, -1), (10, 1), (13, 1), (14, -1), (19, 1)]],
    ![[(0, -1), (1, -1), (2, 1), (3, 1), (4, -1), (6, 1), (8, 1), (9, -1), (11, 1), (12, 1), (15, -1), (16, -1), (18, -1)], [(2, -1), (5, 1), (8, -1), (10, -1), (11, -1), (13, -1), (17, 1), (19, -1), (20, 1)], [(2, -1), (3, 1), (5, 1), (6, 1), (8, -1), (9, -1), (11, -1), (12, 1), (14, 1), (15, -1), (17, 1), (18, -1), (20, 1)], [(1, -1), (2, 1), (3, -1), (4, -1), (5, -1), (6, -1), (8, 1), (11, 1), (12, -1), (16, -1), (17, -1), (20, -1)]],
    ![[], [], [], []],
    ![[], [], [], []]]

lemma ent01 : ∀ i j g, ofList (rows01 i j) g = 0 ∨ ofList (rows01 i j) g = 1
    ∨ ofList (rows01 i j) g = -1 := by
  decide +kernel

lemma disj01 : ∀ i l j, i ≠ l → ∀ g, ofList (rows01 i j) g = 0 ∨ ofList (rows01 l j) g = 0 := by
  decide +kernel

lemma sq01_0_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows01 0 0 g = if g = 0 then ((15 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq01_0_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows01 0 0 g = if g = 0 then ((15 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq01_0_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows01 0 0 g = if g = 0 then ((15 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq01_0 : ∀ g : ZMod 21, corr rows01 0 0 g = if g = 0 then ((15 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq01_0_0 g h
  · exact sq01_0_1 g h
  · exact sq01_0_2 g h

lemma sq01_1_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows01 1 1 g = if g = 0 then ((47 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq01_1_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows01 1 1 g = if g = 0 then ((47 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq01_1_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows01 1 1 g = if g = 0 then ((47 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq01_1 : ∀ g : ZMod 21, corr rows01 1 1 g = if g = 0 then ((47 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq01_1_0 g h
  · exact sq01_1_1 g h
  · exact sq01_1_2 g h

lemma sq01_2 : ∀ g : ZMod 21, corr rows01 2 2 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq01_3 : ∀ g : ZMod 21, corr rows01 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti01_01_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows01 0 1 g + corr rows01 1 0 g = 0 := by
  decide +kernel

lemma anti01_01_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows01 0 1 g + corr rows01 1 0 g = 0 := by
  decide +kernel

lemma anti01_01_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows01 0 1 g + corr rows01 1 0 g = 0 := by
  decide +kernel

lemma anti01_01 : ∀ g : ZMod 21, corr rows01 0 1 g + corr rows01 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti01_01_0 g h
  · exact anti01_01_1 g h
  · exact anti01_01_2 g h

lemma anti01_02 : ∀ g : ZMod 21, corr rows01 0 2 g + corr rows01 2 0 g = 0 := by
  decide +kernel

lemma anti01_03 : ∀ g : ZMod 21, corr rows01 0 3 g + corr rows01 3 0 g = 0 := by
  decide +kernel

lemma anti01_12 : ∀ g : ZMod 21, corr rows01 1 2 g + corr rows01 2 1 g = 0 := by
  decide +kernel

lemma anti01_13 : ∀ g : ZMod 21, corr rows01 1 3 g + corr rows01 3 1 g = 0 := by
  decide +kernel

lemma anti01_23 : ∀ g : ZMod 21, corr rows01 2 3 g + corr rows01 3 2 g = 0 := by
  decide +kernel

lemma sq01 : ∀ i g, corr rows01 i i g = if g = 0 then (((![15, 47, 0, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq01_0 g
  · exact sq01_1 g
  · exact sq01_2 g
  · exact sq01_3 g

lemma anti01 : ∀ i l, i < l → ∀ g, corr rows01 i l g + corr rows01 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti01_01 g
  · exact anti01_02 g
  · exact anti01_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti01_12 g
  · exact anti01_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti01_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table01 : HasWeak ![15, 47, 0, 0] :=
  ⟨ZMod 21, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows01 ![15, 47, 0, 0] ent01 disj01 sq01 anti01⟩⟩

end OD4.Two
