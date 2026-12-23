import OD4.Two.SmallList

/-! A table with 3 rows over `Z_11`: type `(2, 7, 26)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows17 : Fin 4 → Fin 4 → List (ZMod 11 × ℤ) :=
  ![![[(1, -1)], [(2, -1)], [], []],
    ![[(3, 1)], [(4, -1), (5, 1), (10, -1)], [(4, 1)], [(6, 1), (7, 1)]],
    ![[(0, -1), (2, 1), (4, -1), (5, -1), (6, -1), (7, 1), (8, -1), (9, 1), (10, -1)], [(0, 1), (1, -1), (3, 1), (6, 1), (9, 1)], [(1, -1), (2, -1), (5, 1), (7, 1), (8, 1), (9, 1)], [(1, -1), (2, 1), (4, -1), (5, 1), (9, 1), (10, 1)]],
    ![[], [], [], []]]

lemma ent17 : ∀ i j g, ofList (rows17 i j) g = 0 ∨ ofList (rows17 i j) g = 1
    ∨ ofList (rows17 i j) g = -1 := by
  decide +kernel

lemma disj17 : ∀ i l j, i ≠ l → ∀ g, ofList (rows17 i j) g = 0 ∨ ofList (rows17 l j) g = 0 := by
  decide +kernel

lemma sq17_0_0 : ∀ g : ZMod 11, g.val / 8 = 0 →
    corr rows17 0 0 g = if g = 0 then ((2 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq17_0_1 : ∀ g : ZMod 11, g.val / 8 = 1 →
    corr rows17 0 0 g = if g = 0 then ((2 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq17_0 : ∀ g : ZMod 11, corr rows17 0 0 g = if g = 0 then ((2 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq17_0_0 g h
  · exact sq17_0_1 g h

lemma sq17_1_0 : ∀ g : ZMod 11, g.val / 8 = 0 →
    corr rows17 1 1 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq17_1_1 : ∀ g : ZMod 11, g.val / 8 = 1 →
    corr rows17 1 1 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq17_1 : ∀ g : ZMod 11, corr rows17 1 1 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq17_1_0 g h
  · exact sq17_1_1 g h

lemma sq17_2_0 : ∀ g : ZMod 11, g.val / 8 = 0 →
    corr rows17 2 2 g = if g = 0 then ((26 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq17_2_1 : ∀ g : ZMod 11, g.val / 8 = 1 →
    corr rows17 2 2 g = if g = 0 then ((26 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq17_2 : ∀ g : ZMod 11, corr rows17 2 2 g = if g = 0 then ((26 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq17_2_0 g h
  · exact sq17_2_1 g h

lemma sq17_3 : ∀ g : ZMod 11, corr rows17 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti17_01_0 : ∀ g : ZMod 11, g.val / 8 = 0 →
    corr rows17 0 1 g + corr rows17 1 0 g = 0 := by
  decide +kernel

lemma anti17_01_1 : ∀ g : ZMod 11, g.val / 8 = 1 →
    corr rows17 0 1 g + corr rows17 1 0 g = 0 := by
  decide +kernel

lemma anti17_01 : ∀ g : ZMod 11, corr rows17 0 1 g + corr rows17 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti17_01_0 g h
  · exact anti17_01_1 g h

lemma anti17_02_0 : ∀ g : ZMod 11, g.val / 8 = 0 →
    corr rows17 0 2 g + corr rows17 2 0 g = 0 := by
  decide +kernel

lemma anti17_02_1 : ∀ g : ZMod 11, g.val / 8 = 1 →
    corr rows17 0 2 g + corr rows17 2 0 g = 0 := by
  decide +kernel

lemma anti17_02 : ∀ g : ZMod 11, corr rows17 0 2 g + corr rows17 2 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti17_02_0 g h
  · exact anti17_02_1 g h

lemma anti17_03 : ∀ g : ZMod 11, corr rows17 0 3 g + corr rows17 3 0 g = 0 := by
  decide +kernel

lemma anti17_12_0 : ∀ g : ZMod 11, g.val / 8 = 0 →
    corr rows17 1 2 g + corr rows17 2 1 g = 0 := by
  decide +kernel

lemma anti17_12_1 : ∀ g : ZMod 11, g.val / 8 = 1 →
    corr rows17 1 2 g + corr rows17 2 1 g = 0 := by
  decide +kernel

lemma anti17_12 : ∀ g : ZMod 11, corr rows17 1 2 g + corr rows17 2 1 g = 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti17_12_0 g h
  · exact anti17_12_1 g h

lemma anti17_13 : ∀ g : ZMod 11, corr rows17 1 3 g + corr rows17 3 1 g = 0 := by
  decide +kernel

lemma anti17_23 : ∀ g : ZMod 11, corr rows17 2 3 g + corr rows17 3 2 g = 0 := by
  decide +kernel

lemma sq17 : ∀ i g, corr rows17 i i g = if g = 0 then (((![2, 7, 26, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq17_0 g
  · exact sq17_1 g
  · exact sq17_2 g
  · exact sq17_3 g

lemma anti17 : ∀ i l, i < l → ∀ g, corr rows17 i l g + corr rows17 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti17_01 g
  · exact anti17_02 g
  · exact anti17_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti17_12 g
  · exact anti17_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti17_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table17 : HasWeak ![2, 7, 26, 0] :=
  ⟨ZMod 11, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows17 ![2, 7, 26, 0] ent17 disj17 sq17 anti17⟩⟩

end OD4.Two
