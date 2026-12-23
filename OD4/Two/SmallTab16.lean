import OD4.Two.SmallList

/-! A table with 3 rows over `Z_9`: type `(2, 7, 19)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows16 : Fin 4 → Fin 4 → List (ZMod 9 × ℤ) :=
  ![![[(8, 1)], [], [], [(3, 1)]],
    ![[(5, 1)], [(1, -1), (2, -1)], [(3, -1), (4, 1), (8, -1)], [(0, -1)]],
    ![[(2, -1), (3, -1), (4, 1), (6, 1), (7, 1)], [(3, 1), (4, -1), (5, -1)], [(0, -1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 1)], [(2, -1), (5, -1), (6, 1), (7, -1), (8, 1)]],
    ![[], [], [], []]]

lemma ent16 : ∀ i j g, ofList (rows16 i j) g = 0 ∨ ofList (rows16 i j) g = 1
    ∨ ofList (rows16 i j) g = -1 := by
  decide +kernel

lemma disj16 : ∀ i l j, i ≠ l → ∀ g, ofList (rows16 i j) g = 0 ∨ ofList (rows16 l j) g = 0 := by
  decide +kernel

lemma sq16_0_0 : ∀ g : ZMod 9, g.val / 8 = 0 →
    corr rows16 0 0 g = if g = 0 then ((2 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq16_0_1 : ∀ g : ZMod 9, g.val / 8 = 1 →
    corr rows16 0 0 g = if g = 0 then ((2 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq16_0 : ∀ g : ZMod 9, corr rows16 0 0 g = if g = 0 then ((2 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq16_0_0 g h
  · exact sq16_0_1 g h

lemma sq16_1_0 : ∀ g : ZMod 9, g.val / 8 = 0 →
    corr rows16 1 1 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq16_1_1 : ∀ g : ZMod 9, g.val / 8 = 1 →
    corr rows16 1 1 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq16_1 : ∀ g : ZMod 9, corr rows16 1 1 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq16_1_0 g h
  · exact sq16_1_1 g h

lemma sq16_2_0 : ∀ g : ZMod 9, g.val / 8 = 0 →
    corr rows16 2 2 g = if g = 0 then ((19 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq16_2_1 : ∀ g : ZMod 9, g.val / 8 = 1 →
    corr rows16 2 2 g = if g = 0 then ((19 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq16_2 : ∀ g : ZMod 9, corr rows16 2 2 g = if g = 0 then ((19 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq16_2_0 g h
  · exact sq16_2_1 g h

lemma sq16_3 : ∀ g : ZMod 9, corr rows16 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti16_01_0 : ∀ g : ZMod 9, g.val / 8 = 0 →
    corr rows16 0 1 g + corr rows16 1 0 g = 0 := by
  decide +kernel

lemma anti16_01_1 : ∀ g : ZMod 9, g.val / 8 = 1 →
    corr rows16 0 1 g + corr rows16 1 0 g = 0 := by
  decide +kernel

lemma anti16_01 : ∀ g : ZMod 9, corr rows16 0 1 g + corr rows16 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti16_01_0 g h
  · exact anti16_01_1 g h

lemma anti16_02_0 : ∀ g : ZMod 9, g.val / 8 = 0 →
    corr rows16 0 2 g + corr rows16 2 0 g = 0 := by
  decide +kernel

lemma anti16_02_1 : ∀ g : ZMod 9, g.val / 8 = 1 →
    corr rows16 0 2 g + corr rows16 2 0 g = 0 := by
  decide +kernel

lemma anti16_02 : ∀ g : ZMod 9, corr rows16 0 2 g + corr rows16 2 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti16_02_0 g h
  · exact anti16_02_1 g h

lemma anti16_03 : ∀ g : ZMod 9, corr rows16 0 3 g + corr rows16 3 0 g = 0 := by
  decide +kernel

lemma anti16_12_0 : ∀ g : ZMod 9, g.val / 8 = 0 →
    corr rows16 1 2 g + corr rows16 2 1 g = 0 := by
  decide +kernel

lemma anti16_12_1 : ∀ g : ZMod 9, g.val / 8 = 1 →
    corr rows16 1 2 g + corr rows16 2 1 g = 0 := by
  decide +kernel

lemma anti16_12 : ∀ g : ZMod 9, corr rows16 1 2 g + corr rows16 2 1 g = 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti16_12_0 g h
  · exact anti16_12_1 g h

lemma anti16_13 : ∀ g : ZMod 9, corr rows16 1 3 g + corr rows16 3 1 g = 0 := by
  decide +kernel

lemma anti16_23 : ∀ g : ZMod 9, corr rows16 2 3 g + corr rows16 3 2 g = 0 := by
  decide +kernel

lemma sq16 : ∀ i g, corr rows16 i i g = if g = 0 then (((![2, 7, 19, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq16_0 g
  · exact sq16_1 g
  · exact sq16_2 g
  · exact sq16_3 g

lemma anti16 : ∀ i l, i < l → ∀ g, corr rows16 i l g + corr rows16 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti16_01 g
  · exact anti16_02 g
  · exact anti16_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti16_12 g
  · exact anti16_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti16_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table16 : HasWeak ![2, 7, 19, 0] :=
  ⟨ZMod 9, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows16 ![2, 7, 19, 0] ent16 disj16 sq16 anti16⟩⟩

end OD4.Two
