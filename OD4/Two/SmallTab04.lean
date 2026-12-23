import OD4.Two.SmallList

/-! A table with 3 rows over `Z_21`: type `(1, 21, 33)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows04 : Fin 4 → Fin 4 → List (ZMod 21 × ℤ) :=
  ![![[], [(7, 1)], [], []],
    ![[(1, -1), (4, -1), (7, -1), (10, 1), (13, 1), (16, -1), (19, 1)], [(1, -1), (4, -1), (10, 1), (13, 1), (16, -1), (19, 1)], [(7, -1), (10, -1), (13, -1), (19, -1)], [(5, 1), (14, -1), (17, 1), (20, 1)]],
    ![[(0, 1), (3, -1), (5, -1), (6, -1), (12, -1), (14, 1), (17, -1), (20, -1)], [(0, -1), (2, -1), (3, 1), (6, 1), (8, -1), (11, -1), (12, 1), (14, 1)], [(0, -1), (2, 1), (5, -1), (8, 1), (11, 1), (17, -1), (20, -1)], [(1, -1), (3, -1), (4, -1), (6, -1), (7, -1), (9, 1), (12, -1), (15, 1), (16, -1), (18, 1)]],
    ![[], [], [], []]]

lemma ent04 : ∀ i j g, ofList (rows04 i j) g = 0 ∨ ofList (rows04 i j) g = 1
    ∨ ofList (rows04 i j) g = -1 := by
  decide +kernel

lemma disj04 : ∀ i l j, i ≠ l → ∀ g, ofList (rows04 i j) g = 0 ∨ ofList (rows04 l j) g = 0 := by
  decide +kernel

lemma sq04_0_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows04 0 0 g = if g = 0 then ((1 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq04_0_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows04 0 0 g = if g = 0 then ((1 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq04_0_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows04 0 0 g = if g = 0 then ((1 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq04_0 : ∀ g : ZMod 21, corr rows04 0 0 g = if g = 0 then ((1 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq04_0_0 g h
  · exact sq04_0_1 g h
  · exact sq04_0_2 g h

lemma sq04_1_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows04 1 1 g = if g = 0 then ((21 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq04_1_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows04 1 1 g = if g = 0 then ((21 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq04_1_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows04 1 1 g = if g = 0 then ((21 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq04_1 : ∀ g : ZMod 21, corr rows04 1 1 g = if g = 0 then ((21 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq04_1_0 g h
  · exact sq04_1_1 g h
  · exact sq04_1_2 g h

lemma sq04_2_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows04 2 2 g = if g = 0 then ((33 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq04_2_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows04 2 2 g = if g = 0 then ((33 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq04_2_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows04 2 2 g = if g = 0 then ((33 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq04_2 : ∀ g : ZMod 21, corr rows04 2 2 g = if g = 0 then ((33 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq04_2_0 g h
  · exact sq04_2_1 g h
  · exact sq04_2_2 g h

lemma sq04_3 : ∀ g : ZMod 21, corr rows04 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti04_01_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows04 0 1 g + corr rows04 1 0 g = 0 := by
  decide +kernel

lemma anti04_01_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows04 0 1 g + corr rows04 1 0 g = 0 := by
  decide +kernel

lemma anti04_01_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows04 0 1 g + corr rows04 1 0 g = 0 := by
  decide +kernel

lemma anti04_01 : ∀ g : ZMod 21, corr rows04 0 1 g + corr rows04 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti04_01_0 g h
  · exact anti04_01_1 g h
  · exact anti04_01_2 g h

lemma anti04_02_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows04 0 2 g + corr rows04 2 0 g = 0 := by
  decide +kernel

lemma anti04_02_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows04 0 2 g + corr rows04 2 0 g = 0 := by
  decide +kernel

lemma anti04_02_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows04 0 2 g + corr rows04 2 0 g = 0 := by
  decide +kernel

lemma anti04_02 : ∀ g : ZMod 21, corr rows04 0 2 g + corr rows04 2 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti04_02_0 g h
  · exact anti04_02_1 g h
  · exact anti04_02_2 g h

lemma anti04_03 : ∀ g : ZMod 21, corr rows04 0 3 g + corr rows04 3 0 g = 0 := by
  decide +kernel

lemma anti04_12_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows04 1 2 g + corr rows04 2 1 g = 0 := by
  decide +kernel

lemma anti04_12_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows04 1 2 g + corr rows04 2 1 g = 0 := by
  decide +kernel

lemma anti04_12_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows04 1 2 g + corr rows04 2 1 g = 0 := by
  decide +kernel

lemma anti04_12 : ∀ g : ZMod 21, corr rows04 1 2 g + corr rows04 2 1 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti04_12_0 g h
  · exact anti04_12_1 g h
  · exact anti04_12_2 g h

lemma anti04_13 : ∀ g : ZMod 21, corr rows04 1 3 g + corr rows04 3 1 g = 0 := by
  decide +kernel

lemma anti04_23 : ∀ g : ZMod 21, corr rows04 2 3 g + corr rows04 3 2 g = 0 := by
  decide +kernel

lemma sq04 : ∀ i g, corr rows04 i i g = if g = 0 then (((![1, 21, 33, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq04_0 g
  · exact sq04_1 g
  · exact sq04_2 g
  · exact sq04_3 g

lemma anti04 : ∀ i l, i < l → ∀ g, corr rows04 i l g + corr rows04 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti04_01 g
  · exact anti04_02 g
  · exact anti04_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti04_12 g
  · exact anti04_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti04_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table04 : HasWeak ![1, 21, 33, 0] :=
  ⟨ZMod 21, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows04 ![1, 21, 33, 0] ent04 disj04 sq04 anti04⟩⟩

end OD4.Two
