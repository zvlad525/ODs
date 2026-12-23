import OD4.Two.SmallList

/-! A table with 3 rows over `Z_21`: type `(1, 14, 38)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows03 : Fin 4 → Fin 4 → List (ZMod 21 × ℤ) :=
  ![![[], [(0, 1)], [], []],
    ![[(14, 1)], [(3, -1), (6, -1), (9, 1), (12, -1), (15, 1), (18, 1)], [(7, 1), (10, -1), (13, -1), (19, -1)], [(9, -1), (15, -1), (18, -1)]],
    ![[(0, -1), (1, 1), (2, 1), (4, 1), (5, -1), (7, -1), (8, 1), (9, -1), (10, -1), (11, 1), (13, -1), (15, -1), (16, 1), (17, -1), (18, -1), (19, -1), (20, -1)], [], [(0, -1), (2, 1), (5, -1), (8, 1), (9, 1), (11, 1), (15, 1), (17, -1), (18, 1), (20, -1)], [(1, 1), (2, -1), (4, 1), (7, 1), (8, -1), (10, -1), (11, -1), (13, -1), (14, -1), (16, 1), (19, -1)]],
    ![[], [], [], []]]

lemma ent03 : ∀ i j g, ofList (rows03 i j) g = 0 ∨ ofList (rows03 i j) g = 1
    ∨ ofList (rows03 i j) g = -1 := by
  decide +kernel

lemma disj03 : ∀ i l j, i ≠ l → ∀ g, ofList (rows03 i j) g = 0 ∨ ofList (rows03 l j) g = 0 := by
  decide +kernel

lemma sq03_0_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows03 0 0 g = if g = 0 then ((1 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq03_0_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows03 0 0 g = if g = 0 then ((1 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq03_0_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows03 0 0 g = if g = 0 then ((1 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq03_0 : ∀ g : ZMod 21, corr rows03 0 0 g = if g = 0 then ((1 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq03_0_0 g h
  · exact sq03_0_1 g h
  · exact sq03_0_2 g h

lemma sq03_1_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows03 1 1 g = if g = 0 then ((14 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq03_1_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows03 1 1 g = if g = 0 then ((14 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq03_1_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows03 1 1 g = if g = 0 then ((14 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq03_1 : ∀ g : ZMod 21, corr rows03 1 1 g = if g = 0 then ((14 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq03_1_0 g h
  · exact sq03_1_1 g h
  · exact sq03_1_2 g h

lemma sq03_2_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows03 2 2 g = if g = 0 then ((38 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq03_2_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows03 2 2 g = if g = 0 then ((38 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq03_2_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows03 2 2 g = if g = 0 then ((38 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq03_2 : ∀ g : ZMod 21, corr rows03 2 2 g = if g = 0 then ((38 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq03_2_0 g h
  · exact sq03_2_1 g h
  · exact sq03_2_2 g h

lemma sq03_3 : ∀ g : ZMod 21, corr rows03 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti03_01_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows03 0 1 g + corr rows03 1 0 g = 0 := by
  decide +kernel

lemma anti03_01_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows03 0 1 g + corr rows03 1 0 g = 0 := by
  decide +kernel

lemma anti03_01_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows03 0 1 g + corr rows03 1 0 g = 0 := by
  decide +kernel

lemma anti03_01 : ∀ g : ZMod 21, corr rows03 0 1 g + corr rows03 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti03_01_0 g h
  · exact anti03_01_1 g h
  · exact anti03_01_2 g h

lemma anti03_02_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows03 0 2 g + corr rows03 2 0 g = 0 := by
  decide +kernel

lemma anti03_02_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows03 0 2 g + corr rows03 2 0 g = 0 := by
  decide +kernel

lemma anti03_02_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows03 0 2 g + corr rows03 2 0 g = 0 := by
  decide +kernel

lemma anti03_02 : ∀ g : ZMod 21, corr rows03 0 2 g + corr rows03 2 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti03_02_0 g h
  · exact anti03_02_1 g h
  · exact anti03_02_2 g h

lemma anti03_03 : ∀ g : ZMod 21, corr rows03 0 3 g + corr rows03 3 0 g = 0 := by
  decide +kernel

lemma anti03_12_0 : ∀ g : ZMod 21, g.val / 8 = 0 →
    corr rows03 1 2 g + corr rows03 2 1 g = 0 := by
  decide +kernel

lemma anti03_12_1 : ∀ g : ZMod 21, g.val / 8 = 1 →
    corr rows03 1 2 g + corr rows03 2 1 g = 0 := by
  decide +kernel

lemma anti03_12_2 : ∀ g : ZMod 21, g.val / 8 = 2 →
    corr rows03 1 2 g + corr rows03 2 1 g = 0 := by
  decide +kernel

lemma anti03_12 : ∀ g : ZMod 21, corr rows03 1 2 g + corr rows03 2 1 g = 0 := by
  intro g
  have hlt : g.val / 8 < 3 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti03_12_0 g h
  · exact anti03_12_1 g h
  · exact anti03_12_2 g h

lemma anti03_13 : ∀ g : ZMod 21, corr rows03 1 3 g + corr rows03 3 1 g = 0 := by
  decide +kernel

lemma anti03_23 : ∀ g : ZMod 21, corr rows03 2 3 g + corr rows03 3 2 g = 0 := by
  decide +kernel

lemma sq03 : ∀ i g, corr rows03 i i g = if g = 0 then (((![1, 14, 38, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq03_0 g
  · exact sq03_1 g
  · exact sq03_2 g
  · exact sq03_3 g

lemma anti03 : ∀ i l, i < l → ∀ g, corr rows03 i l g + corr rows03 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti03_01 g
  · exact anti03_02 g
  · exact anti03_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti03_12 g
  · exact anti03_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti03_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table03 : HasWeak ![1, 14, 38, 0] :=
  ⟨ZMod 21, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows03 ![1, 14, 38, 0] ent03 disj03 sq03 anti03⟩⟩

end OD4.Two
