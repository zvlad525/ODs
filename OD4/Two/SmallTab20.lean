import OD4.Two.SmallList

/-! A table with 2 rows over `Z_31`: type `(30, 43)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows20 : Fin 4 → Fin 4 → List (ZMod 31 × ℤ) :=
  ![![[(0, -1), (2, 1), (3, -1), (6, -1), (10, 1), (13, -1), (15, -1), (16, 1), (18, 1), (19, 1), (26, -1), (28, 1), (30, -1)], [(3, 1), (6, -1), (11, -1), (13, 1), (15, 1), (24, -1), (26, -1), (27, -1), (30, -1)], [(0, -1), (11, -1), (24, -1), (27, -1)], [(0, -1), (1, 1), (5, 1), (25, 1)]],
    ![[(12, -1), (21, -1), (29, -1)], [(0, -1), (2, 1), (10, 1), (12, 1), (19, 1), (21, 1), (29, 1)], [(3, -1), (6, 1), (8, 1), (9, 1), (12, -1), (13, -1), (14, 1), (15, -1), (17, -1), (21, -1), (22, -1), (23, -1), (26, 1), (29, -1), (30, 1)], [(2, -1), (3, -1), (6, -1), (8, 1), (9, 1), (10, -1), (11, 1), (13, -1), (14, 1), (15, -1), (17, 1), (19, -1), (22, 1), (23, 1), (24, 1), (26, -1), (27, 1), (30, -1)]],
    ![[], [], [], []],
    ![[], [], [], []]]

lemma ent20 : ∀ i j g, ofList (rows20 i j) g = 0 ∨ ofList (rows20 i j) g = 1
    ∨ ofList (rows20 i j) g = -1 := by
  decide +kernel

lemma disj20 : ∀ i l j, i ≠ l → ∀ g, ofList (rows20 i j) g = 0 ∨ ofList (rows20 l j) g = 0 := by
  decide +kernel

lemma sq20_0_0 : ∀ g : ZMod 31, g.val / 8 = 0 →
    corr rows20 0 0 g = if g = 0 then ((30 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq20_0_1 : ∀ g : ZMod 31, g.val / 8 = 1 →
    corr rows20 0 0 g = if g = 0 then ((30 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq20_0_2 : ∀ g : ZMod 31, g.val / 8 = 2 →
    corr rows20 0 0 g = if g = 0 then ((30 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq20_0_3 : ∀ g : ZMod 31, g.val / 8 = 3 →
    corr rows20 0 0 g = if g = 0 then ((30 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq20_0 : ∀ g : ZMod 31, corr rows20 0 0 g = if g = 0 then ((30 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 4 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq20_0_0 g h
  · exact sq20_0_1 g h
  · exact sq20_0_2 g h
  · exact sq20_0_3 g h

lemma sq20_1_0 : ∀ g : ZMod 31, g.val / 8 = 0 →
    corr rows20 1 1 g = if g = 0 then ((43 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq20_1_1 : ∀ g : ZMod 31, g.val / 8 = 1 →
    corr rows20 1 1 g = if g = 0 then ((43 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq20_1_2 : ∀ g : ZMod 31, g.val / 8 = 2 →
    corr rows20 1 1 g = if g = 0 then ((43 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq20_1_3 : ∀ g : ZMod 31, g.val / 8 = 3 →
    corr rows20 1 1 g = if g = 0 then ((43 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq20_1 : ∀ g : ZMod 31, corr rows20 1 1 g = if g = 0 then ((43 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 4 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq20_1_0 g h
  · exact sq20_1_1 g h
  · exact sq20_1_2 g h
  · exact sq20_1_3 g h

lemma sq20_2 : ∀ g : ZMod 31, corr rows20 2 2 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq20_3 : ∀ g : ZMod 31, corr rows20 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti20_01_0 : ∀ g : ZMod 31, g.val / 8 = 0 →
    corr rows20 0 1 g + corr rows20 1 0 g = 0 := by
  decide +kernel

lemma anti20_01_1 : ∀ g : ZMod 31, g.val / 8 = 1 →
    corr rows20 0 1 g + corr rows20 1 0 g = 0 := by
  decide +kernel

lemma anti20_01_2 : ∀ g : ZMod 31, g.val / 8 = 2 →
    corr rows20 0 1 g + corr rows20 1 0 g = 0 := by
  decide +kernel

lemma anti20_01_3 : ∀ g : ZMod 31, g.val / 8 = 3 →
    corr rows20 0 1 g + corr rows20 1 0 g = 0 := by
  decide +kernel

lemma anti20_01 : ∀ g : ZMod 31, corr rows20 0 1 g + corr rows20 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 4 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti20_01_0 g h
  · exact anti20_01_1 g h
  · exact anti20_01_2 g h
  · exact anti20_01_3 g h

lemma anti20_02 : ∀ g : ZMod 31, corr rows20 0 2 g + corr rows20 2 0 g = 0 := by
  decide +kernel

lemma anti20_03 : ∀ g : ZMod 31, corr rows20 0 3 g + corr rows20 3 0 g = 0 := by
  decide +kernel

lemma anti20_12 : ∀ g : ZMod 31, corr rows20 1 2 g + corr rows20 2 1 g = 0 := by
  decide +kernel

lemma anti20_13 : ∀ g : ZMod 31, corr rows20 1 3 g + corr rows20 3 1 g = 0 := by
  decide +kernel

lemma anti20_23 : ∀ g : ZMod 31, corr rows20 2 3 g + corr rows20 3 2 g = 0 := by
  decide +kernel

lemma sq20 : ∀ i g, corr rows20 i i g = if g = 0 then (((![30, 43, 0, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq20_0 g
  · exact sq20_1 g
  · exact sq20_2 g
  · exact sq20_3 g

lemma anti20 : ∀ i l, i < l → ∀ g, corr rows20 i l g + corr rows20 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti20_01 g
  · exact anti20_02 g
  · exact anti20_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti20_12 g
  · exact anti20_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti20_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table20 : HasWeak ![30, 43, 0, 0] :=
  ⟨ZMod 31, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows20 ![30, 43, 0, 0] ent20 disj20 sq20 anti20⟩⟩

end OD4.Two
