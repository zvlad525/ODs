import OD4.Two.SmallList

/-! A table with 3 rows over `Z_9`: type `(3, 7, 15)`. -/

set_option Elab.async false

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

def rows25 : Fin 4 → Fin 4 → List (ZMod 9 × ℤ) :=
  ![![[(7, -1)], [], [(2, 1)], [(8, 1)]],
    ![[(2, -1), (5, 1), (8, 1)], [(1, 1)], [(7, -1)], [(1, 1), (7, 1)]],
    ![[(1, -1), (3, 1), (4, -1)], [(3, -1), (4, -1), (6, -1), (7, 1), (8, -1)], [(0, 1), (1, 1), (3, -1), (4, -1), (5, -1), (8, -1)], [(3, 1)]],
    ![[], [], [], []]]

lemma ent25 : ∀ i j g, ofList (rows25 i j) g = 0 ∨ ofList (rows25 i j) g = 1
    ∨ ofList (rows25 i j) g = -1 := by
  decide +kernel

lemma disj25 : ∀ i l j, i ≠ l → ∀ g, ofList (rows25 i j) g = 0 ∨ ofList (rows25 l j) g = 0 := by
  decide +kernel

lemma sq25_0_0 : ∀ g : ZMod 9, g.val / 8 = 0 →
    corr rows25 0 0 g = if g = 0 then ((3 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq25_0_1 : ∀ g : ZMod 9, g.val / 8 = 1 →
    corr rows25 0 0 g = if g = 0 then ((3 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq25_0 : ∀ g : ZMod 9, corr rows25 0 0 g = if g = 0 then ((3 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq25_0_0 g h
  · exact sq25_0_1 g h

lemma sq25_1_0 : ∀ g : ZMod 9, g.val / 8 = 0 →
    corr rows25 1 1 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq25_1_1 : ∀ g : ZMod 9, g.val / 8 = 1 →
    corr rows25 1 1 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq25_1 : ∀ g : ZMod 9, corr rows25 1 1 g = if g = 0 then ((7 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq25_1_0 g h
  · exact sq25_1_1 g h

lemma sq25_2_0 : ∀ g : ZMod 9, g.val / 8 = 0 →
    corr rows25 2 2 g = if g = 0 then ((15 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq25_2_1 : ∀ g : ZMod 9, g.val / 8 = 1 →
    corr rows25 2 2 g = if g = 0 then ((15 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma sq25_2 : ∀ g : ZMod 9, corr rows25 2 2 g = if g = 0 then ((15 : ℕ) : ℤ) else 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact sq25_2_0 g h
  · exact sq25_2_1 g h

lemma sq25_3 : ∀ g : ZMod 9, corr rows25 3 3 g = if g = 0 then ((0 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma anti25_01_0 : ∀ g : ZMod 9, g.val / 8 = 0 →
    corr rows25 0 1 g + corr rows25 1 0 g = 0 := by
  decide +kernel

lemma anti25_01_1 : ∀ g : ZMod 9, g.val / 8 = 1 →
    corr rows25 0 1 g + corr rows25 1 0 g = 0 := by
  decide +kernel

lemma anti25_01 : ∀ g : ZMod 9, corr rows25 0 1 g + corr rows25 1 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti25_01_0 g h
  · exact anti25_01_1 g h

lemma anti25_02_0 : ∀ g : ZMod 9, g.val / 8 = 0 →
    corr rows25 0 2 g + corr rows25 2 0 g = 0 := by
  decide +kernel

lemma anti25_02_1 : ∀ g : ZMod 9, g.val / 8 = 1 →
    corr rows25 0 2 g + corr rows25 2 0 g = 0 := by
  decide +kernel

lemma anti25_02 : ∀ g : ZMod 9, corr rows25 0 2 g + corr rows25 2 0 g = 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti25_02_0 g h
  · exact anti25_02_1 g h

lemma anti25_03 : ∀ g : ZMod 9, corr rows25 0 3 g + corr rows25 3 0 g = 0 := by
  decide +kernel

lemma anti25_12_0 : ∀ g : ZMod 9, g.val / 8 = 0 →
    corr rows25 1 2 g + corr rows25 2 1 g = 0 := by
  decide +kernel

lemma anti25_12_1 : ∀ g : ZMod 9, g.val / 8 = 1 →
    corr rows25 1 2 g + corr rows25 2 1 g = 0 := by
  decide +kernel

lemma anti25_12 : ∀ g : ZMod 9, corr rows25 1 2 g + corr rows25 2 1 g = 0 := by
  intro g
  have hlt : g.val / 8 < 2 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 8
  · exact anti25_12_0 g h
  · exact anti25_12_1 g h

lemma anti25_13 : ∀ g : ZMod 9, corr rows25 1 3 g + corr rows25 3 1 g = 0 := by
  decide +kernel

lemma anti25_23 : ∀ g : ZMod 9, corr rows25 2 3 g + corr rows25 3 2 g = 0 := by
  decide +kernel

lemma sq25 : ∀ i g, corr rows25 i i g = if g = 0 then (((![3, 7, 15, 0] : Fin 4 → ℕ) i : ℕ) : ℤ) else 0 := by
  intro i g
  fin_cases i
  · exact sq25_0 g
  · exact sq25_1 g
  · exact sq25_2 g
  · exact sq25_3 g

lemma anti25 : ∀ i l, i < l → ∀ g, corr rows25 i l g + corr rows25 l i g = 0 := by
  intro i l h g
  fin_cases i <;> fin_cases l
  · exact absurd h (by decide)
  · exact anti25_01 g
  · exact anti25_02 g
  · exact anti25_03 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti25_12 g
  · exact anti25_13 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact anti25_23 g
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem table25 : HasWeak ![3, 7, 15, 0] :=
  ⟨ZMod 9, inferInstance, inferInstance, by decide,
    ⟨weakOfRows rows25 ![3, 7, 15, 0] ent25 disj25 sq25 anti25⟩⟩

end OD4.Two
