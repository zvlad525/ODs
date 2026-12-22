import OD4.Ratio.QuatList

/-! The vector `r` over `Z_93` with `s = 62`, given by the list of its support. -/

set_option Elab.async false

open Finset

namespace OD4.Ratio

open OD4.Weak

def list62 : Fin 4 → List (ZMod 93 × ℤ) :=
  ![[(9, 1), (15, 1), (18, 1), (21, -1), (27, 1), (30, 1), (33, -1), (36, 1), (39, -1), (42, -1), (51, 1), (54, 1), (57, -1), (60, 1), (63, -1), (66, -1), (72, 1), (75, -1), (78, -1), (84, -1)],
    [(2, 1), (8, 1), (11, -1), (14, 1), (23, -1), (26, -1), (29, -1), (32, 1), (35, 1), (38, 1), (44, -1), (47, 1), (50, 1), (53, -1), (56, 1), (59, 1), (62, 1), (77, -1), (83, -1), (89, -1), (92, -1)],
    [(1, 1), (4, 1), (16, 1), (64, 1), (70, 1)],
    [(10, 1), (31, -1), (34, -1), (37, -1), (40, 1), (43, -1), (46, -1), (49, 1), (55, -1), (58, -1), (61, -1), (67, 1), (79, -1), (82, 1), (85, -1), (91, -1)]]

def r62 : Fin 4 → ZMod 93 → ℤ := fun j => ofList (list62 j)

lemma ent62 : ∀ j g, r62 j g = 0 ∨ r62 j g = 1 ∨ r62 j g = -1 := by
  decide +kernel

lemma disj62 : ∀ j k, j ≠ k → ∀ g, r62 j g = 0 ∨ r62 k g = 0 := by
  decide +kernel

lemma zero62 : ∀ j, r62 j 0 = 0 := by
  decide +kernel

lemma skewA62 : ∀ g, r62 0 (-g) = -r62 0 g := by
  decide +kernel

lemma skewB62 : ∀ g, r62 1 (-g) + r62 2 (-g) + r62 3 (-g)
    = -(r62 1 g + r62 2 g + r62 3 g) := by
  decide +kernel

lemma norm62_0 : ∀ g : ZMod 93, g.val / 4 = 0 →
    ∑ j, ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum
      = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm62_1 : ∀ g : ZMod 93, g.val / 4 = 1 →
    ∑ j, ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum
      = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm62_2 : ∀ g : ZMod 93, g.val / 4 = 2 →
    ∑ j, ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum
      = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm62_3 : ∀ g : ZMod 93, g.val / 4 = 3 →
    ∑ j, ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum
      = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm62_4 : ∀ g : ZMod 93, g.val / 4 = 4 →
    ∑ j, ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum
      = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm62_5 : ∀ g : ZMod 93, g.val / 4 = 5 →
    ∑ j, ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum
      = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm62_6 : ∀ g : ZMod 93, g.val / 4 = 6 →
    ∑ j, ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum
      = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm62_7 : ∀ g : ZMod 93, g.val / 4 = 7 →
    ∑ j, ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum
      = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm62_8 : ∀ g : ZMod 93, g.val / 4 = 8 →
    ∑ j, ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum
      = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm62_9 : ∀ g : ZMod 93, g.val / 4 = 9 →
    ∑ j, ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum
      = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm62_10 : ∀ g : ZMod 93, g.val / 4 = 10 →
    ∑ j, ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum
      = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm62_11 : ∀ g : ZMod 93, g.val / 4 = 11 →
    ∑ j, ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum
      = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm62_12 : ∀ g : ZMod 93, g.val / 4 = 12 →
    ∑ j, ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum
      = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm62_13 : ∀ g : ZMod 93, g.val / 4 = 13 →
    ∑ j, ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum
      = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm62_14 : ∀ g : ZMod 93, g.val / 4 = 14 →
    ∑ j, ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum
      = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm62_15 : ∀ g : ZMod 93, g.val / 4 = 15 →
    ∑ j, ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum
      = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm62_16 : ∀ g : ZMod 93, g.val / 4 = 16 →
    ∑ j, ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum
      = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm62_17 : ∀ g : ZMod 93, g.val / 4 = 17 →
    ∑ j, ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum
      = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm62_18 : ∀ g : ZMod 93, g.val / 4 = 18 →
    ∑ j, ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum
      = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm62_19 : ∀ g : ZMod 93, g.val / 4 = 19 →
    ∑ j, ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum
      = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm62_20 : ∀ g : ZMod 93, g.val / 4 = 20 →
    ∑ j, ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum
      = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm62_21 : ∀ g : ZMod 93, g.val / 4 = 21 →
    ∑ j, ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum
      = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm62_22 : ∀ g : ZMod 93, g.val / 4 = 22 →
    ∑ j, ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum
      = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm62_23 : ∀ g : ZMod 93, g.val / 4 = 23 →
    ∑ j, ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum
      = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm62 : ∀ g, ∑ j, ∑ h, r62 j h * r62 j (h - g)
    = if g = 0 then ((62 : ℕ) : ℤ) else 0 := by
  intro g
  have e : ∀ j, ∑ h, r62 j h * r62 j (h - g)
      = ((list62 j).map fun p => p.2 * r62 j (p.1 - g)).sum :=
    fun j => sum_ofList (list62 j) fun h => r62 j (h - g)
  simp only [e]
  have hlt : g.val / 4 < 24 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 4
  · exact norm62_0 g h
  · exact norm62_1 g h
  · exact norm62_2 g h
  · exact norm62_3 g h
  · exact norm62_4 g h
  · exact norm62_5 g h
  · exact norm62_6 g h
  · exact norm62_7 g h
  · exact norm62_8 g h
  · exact norm62_9 g h
  · exact norm62_10 g h
  · exact norm62_11 g h
  · exact norm62_12 g h
  · exact norm62_13 g h
  · exact norm62_14 g h
  · exact norm62_15 g h
  · exact norm62_16 g h
  · exact norm62_17 g h
  · exact norm62_18 g h
  · exact norm62_19 g h
  · exact norm62_20 g h
  · exact norm62_21 g h
  · exact norm62_22 g h
  · exact norm62_23 g h

/-- the weak solution of type `(1, 3, 62, 186)` -/
def sol_1_3_62_186 : WeakSol (ZMod 93) ![1, 3, 62, 3 * 62] :=
  ofQuat r62 ent62 disj62 zero62 skewA62 skewB62 62 norm62

end OD4.Ratio
