import OD4.Ratio.QuatList

/-! The vector `r` over `Z_87` with `s = 86`, given by the list of its support. -/

set_option Elab.async false

open Finset

namespace OD4.Ratio

open OD4.Weak

def list86 : Fin 4 → List (ZMod 87 × ℤ) :=
  ![[],
    [(1, -1), (7, -1), (16, -1), (19, 1), (20, -1), (23, -1), (25, -1), (31, 1), (40, 1), (43, 1), (46, 1), (49, -1), (52, -1), (53, -1), (59, -1), (61, 1), (65, -1), (74, -1), (79, 1), (82, -1), (83, -1)],
    [(4, 1), (5, 1), (6, -1), (8, -1), (9, -1), (10, -1), (13, 1), (22, 1), (24, 1), (26, -1), (28, 1), (30, 1), (33, -1), (34, 1), (35, 1), (36, 1), (37, -1), (38, 1), (41, -1), (42, -1), (44, -1), (45, 1), (47, -1), (51, -1), (54, 1), (55, -1), (56, -1), (57, -1), (58, 1), (62, 1), (63, -1), (64, 1), (67, 1), (68, -1), (70, -1), (71, 1), (73, -1), (76, -1), (78, 1), (80, 1), (81, 1), (85, -1), (86, 1)],
    [(2, 1), (3, -1), (11, 1), (12, 1), (14, 1), (15, 1), (17, 1), (18, 1), (21, -1), (27, 1), (29, -1), (32, 1), (39, 1), (48, -1), (50, 1), (60, -1), (66, 1), (69, -1), (72, -1), (75, -1), (77, 1), (84, 1)]]

def r86 : Fin 4 → ZMod 87 → ℤ := fun j => ofList (list86 j)

lemma ent86 : ∀ j g, r86 j g = 0 ∨ r86 j g = 1 ∨ r86 j g = -1 := by
  decide +kernel

lemma disj86 : ∀ j k, j ≠ k → ∀ g, r86 j g = 0 ∨ r86 k g = 0 := by
  decide +kernel

lemma zero86 : ∀ j, r86 j 0 = 0 := by
  decide +kernel

lemma skewA86 : ∀ g, r86 0 (-g) = -r86 0 g := by
  decide +kernel

lemma skewB86 : ∀ g, r86 1 (-g) + r86 2 (-g) + r86 3 (-g)
    = -(r86 1 g + r86 2 g + r86 3 g) := by
  decide +kernel

lemma norm86_0 : ∀ g : ZMod 87, g.val / 4 = 0 →
    ∑ j, ((list86 j).map fun p => p.2 * r86 j (p.1 - g)).sum
      = if g = 0 then ((86 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm86_1 : ∀ g : ZMod 87, g.val / 4 = 1 →
    ∑ j, ((list86 j).map fun p => p.2 * r86 j (p.1 - g)).sum
      = if g = 0 then ((86 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm86_2 : ∀ g : ZMod 87, g.val / 4 = 2 →
    ∑ j, ((list86 j).map fun p => p.2 * r86 j (p.1 - g)).sum
      = if g = 0 then ((86 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm86_3 : ∀ g : ZMod 87, g.val / 4 = 3 →
    ∑ j, ((list86 j).map fun p => p.2 * r86 j (p.1 - g)).sum
      = if g = 0 then ((86 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm86_4 : ∀ g : ZMod 87, g.val / 4 = 4 →
    ∑ j, ((list86 j).map fun p => p.2 * r86 j (p.1 - g)).sum
      = if g = 0 then ((86 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm86_5 : ∀ g : ZMod 87, g.val / 4 = 5 →
    ∑ j, ((list86 j).map fun p => p.2 * r86 j (p.1 - g)).sum
      = if g = 0 then ((86 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm86_6 : ∀ g : ZMod 87, g.val / 4 = 6 →
    ∑ j, ((list86 j).map fun p => p.2 * r86 j (p.1 - g)).sum
      = if g = 0 then ((86 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm86_7 : ∀ g : ZMod 87, g.val / 4 = 7 →
    ∑ j, ((list86 j).map fun p => p.2 * r86 j (p.1 - g)).sum
      = if g = 0 then ((86 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm86_8 : ∀ g : ZMod 87, g.val / 4 = 8 →
    ∑ j, ((list86 j).map fun p => p.2 * r86 j (p.1 - g)).sum
      = if g = 0 then ((86 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm86_9 : ∀ g : ZMod 87, g.val / 4 = 9 →
    ∑ j, ((list86 j).map fun p => p.2 * r86 j (p.1 - g)).sum
      = if g = 0 then ((86 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm86_10 : ∀ g : ZMod 87, g.val / 4 = 10 →
    ∑ j, ((list86 j).map fun p => p.2 * r86 j (p.1 - g)).sum
      = if g = 0 then ((86 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm86_11 : ∀ g : ZMod 87, g.val / 4 = 11 →
    ∑ j, ((list86 j).map fun p => p.2 * r86 j (p.1 - g)).sum
      = if g = 0 then ((86 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm86_12 : ∀ g : ZMod 87, g.val / 4 = 12 →
    ∑ j, ((list86 j).map fun p => p.2 * r86 j (p.1 - g)).sum
      = if g = 0 then ((86 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm86_13 : ∀ g : ZMod 87, g.val / 4 = 13 →
    ∑ j, ((list86 j).map fun p => p.2 * r86 j (p.1 - g)).sum
      = if g = 0 then ((86 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm86_14 : ∀ g : ZMod 87, g.val / 4 = 14 →
    ∑ j, ((list86 j).map fun p => p.2 * r86 j (p.1 - g)).sum
      = if g = 0 then ((86 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm86_15 : ∀ g : ZMod 87, g.val / 4 = 15 →
    ∑ j, ((list86 j).map fun p => p.2 * r86 j (p.1 - g)).sum
      = if g = 0 then ((86 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm86_16 : ∀ g : ZMod 87, g.val / 4 = 16 →
    ∑ j, ((list86 j).map fun p => p.2 * r86 j (p.1 - g)).sum
      = if g = 0 then ((86 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm86_17 : ∀ g : ZMod 87, g.val / 4 = 17 →
    ∑ j, ((list86 j).map fun p => p.2 * r86 j (p.1 - g)).sum
      = if g = 0 then ((86 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm86_18 : ∀ g : ZMod 87, g.val / 4 = 18 →
    ∑ j, ((list86 j).map fun p => p.2 * r86 j (p.1 - g)).sum
      = if g = 0 then ((86 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm86_19 : ∀ g : ZMod 87, g.val / 4 = 19 →
    ∑ j, ((list86 j).map fun p => p.2 * r86 j (p.1 - g)).sum
      = if g = 0 then ((86 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm86_20 : ∀ g : ZMod 87, g.val / 4 = 20 →
    ∑ j, ((list86 j).map fun p => p.2 * r86 j (p.1 - g)).sum
      = if g = 0 then ((86 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm86_21 : ∀ g : ZMod 87, g.val / 4 = 21 →
    ∑ j, ((list86 j).map fun p => p.2 * r86 j (p.1 - g)).sum
      = if g = 0 then ((86 : ℕ) : ℤ) else 0 := by
  decide +kernel

lemma norm86 : ∀ g, ∑ j, ∑ h, r86 j h * r86 j (h - g)
    = if g = 0 then ((86 : ℕ) : ℤ) else 0 := by
  intro g
  have e : ∀ j, ∑ h, r86 j h * r86 j (h - g)
      = ((list86 j).map fun p => p.2 * r86 j (p.1 - g)).sum :=
    fun j => sum_ofList (list86 j) fun h => r86 j (h - g)
  simp only [e]
  have hlt : g.val / 4 < 22 := by
    have := ZMod.val_lt g
    omega
  interval_cases h : g.val / 4
  · exact norm86_0 g h
  · exact norm86_1 g h
  · exact norm86_2 g h
  · exact norm86_3 g h
  · exact norm86_4 g h
  · exact norm86_5 g h
  · exact norm86_6 g h
  · exact norm86_7 g h
  · exact norm86_8 g h
  · exact norm86_9 g h
  · exact norm86_10 g h
  · exact norm86_11 g h
  · exact norm86_12 g h
  · exact norm86_13 g h
  · exact norm86_14 g h
  · exact norm86_15 g h
  · exact norm86_16 g h
  · exact norm86_17 g h
  · exact norm86_18 g h
  · exact norm86_19 g h
  · exact norm86_20 g h
  · exact norm86_21 g h

/-- the weak solution of type `(1, 3, 86, 258)` -/
def sol_1_3_86_258 : WeakSol (ZMod 87) ![1, 3, 86, 3 * 86] :=
  ofQuat r86 ent86 disj86 zero86 skewA86 skewB86 86 norm86

end OD4.Ratio
