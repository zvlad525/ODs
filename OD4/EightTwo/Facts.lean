import OD4.EightTwo.Glue

/-!
# The finite facts about the frames, the cells and the sign patterns

All are checked by the kernel on integer matrices of order 8 and 6.
-/

open Matrix

namespace OD4.EightTwo

set_option maxRecDepth 100000
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-- all entries are 0, 1, -1 -/
def E01 (M : Matrix (Fin 8) (Fin 8) ℤ) : Prop :=
  ∀ x : Fin 8 × Fin 8, M x.1 x.2 = 0 ∨ M x.1 x.2 = 1 ∨ M x.1 x.2 = -1

instance (M : Matrix (Fin 8) (Fin 8) ℤ) : Decidable (E01 M) := by unfold E01; infer_instance

/-- the supports are disjoint -/
def Disj (M N : Matrix (Fin 8) (Fin 8) ℤ) : Prop := ∀ x : Fin 8 × Fin 8, M x.1 x.2 = 0 ∨ N x.1 x.2 = 0

instance (M N : Matrix (Fin 8) (Fin 8) ℤ) : Decidable (Disj M N) := by unfold Disj; infer_instance

/-! ## The frames -/

/-- the properties of one list of seven matrices -/
structure GoodFrame (F : Fin 7 → Matrix (Fin 8) (Fin 8) ℤ) : Prop where
  entries : ∀ i a b, F i a b = 0 ∨ F i a b = 1 ∨ F i a b = -1
  skew : ∀ i, (F i)ᵀ = -F i
  orth : ∀ i, F i * (F i)ᵀ = 1
  anti : ∀ i j, i ≠ j → F i * (F j)ᵀ + F j * (F i)ᵀ = 0
  disjoint : ∀ i j, i ≠ j → ∀ a b, F i a b = 0 ∨ F j a b = 0

lemma goodFrames : ∀ r, GoodFrame (frame r) := by
  have h1 : ∀ r i, E01 (frame r i) := by decide +kernel
  have h2 : ∀ r i, (frame r i)ᵀ = -frame r i := by decide +kernel
  have h3 : ∀ r i, frame r i * (frame r i)ᵀ = 1 := by decide +kernel
  have h4 : ∀ r i j, i ≠ j → frame r i * (frame r j)ᵀ + frame r j * (frame r i)ᵀ = 0 := by decide +kernel
  have h5 : ∀ r i j, i ≠ j → Disj (frame r i) (frame r j) := by decide +kernel
  exact fun r => ⟨fun i a b => h1 r i (a, b), h2 r, h3 r, h4 r, fun i j hij a b => h5 r i j hij (a, b)⟩

/-! ## The six different frames and their cells -/

lemma Hc_mul : ∀ r s t, Hc r s * (Hc t s)ᵀ = cc r s t • Hc r t := by decide +kernel

lemma Hc_self : ∀ r, Hc r r = 1 := by decide +kernel

lemma frame_Hc : ∀ i r s, frame r i * Hc r s = Hc r s * frame s i := by decide +kernel

lemma Hc_entries : ∀ r s, E01 (Hc r s) := by decide +kernel

/-! ## The sign patterns, for the six cells -/

lemma six11 : comp cc pA1 pA1 = 1 := by decide +kernel
lemma six11b : comp cc pB1 pB1 = (2 : ℤ) • 1 := by decide +kernel
lemma six11x : comp cc pA1 pB1 + comp cc pB1 pA1 = 0 := by decide +kernel
lemma six22 : comp cc pA2 pA2 = (2 : ℤ) • 1 := by decide +kernel
lemma six22b : comp cc pB2 pB2 = (4 : ℤ) • 1 := by decide +kernel
lemma six22x : comp cc pA2 pB2 + comp cc pB2 pA2 = 0 := by decide +kernel
lemma six12 : comp cc pA1 pA2 + comp cc pA2 pA1 = 0 := by decide +kernel
lemma six12b : comp cc pB1 pB2 + comp cc pB2 pB1 = 0 := by decide +kernel
lemma six12x : comp cc pA1 pB2 + comp cc pB2 pA1 + (comp cc pB1 pA2 + comp cc pA2 pB1) = 0 := by decide +kernel

/-! ## The sign patterns, for one frame (all cells are the identity) -/

def c1 : Fin 6 → Fin 6 → Fin 6 → ℤ := fun _ _ _ => 1

lemma one11 : comp c1 pA1 pA1 = 1 := by decide +kernel
lemma one11b : comp c1 pB1 pB1 = 1 := by decide +kernel
lemma one11x : comp c1 pA1 pB1 + comp c1 pB1 pA1 = 0 := by decide +kernel
lemma one22 : comp c1 pA2 pA2 = 1 := by decide +kernel
lemma one22b : comp c1 pB2 pB2 = 1 := by decide +kernel
lemma one22x : comp c1 pA2 pB2 + comp c1 pB2 pA2 = 0 := by decide +kernel
lemma one12 : comp c1 pA1 pA2 + comp c1 pA2 pA1 = 0 := by decide +kernel
lemma one12b : comp c1 pB1 pB2 + comp c1 pB2 pB1 = 0 := by decide +kernel
lemma one12x : comp c1 pA1 pB2 + comp c1 pB2 pA1 + (comp c1 pB1 pA2 + comp c1 pA2 pB1) = 0 := by decide +kernel

/-- at every place at most one of the four patterns is not zero -/
def PatOK (r s : Fin 6) : Prop := (pA1 r s = 0 ∨ pA1 r s = 1 ∨ pA1 r s = -1) ∧
    (pB1 r s = 0 ∨ pB1 r s = 1 ∨ pB1 r s = -1) ∧ (pA2 r s = 0 ∨ pA2 r s = 1 ∨ pA2 r s = -1) ∧
    (pB2 r s = 0 ∨ pB2 r s = 1 ∨ pB2 r s = -1) ∧
    (pA1 r s = 0 ∨ pB1 r s = 0) ∧ (pA2 r s = 0 ∨ pB2 r s = 0) ∧
    (pA1 r s = 0 ∧ pB1 r s = 0 ∨ pA2 r s = 0 ∧ pB2 r s = 0)

instance (r s : Fin 6) : Decidable (PatOK r s) := by unfold PatOK; infer_instance

lemma patterns : ∀ r s, PatOK r s := by decide +kernel

end OD4.EightTwo
