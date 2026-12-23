import OD4.Ratio.QuatEnc

/-! The vector `r` over `Z_219` with `s = 146`, given by the places of its values `1` and `-1`. -/

set_option Elab.async false

open Finset

namespace OD4.Ratio

open OD4.Weak

def pos146 : Fin 4 → List (ZMod 219) :=
  ![[51, 99, 102, 135, 159, 177, 189, 198, 204],
    [73],
    [19, 25, 34, 46, 49, 61, 67, 70, 76, 79, 85, 97, 100, 106, 118, 121, 127, 136, 139, 163, 169, 181, 184, 196, 199, 205, 214],
    [2, 8, 17, 26, 29, 32, 41, 53, 59, 62, 65, 68, 71, 74, 77, 86, 89, 104, 107, 110, 116, 125, 128, 131, 137, 155, 164, 179, 182, 191, 197, 203, 209, 212, 215, 218]]

def neg146 : Fin 4 → List (ZMod 219) :=
  ![[15, 21, 30, 42, 60, 84, 117, 120, 168],
    [],
    [1, 4, 7, 10, 16, 22, 28, 37, 40, 55, 64, 82, 88, 91, 94, 103, 109, 112, 115, 130, 133, 142, 145, 148, 151, 154, 157, 160, 166, 178, 187, 190, 193, 202, 211, 217],
    [5, 14, 20, 23, 35, 38, 50, 56, 80, 83, 92, 98, 101, 113, 119, 122, 134, 140, 143, 146, 149, 152, 158, 170, 173, 185, 194, 200]]

def r146 : Fin 4 → ZMod 219 → ℤ := rPN pos146 neg146

lemma zero146 : ∀ j, r146 j 0 = 0 := by
  decide +kernel

lemma skewA146 : ∀ g, r146 0 (-g) = -r146 0 g :=
  skew_of_perm (pos146 0) (neg146 0) (by decide +kernel)

lemma skewB146 : ∀ g, r146 1 (-g) + r146 2 (-g) + r146 3 (-g)
    = -(r146 1 g + r146 2 g + r146 3 g) :=
  skew3_of_perm pos146 neg146 (by decide +kernel)

lemma ent146_0 : ∀ g, r146 0 g = 0 ∨ r146 0 g = 1 ∨ r146 0 g = -1 := by
  decide +kernel

lemma ent146_1 : ∀ g, r146 1 g = 0 ∨ r146 1 g = 1 ∨ r146 1 g = -1 := by
  decide +kernel

lemma ent146_2 : ∀ g, r146 2 g = 0 ∨ r146 2 g = 1 ∨ r146 2 g = -1 := by
  decide +kernel

lemma ent146_3 : ∀ g, r146 3 g = 0 ∨ r146 3 g = 1 ∨ r146 3 g = -1 := by
  decide +kernel

lemma ent146 : ∀ j g, r146 j g = 0 ∨ r146 j g = 1 ∨ r146 j g = -1 := by
  intro j g
  fin_cases j
  · exact ent146_0 g
  · exact ent146_1 g
  · exact ent146_2 g
  · exact ent146_3 g

lemma disj146_01 : ∀ g, r146 0 g = 0 ∨ r146 1 g = 0 := by
  decide +kernel

lemma disj146_02 : ∀ g, r146 0 g = 0 ∨ r146 2 g = 0 := by
  decide +kernel

lemma disj146_03 : ∀ g, r146 0 g = 0 ∨ r146 3 g = 0 := by
  decide +kernel

lemma disj146_12 : ∀ g, r146 1 g = 0 ∨ r146 2 g = 0 := by
  decide +kernel

lemma disj146_13 : ∀ g, r146 1 g = 0 ∨ r146 3 g = 0 := by
  decide +kernel

lemma disj146_23 : ∀ g, r146 2 g = 0 ∨ r146 3 g = 0 := by
  decide +kernel

lemma disj146 : ∀ j k, j ≠ k → ∀ g, r146 j g = 0 ∨ r146 k g = 0 := by
  intro j k h g
  fin_cases j <;> fin_cases k
  · exact absurd h (by decide)
  · exact disj146_01 g
  · exact disj146_02 g
  · exact disj146_03 g
  · exact (disj146_01 g).symm
  · exact absurd h (by decide)
  · exact disj146_12 g
  · exact disj146_13 g
  · exact (disj146_02 g).symm
  · exact (disj146_12 g).symm
  · exact absurd h (by decide)
  · exact disj146_23 g
  · exact (disj146_03 g).symm
  · exact (disj146_13 g).symm
  · exact (disj146_23 g).symm
  · exact absurd h (by decide)

lemma bound146 : (∑ j, ((pos146 j).length + (neg146 j).length) ^ 2) + 146 < 65535 := by
  decide +kernel

lemma enc146 : (∑ j, (enc (pos146 j) * renc (pos146 j) + enc (neg146 j) * renc (neg146 j)))
      % (65536 ^ 219 - 1)
    = (∑ j, (enc (pos146 j) * renc (neg146 j) + enc (neg146 j) * renc (pos146 j)) + 146)
      % (65536 ^ 219 - 1) := by
  decide +kernel

lemma norm146 : ∀ g, ∑ j, ∑ h, r146 j h * r146 j (h - g)
    = if g = 0 then ((146 : ℕ) : ℤ) else 0 :=
  norm_of_enc pos146 neg146 146 bound146 enc146

/-- the weak solution of type `(1, 3, 146, 438)` -/
def sol_1_3_146_438 : WeakSol (ZMod 219) ![1, 3, 146, 3 * 146] :=
  ofQuat r146 ent146 disj146 zero146 skewA146 skewB146 146 norm146

end OD4.Ratio
