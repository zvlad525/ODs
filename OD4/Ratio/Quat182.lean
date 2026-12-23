import OD4.Ratio.QuatEnc

/-! The vector `r` over `Z_219` with `s = 182`, given by the places of its values `1` and `-1`. -/

set_option Elab.async false

open Finset

namespace OD4.Ratio

open OD4.Weak

def pos182 : Fin 4 → List (ZMod 219) :=
  ![[3, 6, 12, 24, 39, 48, 51, 78, 87, 93, 96, 99, 102, 111, 129, 135, 153, 156, 159, 165, 174, 177, 186, 189, 192, 198, 204],
    [13, 22, 31, 34, 43, 52, 58, 73, 82, 88, 91, 94, 103, 106, 109, 115, 118, 124, 130, 133, 136, 139, 142, 145, 157, 163, 172, 175, 187, 190, 193, 199, 205, 208, 211, 214, 217],
    [23, 38, 41, 65, 71, 92, 119, 149, 152, 155, 158, 164, 170, 182, 194, 203, 215, 218],
    [17, 53, 59, 68, 107, 179, 191, 209, 212]]

def neg182 : Fin 4 → List (ZMod 219) :=
  ![[15, 21, 27, 30, 33, 42, 45, 54, 60, 63, 66, 84, 90, 108, 117, 120, 123, 126, 132, 141, 168, 171, 180, 195, 207, 213, 216],
    [1, 4, 7, 10, 16, 25, 28, 37, 40, 49, 55, 61, 64, 67, 70, 100, 112, 127, 148, 151, 154, 160, 166, 178, 181, 196, 202],
    [11, 26, 29, 44, 47, 62, 86, 95, 104, 116, 125, 131, 146, 161, 167, 176, 188, 197, 206],
    [2, 5, 8, 14, 20, 32, 56, 74, 77, 80, 83, 89, 101, 110, 113, 128, 137, 185]]

def r182 : Fin 4 → ZMod 219 → ℤ := rPN pos182 neg182

lemma zero182 : ∀ j, r182 j 0 = 0 := by
  decide +kernel

lemma skewA182 : ∀ g, r182 0 (-g) = -r182 0 g :=
  skew_of_perm (pos182 0) (neg182 0) (by decide +kernel)

lemma skewB182 : ∀ g, r182 1 (-g) + r182 2 (-g) + r182 3 (-g)
    = -(r182 1 g + r182 2 g + r182 3 g) :=
  skew3_of_perm pos182 neg182 (by decide +kernel)

lemma ent182_0 : ∀ g, r182 0 g = 0 ∨ r182 0 g = 1 ∨ r182 0 g = -1 := by
  decide +kernel

lemma ent182_1 : ∀ g, r182 1 g = 0 ∨ r182 1 g = 1 ∨ r182 1 g = -1 := by
  decide +kernel

lemma ent182_2 : ∀ g, r182 2 g = 0 ∨ r182 2 g = 1 ∨ r182 2 g = -1 := by
  decide +kernel

lemma ent182_3 : ∀ g, r182 3 g = 0 ∨ r182 3 g = 1 ∨ r182 3 g = -1 := by
  decide +kernel

lemma ent182 : ∀ j g, r182 j g = 0 ∨ r182 j g = 1 ∨ r182 j g = -1 := by
  intro j g
  fin_cases j
  · exact ent182_0 g
  · exact ent182_1 g
  · exact ent182_2 g
  · exact ent182_3 g

lemma disj182_01 : ∀ g, r182 0 g = 0 ∨ r182 1 g = 0 := by
  decide +kernel

lemma disj182_02 : ∀ g, r182 0 g = 0 ∨ r182 2 g = 0 := by
  decide +kernel

lemma disj182_03 : ∀ g, r182 0 g = 0 ∨ r182 3 g = 0 := by
  decide +kernel

lemma disj182_12 : ∀ g, r182 1 g = 0 ∨ r182 2 g = 0 := by
  decide +kernel

lemma disj182_13 : ∀ g, r182 1 g = 0 ∨ r182 3 g = 0 := by
  decide +kernel

lemma disj182_23 : ∀ g, r182 2 g = 0 ∨ r182 3 g = 0 := by
  decide +kernel

lemma disj182 : ∀ j k, j ≠ k → ∀ g, r182 j g = 0 ∨ r182 k g = 0 := by
  intro j k h g
  fin_cases j <;> fin_cases k
  · exact absurd h (by decide)
  · exact disj182_01 g
  · exact disj182_02 g
  · exact disj182_03 g
  · exact (disj182_01 g).symm
  · exact absurd h (by decide)
  · exact disj182_12 g
  · exact disj182_13 g
  · exact (disj182_02 g).symm
  · exact (disj182_12 g).symm
  · exact absurd h (by decide)
  · exact disj182_23 g
  · exact (disj182_03 g).symm
  · exact (disj182_13 g).symm
  · exact (disj182_23 g).symm
  · exact absurd h (by decide)

lemma bound182 : (∑ j, ((pos182 j).length + (neg182 j).length) ^ 2) + 182 < 65535 := by
  decide +kernel

lemma enc182 : (∑ j, (enc (pos182 j) * renc (pos182 j) + enc (neg182 j) * renc (neg182 j)))
      % (65536 ^ 219 - 1)
    = (∑ j, (enc (pos182 j) * renc (neg182 j) + enc (neg182 j) * renc (pos182 j)) + 182)
      % (65536 ^ 219 - 1) := by
  decide +kernel

lemma norm182 : ∀ g, ∑ j, ∑ h, r182 j h * r182 j (h - g)
    = if g = 0 then ((182 : ℕ) : ℤ) else 0 :=
  norm_of_enc pos182 neg182 182 bound182 enc182

/-- the weak solution of type `(1, 3, 182, 546)` -/
def sol_1_3_182_546 : WeakSol (ZMod 219) ![1, 3, 182, 3 * 182] :=
  ofQuat r182 ent182 disj182 zero182 skewA182 skewB182 182 norm182

end OD4.Ratio
