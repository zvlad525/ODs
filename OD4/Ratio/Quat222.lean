import OD4.Ratio.QuatEnc

/-! The vector `r` over `Z_267` with `s = 222`, given by the places of its values `1` and `-1`. -/

set_option Elab.async false

open Finset

namespace OD4.Ratio

open OD4.Weak

def pos222 : Fin 4 → List (ZMod 267) :=
  ![[9, 18, 21, 27, 36, 39, 42, 45, 54, 63, 69, 72, 78, 84, 90, 93, 105, 108, 126, 138, 144, 147, 153, 156, 165, 168, 180, 186, 207, 210, 216, 237, 252],
    [2, 8, 26, 32, 35, 62, 89, 104, 119, 128, 134, 140, 149, 167, 179, 182, 191, 194, 209, 230, 242, 245, 248],
    [1, 4, 7, 13, 16, 28, 31, 46, 49, 52, 55, 64, 67, 70, 79, 91, 97, 103, 112, 115, 121, 124, 145, 151, 181, 184, 187, 190, 193, 196, 199, 202, 208, 214, 217, 220, 223, 226, 229, 238, 247, 250, 256, 262],
    [14, 23, 56, 92, 95, 101, 113, 137, 185, 206, 224]]

def neg222 : Fin 4 → List (ZMod 267) :=
  ![[15, 30, 51, 57, 60, 81, 87, 99, 102, 111, 114, 120, 123, 129, 141, 159, 162, 174, 177, 183, 189, 195, 198, 204, 213, 222, 225, 228, 231, 240, 246, 249, 258],
    [11, 29, 38, 44, 50, 59, 74, 116, 143, 146, 152, 170, 176, 197, 200, 203, 215, 236, 251, 254, 263, 266],
    [19, 22, 25, 37, 43, 58, 61, 73, 76, 82, 85, 88, 100, 118, 127, 130, 133, 139, 148, 154, 163, 166, 172, 175, 178, 205, 211, 232, 235, 241, 244, 253, 259, 265],
    [5, 17, 20, 41, 47, 53, 65, 68, 71, 77, 80, 83, 86, 122, 155, 164, 188, 212, 218, 221, 239, 260]]

def r222 : Fin 4 → ZMod 267 → ℤ := rPN pos222 neg222

lemma zero222 : ∀ j, r222 j 0 = 0 := by
  decide +kernel

lemma skewA222 : ∀ g, r222 0 (-g) = -r222 0 g :=
  skew_of_perm (pos222 0) (neg222 0) (by decide +kernel)

lemma skewB222 : ∀ g, r222 1 (-g) + r222 2 (-g) + r222 3 (-g)
    = -(r222 1 g + r222 2 g + r222 3 g) :=
  skew3_of_perm pos222 neg222 (by decide +kernel)

lemma ent222_0 : ∀ g, r222 0 g = 0 ∨ r222 0 g = 1 ∨ r222 0 g = -1 := by
  decide +kernel

lemma ent222_1 : ∀ g, r222 1 g = 0 ∨ r222 1 g = 1 ∨ r222 1 g = -1 := by
  decide +kernel

lemma ent222_2 : ∀ g, r222 2 g = 0 ∨ r222 2 g = 1 ∨ r222 2 g = -1 := by
  decide +kernel

lemma ent222_3 : ∀ g, r222 3 g = 0 ∨ r222 3 g = 1 ∨ r222 3 g = -1 := by
  decide +kernel

lemma ent222 : ∀ j g, r222 j g = 0 ∨ r222 j g = 1 ∨ r222 j g = -1 := by
  intro j g
  fin_cases j
  · exact ent222_0 g
  · exact ent222_1 g
  · exact ent222_2 g
  · exact ent222_3 g

lemma disj222_01 : ∀ g, r222 0 g = 0 ∨ r222 1 g = 0 := by
  decide +kernel

lemma disj222_02 : ∀ g, r222 0 g = 0 ∨ r222 2 g = 0 := by
  decide +kernel

lemma disj222_03 : ∀ g, r222 0 g = 0 ∨ r222 3 g = 0 := by
  decide +kernel

lemma disj222_12 : ∀ g, r222 1 g = 0 ∨ r222 2 g = 0 := by
  decide +kernel

lemma disj222_13 : ∀ g, r222 1 g = 0 ∨ r222 3 g = 0 := by
  decide +kernel

lemma disj222_23 : ∀ g, r222 2 g = 0 ∨ r222 3 g = 0 := by
  decide +kernel

lemma disj222 : ∀ j k, j ≠ k → ∀ g, r222 j g = 0 ∨ r222 k g = 0 := by
  intro j k h g
  fin_cases j <;> fin_cases k
  · exact absurd h (by decide)
  · exact disj222_01 g
  · exact disj222_02 g
  · exact disj222_03 g
  · exact (disj222_01 g).symm
  · exact absurd h (by decide)
  · exact disj222_12 g
  · exact disj222_13 g
  · exact (disj222_02 g).symm
  · exact (disj222_12 g).symm
  · exact absurd h (by decide)
  · exact disj222_23 g
  · exact (disj222_03 g).symm
  · exact (disj222_13 g).symm
  · exact (disj222_23 g).symm
  · exact absurd h (by decide)

lemma bound222 : (∑ j, ((pos222 j).length + (neg222 j).length) ^ 2) + 222 < 65535 := by
  decide +kernel

lemma enc222 : (∑ j, (enc (pos222 j) * renc (pos222 j) + enc (neg222 j) * renc (neg222 j)))
      % (65536 ^ 267 - 1)
    = (∑ j, (enc (pos222 j) * renc (neg222 j) + enc (neg222 j) * renc (pos222 j)) + 222)
      % (65536 ^ 267 - 1) := by
  decide +kernel

lemma norm222 : ∀ g, ∑ j, ∑ h, r222 j h * r222 j (h - g)
    = if g = 0 then ((222 : ℕ) : ℤ) else 0 :=
  norm_of_enc pos222 neg222 222 bound222 enc222

/-- the weak solution of type `(1, 3, 222, 666)` -/
def sol_1_3_222_666 : WeakSol (ZMod 267) ![1, 3, 222, 3 * 222] :=
  ofQuat r222 ent222 disj222 zero222 skewA222 skewB222 222 norm222

end OD4.Ratio
