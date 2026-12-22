import OD4.EightTwo.Data

/-!
# The matrices of order 48

The index set is (a plane, a point of the frame), of size `6 * 8`. The planes are numbered `0, 1, 2` and `3, 4, 5`.
-/

open Matrix

namespace OD4.EightTwo

abbrev Ix := Fin 6 × Fin 8

/-- the sign patterns of order 6 -/
def pA1 : Matrix (Fin 6) (Fin 6) ℤ := !![1,0,0,0,0,0; 0,1,0,0,0,0; 0,0,1,0,0,0; 0,0,0,1,0,0; 0,0,0,0,1,0; 0,0,0,0,0,1]
def pB1 : Matrix (Fin 6) (Fin 6) ℤ := !![0,0,0,1,0,0; 0,0,0,0,1,0; 0,0,0,0,0,1; -1,0,0,0,0,0; 0,-1,0,0,0,0; 0,0,-1,0,0,0]
def pA2 : Matrix (Fin 6) (Fin 6) ℤ := !![0,0,0,0,1,0; 0,0,0,0,0,1; 0,0,0,1,0,0; 0,0,-1,0,0,0; -1,0,0,0,0,0; 0,-1,0,0,0,0]
def pB2 : Matrix (Fin 6) (Fin 6) ℤ := !![0,-1,0,0,0,0; 0,0,-1,0,0,0; -1,0,0,0,0,0; 0,0,0,0,0,-1; 0,0,0,-1,0,0; 0,0,0,0,-1,0]

/-- the matrix of order 48 with the block `p r s • H r s` in the place `(r, s)` -/
def blk (H : Fin 6 → Fin 6 → Matrix (Fin 8) (Fin 8) ℤ) (p : Matrix (Fin 6) (Fin 6) ℤ) : Matrix Ix Ix ℤ :=
  Matrix.of fun i j => p i.1 j.1 * H i.1 j.1 i.2 j.2

/-- the block diagonal matrix with the matrix number `i` of the frame `F r` in the place `(r, r)` -/
def diagF (F : Fin 6 → Fin 7 → Matrix (Fin 8) (Fin 8) ℤ) (i : Fin 7) : Matrix Ix Ix ℤ :=
  Matrix.of fun x y => if x.1 = y.1 then F x.1 i x.2 y.2 else 0

end OD4.EightTwo
