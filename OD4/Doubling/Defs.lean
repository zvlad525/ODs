import OD3.Statement

/-!
# The four-part doubling: definitions

`IsOD n u s M` (from `OD3/Statement.lean`) says that `M 0, ..., M (u-1)` are the coefficient matrices of an orthogonal
design `OD(n; s 0, ..., s (u-1))`.
-/

open Matrix OD3.Statement
open scoped Kronecker

namespace OD4.Doubling

/-- the matrix `diag(1, -1)` -/
def G : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

/-- the symmetric permutation matrix -/
def K : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

/-- the skew matrix of order 2 -/
def L : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

/-- the numbering of the rows and columns of a Kronecker product with a matrix of order 2 -/
def pos (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) := finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))

/-- the Kronecker product `X ⊗ V` of a matrix of order `n` and a matrix of order 2, as a matrix of order `2n` -/
def kr {n : ℕ} (X : Matrix (Fin n) (Fin n) ℤ) (V : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℤ :=
  (X ⊗ₖ V).submatrix (pos n).symm (pos n).symm

/-- `X` and `Y` are amicable. -/
def Amicable {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℤ) : Prop := X * Yᵀ = Y * Xᵀ

/-- the equation of two coefficient matrices of an orthogonal design -/
def Anti {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℤ) : Prop := X * Yᵀ + Y * Xᵀ = 0

/-- The equations of the four-part doubling. The matrices `M_a`, `M'_b`, `N_c`, `N'_d` have entries `0, 1, -1`, and each
matrix `X` satisfies `X Xᵀ = w(X) I`. The `M_a` are amicable to the `M'_b` and the `N_c` are amicable to the `N'_d` (`r1`). Every
other pair of two matrices of the list satisfies `X Yᵀ + Y Xᵀ = 0` (`r2`). -/
structure FourParts {n p p' q q' : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) ℤ) (M' : Fin p' → Matrix (Fin n) (Fin n) ℤ)
    (N : Fin q → Matrix (Fin n) (Fin n) ℤ) (N' : Fin q' → Matrix (Fin n) (Fin n) ℤ)
    (w : Fin p → ℕ) (w' : Fin p' → ℕ) (v : Fin q → ℕ) (v' : Fin q' → ℕ) : Prop where
  entM : ∀ a, Entries01 (M a)
  entM' : ∀ b, Entries01 (M' b)
  entN : ∀ c, Entries01 (N c)
  entN' : ∀ d, Entries01 (N' d)
  orthM : ∀ a, M a * (M a)ᵀ = ((w a : ℕ) : ℤ) • 1
  orthM' : ∀ b, M' b * (M' b)ᵀ = ((w' b : ℕ) : ℤ) • 1
  orthN : ∀ c, N c * (N c)ᵀ = ((v c : ℕ) : ℤ) • 1
  orthN' : ∀ d, N' d * (N' d)ᵀ = ((v' d : ℕ) : ℤ) • 1
  r1M : ∀ a b, Amicable (M a) (M' b)
  r1N : ∀ c d, Amicable (N c) (N' d)
  r2MM : ∀ a a', a ≠ a' → Anti (M a) (M a')
  r2M'M' : ∀ b b', b ≠ b' → Anti (M' b) (M' b')
  r2NN : ∀ c c', c ≠ c' → Anti (N c) (N c')
  r2N'N' : ∀ d d', d ≠ d' → Anti (N' d) (N' d')
  r2MN : ∀ a c, Anti (M a) (N c)
  r2MN' : ∀ a d, Anti (M a) (N' d)
  r2M'N : ∀ b c, Anti (M' b) (N c)
  r2M'N' : ∀ b d, Anti (M' b) (N' d)

end OD4.Doubling
