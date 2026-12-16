import Mathlib

/-!
# Kronecker products of the matrices `I₂, G, K, L`

The matrices of the lemma on the classical designs `OD(8;1_8)` and `OD(16;1_9)`.

`letter R a` for `a = 0, 1, 2, 3` is `I₂, G, K, L` over a commutative ring `R`. Two letters
commute or anticommute (`letter_comm`, sign `sgnZ`), a letter is symmetric or skew
(`letter_transpose`, sign `tauZ`) and its square is `±1` (`letter_sq`). The products `W3` and
`W4` of three and four letters inherit these rules with the product of the signs. The matrices
`ω₁, …, ω₇` of order `8` are `omegaW R 1, …, omegaW R 7`, and the eight matrices `ωᵢ ⊗ K`,
`I₈ ⊗ L` of order `16` are `OmegaW R 1, …, OmegaW R 8`.
-/

open Matrix
open scoped Kronecker

set_option linter.unusedSectionVars false

namespace OD3

section KronGeneral

variable {α : Type*} [CommRing α] {l m : Type*} [Fintype l] [DecidableEq l] [Fintype m]
  [DecidableEq m]

lemma neg_kron (A : Matrix l l α) (B : Matrix m m α) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  rw [← neg_one_smul α A, smul_kronecker, neg_one_smul]

lemma kron_neg (A : Matrix l l α) (B : Matrix m m α) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  rw [← neg_one_smul α B, kronecker_smul, neg_one_smul]

lemma kr_skew1 {A : Matrix l l α} (hA : Aᵀ = -A) :
    (A ⊗ₖ (1 : Matrix m m α))ᵀ = -(A ⊗ₖ (1 : Matrix m m α)) := by
  rw [← kroneckerMap_transpose, hA, transpose_one, neg_kron]

lemma kr_sq1 {A : Matrix l l α} (hA : A * A = -1) :
    (A ⊗ₖ (1 : Matrix m m α)) * (A ⊗ₖ (1 : Matrix m m α)) = -1 := by
  rw [← mul_kronecker_mul, hA, Matrix.mul_one, neg_kron, one_kronecker_one]

lemma kr_anti11 {A B : Matrix l l α} (h : A * B = -(B * A)) :
    (A ⊗ₖ (1 : Matrix m m α)) * (B ⊗ₖ (1 : Matrix m m α)) =
      -((B ⊗ₖ (1 : Matrix m m α)) * (A ⊗ₖ (1 : Matrix m m α))) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, h, neg_kron]

lemma kr_skew2 {W : Matrix l l α} {Q : Matrix m m α} (hW : Wᵀ = W) (hQ : Qᵀ = -Q) :
    (W ⊗ₖ Q)ᵀ = -(W ⊗ₖ Q) := by
  rw [← kroneckerMap_transpose, hW, hQ, kron_neg]

lemma kr_sq2 {W : Matrix l l α} {Q : Matrix m m α} (hW : W * W = 1) (hQ : Q * Q = -1) :
    (W ⊗ₖ Q) * (W ⊗ₖ Q) = -1 := by
  rw [← mul_kronecker_mul, hW, hQ, kron_neg, one_kronecker_one]

lemma kr_anti12 {A W : Matrix l l α} (Q : Matrix m m α) (h : A * W = -(W * A)) :
    (A ⊗ₖ (1 : Matrix m m α)) * (W ⊗ₖ Q) = -((W ⊗ₖ Q) * (A ⊗ₖ (1 : Matrix m m α))) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, h, Matrix.one_mul, Matrix.mul_one, neg_kron]

lemma kr_anti22 {W : Matrix l l α} {Q Q' : Matrix m m α} (hW : W * W = 1)
    (h : Q * Q' = -(Q' * Q)) : (W ⊗ₖ Q) * (W ⊗ₖ Q') = -((W ⊗ₖ Q') * (W ⊗ₖ Q)) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hW, h, kron_neg]

end KronGeneral

/-! ## The letters `I₂, G, K, L` -/

/-- `letter R 0, 1, 2, 3` are `I₂`, `G = [[0,1],[1,0]]`, `K = [[1,0],[0,-1]]`,
`L = [[0,1],[-1,0]]`. -/
def letter (R : Type*) [CommRing R] : Fin 4 → Matrix (Fin 2) (Fin 2) R :=
  ![1, !![0, 1; 1, 0], !![1, 0; 0, -1], !![0, 1; -1, 0]]

/-- two letters commute (`1`) or anticommute (`-1`) -/
def sgnZ (a b : Fin 4) : ℤ := if a = 0 ∨ b = 0 ∨ a = b then 1 else -1

/-- a letter is symmetric (`1`) or skew (`-1`); this is also its square -/
def tauZ (a : Fin 4) : ℤ := if a = 3 then -1 else 1

variable (R : Type*) [CommRing R]

lemma letter_comm (a b : Fin 4) :
    letter R a * letter R b = ((sgnZ a b : ℤ) : R) • (letter R b * letter R a) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [letter, sgnZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma letter_transpose (a : Fin 4) : (letter R a)ᵀ = ((tauZ a : ℤ) : R) • letter R a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [letter, tauZ]

lemma letter_sq (a : Fin 4) : letter R a * letter R a = ((tauZ a : ℤ) : R) • 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [letter, tauZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma letter_entries (a : Fin 4) (i j : Fin 2) :
    letter ℤ a i j = 0 ∨ letter ℤ a i j = 1 ∨ letter ℤ a i j = -1 := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [letter]

/-! ## Products of three and four letters -/

/-- the index set `(Fin 2 × Fin 2) × Fin 2` of the matrices of order `8` -/
abbrev I8 := (Fin 2 × Fin 2) × Fin 2

/-- the index set of the matrices of order `16` -/
abbrev I16 := I8 × Fin 2

def W3 (a b c : Fin 4) : Matrix I8 I8 R := letter R a ⊗ₖ letter R b ⊗ₖ letter R c

def W4 (a b c d : Fin 4) : Matrix I16 I16 R := W3 R a b c ⊗ₖ letter R d

lemma W3_comm (a b c a' b' c' : Fin 4) :
    W3 R a b c * W3 R a' b' c' =
      ((sgnZ a a' * sgnZ b b' * sgnZ c c' : ℤ) : R) • (W3 R a' b' c' * W3 R a b c) := by
  simp only [W3, ← mul_kronecker_mul]
  rw [letter_comm R a a', letter_comm R b b', letter_comm R c c']
  simp only [smul_kronecker, kronecker_smul, smul_smul]
  congr 1
  push_cast
  ring

lemma W3_transpose (a b c : Fin 4) :
    (W3 R a b c)ᵀ = ((tauZ a * tauZ b * tauZ c : ℤ) : R) • W3 R a b c := by
  simp only [W3, ← kroneckerMap_transpose]
  rw [letter_transpose R a, letter_transpose R b, letter_transpose R c]
  simp only [smul_kronecker, kronecker_smul, smul_smul]
  congr 1
  push_cast
  ring

lemma W3_sq (a b c : Fin 4) :
    W3 R a b c * W3 R a b c = ((tauZ a * tauZ b * tauZ c : ℤ) : R) • 1 := by
  simp only [W3, ← mul_kronecker_mul]
  rw [letter_sq R a, letter_sq R b, letter_sq R c]
  simp only [smul_kronecker, kronecker_smul, smul_smul, one_kronecker_one]
  congr 1
  push_cast
  ring

lemma W3_one : W3 R 0 0 0 = 1 := by
  have h : letter R 0 = 1 := rfl
  simp only [W3, h, one_kronecker_one]

lemma W4_comm (a b c d a' b' c' d' : Fin 4) :
    W4 R a b c d * W4 R a' b' c' d' =
      ((sgnZ a a' * sgnZ b b' * sgnZ c c' * sgnZ d d' : ℤ) : R) •
        (W4 R a' b' c' d' * W4 R a b c d) := by
  simp only [W4, ← mul_kronecker_mul]
  rw [W3_comm R a b c a' b' c', letter_comm R d d']
  simp only [smul_kronecker, kronecker_smul, smul_smul]
  congr 1
  push_cast
  ring

lemma W4_transpose (a b c d : Fin 4) :
    (W4 R a b c d)ᵀ = ((tauZ a * tauZ b * tauZ c * tauZ d : ℤ) : R) • W4 R a b c d := by
  simp only [W4, ← kroneckerMap_transpose]
  rw [W3_transpose R a b c, letter_transpose R d]
  simp only [smul_kronecker, kronecker_smul, smul_smul]
  congr 1
  push_cast
  ring

lemma W4_sq (a b c d : Fin 4) :
    W4 R a b c d * W4 R a b c d = ((tauZ a * tauZ b * tauZ c * tauZ d : ℤ) : R) • 1 := by
  simp only [W4, ← mul_kronecker_mul]
  rw [W3_sq R a b c, letter_sq R d]
  simp only [smul_kronecker, kronecker_smul, smul_smul, one_kronecker_one]
  congr 1
  push_cast
  ring

/-! ## The matrices `ω₁, …, ω₇` and `Ω₁, …, Ω₈` -/

/-- the words: `ωᵢ = letter (wA i) ⊗ letter (wB i) ⊗ letter (wC i)`, and
`Ωᵢ = ωᵢ ⊗ K` for `i ≤ 7`, `Ω₈ = I₈ ⊗ L` (the fourth letter is `wD i`) -/
def wA (i : ℕ) : Fin 4 := ([0, 3, 3, 0, 0, 1, 2, 3, 0] : List (Fin 4)).getD i 0
def wB (i : ℕ) : Fin 4 := ([0, 1, 2, 3, 3, 0, 0, 3, 0] : List (Fin 4)).getD i 0
def wC (i : ℕ) : Fin 4 := ([0, 0, 0, 1, 2, 3, 3, 3, 0] : List (Fin 4)).getD i 0
def wD (i : ℕ) : Fin 4 := ([0, 2, 2, 2, 2, 2, 2, 2, 3] : List (Fin 4)).getD i 0

def omegaW (i : ℕ) : Matrix I8 I8 R := W3 R (wA i) (wB i) (wC i)

def OmegaW (i : ℕ) : Matrix I16 I16 R := W4 R (wA i) (wB i) (wC i) (wD i)

lemma omegaW_skew (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 7) : (omegaW R i)ᵀ = -omegaW R i := by
  have h : tauZ (wA i) * tauZ (wB i) * tauZ (wC i) = -1 := by interval_cases i <;> decide
  rw [omegaW, W3_transpose, h]
  simp

lemma omegaW_sq (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 7) : omegaW R i * omegaW R i = -1 := by
  have h : tauZ (wA i) * tauZ (wB i) * tauZ (wC i) = -1 := by interval_cases i <;> decide
  rw [omegaW, W3_sq, h]
  simp

lemma omegaW_anti (i j : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 7) (h3 : 1 ≤ j) (h4 : j ≤ 7) (hij : i ≠ j) :
    omegaW R i * omegaW R j = -(omegaW R j * omegaW R i) := by
  have h : sgnZ (wA i) (wA j) * sgnZ (wB i) (wB j) * sgnZ (wC i) (wC j) = -1 := by
    interval_cases i <;> interval_cases j <;> first | exact absurd rfl hij | decide
  rw [omegaW, omegaW, W3_comm, h]
  simp

lemma OmegaW_skew (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 8) : (OmegaW R i)ᵀ = -OmegaW R i := by
  have h : tauZ (wA i) * tauZ (wB i) * tauZ (wC i) * tauZ (wD i) = -1 := by
    interval_cases i <;> decide
  rw [OmegaW, W4_transpose, h]
  simp

lemma OmegaW_sq (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 8) : OmegaW R i * OmegaW R i = -1 := by
  have h : tauZ (wA i) * tauZ (wB i) * tauZ (wC i) * tauZ (wD i) = -1 := by
    interval_cases i <;> decide
  rw [OmegaW, W4_sq, h]
  simp

lemma OmegaW_anti (i j : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 8) (h3 : 1 ≤ j) (h4 : j ≤ 8) (hij : i ≠ j) :
    OmegaW R i * OmegaW R j = -(OmegaW R j * OmegaW R i) := by
  have h : sgnZ (wA i) (wA j) * sgnZ (wB i) (wB j) * sgnZ (wC i) (wC j) *
      sgnZ (wD i) (wD j) = -1 := by
    interval_cases i <;> interval_cases j <;> first | exact absurd rfl hij | decide
  rw [OmegaW, OmegaW, W4_comm, h]
  simp

/-! ## Entries in `{0, 1, -1}` -/

/-- all entries are `0`, `1` or `-1` -/
def E01 {ι κ : Type*} (M : Matrix ι κ ℤ) : Prop := ∀ i j, M i j = 0 ∨ M i j = 1 ∨ M i j = -1

lemma E01_mul {x y : ℤ} (hx : x = 0 ∨ x = 1 ∨ x = -1) (hy : y = 0 ∨ y = 1 ∨ y = -1) :
    x * y = 0 ∨ x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp

lemma E01_kron {ι κ ι' κ' : Type*} {A : Matrix ι κ ℤ} {B : Matrix ι' κ' ℤ} (hA : E01 A)
    (hB : E01 B) : E01 (A ⊗ₖ B) := fun i j => by
  rw [kroneckerMap_apply]; exact E01_mul (hA _ _) (hB _ _)

lemma E01_letter (a : Fin 4) : E01 (letter ℤ a) := fun i j => letter_entries a i j

lemma E01_W4 (a b c d : Fin 4) : E01 (W4 ℤ a b c d) :=
  E01_kron (E01_kron (E01_kron (E01_letter a) (E01_letter b)) (E01_letter c)) (E01_letter d)

lemma E01_W3 (a b c : Fin 4) : E01 (W3 ℤ a b c) :=
  E01_kron (E01_kron (E01_letter a) (E01_letter b)) (E01_letter c)

/-! ## Numbering the index sets -/

/-- `(Fin 2 × Fin 2) × Fin 2 ≃ Fin 8` -/
def e8 : I8 ≃ Fin 8 :=
  ((finProdFinEquiv.prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv).trans
    (finCongr (by norm_num))

/-- `((Fin 2 × Fin 2) × Fin 2) × Fin 2 ≃ Fin 16` -/
def e16 : I16 ≃ Fin 16 :=
  ((e8.prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv).trans (finCongr (by norm_num))

end OD3
