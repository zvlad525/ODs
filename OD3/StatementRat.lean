import OD3.Statement
import OD3.Rational.OD
import OD3.Rational.FinForm

/-!
# Rational families and the classical designs: statements

All final statements of this part and the definitions they use are in this file; the proofs
are in the folder `OD3/Rational` (each proof here is a short call). Matrices are `n × n`
rational matrices `Matrix (Fin n) (Fin n) ℚ` (integer matrices for the designs), `Mᵀ` is the
transpose, `1` the identity matrix, `c • 1` the scalar matrix `c I`, and `A ⊗ₖ B` the
Kronecker product (indexed by pairs of indices). Types are numbered from `0` as in
`OD3/Statement.lean`: the type `(s_1, …, s_u)` is a function `Fin u → ℕ`, for example
`![1, 1, 1, 1, 2, 3]` or `fun i => if (i : ℕ) < 8 * q + 7 then 1 else t`.

The orthogonal designs are those of `OD3/Statement.lean` (imported, not redefined):
`IsOD n u s M` says that `M 0, …, M (u-1) : Matrix (Fin n) (Fin n) ℤ` have entries in
`{0, 1, -1}` (`Entries01`), pairwise disjoint supports (`SuppDisjoint`), and satisfy
`M i * (M i)ᵀ = (s i) • 1` and `M i * (M i')ᵀ + M i' * (M i)ᵀ = 0` for `i ≠ i'`.

Statements:
* `IsRatFamily`, `isRatFamily_of_isOD`: rational families (the equations of the coefficient
  matrices).
* `matG`, `matK`, `matL`, `omega`, `Omega`: the matrices of the lemma on the classical designs
  `OD(8;1_8)` and `OD(16;1_9)`, over any commutative ring; `classical_omega`, `classical_Omega`,
  `classical_od8`, `classical_od16`.
* `b_rat_a`, `b_rat_b`, `bRatC`, `b_rat_c`, `b_rat_c_classical`: the rational construction lemma,
  parts (a), (b), (c).
* `cor_b_rat_a1`, `cor_b_rat_a2`, `cor_b_rat_b`, `cor_b_rat_c`: the corollary on the existence of
  rational families.
* `rat_family_oct_7`, `rat_family_oct_3`, `rat_family_ladder_8q8`: rational families of the
  types of `no_od_oct_7`, `no_od_oct_3` and `no_od_ladder_8q8` (`OD3/Statement.lean`) in the orders
  `16^(q+1)`, `2 * 16^(q+1)` and `2^(4q+5)`.
-/

open Matrix
open scoped Kronecker
open OD3.Statement (IsOD)

namespace OD3.StatementRat

/-- A rational family of type `s` and order `n` (the equations of the coefficient matrices):
`M i * (M i)ᵀ = (s i) • 1` and `M i * (M i')ᵀ + M i' * (M i)ᵀ = 0` for `i ≠ i'`. -/
structure IsRatFamily (n u : ℕ) (s : Fin u → ℕ) (M : Fin u → Matrix (Fin n) (Fin n) ℚ) :
    Prop where
  orth : ∀ i, M i * (M i)ᵀ = ((s i : ℕ) : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)
  anti : ∀ i i', i ≠ i' → M i * (M i')ᵀ + M i' * (M i)ᵀ = 0

/-- The coefficient matrices of an orthogonal design, read as rational matrices, are a rational
family of the same type and order. -/
theorem isRatFamily_of_isOD {n u : ℕ} {s : Fin u → ℕ} {M : Fin u → Matrix (Fin n) (Fin n) ℤ}
    (h : IsOD n u s M) : IsRatFamily n u s (fun i => (M i).map (Int.cast : ℤ → ℚ)) where
  orth i := by
    ext a b
    have h1 := congrFun (congrFun (h.orth i) a) b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] at h1 ⊢
    split_ifs at h1 ⊢ <;> exact_mod_cast h1
  anti i i' hii := by
    ext a b
    have h1 := congrFun (congrFun (h.anti i i' hii) a) b
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.zero_apply] at h1 ⊢
    exact_mod_cast h1

/-! ## The lemma on the classical designs `OD(8;1_8)` and `OD(16;1_9)` -/

/-- `G = [[0, 1], [1, 0]]` -/
def matG (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![0, 1; 1, 0]

/-- `K = [[1, 0], [0, -1]]` -/
def matK (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![1, 0; 0, -1]

/-- `L = [[0, 1], [-1, 0]]` -/
def matL (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![0, 1; -1, 0]

/-- `ω₁ = L ⊗ G ⊗ I₂, ω₂ = L ⊗ K ⊗ I₂, ω₃ = I₂ ⊗ L ⊗ G, ω₄ = I₂ ⊗ L ⊗ K, ω₅ = G ⊗ I₂ ⊗ L,
ω₆ = K ⊗ I₂ ⊗ L, ω₇ = L ⊗ L ⊗ L` (numbered `0, …, 6`), matrices of order `8` indexed by
`(Fin 2 × Fin 2) × Fin 2`. -/
def omega (R : Type*) [CommRing R] :
    Fin 7 → Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) R :=
  ![matL R ⊗ₖ matG R ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R),
    matL R ⊗ₖ matK R ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R),
    (1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ matL R ⊗ₖ matG R,
    (1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ matL R ⊗ₖ matK R,
    matG R ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ matL R,
    matK R ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ matL R,
    matL R ⊗ₖ matL R ⊗ₖ matL R]

/-- the eight matrices `ω₁ ⊗ K, …, ω₇ ⊗ K, I₈ ⊗ L` of order `16` (numbered `0, …, 7`) -/
def Omega (R : Type*) [CommRing R] :
    Fin 8 → Matrix (((Fin 2 × Fin 2) × Fin 2) × Fin 2) (((Fin 2 × Fin 2) × Fin 2) × Fin 2) R :=
  ![omega R 0 ⊗ₖ matK R, omega R 1 ⊗ₖ matK R, omega R 2 ⊗ₖ matK R, omega R 3 ⊗ₖ matK R,
    omega R 4 ⊗ₖ matK R, omega R 5 ⊗ₖ matK R, omega R 6 ⊗ₖ matK R,
    (1 : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) R) ⊗ₖ matL R]

lemma omega_eq (R : Type*) [CommRing R] (i : Fin 7) : omega R i = omegaW R ((i : ℕ) + 1) := by
  fin_cases i <;> rfl

lemma Omega_eq (R : Type*) [CommRing R] (i : Fin 8) : Omega R i = OmegaW R ((i : ℕ) + 1) := by
  fin_cases i
  all_goals first
    | rfl
    | (show _ = W3 R 0 0 0 ⊗ₖ letter R 3
       rw [W3_one]
       rfl)

/-- The lemma on the classical designs `OD(8;1_8)` and `OD(16;1_9)`, first part: `ω₁, …, ω₇` are
skew with the square `-1` and any two of them anticommute (over every commutative ring, in
particular over `ℤ` and `ℚ`). -/
theorem classical_omega (R : Type*) [CommRing R] :
    (∀ i, (omega R i)ᵀ = -omega R i) ∧ (∀ i, omega R i * omega R i = -1) ∧
    (∀ i j, i ≠ j → omega R i * omega R j = -(omega R j * omega R i)) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩ <;> simp only [omega_eq]
  · exact omegaW_skew R _ (by omega) (by omega)
  · exact omegaW_sq R _ (by omega) (by omega)
  · exact omegaW_anti R _ _ (by omega) (by omega) (by omega) (by omega)
      (fun h => hij (Fin.ext (by omega)))

/-- The lemma on the classical designs `OD(8;1_8)` and `OD(16;1_9)`, second part: the eight matrices
of order `16` are skew with the square `-1` and any two of them anticommute. -/
theorem classical_Omega (R : Type*) [CommRing R] :
    (∀ i, (Omega R i)ᵀ = -Omega R i) ∧ (∀ i, Omega R i * Omega R i = -1) ∧
    (∀ i j, i ≠ j → Omega R i * Omega R j = -(Omega R j * Omega R i)) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩ <;> simp only [Omega_eq]
  · exact OmegaW_skew R _ (by omega) (by omega)
  · exact OmegaW_sq R _ (by omega) (by omega)
  · exact OmegaW_anti R _ _ (by omega) (by omega) (by omega) (by omega)
      (fun h => hij (Fin.ext (by omega)))

/-- The lemma on the classical designs `OD(8;1_8)` and `OD(16;1_9)`: an `OD(8;1_8)` exists
(`I₈, ω₁, …, ω₇`). -/
theorem classical_od8 : ∃ M : Fin 8 → Matrix (Fin 8) (Fin 8) ℤ, IsOD 8 8 (fun _ => 1) M :=
  ⟨_, od8_int⟩

/-- The lemma on the classical designs `OD(8;1_8)` and `OD(16;1_9)`: an `OD(16;1_9)` exists (`I₁₆`
and the eight matrices of order `16`). -/
theorem classical_od16 : ∃ M : Fin 9 → Matrix (Fin 16) (Fin 16) ℤ, IsOD 16 9 (fun _ => 1) M :=
  ⟨_, od16_int⟩

/-! ## The rational construction lemma -/

/-- The rational construction lemma, part (a): let `Q 0, …, Q (r-1)` be skew, any two
anticommuting, with the square `-1`, and put `Q₀ = I` and `Qⱼ = Q (j-1)` for `1 ≤ j ≤ r`
(`Fin.cons 1 Q`). If `P Pᵀ = diag(σ)` for a rational `u × (r+1)` matrix `P`, the matrices
`M i = ∑ⱼ P i j • Qⱼ` are a rational family of type `σ`. -/
theorem b_rat_a (n r u : ℕ) (Q : Fin r → Matrix (Fin n) (Fin n) ℚ)
    (hskew : ∀ j, (Q j)ᵀ = -Q j) (hsq : ∀ j, Q j * Q j = -1)
    (hanti : ∀ j l, j ≠ l → Q j * Q l = -(Q l * Q j))
    (P : Matrix (Fin u) (Fin (r + 1)) ℚ) (σ : Fin u → ℕ)
    (hP : P * Pᵀ = Matrix.diagonal (fun i => (σ i : ℚ))) :
    IsRatFamily n u σ
      (fun i => ∑ j, P i j • (Fin.cons 1 Q : Fin (r + 1) → Matrix (Fin n) (Fin n) ℚ) j) :=
  ⟨(b_rat_a_gen Q hskew hsq hanti P _ hP).1, (b_rat_a_gen Q hskew hsq hanti P _ hP).2⟩

/-- The rational construction lemma, part (b): `N 0, …, N (v-1)` (`N₁, …, N_v` with indices
from 1) skew, any two anticommuting, with `N i * N i = -(s i) • 1`, `v ≥ 3` and
`s 0 = s 1 = s 2 = 1`, and `t > 0`: there are `v + 1` skew matrices of order `2n`, any two
anticommuting, with the squares `-(s 0), …, -(s (v-1))` (`N' i.castSucc`) and `-t`
(`N' (Fin.last v)`). The `s i` need not be positive. -/
theorem b_rat_b (n v t : ℕ) (hv : 3 ≤ v) (ht : 0 < t) (N : Fin v → Matrix (Fin n) (Fin n) ℚ)
    (s : Fin v → ℕ) (hskew : ∀ i, (N i)ᵀ = -N i)
    (hsq : ∀ i, N i * N i = -((s i : ℕ) : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ))
    (hanti : ∀ i j, i ≠ j → N i * N j = -(N j * N i))
    (hs : ∀ i : Fin v, (i : ℕ) < 3 → s i = 1) :
    ∃ N' : Fin (v + 1) → Matrix (Fin (2 * n)) (Fin (2 * n)) ℚ,
      (∀ i, (N' i)ᵀ = -N' i) ∧
      (∀ i : Fin v, N' i.castSucc * N' i.castSucc =
        -((s i : ℕ) : ℚ) • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℚ)) ∧
      N' (Fin.last v) * N' (Fin.last v) =
        -((t : ℕ) : ℚ) • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℚ) ∧
      (∀ i j, i ≠ j → N' i * N' j = -(N' j * N' i)) :=
  b_rat_b_fin n v t hv ht N s hskew hsq hanti hs

/-- the `8 + r` matrices `Ωⱼ ⊗ Iₙ` and `Ω ⊗ Qᵢ` of the rational construction lemma, part (c),
`Ω = Ω₁ Ω₂ ⋯ Ω₈` -/
def bRatC {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] {r : ℕ}
    (Ω : Fin 8 → Matrix κ κ ℚ) (Q : Fin r → Matrix ι ι ℚ) :
    Fin 8 ⊕ Fin r → Matrix (κ × ι) (κ × ι) ℚ :=
  Sum.elim (fun j => Ω j ⊗ₖ (1 : Matrix ι ι ℚ)) (fun i => (List.ofFn Ω).prod ⊗ₖ Q i)

/-- The rational construction lemma, part (c), for any eight skew matrices `Ω 0, …, Ω 7` with
the square `-1`, any two anticommuting, in place of the eight matrices of the lemma on the
classical designs `OD(8;1_8)` and `OD(16;1_9)` (those satisfy the hypotheses by
`classical_Omega`; see `b_rat_c_classical`): the matrices `bRatC Ω Q` are skew with the square
`-1`, and any two of them anticommute. -/
theorem b_rat_c {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] {r : ℕ}
    (Ω : Fin 8 → Matrix κ κ ℚ) (hΩs : ∀ j, (Ω j)ᵀ = -Ω j) (hΩ2 : ∀ j, Ω j * Ω j = -1)
    (hΩa : ∀ j k, j ≠ k → Ω j * Ω k = -(Ω k * Ω j))
    (Q : Fin r → Matrix ι ι ℚ) (hQs : ∀ i, (Q i)ᵀ = -Q i) (hQ2 : ∀ i, Q i * Q i = -1)
    (hQa : ∀ i l, i ≠ l → Q i * Q l = -(Q l * Q i)) :
    (∀ a, (bRatC Ω Q a)ᵀ = -bRatC Ω Q a) ∧ (∀ a, bRatC Ω Q a * bRatC Ω Q a = -1) ∧
    (∀ a b, a ≠ b → bRatC Ω Q a * bRatC Ω Q b = -(bRatC Ω Q b * bRatC Ω Q a)) :=
  b_rat_c_gen Ω hΩs hΩ2 hΩa Q hQs hQ2 hQa

/-- The rational construction lemma, part (c), with the eight matrices `Omega ℚ` of the lemma on
the classical designs `OD(8;1_8)` and `OD(16;1_9)`; the new matrices have the order `16n`. -/
theorem b_rat_c_classical (n r : ℕ) (Q : Fin r → Matrix (Fin n) (Fin n) ℚ)
    (hQs : ∀ i, (Q i)ᵀ = -Q i) (hQ2 : ∀ i, Q i * Q i = -1)
    (hQa : ∀ i l, i ≠ l → Q i * Q l = -(Q l * Q i)) :
    (∀ a, (bRatC (Omega ℚ) Q a)ᵀ = -bRatC (Omega ℚ) Q a) ∧
    (∀ a, bRatC (Omega ℚ) Q a * bRatC (Omega ℚ) Q a = -1) ∧
    (∀ a b, a ≠ b →
      bRatC (Omega ℚ) Q a * bRatC (Omega ℚ) Q b = -(bRatC (Omega ℚ) Q b * bRatC (Omega ℚ) Q a)) :=
  b_rat_c (Omega ℚ) (classical_Omega ℚ).1 (classical_Omega ℚ).2.1 (classical_Omega ℚ).2.2
    Q hQs hQ2 hQa

/-! ## The corollary on the existence of rational families -/

lemma ofEqs {n u : ℕ} {s : Fin u → ℕ}
    (h : ∃ M : Fin u → Matrix (Fin n) (Fin n) ℚ, RatEqs n u s M) :
    ∃ M : Fin u → Matrix (Fin n) (Fin n) ℚ, IsRatFamily n u s M := by
  obtain ⟨M, h1, h2⟩ := h
  exact ⟨M, h1, h2⟩

/-- There is a rational family of type `(1, 1, 1, 1, 2, 3)` and order `8`. -/
theorem cor_b_rat_a1 :
    ∃ M : Fin 6 → Matrix (Fin 8) (Fin 8) ℚ, IsRatFamily 8 6 ![1, 1, 1, 1, 2, 3] M :=
  ofEqs cor_a1

/-- There is a rational family of type `(1_5, 2, t)` and order `8` if `t = x² + 2y²`. -/
theorem cor_b_rat_a2 (t : ℕ) (x y : ℤ) (h : (t : ℤ) = x ^ 2 + 2 * y ^ 2) :
    ∃ M : Fin 7 → Matrix (Fin 8) (Fin 8) ℚ, IsRatFamily 8 7 ![1, 1, 1, 1, 1, 2, t] M :=
  ofEqs (cor_a2 t x y h)

/-- For every `t > 0` there are rational families of the types `(1_6, 2, t)`, `(1_7, t)`, `(1_8, t)`
in the order `16` and of the types `(1_8, t)`, `(1_9, t)` in the order `32`. -/
theorem cor_b_rat_b (t : ℕ) (ht : 0 < t) :
    (∃ M : Fin 8 → Matrix (Fin 16) (Fin 16) ℚ, IsRatFamily 16 8 ![1, 1, 1, 1, 1, 1, 2, t] M) ∧
    (∃ M : Fin 8 → Matrix (Fin 16) (Fin 16) ℚ, IsRatFamily 16 8 ![1, 1, 1, 1, 1, 1, 1, t] M) ∧
    (∃ M : Fin 9 → Matrix (Fin 16) (Fin 16) ℚ,
      IsRatFamily 16 9 ![1, 1, 1, 1, 1, 1, 1, 1, t] M) ∧
    (∃ M : Fin 9 → Matrix (Fin 32) (Fin 32) ℚ,
      IsRatFamily 32 9 ![1, 1, 1, 1, 1, 1, 1, 1, t] M) ∧
    (∃ M : Fin 10 → Matrix (Fin 32) (Fin 32) ℚ,
      IsRatFamily 32 10 ![1, 1, 1, 1, 1, 1, 1, 1, 1, t] M) :=
  ⟨ofEqs (cor_b1 t ht), ofEqs (cor_b2 t ht), ofEqs (cor_b3 t ht), ofEqs (cor_b4 t ht),
    ofEqs (cor_b5 t ht)⟩

/-- For every `q ≥ 0` and `t > 0` there are rational families of the type `(1_{8q+8}, t)` in the
order `16^(q+1)` and of the type `(1_{8q+9}, t)` in the order `2 * 16^(q+1)`. -/
theorem cor_b_rat_c (q t : ℕ) (ht : 0 < t) :
    (∃ M : Fin (8 * q + 9) → Matrix (Fin (16 ^ (q + 1))) (Fin (16 ^ (q + 1))) ℚ,
      IsRatFamily (16 ^ (q + 1)) (8 * q + 9) (fun i => if (i : ℕ) < 8 * q + 8 then 1 else t) M) ∧
    (∃ M : Fin (8 * q + 10) → Matrix (Fin (2 * 16 ^ (q + 1))) (Fin (2 * 16 ^ (q + 1))) ℚ,
      IsRatFamily (2 * 16 ^ (q + 1)) (8 * q + 10)
        (fun i => if (i : ℕ) < 8 * q + 9 then 1 else t) M) :=
  ⟨ofEqs (cor_c1 q t ht), ofEqs (cor_c2 q t ht)⟩

/-! ## The three families used for the Asymptotic Sufficiency Conjecture -/

/-- There is a rational family of type `(1_{8q+7}, 7)` and order `16^(q+1)` (`cor_b_rat_c`, leaving
out one matrix of weight `1`). -/
theorem rat_family_oct_7 (q : ℕ) :
    ∃ M : Fin (8 * q + 8) → Matrix (Fin (16 ^ (q + 1))) (Fin (16 ^ (q + 1))) ℚ,
      IsRatFamily (16 ^ (q + 1)) (8 * q + 8) (fun i => if (i : ℕ) < 8 * q + 7 then 1 else 7) M :=
  ofEqs (fam_oct_7 q)

/-- There is a rational family of type `(1_{8q+9}, 3)` and order `2 * 16^(q+1)` (`cor_b_rat_c`). -/
theorem rat_family_oct_3 (q : ℕ) :
    ∃ M : Fin (8 * q + 10) → Matrix (Fin (2 * 16 ^ (q + 1))) (Fin (2 * 16 ^ (q + 1))) ℚ,
      IsRatFamily (2 * 16 ^ (q + 1)) (8 * q + 10)
        (fun i => if (i : ℕ) < 8 * q + 9 then 1 else 3) M :=
  ofEqs (fam_oct_3 q)

/-- There is a rational family of type `(1_{8q+8}, 2, 3)` and order `2^(4q+5)` (`b_rat_c` applied
`q` times to `ω₁, …, ω₇`, then `b_rat_b` for `t = 2` and for `t = 3`). -/
theorem rat_family_ladder_8q8 (q : ℕ) :
    ∃ M : Fin (8 * q + 10) → Matrix (Fin (2 ^ (4 * q + 5))) (Fin (2 ^ (4 * q + 5))) ℚ,
      IsRatFamily (2 ^ (4 * q + 5)) (8 * q + 10)
        (fun i => if (i : ℕ) < 8 * q + 8 then 1 else if (i : ℕ) = 8 * q + 8 then 2 else 3) M :=
  ofEqs (fam_ladder_8q8 q)

end OD3.StatementRat
