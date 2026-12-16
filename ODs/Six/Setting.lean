import ODs.Six.Col5
import ODs.Six.Restrict5

/-!
# The setting of the proof of the theorem that `OD(n; 1, 1, 1, 1, 1, 1, 2, 3)` forces `32 ∣ n`

`Set53 ι` is a (5,3)-family (`A 0, ..., A 4` stand for `A_1, ..., A_5`) together with the
two minimality conditions of a smallest counterexample: `n ≡ 16 (mod 32)` and every nonempty
closed union of blocks is the set of all coordinates.

Definitions (all over `ℚ` unless they are integer matrices):
* `J = A^{g_0} = A_1 A_2 A_3 A_4 A_5`, `H = J B`, `Z = H C` (integer matrices);
* `B' = (B - H)/2`, `Π_1 = A_1A_2A_3`, `Π_2 = A_1A_4A_5`, `Π_3 = A_2A_4B'` and the idempotent
  `e = (1 + Π_1)(1 + Π_2)(1 + Π_3)/8`;
* `IsEquiv X`: `X` commutes with every `A_i` and with `B` (that is, `X` is "equivariant");
* `Fsp P = e ℚ^P` (the space `F_P`), `Lam P = e ℤ[1/2]^P` (the set `Λ_P`);
* `IsOdd P`: the Gram determinant of a basis of `F_P` is `2^q` times a square with `q` odd;
* `Xi P Q = C_PQ C_PQᵀ` and `Zm P Q = Z_PQ` as `ι × ι` matrices (the maps `ξ_PQ`, `ζ_PQ` are
  these matrices acting on `F`).
-/

open Matrix Finset

namespace ODs

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- an integer matrix as a rational matrix -/
def qz (X : Matrix ι ι ℤ) : Matrix ι ι ℚ := X.map (Int.castRingHom ℚ)

/-- the part `X_PQ` of a matrix, as an `ι × ι` matrix (zero outside `P × Q`) -/
def restr {R : Type*} [Zero R] (X : Matrix ι ι R) (P Q : Finset ι) : Matrix ι ι R :=
  fun j k => if j ∈ P ∧ k ∈ Q then X j k else 0

/-- the diagonal matrix `I_P` -/
def ind (P : Finset ι) : Matrix ι ι ℚ := Matrix.diagonal (fun j => if j ∈ P then 1 else 0)

/-- `X` lies in `P × Q` -/
def LiesIn {R : Type*} [Zero R] (X : Matrix ι ι R) (P Q : Finset ι) : Prop :=
  ∀ j k, X j k ≠ 0 → j ∈ P ∧ k ∈ Q

/-- a rational number with a power of `2` as denominator (an element of `ℤ[1/2]`) -/
def IsDy (x : ℚ) : Prop := ∃ (m : ℤ) (k : ℕ), x = m / 2 ^ k

/-- the Gram matrix of a family of vectors -/
def gram {κ : Type*} (b : κ → ι → ℚ) : Matrix κ κ ℚ :=
  Matrix.of fun i j => b i ⬝ᵥ b j

/-- `b` is a basis of the rational subspace `V` -/
def IsQBasis {κ : Type*} (V : Submodule ℚ (ι → ℚ)) (b : κ → ι → ℚ) : Prop :=
  LinearIndependent ℚ b ∧ Submodule.span ℚ (Set.range b) = V

/-- the parity of a subspace: the Gram determinant of a basis is `2^q` times a square (of a
rational number) with `q` odd; well defined because two bases differ by an invertible matrix -/
def QOdd (V : Submodule ℚ (ι → ℚ)) : Prop :=
  ∃ (d : ℕ) (b : Fin d → ι → ℚ), IsQBasis V b ∧ Odd (padicValRat 2 (gram b).det)

end General

/-- the setting of the proof of `32 ∣ n`: a (5,3)-family with the minimality conditions -/
structure Set53 (ι : Type*) [Fintype ι] [DecidableEq ι] extends FamR 5 ι where
  h16 : Fintype.card ι % 32 = 16
  hmin : ∀ S : Finset ι, toFamR.IsUnion S → (∀ j ∈ S, ∀ k ∉ S, C j k = 0) → S.Nonempty →
    S = Finset.univ

namespace Set53

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

/-! ### The matrices `J`, `H`, `Z`, `B'` and the idempotent `e` -/

/-- `J = A^{g_0} = A_1 A_2 A_3 A_4 A_5` -/
def J : Matrix ι ι ℤ := S.A 0 * S.A 1 * S.A 2 * S.A 3 * S.A 4

/-- `H = J B` -/
def H : Matrix ι ι ℤ := S.J * S.B

/-- `Z = H C` -/
def Z : Matrix ι ι ℤ := S.H * S.C

/-- `B' = (B - H)/2` -/
def Bp : Matrix ι ι ℚ := (1 / 2 : ℚ) • (qz S.B - qz S.H)

def P1 : Matrix ι ι ℚ := qz (S.A 0 * S.A 1 * S.A 2)
def P2 : Matrix ι ι ℚ := qz (S.A 0 * S.A 3 * S.A 4)
def P3 : Matrix ι ι ℚ := qz (S.A 1) * qz (S.A 3) * S.Bp

/-- the idempotent `e` of part (a) of the idempotent lemma for `A_1, ..., A_5, B'` -/
def e : Matrix ι ι ℚ := (1 / 8 : ℚ) • ((1 + S.P1) * (1 + S.P2) * (1 + S.P3))

/-- `X` commutes with every `A_i` and with `B` -/
def IsEquiv (X : Matrix ι ι ℚ) : Prop :=
  (∀ i, qz (S.A i) * X = X * qz (S.A i)) ∧ qz S.B * X = X * qz S.B

/-! ### The spaces `F_P` and the sets `Λ_P` -/

/-- `F_P = e ℚ^P` -/
def Fsp (P : Finset ι) : Submodule ℚ (ι → ℚ) where
  carrier := {v | S.e *ᵥ v = v ∧ ∀ j ∉ P, v j = 0}
  add_mem' := by
    intro u v hu hv
    refine ⟨by rw [mulVec_add, hu.1, hv.1], fun j hj => ?_⟩
    simp [hu.2 j hj, hv.2 j hj]
  zero_mem' := ⟨by simp, fun j _ => rfl⟩
  smul_mem' := by
    intro c v hv
    refine ⟨by rw [mulVec_smul, hv.1], fun j hj => ?_⟩
    simp [hv.2 j hj]

/-- `Λ_P = e ℤ[1/2]^P`: the vectors of `F_P` with entries in `ℤ[1/2]` -/
def Lam (P : Finset ι) : Set (ι → ℚ) := {v | v ∈ S.Fsp P ∧ ∀ j, IsDy (v j)}

/-- `b` is a basis of the `ℤ[1/2]`-module `Λ_P` -/
def IsDBasis (P : Finset ι) {d : ℕ} (b : Fin d → ι → ℚ) : Prop :=
  (∀ i, b i ∈ S.Lam P) ∧ LinearIndependent ℚ b ∧
    ∀ v ∈ S.Lam P, ∃ c : Fin d → ℚ, (∀ i, IsDy (c i)) ∧ v = ∑ i, c i • b i

/-- `P` is odd (the definition of even and odd unions of blocks) -/
def IsOdd (P : Finset ι) : Prop := QOdd (S.Fsp P)

/-! ### Blocks, weights and the maps `ξ_PQ`, `ζ_PQ` -/

/-- `P` is a block -/
def IsBlk (P : Finset ι) : Prop := ∃ j, S.blk j = P

/-- the number `κ_PQ` of the nonzero entries of `C_PQ` -/
def kap (P Q : Finset ι) : ℕ := ∑ j ∈ P, S.wt j Q

/-- `P` and `Q` are different and linked -/
def Linked (P Q : Finset ι) : Prop := P ≠ Q ∧ 0 < S.kap P Q

/-- the matrix `C_PQ C_PQᵀ` (the map `ξ_PQ`) -/
def Xi (P Q : Finset ι) : Matrix ι ι ℚ := qz (restr S.C P Q * (restr S.C P Q)ᵀ)

/-- the matrix `Z_PQ` (the map `ζ_PQ`) -/
def Zm (P Q : Finset ι) : Matrix ι ι ℚ := qz (restr S.Z P Q)

/-- `w_U = κ_UU / 16` -/
def wU (U : Finset ι) : ℕ := S.kap U U / 16

end

end Set53

end ODs
