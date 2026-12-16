import OD3.StatementRat
import OD3.Rational.Bridge

/-!
# Rational families, part 2: statements

The normal form of a rational family, the nonexistence results for rational families, and the
lemma on `P Pᵀ = diag(1,1,1,1,1,2,t)`. `IsRatFamily n u s M` is the definition of
`OD3/StatementRat.lean`: rational matrices `M 0, …, M (u-1)` of order `n` with
`M i * (M i)ᵀ = (s i) • 1` and `M i * (M i')ᵀ + M i' * (M i)ᵀ = 0` for `i ≠ i'` (the equations
of the coefficient matrices). Types are numbered from `0` as in `OD3/Statement.lean`. The proofs are
in `OD3/Rational/Normal.lean`, `OD3/Rational/Alg5.lean` and `OD3/Rational/Bridge.lean`.

Statements:
* `rat_normal_form`: the matrices `(M 0)ᵀ * M i` of a rational family with `s 0 = 1`.
* `ladder_rat`, `no_rat_family_ladder`: nonexistence of rational families of type `(1_m, 2, 3)`.
* `no_int_rat_family_oct_7`, `no_int_rat_family_1111111_7`: no rational family of type
  `(1_{8q+7}, 7)` with integer entries in the orders `16^(q+1) k`, `k` odd.
* `alg5`: the lemma on `P Pᵀ = diag(1,1,1,1,1,2,t)`.
-/

open Matrix
open OD3.StatementRat (IsRatFamily)

namespace OD3.StatementRat2

/-- If `M 0, …, M u` is a rational
family with `s 0 = 1`, then the matrices `N i = (M 0)ᵀ * M (i + 1)` (`0 ≤ i < u`, `N₁, …, N_u`
with indices from 1) are skew, any two of them anticommute, and
`N i * N i = -(s (i + 1)) • 1`. -/
theorem rat_normal_form (n u : ℕ) (s : Fin (u + 1) → ℕ)
    (M : Fin (u + 1) → Matrix (Fin n) (Fin n) ℚ) (h : IsRatFamily n (u + 1) s M) (hs0 : s 0 = 1) :
    (∀ i : Fin u, ((M 0)ᵀ * M i.succ)ᵀ = -((M 0)ᵀ * M i.succ)) ∧
    (∀ i : Fin u, ((M 0)ᵀ * M i.succ) * ((M 0)ᵀ * M i.succ) =
      -((s i.succ : ℕ) : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)) ∧
    (∀ i j : Fin u, i ≠ j → ((M 0)ᵀ * M i.succ) * ((M 0)ᵀ * M j.succ) =
      -(((M 0)ᵀ * M j.succ) * ((M 0)ᵀ * M i.succ))) :=
  rat_normal_fin n u s M h hs0

/-- For `m ≥ 2` with `m % 8 = 2` or `m % 8 = 7`, the order of every rational family of type
`(1_m, 2, 3)` is divisible by `ℓ(m) = 2^(⌊m/2⌋ + 2)`. -/
theorem ladder_rat (m n : ℕ) (hm : 2 ≤ m) (hm8 : m % 8 = 2 ∨ m % 8 = 7)
    (M : Fin (m + 2) → Matrix (Fin n) (Fin n) ℚ)
    (h : IsRatFamily n (m + 2)
      (fun i => if (i : ℕ) < m then 1 else if (i : ℕ) = m then 2 else 3) M) :
    2 ^ (m / 2 + 2) ∣ n :=
  ladder_rat_fin m n hm hm8 M h

/-- For `a ≡ 2 (mod 4)`, `a ≥ 6`, there is no rational family of type `(1_{2a-2}, 2, 3)` and order
`n` when `2^a` divides `n` and `n / 2^a` is odd. -/
theorem no_rat_family_ladder (a n : ℕ) (ha : a % 4 = 2) (ha6 : 6 ≤ a) (hn : 2 ^ a ∣ n)
    (hodd : Odd (n / 2 ^ a)) :
    ¬ ∃ M : Fin (2 * a) → Matrix (Fin n) (Fin n) ℚ,
      IsRatFamily n (2 * a)
        (fun i => if (i : ℕ) < 2 * a - 2 then 1 else if (i : ℕ) = 2 * a - 2 then 2 else 3) M :=
  no_rat_ladder_fin a n ha ha6 hn hodd

/-- For every `q` there is no rational family of type `(1_{8q+7}, 7)` and order `n` whose
matrices have integer entries, when `16^(q+1)` divides `n` and `n / 16^(q+1)` is odd. (The proof
of `b_oct_a` uses only the equations of the coefficient matrices and that the matrices of weight 1
have entries in `Zh`.) -/
theorem no_int_rat_family_oct_7 (q n : ℕ) (hn : 16 ^ (q + 1) ∣ n)
    (hodd : Odd (n / 16 ^ (q + 1))) :
    ¬ ∃ M : Fin (8 * q + 8) → Matrix (Fin n) (Fin n) ℚ,
      IsRatFamily n (8 * q + 8) (fun i => if (i : ℕ) < 8 * q + 7 then 1 else 7) M ∧
        ∀ i a b, ∃ z : ℤ, M i a b = z :=
  no_int_oct7_fin q n hn hodd

/-- The case `q = 0`: there is no rational family of type `(1_7, 7)` and order `n` whose matrices
have integer entries, when `16` divides `n` and `n / 16` is odd. -/
theorem no_int_rat_family_1111111_7 (n : ℕ) (hn : 16 ∣ n) (hodd : Odd (n / 16)) :
    ¬ ∃ M : Fin 8 → Matrix (Fin n) (Fin n) ℚ,
      IsRatFamily n 8 ![1, 1, 1, 1, 1, 1, 1, 7] M ∧ ∀ i a b, ∃ z : ℤ, M i a b = z :=
  no_int_1111111_7_fin n hn hodd

/-- There is a rational `7 × 8` matrix `P` with `P Pᵀ = diag(1, 1, 1, 1, 1, 2, t)` if and only if
`t = x² + 2y²` for some integers `x, y` (for every natural number `t`, not only for positive `t`).
-/
theorem alg5 (t : ℕ) :
    (∃ P : Matrix (Fin 7) (Fin 8) ℚ,
      P * Pᵀ = Matrix.diagonal (fun i => ((![1, 1, 1, 1, 1, 2, t] i : ℕ) : ℚ))) ↔
    ∃ x y : ℤ, (t : ℤ) = x ^ 2 + 2 * y ^ 2 :=
  alg5_iff t

end OD3.StatementRat2
