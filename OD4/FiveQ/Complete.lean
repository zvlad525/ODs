import OD4.FiveQ.Large
import OD4.FiveQ.TypesOne
import OD4.FiveQ.TypesSeven
import OD4.SixOnes.Statement

/-!
# Complete answers for types with many ones: the statements

`IsOD n u s M` (from `OD3/Statement.lean`) says that `M 0, ..., M (u-1)` are the coefficient matrices of an orthogonal
design `OD(n; s 0, ..., s (u-1))`. Here `q` is any natural number, and `1_m` stands for `m` weights equal to 1.

| type | orders, `k` odd | an orthogonal design exists for some odd `k` if and only if |
| --- | --- | --- |
| `(1_{8q+1}, t)` | `4 * 16^q * k` | `t` is a sum of three squares (see the remark) |
| `(1_{8q+2}, t)` | `4 * 16^q * k` | `t = x² + y²` |
| `(1_{8q+5}, 2, t)` | `8 * 16^q * k` | `t = x² + 8y²` |
| `(1_{8q+6}, t)` | `8 * 16^q * k` | `t = x² + y²` |
| `(1_{8q+7}, t)` | `8 * 16^q * k` | `t = x²` |
| `(1_{8q+7}, t)` | `16^(q+1) * k` | `t = x² + y²` or `t = x² + 2y²` |
| `(1_{8q+8}, t)` | `16^(q+1) * k` | `t = x²` or `t = 2x²` |
| `(1_{8q+8}, t)` | `2 * 16^(q+1) * k` | `t = x² + y²` or `t = x² + 2y²` |
| `(1_{8q+9}, t)` | `2 * 16^(q+1) * k` | `t = x²` or `t = 2x²` |

Remark. For the first type two halves are proved: a design exists if `t` is a sum of three squares, and if a design exists,
then `t` is not of the form `4^e (8f + 7)`. That the two conditions on `t` are the same is the three squares theorem of
Legendre. It is not in Mathlib and it is not proved here.

`odd_k_iff_large_k`: in all these statements "for some odd `k`" can be replaced by "for all large `k`".
The weight `t` can be any natural number. For `t = 0` the last coefficient matrix is zero, and both sides are true.
-/

open Matrix OD3.Statement

namespace OD4.FiveQ.Complete

/-- `(1_{8q+1}, t)`, existence: if `t = x² + y² + z²`, a design exists for some odd `k`. -/
theorem ones1_of_three_squares (q t : ℕ) (h : ∃ x y z : ℕ, t = x ^ 2 + y ^ 2 + z ^ 2) :
    ∃ k, Odd k ∧ ∃ M : Fin (8 * q + 2) → Matrix (Fin (4 * 16 ^ q * k)) (Fin (4 * 16 ^ q * k)) ℤ,
      IsOD (4 * 16 ^ q * k) (8 * q + 2) (fun i => if (i : ℕ) < 8 * q + 1 then 1 else t) M := by
  obtain ⟨x, y, z, rfl⟩ := h
  exact one_exists q x y z

/-- `(1_{8q+1}, t)`, nonexistence: if a design exists for some odd `k`, then `t` is not of the form `4^e (8f + 7)`. -/
theorem ones1_not_4e8f7 (q t : ℕ)
    (h : ∃ k, Odd k ∧ ∃ M : Fin (8 * q + 2) → Matrix (Fin (4 * 16 ^ q * k)) (Fin (4 * 16 ^ q * k)) ℤ,
      IsOD (4 * 16 ^ q * k) (8 * q + 2) (fun i => if (i : ℕ) < 8 * q + 1 then 1 else t) M) :
    ¬ ∃ e f : ℕ, t = 4 ^ e * (8 * f + 7) := by
  obtain ⟨k, hk, M, hM⟩ := h
  exact od_ones_t_not_4e8f7 q k _ t rfl hk M hM

/-- `(1_{8q+2}, t)` in the orders `4 * 16^q * k`. -/
theorem ones2 (q t : ℕ) :
    (∃ k, Odd k ∧ ∃ M : Fin (8 * q + 3) → Matrix (Fin (4 * 16 ^ q * k)) (Fin (4 * 16 ^ q * k)) ℤ,
      IsOD (4 * 16 ^ q * k) (8 * q + 3) (fun i => if (i : ℕ) < 8 * q + 2 then 1 else t) M) ↔
    ∃ x y : ℤ, (t : ℤ) = x ^ 2 + y ^ 2 := two_iff q t

/-- `(1_{8q+5}, 2, t)` in the orders `8 * 16^q * k`. -/
theorem ones5 (q t : ℕ) :
    (∃ k, Odd k ∧ ∃ M : Fin (8 * q + 7) → Matrix (Fin (8 * 16 ^ q * k)) (Fin (8 * 16 ^ q * k)) ℤ,
      IsOD (8 * 16 ^ q * k) (8 * q + 7)
        (fun i => if (i : ℕ) < 8 * q + 5 then 1 else if (i : ℕ) = 8 * q + 5 then 2 else t) M) ↔
    ∃ x y : ℤ, (t : ℤ) = x ^ 2 + 8 * y ^ 2 := five_two_t_iff q t

/-- `(1_{8q+6}, t)` in the orders `8 * 16^q * k`. (Known for `q = 0`.) -/
theorem ones6 (q t : ℕ) :
    (∃ k, Odd k ∧ ∃ M : Fin (8 * q + 7) → Matrix (Fin (8 * 16 ^ q * k)) (Fin (8 * 16 ^ q * k)) ℤ,
      IsOD (8 * 16 ^ q * k) (8 * q + 7) (fun i => if (i : ℕ) < 8 * q + 6 then 1 else t) M) ↔
    ∃ x y : ℤ, (t : ℤ) = x ^ 2 + y ^ 2 := OD4.SixOnes.six_iff q t

/-- `(1_{8q+7}, t)` in the orders `8 * 16^q * k`. -/
theorem ones7_eight (q t : ℕ) :
    (∃ k, Odd k ∧ ∃ M : Fin (8 * q + 8) → Matrix (Fin (8 * 16 ^ q * k)) (Fin (8 * 16 ^ q * k)) ℤ,
      IsOD (8 * 16 ^ q * k) (8 * q + 8) (fun i => if (i : ℕ) < 8 * q + 7 then 1 else t) M) ↔
    ∃ x : ℤ, (t : ℤ) = x ^ 2 := OD4.SixOnes.seven_iff q t

/-- `(1_{8q+7}, t)` in the orders `16^(q+1) * k`. -/
theorem ones7 (q t : ℕ) :
    (∃ k, Odd k ∧ ∃ M : Fin (8 * q + 8) → Matrix (Fin (16 ^ (q + 1) * k)) (Fin (16 ^ (q + 1) * k)) ℤ,
      IsOD (16 ^ (q + 1) * k) (8 * q + 8) (fun i => if (i : ℕ) < 8 * q + 7 then 1 else t) M) ↔
    ∃ x y : ℤ, (t : ℤ) = x ^ 2 + y ^ 2 ∨ (t : ℤ) = x ^ 2 + 2 * y ^ 2 := seven_iff q t

/-- `(1_{8q+8}, t)` in the orders `16^(q+1) * k`. -/
theorem ones8 (q t : ℕ) :
    (∃ k, Odd k ∧ ∃ M : Fin (8 * q + 9) → Matrix (Fin (16 ^ (q + 1) * k)) (Fin (16 ^ (q + 1) * k)) ℤ,
      IsOD (16 ^ (q + 1) * k) (8 * q + 9) (fun i => if (i : ℕ) < 8 * q + 8 then 1 else t) M) ↔
    ∃ x : ℤ, (t : ℤ) = x ^ 2 ∨ (t : ℤ) = 2 * x ^ 2 := eight_iff q t

/-- `(1_{8q+8}, t)` in the orders `2 * 16^(q+1) * k`. -/
theorem ones8_double (q t : ℕ) :
    (∃ k, Odd k ∧
      ∃ M : Fin (8 * q + 9) → Matrix (Fin (2 * 16 ^ (q + 1) * k)) (Fin (2 * 16 ^ (q + 1) * k)) ℤ,
        IsOD (2 * 16 ^ (q + 1) * k) (8 * q + 9) (fun i => if (i : ℕ) < 8 * q + 8 then 1 else t) M) ↔
    ∃ x y : ℤ, (t : ℤ) = x ^ 2 + y ^ 2 ∨ (t : ℤ) = x ^ 2 + 2 * y ^ 2 := eight_iff' q t

/-- `(1_{8q+9}, t)` in the orders `2 * 16^(q+1) * k`. -/
theorem ones9 (q t : ℕ) :
    (∃ k, Odd k ∧
      ∃ M : Fin (8 * q + 10) → Matrix (Fin (2 * 16 ^ (q + 1) * k)) (Fin (2 * 16 ^ (q + 1) * k)) ℤ,
        IsOD (2 * 16 ^ (q + 1) * k) (8 * q + 10) (fun i => if (i : ℕ) < 8 * q + 9 then 1 else t) M) ↔
    ∃ x : ℤ, (t : ℤ) = x ^ 2 ∨ (t : ℤ) = 2 * x ^ 2 := nine_iff q t

/-- For every type `s`: a design exists in some order `C k` with `k` odd if and only if designs exist in all large orders
`C k`, when `C` is one of the numbers `4 * 16^q`, `8 * 16^q`, `16^(q+1)`, `2 * 16^(q+1)` of the statements above (or any
other power of 2). -/
theorem odd_k_iff_large_k (C : ℕ) (hC : ∃ a, C = 2 ^ a) {u : ℕ} (s : Fin u → ℕ) :
    (∃ k, Odd k ∧ ∃ M : Fin u → Matrix (Fin (C * k)) (Fin (C * k)) ℤ, IsOD (C * k) u s M) ↔
    ∃ N, ∀ k, N ≤ k → ∃ M : Fin u → Matrix (Fin (C * k)) (Fin (C * k)) ℤ, IsOD (C * k) u s M := by
  obtain ⟨a, rfl⟩ := hC
  exact odd_iff_large a s

/-- The four numbers `C` are powers of 2. -/
theorem orders_pow_two (q : ℕ) : 4 * 16 ^ q = 2 ^ (4 * q + 2) ∧ 8 * 16 ^ q = 2 ^ (4 * q + 3) ∧
    16 ^ (q + 1) = 2 ^ (4 * q + 4) ∧ 2 * 16 ^ (q + 1) = 2 ^ (4 * q + 5) := by
  have h : 16 ^ q = 2 ^ (4 * q) := by rw [pow_mul]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pow_succ, h] <;> ring

/-- Example of the combination: for `t = x² + 8y²` the designs of type `(1_{8q+5}, 2, t)` exist in all large orders
`8 * 16^q * k`, and otherwise in no order `8 * 16^q * k` with `k` odd. -/
theorem ones5_large (q t : ℕ) :
    (∃ N, ∀ k, N ≤ k → ∃ M : Fin (8 * q + 7) → Matrix (Fin (8 * 16 ^ q * k)) (Fin (8 * 16 ^ q * k)) ℤ,
      IsOD (8 * 16 ^ q * k) (8 * q + 7)
        (fun i => if (i : ℕ) < 8 * q + 5 then 1 else if (i : ℕ) = 8 * q + 5 then 2 else t) M) ↔
    ∃ x y : ℤ, (t : ℤ) = x ^ 2 + 8 * y ^ 2 :=
  (odd_k_iff_large_k _ ⟨_, (orders_pow_two q).2.1⟩ _).symm.trans (ones5 q t)

end OD4.FiveQ.Complete
