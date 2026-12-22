import OD3.StatementRat
import OD4.FiveQ.Double
import OD4.FiveQ.TypesTwo

/-!
# The types `(1_{8q+7}, t)`, `(1_{8q+8}, t)`, `(1_{8q+9}, t)`

* `seven_iff`: `(1_{8q+7}, t)` in the orders `16^(q+1) k`, `k` odd: `t = x² + y²` or `t = x² + 2y²`.
* `eight_iff`: `(1_{8q+8}, t)` in the orders `16^(q+1) k`, `k` odd: `t = x²` or `t = 2x²`.
* `eight_iff'`: `(1_{8q+8}, t)` in the orders `2 * 16^(q+1) k`, `k` odd: `t = x² + y²` or `t = x² + 2y²`.
* `nine_iff`: `(1_{8q+9}, t)` in the orders `2 * 16^(q+1) k`, `k` odd: `t = x²` or `t = 2x²`.
Nonexistence is `b_oct_a` to `b_oct_d` of `OD3/Statement.lean`. Existence: the product step for the designs `OD(16;1_9)`,
`OD(16;1_8,2)` and the doubled designs `OD(32;1_10)`, `OD(32;1_9,2)`, and the shift by eight ones.
-/

open Matrix OD3.Statement

namespace OD4.FiveQ

lemma od32a : ∃ M, IsOD 32 10 (fun _ => 1) M :=
  exists_double OD3.StatementRat.classical_od16 rfl _ rfl (fun _ => rfl)

/-- the weights `1_9, 2` -/
def w32 : Fin 10 → ℕ := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 2]

lemma od32b : ∃ M, IsOD 32 10 w32 M := exists_double ⟨_, base16⟩ rfl _ rfl (by decide)

/-- the sums of the weights in the groups of variables that are set equal -/
macro "weights" : tactic => `(tactic| (
  intro a
  rw [Finset.sum_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases a <;> simp [w16, w32, Fin.ext_iff]))

theorem seven_exists_a (q x y : ℕ) : ∃ k, Odd k ∧ ∃ M, IsOD (16 ^ (q + 1) * k) (8 * q + 8)
    (fun i => if (i : ℕ) < 8 * q + 7 then 1 else x ^ 2 + y ^ 2) M :=
  exists_shifted 6 16 _ q _ (by ring)
    (exists_prod OD3.StatementRat.classical_od16 ![1, 1, 1, 1, 1, 1, 1, x, y]
      (![0, 1, 2, 3, 4, 5, 6, 7, 7] : Fin 9 → Fin 8) _ (by weights))

theorem seven_exists_b (q x y : ℕ) : ∃ k, Odd k ∧ ∃ M, IsOD (16 ^ (q + 1) * k) (8 * q + 8)
    (fun i => if (i : ℕ) < 8 * q + 7 then 1 else x ^ 2 + 2 * y ^ 2) M :=
  exists_shifted 6 16 _ q _ (by ring)
    (exists_prod ⟨_, base16⟩ ![1, 1, 1, 1, 1, 1, 1, x, y]
      (![0, 1, 2, 3, 4, 5, 6, 7, 7] : Fin 9 → Fin 8) _ (by weights))

theorem eight_exists_a (q x : ℕ) : ∃ k, Odd k ∧ ∃ M, IsOD (16 ^ (q + 1) * k) (8 * q + 9)
    (fun i => if (i : ℕ) < 8 * q + 8 then 1 else x ^ 2) M :=
  exists_shifted 7 16 _ q _ (by ring)
    (exists_prod OD3.StatementRat.classical_od16 ![1, 1, 1, 1, 1, 1, 1, 1, x]
      (![0, 1, 2, 3, 4, 5, 6, 7, 8] : Fin 9 → Fin 9) _ (by weights))

theorem eight_exists_b (q x : ℕ) : ∃ k, Odd k ∧ ∃ M, IsOD (16 ^ (q + 1) * k) (8 * q + 9)
    (fun i => if (i : ℕ) < 8 * q + 8 then 1 else 2 * x ^ 2) M :=
  exists_shifted 7 16 _ q _ (by ring)
    (exists_prod ⟨_, base16⟩ ![1, 1, 1, 1, 1, 1, 1, 1, x]
      (![0, 1, 2, 3, 4, 5, 6, 7, 8] : Fin 9 → Fin 9) _ (by weights))

theorem eight_exists_c (q x y : ℕ) : ∃ k, Odd k ∧ ∃ M, IsOD (2 * 16 ^ (q + 1) * k) (8 * q + 9)
    (fun i => if (i : ℕ) < 8 * q + 8 then 1 else x ^ 2 + y ^ 2) M :=
  exists_shifted 7 32 _ q _ (by ring)
    (exists_prod od32a ![1, 1, 1, 1, 1, 1, 1, 1, x, y]
      (![0, 1, 2, 3, 4, 5, 6, 7, 8, 8] : Fin 10 → Fin 9) _ (by weights))

theorem eight_exists_d (q x y : ℕ) : ∃ k, Odd k ∧ ∃ M, IsOD (2 * 16 ^ (q + 1) * k) (8 * q + 9)
    (fun i => if (i : ℕ) < 8 * q + 8 then 1 else x ^ 2 + 2 * y ^ 2) M :=
  exists_shifted 7 32 _ q _ (by ring)
    (exists_prod od32b ![1, 1, 1, 1, 1, 1, 1, 1, x, y]
      (![0, 1, 2, 3, 4, 5, 6, 7, 8, 8] : Fin 10 → Fin 9) _ (by weights))

theorem nine_exists_a (q x : ℕ) : ∃ k, Odd k ∧ ∃ M, IsOD (2 * 16 ^ (q + 1) * k) (8 * q + 10)
    (fun i => if (i : ℕ) < 8 * q + 9 then 1 else x ^ 2) M :=
  exists_shifted 8 32 _ q _ (by ring)
    (exists_prod od32a ![1, 1, 1, 1, 1, 1, 1, 1, 1, x]
      (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : Fin 10 → Fin 10) _ (by weights))

theorem nine_exists_b (q x : ℕ) : ∃ k, Odd k ∧ ∃ M, IsOD (2 * 16 ^ (q + 1) * k) (8 * q + 10)
    (fun i => if (i : ℕ) < 8 * q + 9 then 1 else 2 * x ^ 2) M :=
  exists_shifted 8 32 _ q _ (by ring)
    (exists_prod od32b ![1, 1, 1, 1, 1, 1, 1, 1, 1, x]
      (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : Fin 10 → Fin 10) _ (by weights))

/-! ## The statements -/

lemma nat_form {t : ℕ} (c : ℕ) {x y : ℤ} (h : (t : ℤ) = x ^ 2 + c * y ^ 2) :
    t = x.natAbs ^ 2 + c * y.natAbs ^ 2 := by
  zify
  rw [sq_abs, sq_abs]
  exact h

/-- For every `q`, an `OD(16^(q+1) k;1_{8q+7},t)` exists for some odd `k` if and only if `t = x² + y²` or `t = x² + 2y²`. -/
theorem seven_iff (q t : ℕ) :
    (∃ k, Odd k ∧ ∃ M, IsOD (16 ^ (q + 1) * k) (8 * q + 8) (fun i => if (i : ℕ) < 8 * q + 7 then 1 else t) M) ↔
    ∃ x y : ℤ, (t : ℤ) = x ^ 2 + y ^ 2 ∨ (t : ℤ) = x ^ 2 + 2 * y ^ 2 := by
  constructor
  · rintro ⟨k, hk, M, h⟩
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact ⟨0, 0, by simp⟩
    · exact b_oct_a q _ t M h ht (dvd_mul_right _ _)
        (by rw [Nat.mul_div_cancel_left _ (by positivity)]; exact hk)
  · rintro ⟨x, y, h | h⟩
    · have ht := nat_form 1 (x := x) (y := y) (by rw [h]; push_cast; ring)
      rw [one_mul] at ht
      rw [ht]
      exact seven_exists_a q _ _
    · have ht : t = _ := nat_form 2 (x := x) (y := y) (by rw [h]; push_cast; ring)
      rw [ht]
      exact seven_exists_b q _ _

/-- For every `q`, an `OD(16^(q+1) k;1_{8q+8},t)` exists for some odd `k` if and only if `t` is a square or twice a square. -/
theorem eight_iff (q t : ℕ) :
    (∃ k, Odd k ∧ ∃ M, IsOD (16 ^ (q + 1) * k) (8 * q + 9) (fun i => if (i : ℕ) < 8 * q + 8 then 1 else t) M) ↔
    ∃ x : ℤ, (t : ℤ) = x ^ 2 ∨ (t : ℤ) = 2 * x ^ 2 := by
  constructor
  · rintro ⟨k, hk, M, h⟩
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact ⟨0, by simp⟩
    · exact b_oct_b q _ t M h ht (dvd_mul_right _ _)
        (by rw [Nat.mul_div_cancel_left _ (by positivity)]; exact hk)
  · rintro ⟨x, h | h⟩
    · have ht := nat_form 0 (x := x) (y := 0) (by rw [h]; push_cast; ring)
      rw [zero_mul, add_zero] at ht
      rw [ht]
      exact eight_exists_a q _
    · have ht : t = 2 * x.natAbs ^ 2 := by zify; rw [sq_abs]; exact h
      rw [ht]
      exact eight_exists_b q _

/-- For every `q`, an `OD(2 * 16^(q+1) k;1_{8q+8},t)` exists for some odd `k` if and only if `t = x² + y²` or
`t = x² + 2y²`. -/
theorem eight_iff' (q t : ℕ) :
    (∃ k, Odd k ∧ ∃ M, IsOD (2 * 16 ^ (q + 1) * k) (8 * q + 9)
      (fun i => if (i : ℕ) < 8 * q + 8 then 1 else t) M) ↔
    ∃ x y : ℤ, (t : ℤ) = x ^ 2 + y ^ 2 ∨ (t : ℤ) = x ^ 2 + 2 * y ^ 2 := by
  constructor
  · rintro ⟨k, hk, M, h⟩
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact ⟨0, 0, by simp⟩
    · exact b_oct_c q _ t M h ht (dvd_mul_right _ _)
        (by rw [Nat.mul_div_cancel_left _ (by positivity)]; exact hk)
  · rintro ⟨x, y, h | h⟩
    · have ht := nat_form 1 (x := x) (y := y) (by rw [h]; push_cast; ring)
      rw [one_mul] at ht
      rw [ht]
      exact eight_exists_c q _ _
    · have ht : t = _ := nat_form 2 (x := x) (y := y) (by rw [h]; push_cast; ring)
      rw [ht]
      exact eight_exists_d q _ _

/-- For every `q`, an `OD(2 * 16^(q+1) k;1_{8q+9},t)` exists for some odd `k` if and only if `t` is a square or twice a
square. -/
theorem nine_iff (q t : ℕ) :
    (∃ k, Odd k ∧ ∃ M, IsOD (2 * 16 ^ (q + 1) * k) (8 * q + 10)
      (fun i => if (i : ℕ) < 8 * q + 9 then 1 else t) M) ↔
    ∃ x : ℤ, (t : ℤ) = x ^ 2 ∨ (t : ℤ) = 2 * x ^ 2 := by
  constructor
  · rintro ⟨k, hk, M, h⟩
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact ⟨0, by simp⟩
    · exact b_oct_d q _ t M h ht (dvd_mul_right _ _)
        (by rw [Nat.mul_div_cancel_left _ (by positivity)]; exact hk)
  · rintro ⟨x, h | h⟩
    · have ht := nat_form 0 (x := x) (y := 0) (by rw [h]; push_cast; ring)
      rw [zero_mul, add_zero] at ht
      rw [ht]
      exact nine_exists_a q _
    · have ht : t = 2 * x.natAbs ^ 2 := by zify; rw [sq_abs]; exact h
      rw [ht]
      exact nine_exists_b q _

end OD4.FiveQ
