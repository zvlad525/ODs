import OD4.Eades.TwoSquares
import OD4.FiveQ.Base16
import OD4.FiveQ.Prod

/-!
# The types `(1_{8q+2}, s)` in the orders `4 * 16^q * k`, `k` odd: `s = x² + y²`

Nonexistence is `OD4.Eades.two_squares`. Existence: the product step for the `OD(4;1,1,1,1)`, with `x` and `y` for two
variables that are set equal, and the shift by eight ones.
-/

open Matrix OD3.Statement

namespace OD4.FiveQ

/-- From a design of type `(1_{m+1}, t)` and order `n v`, `v` odd, to the type `(1_{8q+m+1}, t)` and the order `C k`, `k` odd,
where `C = n 16^q`. -/
lemma exists_shifted (m n t q C : ℕ) (hC : C = 16 ^ q * n)
    (h : ∃ v, Odd v ∧ ∃ M, IsOD (n * v) (m + 2) (fun i => if (i : ℕ) < m + 1 then 1 else t) M) :
    ∃ k, Odd k ∧ ∃ M, IsOD (C * k) (8 * q + m + 2) (fun i => if (i : ℕ) < 8 * q + m + 1 then 1 else t) M := by
  obtain ⟨v, hv, h⟩ := h
  refine ⟨v, hv, ?_⟩
  have h2 := ones_shift m (n * v) t h q
  rwa [← mul_assoc, ← hC] at h2

theorem two_exists (q x y : ℕ) : ∃ k, Odd k ∧ ∃ M, IsOD (4 * 16 ^ q * k) (8 * q + 3)
    (fun i => if (i : ℕ) < 8 * q + 2 then 1 else x ^ 2 + y ^ 2) M :=
  exists_shifted 1 4 _ q _ (by ring)
    (exists_prod ⟨_, base4⟩ ![1, 1, x, y] (![0, 1, 2, 2] : Fin 4 → Fin 3) _ (fun a => by
      rw [Finset.sum_filter]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      fin_cases a <;> simp [Fin.ext_iff]))

/-- For every `q`, an `OD(4 * 16^q * k;1_{8q+2},s)` exists for some odd `k` if and only if `s = x² + y²`. -/
theorem two_iff (q s : ℕ) :
    (∃ k, Odd k ∧ ∃ M, IsOD (4 * 16 ^ q * k) (8 * q + 3) (fun i => if (i : ℕ) < 8 * q + 2 then 1 else s) M) ↔
    ∃ x y : ℤ, (s : ℤ) = x ^ 2 + y ^ 2 := by
  constructor
  · rintro ⟨k, hk, M, h⟩
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact ⟨0, 0, by simp⟩
    · have hC : 0 < 4 * 16 ^ q := by positivity
      exact OD4.Eades.two_squares q _ s M h hs (dvd_mul_right _ _)
        (by rw [Nat.mul_div_cancel_left _ hC]; exact hk)
  · rintro ⟨x, y, hxy⟩
    have hs : s = x.natAbs ^ 2 + y.natAbs ^ 2 := by
      zify
      rw [sq_abs, sq_abs]
      exact hxy
    rw [hs]
    exact two_exists q x.natAbs y.natAbs

end OD4.FiveQ
