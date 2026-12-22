import OD4.FiveQ.StatementOnes
import OD4.FiveQ.TypesTwo

/-!
# The types `(1_{8q+1}, t)` in the orders `4 * 16^q * k`, `k` odd: sums of three squares

* `one_exists`: if `t` is a sum of three squares, a design exists for some odd `k`.
* `od_ones_t_not_4e8f7` (`OD4/FiveQ/StatementOnes.lean`): if a design exists, `t` is not of the form `4^e (8f + 7)`.
By the three squares theorem of Legendre the two conditions on `t` are the same. This theorem is not in Mathlib and is not
proved here. `one_iff_of_legendre` states the equivalence with the theorem of Legendre as a hypothesis.
-/

open Matrix OD3.Statement

namespace OD4.FiveQ

/-- If `t = x² + y² + z²`, then an `OD(4 * 16^q * k;1_{8q+1},t)` exists for some odd `k`. -/
theorem one_exists (q x y z : ℕ) : ∃ k, Odd k ∧ ∃ M, IsOD (4 * 16 ^ q * k) (8 * q + 2)
    (fun i => if (i : ℕ) < 8 * q + 1 then 1 else x ^ 2 + y ^ 2 + z ^ 2) M :=
  exists_shifted 0 4 _ q _ (by ring)
    (exists_prod ⟨_, base4⟩ ![1, x, y, z] (![0, 1, 1, 1] : Fin 4 → Fin 2) _ (fun a => by
      rw [Finset.sum_filter]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      fin_cases a <;> simp [add_assoc]))

/-- With the theorem of Legendre as the hypothesis `hL`: an `OD(4 * 16^q * k;1_{8q+1},t)` exists for some odd `k` if and only if
`t` is a sum of three squares. -/
theorem one_iff_of_legendre
    (hL : ∀ t : ℕ, (¬ ∃ e f : ℕ, t = 4 ^ e * (8 * f + 7)) → ∃ x y z : ℕ, t = x ^ 2 + y ^ 2 + z ^ 2)
    (q t : ℕ) :
    (∃ k, Odd k ∧ ∃ M, IsOD (4 * 16 ^ q * k) (8 * q + 2) (fun i => if (i : ℕ) < 8 * q + 1 then 1 else t) M) ↔
    ∃ x y z : ℕ, t = x ^ 2 + y ^ 2 + z ^ 2 := by
  constructor
  · rintro ⟨k, hk, M, h⟩
    exact hL t (od_ones_t_not_4e8f7 q k _ t rfl hk M h)
  · rintro ⟨x, y, z, rfl⟩
    exact one_exists q x y z

end OD4.FiveQ
