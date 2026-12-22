import OD4.Cell.Statement
import OD4.Eades.Statement

/-!
# The types `(1_{8q+4}, 2, 3)` for `a = 4q + 3`

A second family of types for `a ≡ 3 (mod 4)`, with one weight `1` less than in `Statement.lean`. For
`q = 0` it is the type `(1,1,1,1,2,3)`. The nonexistence is `OD4.Cell.ladder_nonexist`.
-/

open Matrix
open OD3.Statement (IsOD)
open OD3.StatementRat (IsRatFamily)

namespace OD4.Eades

/-- `a = 4q + 3`, type `(1_{8q+4}, 2, 3)`: (1) the two algebraic conditions hold, (2) a rational
family of this type and of order `2^a` exists, and (3) no orthogonal design of this type exists in
any order `2^a k`, `k` odd. -/
theorem type_three (q : ℕ) :
    AlgConditions (4 * q + 3) (8 * q + 4 + 2)
      (fun i => if (i : ℕ) < 8 * q + 4 then 1 else if (i : ℕ) = 8 * q + 4 then 2 else 3) ∧
    (∃ M : Fin (8 * q + 4 + 2) → Matrix (Fin (2 ^ (4 * q + 3))) (Fin (2 ^ (4 * q + 3))) ℚ,
      IsRatFamily (2 ^ (4 * q + 3)) (8 * q + 4 + 2)
        (fun i => if (i : ℕ) < 8 * q + 4 then 1 else if (i : ℕ) = 8 * q + 4 then 2 else 3) M) ∧
    ∀ k, Odd k → ¬ ∃ M : Fin (8 * q + 4 + 2) →
        Matrix (Fin (2 ^ (4 * q + 3) * k)) (Fin (2 ^ (4 * q + 3) * k)) ℤ,
      IsOD (2 ^ (4 * q + 3) * k) (8 * q + 4 + 2)
        (fun i => if (i : ℕ) < 8 * q + 4 then 1 else if (i : ℕ) = 8 * q + 4 then 2 else 3) M := by
  have hc : 8 * q + 8 ≤ 2 ^ (4 * q + 3) := by
    rcases q with _ | q
    · norm_num
    · have h1 := columns_le q
      have h2 : 2 ^ (4 * (q + 1) + 3) = 8 * 2 ^ (4 * q + 4) := by
        rw [show 4 * (q + 1) + 3 = 3 + (4 * q + 4) by ring, pow_add]; norm_num
      omega
  refine ⟨⟨?_, ?_⟩, fam_three q (8 * q + 4) (by omega), ?_⟩
  · unfold radon
    rw [show (4 * q + 3) / 4 = q by omega, show (4 * q + 3) % 4 = 3 by omega]
    omega
  · exact rows_exist (8 * q + 4) 2 _ (8 * q + 4 + 2) rfl (by omega) _ _ row_two_three _
      (fun i hi => if_pos hi) (two_three_weights (8 * q + 4))
  · rintro k ⟨r, rfl⟩ ⟨M, hM⟩
    have h := OD4.Cell.ladder_nonexist (8 * q + 4) _ (by omega) M hM
    rw [show (8 * q + 4) / 2 + 2 = (4 * q + 3) + 1 by omega, pow_succ] at h
    have h2 : 2 ∣ 2 * r + 1 := (Nat.mul_dvd_mul_iff_left (by positivity)).1 h
    omega

end OD4.Eades
