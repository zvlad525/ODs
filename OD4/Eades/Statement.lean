import ODs.StatementAll
import OD4.Eades.Defs
import OD4.Eades.TwoSquares
import OD4.Eades.Families
import OD4.FiveQ.Statement

/-!
# The Asymptotic Sufficiency Conjecture of Eades is false for every `a ≥ 3`

`StrongFalse a` (file `Defs.lean`): there is a type such that (1) the two algebraic conditions hold
for the orders `2^a k`, `k` odd, (2) a rational family of this type and of order `2^a` exists, and
(3) no orthogonal design of this type exists in any order `2^a k`, `k` odd.

The types:

* `a = 3`: `(1_4, 2, 3)`;
* `a = 4q + 4`: `(1_{8q+7}, 7)`;
* `a = 4q + 5`: `(1_{8q+9}, 3)`;
* `a = 4q + 6`: `(1_{8q+10}, 3)`, more generally `(1_{8q+10}, s)` for every `s > 0` that is not a
  sum of two squares;
* `a = 4q + 7`: `(1_{8q+13}, 2, 3)`; the file `StatementCell.lean` has the same for the type
  `(1_{8q+12}, 2, 3)`.
-/

open Matrix
open OD3.Statement (IsOD no_od_oct_7 no_od_oct_3)
open OD3.StatementRat (IsRatFamily cor_b_rat_a1 rat_family_oct_7 rat_family_oct_3)

namespace OD4.Eades

/-- there are enough columns for the rows of condition (ii) -/
lemma columns_le (q : ℕ) : 8 * q + 16 ≤ 2 ^ (4 * q + 4) := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    have : 2 ^ (4 * (q + 1) + 4) = 16 * 2 ^ (4 * q + 4) := by
      rw [show 4 * (q + 1) + 4 = 4 + (4 * q + 4) by ring, pow_add]; norm_num
    omega

lemma radon_four (q d : ℕ) (hd : d < 4) : radon (4 * q + 4 + d) = 8 * q + 8 + 2 ^ d := by
  unfold radon
  rw [show (4 * q + 4 + d) / 4 = q + 1 by omega, show (4 * q + 4 + d) % 4 = d by omega]
  ring

/-- `a = 3`, type `(1_4, 2, 3)`. -/
theorem strongFalse_three : StrongFalse 3 := by
  refine ⟨6, ![1, 1, 1, 1, 2, 3], by decide, ⟨by decide, ?_⟩, cor_b_rat_a1, ?_⟩
  · exact rows_exist 4 2 (2 ^ 3) 6 rfl (by norm_num) _ _ row_two_three _
      (fun i hi => by fin_cases i <;> first | rfl | simp at hi)
      (fun i j hij => by
        fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | simp)
  · rintro k ⟨r, rfl⟩ ⟨M, hM⟩
    have := ODs.od111123_sixteen_dvd_isOD _ M hM
    omega

/-- `a = 4q + 4`, type `(1_{8q+7}, 7)`. -/
theorem strongFalse_zero (q : ℕ) : StrongFalse (4 * q + 4) := by
  have he : 16 ^ (q + 1) = 2 ^ (4 * q + 4) := by
    rw [show 4 * q + 4 = 4 * (q + 1) by ring, pow_mul 2]; norm_num
  have hc := columns_le q
  refine ⟨8 * q + 8, fun i => if (i : ℕ) < 8 * q + 7 then 1 else 7, fun i => ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · have := radon_four q 0 (by norm_num)
    rw [add_zero] at this
    rw [this]; omega
  · exact rows_exist (8 * q + 7) 1 _ (8 * q + 8) rfl (by omega) _ _ row_seven _
      (fun i hi => if_pos hi) (fun i j hij => by
        rw [if_neg (by omega)]; norm_num)
  · have h := rat_family_oct_7 q
    rw [he] at h
    exact h
  · intro k hk
    apply no_od_oct_7 q
    · rw [he]; exact dvd_mul_right _ _
    · rw [he, Nat.mul_div_cancel_left _ (by positivity)]; exact hk

/-- `a = 4q + 5`, type `(1_{8q+9}, 3)`. -/
theorem strongFalse_one (q : ℕ) : StrongFalse (4 * q + 5) := by
  have he : 2 * 16 ^ (q + 1) = 2 ^ (4 * q + 5) := by
    rw [show 4 * q + 5 = 1 + 4 * (q + 1) by ring, pow_add 2, pow_mul 2]; norm_num
  have hc := columns_le q
  have hp : 2 ^ (4 * q + 5) = 2 * 2 ^ (4 * q + 4) := by rw [pow_succ]; ring
  refine ⟨8 * q + 10, fun i => if (i : ℕ) < 8 * q + 9 then 1 else 3, fun i => ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · rw [show 4 * q + 5 = 4 * q + 4 + 1 by ring, radon_four q 1 (by norm_num)]; omega
  · exact rows_exist (8 * q + 9) 1 _ (8 * q + 10) rfl (by omega) _ _ row_three _
      (fun i hi => if_pos hi) (fun i j hij => by
        rw [if_neg (by omega)]; norm_num)
  · have h := rat_family_oct_3 q
    rw [he] at h
    exact h
  · intro k hk
    apply no_od_oct_3 q
    · rw [he]; exact dvd_mul_right _ _
    · rw [he, Nat.mul_div_cancel_left _ (by positivity)]; exact hk

/-- `a = 4q + 6`, the types `(1_{8q+10}, s)`: if `s > 0` is not a sum of two squares, then (1) the
two algebraic conditions hold, (2) a rational family of this type and of order `2^a` exists, and
(3) no orthogonal design of this type exists in any order `2^a k`, `k` odd. -/
theorem type_two (q s : ℕ) (hs : 0 < s) (hns : ¬ ∃ x y : ℤ, (s : ℤ) = x ^ 2 + y ^ 2) :
    AlgConditions (4 * q + 6) (8 * (q + 1) + 3)
      (fun i => if (i : ℕ) < 8 * (q + 1) + 2 then 1 else s) ∧
    (∃ M : Fin (8 * (q + 1) + 3) → Matrix (Fin (2 ^ (4 * q + 6))) (Fin (2 ^ (4 * q + 6))) ℚ,
      IsRatFamily (2 ^ (4 * q + 6)) (8 * (q + 1) + 3)
        (fun i => if (i : ℕ) < 8 * (q + 1) + 2 then 1 else s) M) ∧
    ∀ k, Odd k → ¬ ∃ M : Fin (8 * (q + 1) + 3) →
        Matrix (Fin (2 ^ (4 * q + 6) * k)) (Fin (2 ^ (4 * q + 6) * k)) ℤ,
      IsOD (2 ^ (4 * q + 6) * k) (8 * (q + 1) + 3)
        (fun i => if (i : ℕ) < 8 * (q + 1) + 2 then 1 else s) M := by
  have he : 4 * 16 ^ (q + 1) = 2 ^ (4 * q + 6) := by
    rw [show 4 * q + 6 = 2 + 4 * (q + 1) by ring, pow_add 2, pow_mul 2]; norm_num
  have hc := columns_le q
  have hp : 2 ^ (4 * q + 6) = 4 * 2 ^ (4 * q + 4) := by
    rw [show 4 * q + 6 = 2 + (4 * q + 4) by ring, pow_add]; norm_num
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [show 4 * q + 6 = 4 * q + 4 + 2 by ring, radon_four q 2 (by norm_num)]; omega
  · obtain ⟨R, hR⟩ := row_four_squares s
    exact rows_exist (8 * (q + 1) + 2) 1 _ (8 * (q + 1) + 3) rfl (by omega) R _ hR _
      (fun i hi => if_pos hi) (fun i j hij => by rw [if_neg (by omega)])
  · have h := fam_two (q + 1) s (by omega) hs
    rw [show 4 * (q + 1) + 2 = 4 * q + 6 by ring] at h
    exact h
  · rintro k hk ⟨M, hM⟩
    exact hns (two_squares (q + 1) _ s M hM hs
      (by rw [he]; exact dvd_mul_right _ _)
      (by rw [he, Nat.mul_div_cancel_left _ (by positivity)]; exact hk))

/-- `a = 4q + 6`, type `(1_{8q+10}, 3)`. -/
theorem strongFalse_two (q : ℕ) : StrongFalse (4 * q + 6) :=
  ⟨8 * (q + 1) + 3, fun i => if (i : ℕ) < 8 * (q + 1) + 2 then 1 else 3,
    fun i => by dsimp only; split_ifs <;> norm_num,
    type_two q 3 (by norm_num) fun ⟨x, y, h⟩ => OD3.not_sum_two_sq_3 ⟨x, y, by exact_mod_cast h⟩⟩

/-- `a = 4q + 7`, type `(1_{8q+13}, 2, 3)`. -/
theorem strongFalse_mod_three (q : ℕ) : StrongFalse (4 * q + 7) := by
  have hc := columns_le q
  have hp : 2 ^ (4 * q + 7) = 8 * 2 ^ (4 * q + 4) := by
    rw [show 4 * q + 7 = 3 + (4 * q + 4) by ring, pow_add]; norm_num
  have he : 2 ^ (4 * q + 7) = 8 * 16 ^ (q + 1) := by
    rw [show 4 * q + 7 = 3 + 4 * (q + 1) by ring, pow_add 2, pow_mul 2]; norm_num
  refine ⟨8 * (q + 1) + 7, fun i => if (i : ℕ) < 8 * (q + 1) + 5 then 1
    else if (i : ℕ) = 8 * (q + 1) + 5 then 2 else 3, fun i => ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · rw [show 4 * q + 7 = 4 * q + 4 + 3 by ring, radon_four q 3 (by norm_num)]; omega
  · exact rows_exist (8 * (q + 1) + 5) 2 _ (8 * (q + 1) + 7) rfl (by omega) _ _ row_two_three _
      (fun i hi => if_pos hi) (two_three_weights (8 * (q + 1) + 5))
  · have h := fam_three (q + 1) (8 * (q + 1) + 5) le_rfl
    rw [show 4 * (q + 1) + 3 = 4 * q + 7 by ring] at h
    exact h
  · intro k hk
    exact OD4.FiveQ.no_od_five_two_three (q + 1) k _ (by rw [he]) hk

/-- The Asymptotic Sufficiency Conjecture of Eades is false in the strong sense for every
`a ≥ 3`. -/
theorem strongFalse_all (a : ℕ) (ha : 3 ≤ a) : StrongFalse a := by
  rcases Nat.lt_or_ge a 4 with h | h
  · obtain rfl : a = 3 := by omega
    exact strongFalse_three
  · obtain ⟨q, hq⟩ : ∃ q, a = 4 * q + 4 ∨ a = 4 * q + 5 ∨ a = 4 * q + 6 ∨ a = 4 * q + 7 :=
      ⟨a / 4 - 1, by omega⟩
    rcases hq with rfl | rfl | rfl | rfl
    · exact strongFalse_zero q
    · exact strongFalse_one q
    · exact strongFalse_two q
    · exact strongFalse_mod_three q

/-- The Asymptotic Sufficiency Conjecture of Eades is false for every `a ≥ 3`. -/
theorem not_asymptoticSufficiency (a : ℕ) (ha : 3 ≤ a) : ¬ AsymptoticSufficiency a :=
  (strongFalse_all a ha).not_asymptoticSufficiency

end OD4.Eades
