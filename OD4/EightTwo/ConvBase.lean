import Mathlib

/-!
# The parity of an exponent of 2 does not change under multiplication by a rational square
-/

namespace OD4.EightTwo

lemma even_iff_of_sq (c : ℚ) {i j : ℤ} (h : (2 : ℚ) ^ i = c ^ 2 * 2 ^ j) : Even i ↔ Even j := by
  have h2 : ¬ IsSquare (2 : ℚ) := by
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, Rat.isSquare_natCast_iff]
    exact Nat.prime_two.not_isSquare
  have hsq : ∀ m : ℤ, Even m → IsSquare ((2 : ℚ) ^ m) := by
    rintro m ⟨r, rfl⟩
    exact ⟨2 ^ r, zpow_add₀ two_ne_zero r r⟩
  have key : ∀ m : ℤ, IsSquare ((2 : ℚ) ^ m) → Even m := by
    intro m hm
    rcases Int.even_or_odd m with he | ⟨r, hr⟩
    · exact he
    · refine absurd ?_ h2
      have : (2 : ℚ) = 2 ^ m / 2 ^ (2 * r) := by
        rw [hr, zpow_add₀ two_ne_zero, zpow_one]
        field_simp
      rw [this]
      exact hm.div (hsq _ (even_two_mul r))
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, zero_mul] at h
    exact zpow_ne_zero i two_ne_zero h
  constructor
  · intro hi
    refine key j ?_
    have : (2 : ℚ) ^ j = 2 ^ i / c ^ 2 := by rw [h]; field_simp
    rw [this]
    exact (hsq i hi).div (IsSquare.sq c)
  · intro hj
    refine key i ?_
    rw [h]
    exact (IsSquare.sq c).mul (hsq j hj)

end OD4.EightTwo
