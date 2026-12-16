import Mathlib

/-!
# Elementary number theory used in the proof of the theorem on `OD(n;1_6,2,t)` and in the examples
-/

namespace OD3

/-- If `-δ` is not a square modulo the prime `p`, then `p` divides a positive integer of the
form `x² + δ y²` to an even power (the argument in the proof of the theorem on `OD(n;1_6,2,t)`). -/
lemma padic_even_of_form (δ : ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hns : ¬ IsSquare ((-δ : ℤ) : ZMod p)) :
    ∀ t : ℕ, 0 < t → ∀ x y : ℤ, (t : ℤ) = x ^ 2 + δ * y ^ 2 → Even (padicValNat p t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht x y h
  by_cases hpt : p ∣ t
  · have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
    have h0 : ((x : ZMod p)) ^ 2 + (δ : ZMod p) * (y : ZMod p) ^ 2 = 0 := by
      have : ((t : ℤ) : ZMod p) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast hpt
      rw [h] at this; push_cast at this; exact this
    have hy : (p : ℤ) ∣ y := by
      by_contra hy
      apply hns
      have hy' : ((y : ℤ) : ZMod p) ≠ 0 := by
        rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
      refine ⟨(x : ZMod p) / (y : ZMod p), ?_⟩
      push_cast
      field_simp
      linear_combination -h0
    have hx : (p : ℤ) ∣ x := by
      have h1 : (p : ℤ) ∣ (t : ℤ) := by exact_mod_cast hpt
      obtain ⟨c, hc⟩ := hy
      have : (p : ℤ) ∣ x ^ 2 := by
        have h2 : x ^ 2 = (t : ℤ) - δ * y ^ 2 := by rw [h]; ring
        rw [h2, hc]
        exact dvd_sub h1 ⟨δ * c * c * p, by ring⟩
      exact hpZ.dvd_of_dvd_pow this
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    have hpos : 0 < x' ^ 2 + δ * y' ^ 2 := by
      have hp0 : (0 : ℤ) < (p : ℤ) ^ 2 := by have := hp.out.pos; positivity
      have : (t : ℤ) = (p : ℤ) ^ 2 * (x' ^ 2 + δ * y' ^ 2) := by rw [h]; ring
      have ht' : (0 : ℤ) < t := by exact_mod_cast ht
      rw [this] at ht'
      exact pos_of_mul_pos_right ht' hp0.le
    set t' : ℕ := (x' ^ 2 + δ * y' ^ 2).toNat with ht'def
    have ht'e : (t' : ℤ) = x' ^ 2 + δ * y' ^ 2 := Int.toNat_of_nonneg hpos.le
    have htt : t = p ^ 2 * t' := by
      have : (t : ℤ) = (p : ℤ) ^ 2 * t' := by rw [h, ht'e]; ring
      exact_mod_cast this
    have ht'pos : 0 < t' := by omega
    have hlt : t' < t := by
      rw [htt]
      have : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hp.out.one_lt
      nlinarith
    have := ih t' hlt ht'pos x' y' ht'e
    have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.out.ne_zero
    rw [htt, padicValNat.mul hp2 (by omega), padicValNat.prime_pow]
    exact even_two.add this
  · rw [padicValNat.eq_zero_of_not_dvd hpt]
    exact ⟨0, rfl⟩

/-- A positive integer divisible by a prime `p` to an odd power is not a square, and neither
is twice it when `p` is odd. -/
lemma not_isSquare_two_mul (t p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (ht : 0 < t)
    (hodd : Odd (padicValNat p t)) : ¬ IsSquare (2 * t) := by
  rintro ⟨m, hm⟩
  have hm0 : m ≠ 0 := by rintro rfl; omega
  have h1 : padicValNat p (2 * t) = padicValNat p t := by
    rw [padicValNat.mul (by norm_num) (by omega)]
    have : padicValNat p 2 = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      intro h
      have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h
      exact hp2 this
    rw [this, zero_add]
  have h2 : padicValNat p (m * m) = padicValNat p m + padicValNat p m :=
    padicValNat.mul hm0 hm0
  rw [hm, h2] at h1
  rw [← h1] at hodd
  exact (Nat.not_even_iff_odd.2 hodd) ⟨_, rfl⟩

lemma not_sum_two_sq_7 : ¬ ∃ x y : ℤ, (7 : ℤ) = x ^ 2 + y ^ 2 := by
  rintro ⟨x, y, h⟩
  have hx : x ^ 2 ≤ 7 := by nlinarith [sq_nonneg y]
  have hy : y ^ 2 ≤ 7 := by nlinarith [sq_nonneg x]
  have hx1 : -3 < x := by nlinarith
  have hx2 : x < 3 := by nlinarith
  have hy1 : -3 < y := by nlinarith
  have hy2 : y < 3 := by nlinarith
  interval_cases x <;> interval_cases y <;> omega

lemma not_sum_two_sq_3 : ¬ ∃ x y : ℤ, (3 : ℤ) = x ^ 2 + y ^ 2 := by
  rintro ⟨x, y, h⟩
  have hx : x ^ 2 ≤ 3 := by nlinarith [sq_nonneg y]
  have hy : y ^ 2 ≤ 3 := by nlinarith [sq_nonneg x]
  have hx1 : -2 < x := by nlinarith
  have hx2 : x < 2 := by nlinarith
  have hy1 : -2 < y := by nlinarith
  have hy2 : y < 2 := by nlinarith
  interval_cases x <;> interval_cases y <;> omega

lemma not_sq_7 : ¬ ∃ z : ℤ, (7 : ℤ) = z ^ 2 := by
  rintro ⟨z, h⟩
  have h1 : -3 < z := by nlinarith
  have h2 : z < 3 := by nlinarith
  interval_cases z <;> omega

lemma not_sum_sq_two_sq_7 : ¬ ∃ x y : ℤ, (7 : ℤ) = x ^ 2 + 2 * y ^ 2 := by
  rintro ⟨x, y, h⟩
  have hx : x ^ 2 ≤ 7 := by nlinarith [sq_nonneg y]
  have hy : y ^ 2 ≤ 3 := by nlinarith [sq_nonneg x]
  have hx1 : -3 < x := by nlinarith
  have hx2 : x < 3 := by nlinarith
  have hy1 : -2 < y := by nlinarith
  have hy2 : y < 2 := by nlinarith
  interval_cases x <;> interval_cases y <;> omega

lemma not_sq_or_two_sq_3 : ¬ ∃ x : ℤ, (3 : ℤ) = x ^ 2 ∨ (3 : ℤ) = 2 * x ^ 2 := by
  rintro ⟨x, h | h⟩
  · have h1 : -2 < x := by nlinarith
    have h2 : x < 2 := by nlinarith
    interval_cases x <;> omega
  · have h1 : -2 < x := by nlinarith
    have h2 : x < 2 := by nlinarith
    interval_cases x <;> omega

lemma not_sq_or_two_sq_15 : ¬ ∃ z : ℤ, (15 : ℤ) = z ^ 2 ∨ (15 : ℤ) = 2 * z ^ 2 := by
  rintro ⟨z, h | h⟩
  · have h1 : -4 < z := by nlinarith
    have h2 : z < 4 := by nlinarith
    interval_cases z <;> omega
  · have h1 : -3 < z := by nlinarith
    have h2 : z < 3 := by nlinarith
    interval_cases z <;> omega

end OD3
