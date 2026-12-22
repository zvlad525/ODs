import Mathlib

/-!
# The unramified quadratic extension of the `p`-adic integers, `p` odd

`ℤ_[p][t] / (t² - u)` for a unit `u` that is not a square modulo `p`. It is a discrete valuation
ring with the prime `p`, and every unit of `ℤ_[p]` is a square in it.
-/

namespace OD4.TenVar

open IsLocalRing

variable {p : ℕ} [hp : Fact p.Prime]

lemma isUnit_of_toZMod_ne (x : ℤ_[p]) (h : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  by_contra hx
  have hm : x ∈ maximalIdeal ℤ_[p] := (mem_maximalIdeal x).2 hx
  rw [← PadicInt.ker_toZMod] at hm
  exact h hm

lemma toZMod_ne_of_isUnit {x : ℤ_[p]} (h : IsUnit x) : PadicInt.toZMod x ≠ 0 :=
  (h.map PadicInt.toZMod).ne_zero

lemma exists_nonsquare_lift (hp2 : p ≠ 2) :
    ∃ u : ℤ_[p], ¬ IsSquare (PadicInt.toZMod u) := by
  have h : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare h
  refine ⟨(a.val : ℤ_[p]), ?_⟩
  rwa [map_natCast, ZMod.natCast_zmod_val]

section Ext

variable (u : ℤ_[p]) (hu : ¬ IsSquare (PadicInt.toZMod u))

local notation "R" => QuadraticAlgebra ℤ_[p] u 0

include hu

lemma unit_one_left (c : ℤ_[p]) : IsUnit (⟨1, c⟩ : R) := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
  apply isUnit_of_toZMod_ne
  intro h
  simp only [QuadraticAlgebra.norm_def, mul_one, zero_mul, add_zero, map_sub, map_mul,
    map_one] at h
  set a := PadicInt.toZMod u
  set b := PadicInt.toZMod c
  have h1 : a * (b * b) = 1 := by linear_combination -h
  have hb : b ≠ 0 := fun hb => by simp [hb] at h1
  apply hu
  refine ⟨b⁻¹, ?_⟩
  field_simp
  linear_combination h1

lemma unit_one_right (c : ℤ_[p]) : IsUnit (⟨c, 1⟩ : R) := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
  apply isUnit_of_toZMod_ne
  intro h
  simp only [QuadraticAlgebra.norm_def, mul_one, zero_mul, add_zero, map_sub, map_mul] at h
  exact hu ⟨PadicInt.toZMod c, by linear_combination -h⟩

/-- Every nonzero element is a power of `p` times a unit. -/
lemma exists_pow_mul_unit (y : R) (hy : y ≠ 0) :
    ∃ (n : ℕ) (w : R), IsUnit w ∧ y = (p : R) ^ n * w := by
  have key : ∀ (c : ℤ_[p]) (z : R), c ≠ 0 → IsUnit z → y = algebraMap ℤ_[p] R c * z →
      ∃ (n : ℕ) (w : R), IsUnit w ∧ y = (p : R) ^ n * w := by
    intro c z hc hz h
    refine ⟨c.valuation, algebraMap ℤ_[p] R (PadicInt.unitCoeff hc) * z,
      ((PadicInt.unitCoeff hc).isUnit.map _).mul hz, ?_⟩
    conv_lhs => rw [h, PadicInt.unitCoeff_spec hc]
    rw [map_mul, map_pow, map_natCast]
    ring
  obtain ⟨c, hc⟩ := ValuationRing.cond y.re y.im
  rcases hc with hc | hc
  · have hre : y.re ≠ 0 := by
      intro h
      apply hy
      ext
      · simpa using h
      · simp [← hc, h]
    refine key y.re ⟨1, c⟩ hre (unit_one_left u hu c) ?_
    ext
    · simp [QuadraticAlgebra.algebraMap_eq]
    · simp [QuadraticAlgebra.algebraMap_eq, ← hc]
  · have him : y.im ≠ 0 := by
      intro h
      apply hy
      ext
      · simp [← hc, h]
      · simpa using h
    refine key y.im ⟨c, 1⟩ him (unit_one_right u hu c) ?_
    ext
    · simp [QuadraticAlgebra.algebraMap_eq, ← hc]
    · simp [QuadraticAlgebra.algebraMap_eq]

omit hu in
lemma natCast_p_pow_ne (n : ℕ) : (p : R) ^ n ≠ 0 := by
  intro h
  have h1 := congrArg QuadraticAlgebra.re h
  have h2 : ((p : R) ^ n) = algebraMap ℤ_[p] R ((p : ℤ_[p]) ^ n) := by
    rw [map_pow, map_natCast]
  rw [h2] at h1
  simp [QuadraticAlgebra.algebraMap_eq, hp.out.ne_zero] at h1

lemma isDomain_ext : IsDomain R := by
  haveI : Nontrivial R := ⟨⟨(p : R) ^ 0, 0, natCast_p_pow_ne u 0⟩⟩
  haveI : NoZeroDivisors R := ⟨fun {a b} h => by
    by_contra hc
    rw [not_or] at hc
    obtain ⟨n, v, hv, rfl⟩ := exists_pow_mul_unit u hu a hc.1
    obtain ⟨m, w, hw, rfl⟩ := exists_pow_mul_unit u hu b hc.2
    have h1 : (p : R) ^ (n + m) * (v * w) = 0 := by rw [← h]; ring
    exact natCast_p_pow_ne u (n + m) ((hv.mul hw).mul_left_eq_zero.1 h1)⟩
  exact NoZeroDivisors.to_isDomain _

omit hu in
lemma not_isUnit_p : ¬ IsUnit (p : R) := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
  have h : QuadraticAlgebra.norm (p : R) = (p : ℤ_[p]) * p := by
    have h2 : (p : R) = algebraMap ℤ_[p] R p := by rw [map_natCast]
    rw [h2]
    simp [QuadraticAlgebra.norm_def]
  rw [h]
  intro hc
  exact PadicInt.prime_p.not_unit (isUnit_of_mul_isUnit_left hc)

lemma irreducible_p_ext : Irreducible (p : R) := by
  haveI := isDomain_ext u hu
  refine ⟨not_isUnit_p u, fun a b h => ?_⟩
  have hp0 : (p : R) ≠ 0 := by simpa using natCast_p_pow_ne u 1
  have ha : a ≠ 0 := fun ha => hp0 (by rw [h, ha, zero_mul])
  have hb : b ≠ 0 := fun hb => hp0 (by rw [h, hb, mul_zero])
  obtain ⟨n, v, hv, rfl⟩ := exists_pow_mul_unit u hu a ha
  obtain ⟨m, w, hw, rfl⟩ := exists_pow_mul_unit u hu b hb
  rcases n with _ | n
  · left; simpa using hv
  rcases m with _ | m
  · right; simpa using hw
  exfalso
  apply not_isUnit_p u
  have h1 : (p : R) * 1 = (p : R) * ((p : R) * ((p : R) ^ n * (p : R) ^ m * v * w)) := by
    rw [mul_one]
    conv_lhs => rw [h]
    ring
  exact IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hp0 h1).symm

lemma isDVR_ext [IsDomain R] : IsDiscreteValuationRing R := by
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨(p : R), irreducible_p_ext u hu, fun {x} hx => ?_⟩
  obtain ⟨n, w, hw, h⟩ := exists_pow_mul_unit u hu x hx
  exact ⟨n, hw.unit, by rw [IsUnit.unit_spec, ← h]⟩

/-- Every unit of `ℤ_[p]` is a square in the extension. -/
lemma isSquare_of_unit (hp2 : p ≠ 2) (v : ℤ_[p]) (hv : IsUnit v) :
    IsSquare (algebraMap ℤ_[p] R v) := by
  have h2 : IsUnit (2 : ℤ_[p]) := by
    apply isUnit_of_toZMod_ne
    rw [map_ofNat]
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h')
  have hensel : ∀ x : ℤ_[p], IsUnit x → IsSquare (PadicInt.toZMod x) → IsSquare x := by
    intro x hx ⟨r, hr⟩
    have hr0 : r ≠ 0 := fun h => toZMod_ne_of_isUnit hx (by rw [hr, h, mul_zero])
    set a : ℤ_[p] := (r.val : ℤ_[p]) with ha
    have hra : PadicInt.toZMod a = r := by rw [ha, map_natCast, ZMod.natCast_zmod_val]
    have hau : IsUnit a := isUnit_of_toZMod_ne a (by rwa [hra])
    have hF : ‖(Polynomial.aeval a) (Polynomial.X ^ 2 - Polynomial.C x)‖ < 1 := by
      rw [PadicInt.norm_lt_one_iff_dvd]
      have hm : a ^ 2 - x ∈ maximalIdeal ℤ_[p] := by
        rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow, hra, hr, sq, sub_self]
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
      simpa using hm
    have hF' : ‖(Polynomial.aeval a)
        (Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C x))‖ = 1 := by
      have : (Polynomial.aeval a) (Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C x))
          = 2 * a := by
        simp [Polynomial.derivative_X_pow, one_add_one_eq_two, map_ofNat]
      rw [this, ← PadicInt.isUnit_iff]
      exact h2.mul hau
    obtain ⟨z, hz, -⟩ := hensels_lemma (F := Polynomial.X ^ 2 - Polynomial.C x) (a := a)
      (by rw [hF', one_pow]; exact hF)
    refine ⟨z, ?_⟩
    simp at hz
    linear_combination -hz
  by_cases hs : IsSquare (PadicInt.toZMod v)
  · exact (hensel v hv hs).map (algebraMap ℤ_[p] R)
  have hu0 : PadicInt.toZMod u ≠ 0 := fun h => hu (by rw [h]; exact IsSquare.zero)
  have huu : IsUnit u := isUnit_of_toZMod_ne u hu0
  obtain ⟨ui, hui⟩ := huu.exists_right_inv
  have hv0 := toZMod_ne_of_isUnit hv
  have hsq : IsSquare (PadicInt.toZMod (v * ui)) := by
    have hinv : PadicInt.toZMod ui = (PadicInt.toZMod u)⁻¹ := by
      refine (inv_eq_of_mul_eq_one_right ?_).symm
      rw [← map_mul, hui, map_one]
    have nonsq : ∀ x : ZMod p, x ≠ 0 → ¬ IsSquare x → x ^ (p / 2) = -1 := by
      intro x hx h
      rcases ZMod.pow_div_two_eq_neg_one_or_one p hx with h1 | h1
      · exact absurd ((ZMod.euler_criterion p hx).2 h1) h
      · exact h1
    rw [map_mul, hinv, ZMod.euler_criterion p (mul_ne_zero hv0 (inv_ne_zero hu0)), mul_pow,
      inv_pow, nonsq _ hv0 hs, nonsq _ hu0 hu]
    exact mul_inv_cancel₀ (neg_ne_zero.2 one_ne_zero)
  obtain ⟨z, hz⟩ := hensel (v * ui) (hv.mul (IsUnit.of_mul_eq_one _ (by rwa [mul_comm]))) hsq
  have hv' : v = u * (z * z) := by
    rw [← hz]; linear_combination (-v) * hui
  have homega : (QuadraticAlgebra.omega : R) * QuadraticAlgebra.omega
      = algebraMap ℤ_[p] R u := by
    ext <;> simp [QuadraticAlgebra.algebraMap_eq]
  refine ⟨QuadraticAlgebra.omega * algebraMap ℤ_[p] R z, ?_⟩
  rw [hv', map_mul, map_mul, ← homega]
  ring

end Ext

end OD4.TenVar
