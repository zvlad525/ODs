import OD4.TenVar.Main
import OD4.TenVar.Example

/-!
# Ten variables in the orders `32 k`, `k` odd: statements

`ten_variables`: the theorem for integer matrices. `ten_variables_od`: for orthogonal designs.
`not_hasOD_ten`: the non-existence form. `ten_variables_one`, `ten_variables_two`: the case of an
odd prime that divides exactly one or exactly two of the weights. An `OD(32;1,…,1)` with ten
variables, so that the hypotheses can be met, is in `Example.lean`.

The bound "at most two" cannot be replaced by "at most three": an `OD(32;1,1,1,1,1,1,1,3,3,3)`
exists, and `3` divides three weights with product `27`. That design is not formalised here.
-/

open Matrix Finset OD3.Statement

namespace OD4.TenVar

/-- Ten integer matrices of order `32 k`, `k` odd, with `M i (M i)ᵀ = s i I`, `s i > 0`, pairwise
anticommuting. If an odd prime `p` divides at most two of the weights, then the exponent of `p` in
the product of the ten weights is even. -/
theorem ten_variables {k : ℕ} (hk : Odd k) (s : Fin 10 → ℕ) (hs : ∀ i, 0 < s i)
    (M : Fin 10 → Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ)
    (horth : ∀ i, M i * (M i)ᵀ = ((s i : ℕ) : ℤ) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ))
    (hanti : ∀ i j, i ≠ j → M i * (M j)ᵀ + M j * (M i)ᵀ = 0)
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (htwo : (univ.filter fun i => p ∣ s i).card ≤ 2) :
    Even (padicValNat p (∏ i, s i)) := by
  haveI := Fact.mk hp
  exact main_int hk s hs M horth hanti hp2 htwo

/-- The same for every orthogonal design `OD(32 k; s 0, …, s 9)`. -/
theorem ten_variables_od {k : ℕ} (hk : Odd k) (s : Fin 10 → ℕ)
    (M : Fin 10 → Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ) (h : IsOD (32 * k) 10 s M)
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (htwo : (univ.filter fun i => p ∣ s i).card ≤ 2) :
    Even (padicValNat p (∏ i, s i)) := by
  by_cases hs : ∀ i, 0 < s i
  · exact ten_variables hk s hs M h.orth h.anti p hp hp2 htwo
  · push Not at hs
    obtain ⟨i, hi⟩ := hs
    rw [prod_eq_zero (mem_univ i) (Nat.le_zero.1 hi), padicValNat.zero]
    exact Even.zero

/-- Non-existence form: no `OD(32 k; s)` if an odd prime divides at most two weights and occurs in
their product with an odd exponent. -/
theorem not_hasOD_ten {k : ℕ} (hk : Odd k) (s : Fin 10 → ℕ) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (htwo : (univ.filter fun i => p ∣ s i).card ≤ 2)
    (hodd : Odd (padicValNat p (∏ i, s i))) : ¬ HasOD (32 * k) s := by
  rintro ⟨M, h⟩
  exact Nat.not_even_iff_odd.2 hodd (ten_variables_od hk s M h p hp hp2 htwo)

/-- An odd prime that divides exactly one of the ten weights divides it to an even power. -/
theorem ten_variables_one {k : ℕ} (hk : Odd k) (s : Fin 10 → ℕ)
    (M : Fin 10 → Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ) (h : IsOD (32 * k) 10 s M)
    (hs : ∀ i, 0 < s i) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (a : Fin 10)
    (hrest : ∀ i, i ≠ a → ¬ p ∣ s i) : Even (padicValNat p (s a)) := by
  haveI := Fact.mk hp
  have htwo : (univ.filter fun i => p ∣ s i).card ≤ 2 := by
    refine le_trans (card_le_card (t := {a}) fun i hi => ?_) (by simp)
    rw [mem_singleton]
    by_contra hc
    exact hrest i hc (by simpa using hi)
  have e := ten_variables_od hk s M h p hp hp2 htwo
  have hr : ¬ p ∣ ∏ i ∈ univ.erase a, s i :=
    hp.prime.not_dvd_finsetProd fun i hi => hrest i (mem_erase.1 hi).1
  rw [← mul_prod_erase univ s (mem_univ a), padicValNat.mul (hs a).ne'
    (prod_ne_zero_iff.2 fun i _ => (hs i).ne'), padicValNat.eq_zero_of_not_dvd hr, add_zero] at e
  exact e

/-- An odd prime that divides exactly two of the ten weights divides their product to an even
power. -/
theorem ten_variables_two {k : ℕ} (hk : Odd k) (s : Fin 10 → ℕ)
    (M : Fin 10 → Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ) (h : IsOD (32 * k) 10 s M)
    (hs : ∀ i, 0 < s i) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (a b : Fin 10) (hab : a ≠ b)
    (hrest : ∀ i, i ≠ a → i ≠ b → ¬ p ∣ s i) : Even (padicValNat p (s a * s b)) := by
  haveI := Fact.mk hp
  have htwo : (univ.filter fun i => p ∣ s i).card ≤ 2 := by
    refine le_trans (card_le_card (t := {a, b}) fun i hi => ?_) card_le_two
    rw [mem_insert, mem_singleton]
    by_contra hc
    rw [not_or] at hc
    exact hrest i hc.1 hc.2 (by simpa using hi)
  have e := ten_variables_od hk s M h p hp hp2 htwo
  have hr : ¬ p ∣ ∏ i ∈ (univ.erase a).erase b, s i :=
    hp.prime.not_dvd_finsetProd fun i hi => by
      rw [mem_erase, mem_erase] at hi
      exact hrest i hi.2.1 hi.1
  have hb : b ∈ univ.erase a := mem_erase.2 ⟨hab.symm, mem_univ b⟩
  rw [← mul_prod_erase univ s (mem_univ a), ← mul_prod_erase (univ.erase a) s hb, ← mul_assoc,
    padicValNat.mul (Nat.mul_ne_zero (hs a).ne' (hs b).ne')
      (prod_ne_zero_iff.2 fun i _ => (hs i).ne'), padicValNat.eq_zero_of_not_dvd hr, add_zero] at e
  exact e

end OD4.TenVar
