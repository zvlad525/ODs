import Mathlib

/-!
# Doubly even self-orthogonal codes that contain their dual

Let `C` be a subspace of `F_2^κ` such that every element of `C` has a number of ones divisible by 4,
any two elements of `C` are orthogonal, and every vector orthogonal to `C` lies in `C`. Then
`(1 + i)^|κ| = |C|` (`gauss_code`). So `|κ| = 4k` with `k` odd is impossible (`code_even`), because
`(1 + i)^(4k) = (-4)^k`.

Proof: `S = Σ_x i^(number of ones of x)` over all `x ∈ F_2^κ` is `(1+i)^|κ|`. Replacing `x` by `x + c` and
adding over `c ∈ C` gives `|C| S = Σ_x i^|x| Σ_c (-1)^(x·c)`, and the inner sum is `|C|` for `x ∈ C` and
`0` for the other `x`.
-/

open Finset

namespace OD4.FiveQ

/-- `phi 0 = 1`, `phi 1 = i` -/
noncomputable def phi (a : ZMod 2) : ℂ := if a = 0 then 1 else Complex.I

/-- `chi 0 = 1`, `chi 1 = -1` -/
noncomputable def chi (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

lemma z2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma z2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

lemma z2_one_ne : (1 : ZMod 2) ≠ 0 := by decide

lemma chi_zero : chi 0 = 1 := by simp [chi]

lemma chi_one : chi 1 = -1 := by simp [chi]

lemma chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
    simp [chi, z2_one_add_one]

lemma phi_add (a b : ZMod 2) : phi (a + b) = phi a * phi b * chi (a * b) := by
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
    simp [phi, chi, z2_one_add_one]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `i` to the number of ones of `x` -/
noncomputable def psi (x : κ → ZMod 2) : ℂ := ∏ j, phi (x j)

lemma chi_sum (f : κ → ZMod 2) : chi (∑ j, f j) = ∏ j, chi (f j) := by
  classical
  have h : ∀ s : Finset κ, chi (∑ j ∈ s, f j) = ∏ j ∈ s, chi (f j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [chi]
    | insert a s ha ih => rw [sum_insert ha, prod_insert ha, chi_add, ih]
  exact h univ

lemma psi_add (x c : κ → ZMod 2) : psi (x + c) = psi x * psi c * chi (x ⬝ᵥ c) := by
  unfold psi dotProduct
  rw [chi_sum, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => phi_add _ _

lemma sum_psi : ∑ x : κ → ZMod 2, psi x = (1 + Complex.I) ^ Fintype.card κ := by
  have h : ∑ a : ZMod 2, phi a = 1 + Complex.I := by
    have : (univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [this, sum_pair (by decide)]
    simp [phi]
  have h2 := Finset.prod_univ_sum (fun _ : κ => (univ : Finset (ZMod 2))) (fun _ a => phi a)
  rw [Fintype.piFinset_univ] at h2
  unfold psi
  rw [← h2, h, prod_const, card_univ]

/-- `(1 + i)^|κ| = |C|`. -/
theorem gauss_code (C : AddSubgroup (κ → ZMod 2)) (h4 : ∀ c ∈ C, psi c = 1)
    (hself : ∀ x ∈ C, ∀ c ∈ C, x ⬝ᵥ c = 0) (hperp : ∀ x, (∀ c ∈ C, x ⬝ᵥ c = 0) → x ∈ C) :
    (1 + Complex.I) ^ Fintype.card κ = (Nat.card C : ℂ) := by
  classical
  let s : Finset (κ → ZMod 2) := univ.filter fun x => x ∈ C
  have ms : ∀ x, x ∈ s ↔ x ∈ C := fun x => by simp [s]
  have hcard : Nat.card C = s.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpos : (s.card : ℂ) ≠ 0 := by
    have : 0 < s.card := card_pos.2 ⟨0, (ms 0).2 C.zero_mem⟩
    exact_mod_cast this.ne'
  -- the sum of the character over C
  have hchar : ∀ x, ∑ c ∈ s, chi (x ⬝ᵥ c) = if x ∈ C then (s.card : ℂ) else 0 := by
    intro x
    split_ifs with hx
    · rw [sum_congr rfl fun c hc => by rw [hself x hx c ((ms c).1 hc), chi_zero]]
      simp
    · have hex : ∃ c0 ∈ C, x ⬝ᵥ c0 = 1 := by
        by_contra hno
        push Not at hno
        exact hx (hperp x fun c hc => (z2_cases _).resolve_right (hno c hc))
      obtain ⟨c0, hc0, h1⟩ := hex
      have e : ∑ c ∈ s, chi (x ⬝ᵥ c) = ∑ c ∈ s, chi (x ⬝ᵥ (c + c0)) := by
        refine (sum_bij (fun c _ => c + c0) ?_ ?_ ?_ ?_).symm
        · intro c hc; exact (ms _).2 (C.add_mem ((ms c).1 hc) hc0)
        · intro a _ b _ hab; exact add_right_cancel hab
        · intro b hb
          exact ⟨b - c0, (ms _).2 (C.sub_mem ((ms b).1 hb) hc0), sub_add_cancel b c0⟩
        · intro c _; rfl
      have e2 : ∑ c ∈ s, chi (x ⬝ᵥ (c + c0)) = -∑ c ∈ s, chi (x ⬝ᵥ c) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun c _ => ?_
        rw [dotProduct_add, chi_add, h1, chi_one]
        ring
      rw [e2] at e
      exact self_eq_neg.1 e
  -- translate and add over C
  have hshift : ∀ c, ∑ x : κ → ZMod 2, psi (x + c) = ∑ x : κ → ZMod 2, psi x := fun c =>
    Fintype.sum_equiv (Equiv.addRight c) _ _ (fun _ => rfl)
  have key : (s.card : ℂ) * ∑ x : κ → ZMod 2, psi x = (s.card : ℂ) * (s.card : ℂ) := by
    calc (s.card : ℂ) * ∑ x : κ → ZMod 2, psi x
        = ∑ c ∈ s, ∑ x : κ → ZMod 2, psi (x + c) := by
          rw [sum_congr rfl fun c _ => hshift c, sum_const, nsmul_eq_mul]
      _ = ∑ x : κ → ZMod 2, ∑ c ∈ s, psi (x + c) := sum_comm
      _ = ∑ x : κ → ZMod 2, if x ∈ C then (s.card : ℂ) else 0 := by
          refine sum_congr rfl fun x _ => ?_
          have : ∑ c ∈ s, psi (x + c) = psi x * ∑ c ∈ s, chi (x ⬝ᵥ c) := by
            rw [mul_sum]
            refine sum_congr rfl fun c hc => ?_
            rw [psi_add, h4 c ((ms c).1 hc), mul_one]
          rw [this, hchar x]
          split_ifs with hx
          · rw [h4 x hx, one_mul]
          · rw [mul_zero]
      _ = (s.card : ℂ) * (s.card : ℂ) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [hcard, ← sum_psi]
  exact mul_left_cancel₀ hpos key

/-- If such a code exists in `F_2^κ` with `|κ| = 4k`, then `k` is even. -/
theorem code_even (C : AddSubgroup (κ → ZMod 2)) (h4 : ∀ c ∈ C, psi c = 1)
    (hself : ∀ x ∈ C, ∀ c ∈ C, x ⬝ᵥ c = 0) (hperp : ∀ x, (∀ c ∈ C, x ⬝ᵥ c = 0) → x ∈ C)
    {k : ℕ} (hk : Fintype.card κ = 4 * k) : Even k := by
  have h := gauss_code C h4 hself hperp
  have e : (1 + Complex.I) ^ 4 = -4 := by
    have h2 : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
      have := Complex.I_sq
      linear_combination this
    calc (1 + Complex.I) ^ 4 = ((1 + Complex.I) ^ 2) ^ 2 := by ring
      _ = -4 := by rw [h2, mul_pow, Complex.I_sq]; norm_num
  rw [hk, pow_mul, e] at h
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have h3 : ((-4 : ℤ) ^ k : ℤ) = (Nat.card C : ℤ) := by exact_mod_cast h
  rw [hodd.neg_pow] at h3
  have h5 : (0 : ℤ) < 4 ^ k := by positivity
  omega

end OD4.FiveQ
