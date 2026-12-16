import OD3.Oct
import OD3.OctC
import OD3.EightSt
import OD3.NT
import OD3.Ladder

/-!
# Nonexistence results for orthogonal designs: statements

This file contains every definition that the statements use, and the statements. The proofs
are in the other files of the folder `OD3`. All matrices are `n × n` integer matrices
`Matrix (Fin n) (Fin n) ℤ`; `Mᵀ` is the transpose, `1` the identity matrix and `(c : ℤ) • 1`
the scalar matrix `c I`. `IsOD n u s M` says that `M 0, …, M (u-1)` are the coefficient
matrices of an orthogonal design `OD(n; s 0, …, s (u-1))`.

In the comments `1_m` stands for `m` weights equal to `1`, so `(1_7, t)` is the type
`(1,1,1,1,1,1,1,t)`.

* `thm5`: the type `(1_6, 2, t)`.
* `thm6_a`, `thm6_b`, `thm6_c`, `thm6_d`: the types `(1_7, t)`, `(1_8, t)`, `(1_9, t)`.
* `b_oct_a`, `b_oct_b`, `b_oct_c`, `b_oct_d`: the types `(1_{8q+7}, t)`, `(1_{8q+8}, t)`,
  `(1_{8q+9}, t)` for every `q`.
* `sevenst`, `sevenst_2_7`, `sevenst_3_13`: the types `(1_7, s, t)` and two examples.
* `thm7b`: the types `(1_m, 2, 3)` for `m % 8 ∈ {0, 1, 2, 3, 7}`. The full statement, with the
  other cases `m ≤ 11`, is `ODs.thm7b_full` in `ODs/StatementAll.lean`.
* `no_od_oct_7`, `no_od_oct_3`, `no_od_ladder_8q8`: the types that are used as counterexamples to
  the Asymptotic Sufficiency Conjecture of Eades.
* `eightst`, `eightst_0`, `no_od_eight_3_5`: the types `(1_{8q+8}, s, t)`, the case `q = 0`, and one
  example.
-/

open Matrix

namespace OD3.Statement

/-- The entries of `M` lie in {0, 1, -1}. -/
def Entries01 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ j k, M j k = 0 ∨ M j k = 1 ∨ M j k = -1

/-- The supports of `M` and `N` are disjoint: no position holds a nonzero entry of both. -/
def SuppDisjoint {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ j k, M j k = 0 ∨ N j k = 0

/-- `M 0, …, M (u-1)` are the coefficient matrices of an orthogonal design
`OD(n; s 0, …, s (u-1))`: entries in {0,1,-1}, pairwise disjoint supports,
`M i (M i)ᵀ = s i I` and `M i (M i')ᵀ + M i' (M i)ᵀ = 0` for `i ≠ i'`
(the equations of the coefficient matrices). -/
structure IsOD (n u : ℕ) (s : Fin u → ℕ) (M : Fin u → Matrix (Fin n) (Fin n) ℤ) : Prop where
  entries : ∀ i, Entries01 (M i)
  disjoint : ∀ i i', i ≠ i' → SuppDisjoint (M i) (M i')
  orth : ∀ i, M i * (M i)ᵀ = ((s i : ℕ) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)
  anti : ∀ i i', i ≠ i' → M i * (M i')ᵀ + M i' * (M i)ᵀ = 0

/-- If an `OD(n;1,1,1,1,1,1,2,t)` exists, `t > 0`, and (a) some prime `p ≡ 7 (mod 8)` divides `t` to
an odd exact power, or (b) primes `p ≡ 3` and `p' ≡ 5 (mod 8)` both divide `t` to odd exact powers,
then `32` divides `n`. -/
theorem thm5 (n t : ℕ) (M : Fin 8 → Matrix (Fin n) (Fin n) ℤ)
    (h : IsOD n 8 ![1, 1, 1, 1, 1, 1, 2, t] M) (ht : 0 < t)
    (hp : (∃ p, p.Prime ∧ p % 8 = 7 ∧ Odd (padicValNat p t)) ∨
      (∃ p p', p.Prime ∧ p'.Prime ∧ p % 8 = 3 ∧ p' % 8 = 5 ∧
        Odd (padicValNat p t) ∧ Odd (padicValNat p' t))) :
    32 ∣ n := by
  have hcond := hp
  obtain ⟨N, hN, hint⟩ := normal_form_gen (u := 7) _ M h.entries h.disjoint h.orth h.anti rfl
  have hZ : ∀ i, 1 ≤ i → i ≤ 6 → ∀ a b, N i a b ∈ Zh := fun i _ _ a b => by
    obtain ⟨z, hz⟩ := hint i a b; rw [hz]; exact intCast_mem_Zh z
  have hpos : ∀ i, 1 ≤ i → i ≤ 7 →
      0 < (fun i => if h : i < 7 + 1 then (![1, 1, 1, 1, 1, 1, 2, t] : Fin 8 → ℕ) ⟨i, h⟩ else 0) i := by
    intro i h1 h2; interval_cases i <;> simp [ht]
  have hs1 : ∀ i, 1 ≤ i → i ≤ 5 →
      (fun i => if h : i < 7 + 1 then (![1, 1, 1, 1, 1, 1, 2, t] : Fin 8 → ℕ) ⟨i, h⟩ else 0) i = 1 := by
    intro i h1 h2; interval_cases i <;> rfl
  -- some odd prime p divides t to an odd power, so 2t is not a square
  obtain ⟨p, hp, hp2, hpodd⟩ : ∃ p, p.Prime ∧ p ≠ 2 ∧ Odd (padicValNat p t) := by
    rcases hp with ⟨p, hp, h7, ho⟩ | ⟨p, p', hp, -, h3, -, ho, -⟩
    · exact ⟨p, hp, by omega, ho⟩
    · exact ⟨p, hp, by omega, ho⟩
  haveI := Fact.mk hp
  have hns : ¬ IsSquare (2 * t) := not_isSquare_two_mul t p hp2 ht hpodd
  have h16 := b_seven_a (le_refl 7) N _ hN hpos hZ hs1 (Or.inr rfl) hns
  by_contra h32
  have hn : n % 32 = 16 := by omega
  obtain ⟨ε, hε, hform, -⟩ := b_seven_b (le_refl 7) N _ hN hpos hZ hs1 (Or.inr rfl) hn
  obtain ⟨x, y, hxy⟩ := hform 7 le_rfl le_rfl
  have hxy' : (t : ℤ) = x ^ 2 + 2 ^ ε * y ^ 2 := hxy
  -- a prime q with -2^ε not a square modulo q divides t to an odd power
  have key : ∃ q, q.Prime ∧ ¬ IsSquare ((-(2 ^ ε : ℤ) : ℤ) : ZMod q) ∧ Odd (padicValNat q t) := by
    have h2e : ε = 0 ∨ ε = 1 := by omega
    have c0 : ∀ q : ℕ, (((-(2 : ℤ) ^ 0 : ℤ)) : ZMod q) = -1 := fun q => by push_cast; ring
    have c1 : ∀ q : ℕ, (((-(2 : ℤ) ^ 1 : ℤ)) : ZMod q) = -2 := fun q => by push_cast; ring
    rcases hcond with ⟨p, hp, h7, ho⟩ | ⟨p, p', hp, hp', h3, h5, ho, ho'⟩
    · haveI := Fact.mk hp
      refine ⟨p, hp, ?_, ho⟩
      rcases h2e with rfl | rfl
      · rw [c0, ZMod.exists_sq_eq_neg_one_iff]; omega
      · rw [c1, ZMod.exists_sq_eq_neg_two_iff (by omega)]; omega
    · rcases h2e with rfl | rfl
      · haveI := Fact.mk hp
        refine ⟨p, hp, ?_, ho⟩
        rw [c0, ZMod.exists_sq_eq_neg_one_iff]; omega
      · haveI := Fact.mk hp'
        refine ⟨p', hp', ?_, ho'⟩
        rw [c1, ZMod.exists_sq_eq_neg_two_iff (by omega)]; omega
  obtain ⟨q, hq, hqns, hqodd⟩ := key
  haveI := Fact.mk hq
  have := padic_even_of_form (2 ^ ε) q hqns t ht x y hxy'
  exact (Nat.not_even_iff_odd.2 hqodd) this

/-- If an `OD(n;1_7,t)` exists with `n ≡ 16 (mod 32)` and `t > 0`, then `t = x² + y²` or
`t = x² + 2y²` for some integers `x, y`. -/
theorem thm6_a (n t : ℕ) (M : Fin 8 → Matrix (Fin n) (Fin n) ℤ)
    (h : IsOD n 8 ![1, 1, 1, 1, 1, 1, 1, t] M) (ht : 0 < t) (hn : n % 32 = 16) :
    ∃ x y : ℤ, (t : ℤ) = x ^ 2 + y ^ 2 ∨ (t : ℤ) = x ^ 2 + 2 * y ^ 2 := by
  obtain ⟨N, hN, hint⟩ := normal_form_gen (u := 7) _ M h.entries h.disjoint h.orth h.anti rfl
  refine b_oct_a_mat 0 t ht N (hN.congr_weights fun i h1 h2 => ?_)
    (fun i _ _ a b => by obtain ⟨z, hz⟩ := hint i a b; rw [hz]; exact intCast_mem_Zh z)
    (by norm_num; omega) (by rw [Nat.odd_iff]; norm_num; omega)
  interval_cases i <;> rfl

/-- If an `OD(n;1_8,t)` exists with `n ≡ 16 (mod 32)` and `t > 0`, then `t` is a square or twice a
square. -/
theorem thm6_b (n t : ℕ) (M : Fin 9 → Matrix (Fin n) (Fin n) ℤ)
    (h : IsOD n 9 ![1, 1, 1, 1, 1, 1, 1, 1, t] M) (ht : 0 < t) (hn : n % 32 = 16) :
    ∃ x : ℤ, (t : ℤ) = x ^ 2 ∨ (t : ℤ) = 2 * x ^ 2 := by
  obtain ⟨N, hN, hint⟩ := normal_form_gen (u := 8) _ M h.entries h.disjoint h.orth h.anti rfl
  refine b_oct_b_mat 0 t ht N (hN.congr_weights fun i h1 h2 => ?_)
    (fun i _ _ a b => by obtain ⟨z, hz⟩ := hint i a b; rw [hz]; exact intCast_mem_Zh z)
    (by norm_num; omega) (by rw [Nat.odd_iff]; norm_num; omega)
  interval_cases i <;> rfl

/-- If an `OD(n;1_9,t)` exists with `n ≡ 32 (mod 64)` and `t > 0`, then `t` is a square or twice a
square. -/
theorem thm6_c (n t : ℕ) (M : Fin 10 → Matrix (Fin n) (Fin n) ℤ)
    (h : IsOD n 10 ![1, 1, 1, 1, 1, 1, 1, 1, 1, t] M) (ht : 0 < t) (hn : n % 64 = 32) :
    ∃ x : ℤ, (t : ℤ) = x ^ 2 ∨ (t : ℤ) = 2 * x ^ 2 := by
  obtain ⟨N, hN, hint⟩ := normal_form_gen (u := 9) _ M h.entries h.disjoint h.orth h.anti rfl
  refine b_oct_d_mat 0 t ht N (hN.congr_weights fun i h1 h2 => ?_)
    (fun i _ _ a b => by obtain ⟨z, hz⟩ := hint i a b; rw [hz]; exact intCast_mem_Zh z)
    (by norm_num; omega) (by rw [Nat.odd_iff]; norm_num; omega)
  interval_cases i <;> rfl

/-- If an `OD(n;1_8,t)` exists with `n ≡ 32 (mod 64)` and `t > 0`, then `t = x² + y²` or
`t = x² + 2y²` for some integers `x, y`. -/
theorem thm6_d (n t : ℕ) (M : Fin 9 → Matrix (Fin n) (Fin n) ℤ)
    (h : IsOD n 9 ![1, 1, 1, 1, 1, 1, 1, 1, t] M) (ht : 0 < t) (hn : n % 64 = 32) :
    ∃ x y : ℤ, (t : ℤ) = x ^ 2 + y ^ 2 ∨ (t : ℤ) = x ^ 2 + 2 * y ^ 2 := by
  obtain ⟨N, hN, hint⟩ := normal_form_gen (u := 8) _ M h.entries h.disjoint h.orth h.anti rfl
  refine b_oct_c_mat 0 t ht N (hN.congr_weights fun i h1 h2 => ?_)
    (fun i _ _ a b => by obtain ⟨z, hz⟩ := hint i a b; rw [hz]; exact intCast_mem_Zh z)
    (by norm_num; omega) (by rw [Nat.odd_iff]; norm_num; omega)
  interval_cases i <;> rfl

/-- If an `OD(n;1_{8q+7},t)` exists, `t > 0`, `16^(q+1)` divides `n` and `n / 16^(q+1)` is odd, then
`t = x² + y²` or `t = x² + 2y²` for some integers `x, y`. -/
theorem b_oct_a (q n t : ℕ) (M : Fin (8 * q + 8) → Matrix (Fin n) (Fin n) ℤ)
    (h : IsOD n (8 * q + 8) (fun i => if (i : ℕ) < 8 * q + 7 then 1 else t) M) (ht : 0 < t)
    (hn : 16 ^ (q + 1) ∣ n) (hodd : Odd (n / 16 ^ (q + 1))) :
    ∃ x y : ℤ, (t : ℤ) = x ^ 2 + y ^ 2 ∨ (t : ℤ) = x ^ 2 + 2 * y ^ 2 := by
  obtain ⟨N, hN, hint⟩ := normal_form_gen (u := 8 * q + 7) _ M h.entries h.disjoint h.orth h.anti
    (by simp)
  refine b_oct_a_mat q t ht N (hN.congr_weights fun i h1 h2 => ?_)
    (fun i _ _ a b => by obtain ⟨z, hz⟩ := hint i a b; rw [hz]; exact intCast_mem_Zh z) hn hodd
  simp only [octW]
  rw [dif_pos (by omega)]
  split_ifs <;> first | rfl | omega

/-- If an `OD(n;1_{8q+8},t)` exists, `t > 0`, `16^(q+1)` divides `n` and `n / 16^(q+1)` is odd, then
`t` is a square or twice a square. -/
theorem b_oct_b (q n t : ℕ) (M : Fin (8 * q + 9) → Matrix (Fin n) (Fin n) ℤ)
    (h : IsOD n (8 * q + 9) (fun i => if (i : ℕ) < 8 * q + 8 then 1 else t) M) (ht : 0 < t)
    (hn : 16 ^ (q + 1) ∣ n) (hodd : Odd (n / 16 ^ (q + 1))) :
    ∃ x : ℤ, (t : ℤ) = x ^ 2 ∨ (t : ℤ) = 2 * x ^ 2 := by
  obtain ⟨N, hN, hint⟩ := normal_form_gen (u := 8 * q + 8) _ M h.entries h.disjoint h.orth h.anti
    (by simp)
  refine b_oct_b_mat q t ht N (hN.congr_weights fun i h1 h2 => ?_)
    (fun i _ _ a b => by obtain ⟨z, hz⟩ := hint i a b; rw [hz]; exact intCast_mem_Zh z) hn hodd
  simp only [octW]
  rw [dif_pos (by omega)]
  split_ifs <;> first | rfl | omega

/-- If an `OD(n;1_{8q+8},t)` exists, `t > 0`, `2 * 16^(q+1)` divides `n` and `n / (2 * 16^(q+1))` is
odd, then `t = x² + y²` or `t = x² + 2y²` for some integers `x, y`. -/
theorem b_oct_c (q n t : ℕ) (M : Fin (8 * q + 9) → Matrix (Fin n) (Fin n) ℤ)
    (h : IsOD n (8 * q + 9) (fun i => if (i : ℕ) < 8 * q + 8 then 1 else t) M) (ht : 0 < t)
    (hn : 2 * 16 ^ (q + 1) ∣ n) (hodd : Odd (n / (2 * 16 ^ (q + 1)))) :
    ∃ x y : ℤ, (t : ℤ) = x ^ 2 + y ^ 2 ∨ (t : ℤ) = x ^ 2 + 2 * y ^ 2 := by
  obtain ⟨N, hN, hint⟩ := normal_form_gen (u := 8 * q + 8) _ M h.entries h.disjoint h.orth h.anti
    (by simp)
  refine b_oct_c_mat q t ht N (hN.congr_weights fun i h1 h2 => ?_)
    (fun i _ _ a b => by obtain ⟨z, hz⟩ := hint i a b; rw [hz]; exact intCast_mem_Zh z) hn hodd
  simp only [octW]
  rw [dif_pos (by omega)]
  split_ifs <;> first | rfl | omega

/-- If an `OD(n;1_{8q+9},t)` exists, `t > 0`, `2 * 16^(q+1)` divides `n` and `n / (2 * 16^(q+1))` is
odd, then `t` is a square or twice a square. -/
theorem b_oct_d (q n t : ℕ) (M : Fin (8 * q + 10) → Matrix (Fin n) (Fin n) ℤ)
    (h : IsOD n (8 * q + 10) (fun i => if (i : ℕ) < 8 * q + 9 then 1 else t) M) (ht : 0 < t)
    (hn : 2 * 16 ^ (q + 1) ∣ n) (hodd : Odd (n / (2 * 16 ^ (q + 1)))) :
    ∃ x : ℤ, (t : ℤ) = x ^ 2 ∨ (t : ℤ) = 2 * x ^ 2 := by
  obtain ⟨N, hN, hint⟩ := normal_form_gen (u := 8 * q + 9) _ M h.entries h.disjoint h.orth h.anti
    (by simp)
  refine b_oct_d_mat q t ht N (hN.congr_weights fun i h1 h2 => ?_)
    (fun i _ _ a b => by obtain ⟨z, hz⟩ := hint i a b; rw [hz]; exact intCast_mem_Zh z) hn hodd
  simp only [octW]
  rw [dif_pos (by omega)]
  split_ifs <;> first | rfl | omega

/-- If an `OD(n;1_7,s,t)` exists with `n ≡ 16 (mod 32)` and `s, t > 0`, then there is `ε ∈ {0,1}`
such that `s t = 2^ε z²` and `s`, `t` are both of the form `x² + 2^ε y²`. -/
theorem sevenst (n s t : ℕ) (M : Fin 9 → Matrix (Fin n) (Fin n) ℤ)
    (h : IsOD n 9 ![1, 1, 1, 1, 1, 1, 1, s, t] M) (hs : 0 < s) (ht : 0 < t)
    (hn : n % 32 = 16) :
    ∃ ε : ℕ, ε ≤ 1 ∧ (∃ z : ℤ, ((s * t : ℕ) : ℤ) = 2 ^ ε * z ^ 2) ∧
      (∃ x y : ℤ, (s : ℤ) = x ^ 2 + 2 ^ ε * y ^ 2) ∧
      (∃ x y : ℤ, (t : ℤ) = x ^ 2 + 2 ^ ε * y ^ 2) := by
  obtain ⟨N, hN, hint⟩ := normal_form_gen (u := 8) _ M h.entries h.disjoint h.orth h.anti rfl
  have hZ : ∀ i, 1 ≤ i → i ≤ 6 → ∀ a b, N i a b ∈ Zh := fun i _ _ a b => by
    obtain ⟨z, hz⟩ := hint i a b; rw [hz]; exact intCast_mem_Zh z
  have hpos : ∀ i, 1 ≤ i → i ≤ 8 →
      0 < (fun i => if h : i < 8 + 1 then (![1, 1, 1, 1, 1, 1, 1, s, t] : Fin 9 → ℕ) ⟨i, h⟩ else 0) i := by
    intro i h1 h2; interval_cases i <;> simp [hs, ht]
  have hs1 : ∀ i, 1 ≤ i → i ≤ 5 →
      (fun i => if h : i < 8 + 1 then (![1, 1, 1, 1, 1, 1, 1, s, t] : Fin 9 → ℕ) ⟨i, h⟩ else 0) i = 1 := by
    intro i h1 h2; interval_cases i <;> rfl
  obtain ⟨ε, hε, hform, hpair⟩ := b_seven_b (by norm_num : 7 ≤ 8) N _ hN hpos hZ hs1 (Or.inl rfl) hn
  exact ⟨ε, hε, hpair 7 8 le_rfl (by norm_num) le_rfl, hform 7 le_rfl (by norm_num),
    hform 8 (by norm_num) le_rfl⟩

/-- There is no `OD(n;1_7,2,7)` with `n ≡ 16 (mod 32)`. -/
theorem sevenst_2_7 (n : ℕ) (hn : n % 32 = 16) :
    ¬ ∃ M : Fin 9 → Matrix (Fin n) (Fin n) ℤ, IsOD n 9 ![1, 1, 1, 1, 1, 1, 1, 2, 7] M := by
  rintro ⟨M, h⟩
  obtain ⟨ε, hε, ⟨z, hz⟩, -, ⟨x, y, hxy⟩⟩ := sevenst n 2 7 M h (by norm_num) (by norm_num) hn
  have h2 : ε = 0 ∨ ε = 1 := by omega
  rcases h2 with rfl | rfl
  · -- 14 = z²: impossible, so already 7 = x² + y² is the contradiction
    exact not_sum_two_sq_7 ⟨x, y, by simpa using hxy⟩
  · exact not_sq_7 ⟨z, by norm_num at hz; linarith⟩

/-- There is no `OD(n;1_7,3,13)` with `n ≡ 16 (mod 32)`. -/
theorem sevenst_3_13 (n : ℕ) (hn : n % 32 = 16) :
    ¬ ∃ M : Fin 9 → Matrix (Fin n) (Fin n) ℤ, IsOD n 9 ![1, 1, 1, 1, 1, 1, 1, 3, 13] M := by
  rintro ⟨M, h⟩
  obtain ⟨ε, hε, ⟨z, hz⟩, ⟨x, y, hxy⟩, -⟩ := sevenst n 3 13 M h (by norm_num) (by norm_num) hn
  have h2 : ε = 0 ∨ ε = 1 := by omega
  rcases h2 with rfl | rfl
  · exact not_sum_two_sq_3 ⟨x, y, by simpa using hxy⟩
  · norm_num at hz
    omega

/-- If `m ≥ 2` and `m % 8 ∈ {0, 1, 2, 3, 7}`, then the order of every `OD(n;1_m,2,3)` is divisible
by `ℓ(m) = 2^(⌊m/2⌋ + 2)`. -/
theorem thm7b (m n : ℕ) (hm : 2 ≤ m)
    (hm8 : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 7)
    (M : Fin (m + 2) → Matrix (Fin n) (Fin n) ℤ)
    (h : IsOD n (m + 2) (fun i => if (i : ℕ) < m then 1 else if (i : ℕ) = m then 2 else 3) M) :
    2 ^ (m / 2 + 2) ∣ n := by
  obtain ⟨N, hN0, hint⟩ := normal_form_gen (u := m + 1) _ M h.entries h.disjoint h.orth h.anti
    (by have hm0 : 0 < m := by omega
        simp [hm0])
  have hN := hN0.congr_weights (s' := fun i => if i < m then 1 else if i = m then 2 else 3)
    (fun i h1 h2 => by dsimp only; rw [dif_pos (by omega)])
  have hZ : ∀ i, 1 ≤ i → i ≤ m + 1 → ∀ a b, N i a b ∈ Zh := fun i _ _ a b => by
    obtain ⟨z, hz⟩ := hint i a b; rw [hz]; exact intCast_mem_Zh z
  -- the m-list N 1, ..., N (m-1), N m, N (m+1), and the (m-1)-list without N (m-1)
  have hlist : ∀ m' : ℕ, m' ≤ m → 2 ≤ m' → RatMList N (N m) (N (m + 1)) m' := by
    intro m' hm' hm2'
    refine ⟨⟨fun i h1 h2 => ⟨hN.skew i h1 (by omega), ?_⟩,
      fun i j h1 h2 h3 h4 h5 => hN.anti i j h1 (by omega) h3 (by omega) h5⟩,
      hN.skew m (by omega) (by omega), hN.skew (m + 1) (by omega) le_rfl, ?_, ?_,
      fun i h1 h2 => hN.anti i m h1 (by omega) (by omega) (by omega) (by omega),
      fun i h1 h2 => hN.anti i (m + 1) h1 (by omega) (by omega) le_rfl (by omega),
      hN.anti m (m + 1) (by omega) (by omega) (by omega) le_rfl (by omega)⟩
    · rw [hN.sq i h1 (by omega), if_pos (by omega)]; simp
    · rw [hN.sq m (by omega) (by omega), if_neg (by omega), if_pos rfl]; norm_num
    · rw [hN.sq (m + 1) (by omega) le_rfl, if_neg (by omega), if_neg (by omega)]; norm_num
  rcases hm8 with h0 | h1 | h2 | h3 | h7
  · exact laddernec_c hm N (N m) (N (m + 1)) (hlist m le_rfl hm) h0
      (fun i h1 h2 a b => hZ i h1 (by omega) a b)
  · have h := laddernec_c (m := m - 1) (by omega) N (N m) (N (m + 1))
      (hlist (m - 1) (by omega) (by omega)) (by omega)
      (fun i h1 h2 a b => hZ i h1 (by omega) a b)
    rwa [show (m - 1) / 2 = m / 2 by omega] at h
  · exact laddernec_a hm N (N m) (N (m + 1)) (hlist m le_rfl hm) h2
  · have h := laddernec_a (m := m - 1) (by omega) N (N m) (N (m + 1))
      (hlist (m - 1) (by omega) (by omega)) (by omega)
    rwa [show (m - 1) / 2 = m / 2 by omega] at h
  · exact laddernec_b hm N (N m) (N (m + 1)) (hlist m le_rfl hm) h7

/-- For every `q` there is no `OD(n;1_{8q+7},7)` when `16^(q+1)` divides `n` and `n / 16^(q+1)` is
odd (`b_oct_a` with `t = 7`). A rational family of this type and of order `16^(q+1)` exists:
`rat_family_oct_7` in `OD3/StatementRat.lean`. -/
theorem no_od_oct_7 (q n : ℕ) (hn : 16 ^ (q + 1) ∣ n) (hodd : Odd (n / 16 ^ (q + 1))) :
    ¬ ∃ M : Fin (8 * q + 8) → Matrix (Fin n) (Fin n) ℤ,
      IsOD n (8 * q + 8) (fun i => if (i : ℕ) < 8 * q + 7 then 1 else 7) M := by
  rintro ⟨M, h⟩
  obtain ⟨x, y, h1 | h2⟩ := b_oct_a q n 7 M h (by norm_num) hn hodd
  · exact not_sum_two_sq_7 ⟨x, y, by exact_mod_cast h1⟩
  · exact not_sum_sq_two_sq_7 ⟨x, y, by exact_mod_cast h2⟩

/-- For every `q` there is no `OD(n;1_{8q+9},3)` when `2 * 16^(q+1)` divides `n` and
`n / (2 * 16^(q+1))` is odd (`b_oct_d` with `t = 3`). A rational family of this type and of order
`2 * 16^(q+1)` exists: `rat_family_oct_3` in `OD3/StatementRat.lean`. -/
theorem no_od_oct_3 (q n : ℕ) (hn : 2 * 16 ^ (q + 1) ∣ n)
    (hodd : Odd (n / (2 * 16 ^ (q + 1)))) :
    ¬ ∃ M : Fin (8 * q + 10) → Matrix (Fin n) (Fin n) ℤ,
      IsOD n (8 * q + 10) (fun i => if (i : ℕ) < 8 * q + 9 then 1 else 3) M := by
  rintro ⟨M, h⟩
  obtain ⟨x, hx⟩ := b_oct_d q n 3 M h (by norm_num) hn hodd
  exact not_sq_or_two_sq_3 ⟨x, by exact_mod_cast hx⟩

/-- For `a = 4q+5` there is no `OD(n;1_{8q+8},2,3)` when `2^a` divides `n` and `n / 2^a` is odd
(`thm7b` for `m = 8q+8`: `2^(a+1)` divides `n`). A rational family of this type and of order `2^a`
exists: `rat_family_ladder_8q8` in `OD3/StatementRat.lean`. -/
theorem no_od_ladder_8q8 (q n : ℕ) (hn : 2 ^ (4 * q + 5) ∣ n) (hodd : Odd (n / 2 ^ (4 * q + 5))) :
    ¬ ∃ M : Fin (8 * q + 10) → Matrix (Fin n) (Fin n) ℤ,
      IsOD n (8 * q + 10)
        (fun i => if (i : ℕ) < 8 * q + 8 then 1 else if (i : ℕ) = 8 * q + 8 then 2 else 3) M := by
  rintro ⟨M, h⟩
  have hdvd := thm7b (8 * q + 8) n (by omega) (Or.inl (by omega)) M h
  obtain ⟨k, rfl⟩ := hn
  rw [Nat.mul_div_cancel_left _ (by positivity)] at hodd
  rw [show (8 * q + 8) / 2 + 2 = (4 * q + 5) + 1 by omega, pow_succ] at hdvd
  have h2 : 2 ∣ k := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ (4 * q + 5))).1 hdvd
  obtain ⟨r, hr⟩ := hodd
  omega

/-- Leaving out or renumbering coefficient matrices of an orthogonal design: for an injective
`f`, the matrices `M (f i)` are the coefficient matrices of a design of type `s ∘ f`. -/
lemma IsOD.restrict {n u u' : ℕ} {s : Fin u → ℕ} {M : Fin u → Matrix (Fin n) (Fin n) ℤ}
    (h : IsOD n u s M) (f : Fin u' → Fin u) (hf : Function.Injective f) (s' : Fin u' → ℕ)
    (hs' : ∀ i, s' i = s (f i)) : IsOD n u' s' (fun i => M (f i)) where
  entries i := h.entries (f i)
  disjoint i i' hii := h.disjoint _ _ (hf.ne hii)
  orth i := by rw [hs' i]; exact h.orth (f i)
  anti i i' hii := h.anti _ _ (hf.ne hii)

/-- If an `OD(n;1_{8q+8},s,t)` exists, `s, t > 0`, `2 * 16^(q+1)` divides `n` and
`n / (2 * 16^(q+1))` is odd, then `s t` is a square or twice a square, and each of `s`, `t` is of
the form `x² + y²` or `x² + 2y²`. -/
theorem eightst (q n s t : ℕ) (M : Fin (8 * q + 10) → Matrix (Fin n) (Fin n) ℤ)
    (h : IsOD n (8 * q + 10)
      (fun i => if (i : ℕ) < 8 * q + 8 then 1 else if (i : ℕ) = 8 * q + 8 then s else t) M)
    (hs : 0 < s) (ht : 0 < t) (hn : 2 * 16 ^ (q + 1) ∣ n)
    (hodd : Odd (n / (2 * 16 ^ (q + 1)))) :
    (∃ z : ℤ, ((s * t : ℕ) : ℤ) = z ^ 2 ∨ ((s * t : ℕ) : ℤ) = 2 * z ^ 2) ∧
    (∃ x y : ℤ, (s : ℤ) = x ^ 2 + y ^ 2 ∨ (s : ℤ) = x ^ 2 + 2 * y ^ 2) ∧
    (∃ x y : ℤ, (t : ℤ) = x ^ 2 + y ^ 2 ∨ (t : ℤ) = x ^ 2 + 2 * y ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (i): the normalization lemma, then the key lattice lemma, part (b) for E = e⁺ and Y = S T
    obtain ⟨N, hN0, hint⟩ := normal_form_gen (u := 8 * q + 9) _ M h.entries h.disjoint h.orth
      h.anti (by simp)
    have hN := hN0.congr_weights
      (s' := fun i => if i < 8 * q + 8 then 1 else if i = 8 * q + 8 then s else t)
      (fun i h1 h2 => by dsimp only; rw [dif_pos (by omega)])
    exact eightst_mat q s t hs ht N hN
      (fun i _ _ a b => by obtain ⟨z, hz⟩ := hint i a b; rw [hz]; exact intCast_mem_Zh z) hn hodd
  · -- (ii) for s: leave out the matrix of weight t, then the proposition on the types
    -- `(1_{8q+7}, t)` to `(1_{8q+9}, t)`, part (c)
    have h' := h.restrict (fun i : Fin (8 * q + 9) => i.castSucc) (Fin.castSucc_injective _)
      (fun i => if (i : ℕ) < 8 * q + 8 then 1 else s) (fun i => by
        have := i.isLt
        simp only [Fin.val_castSucc]
        split_ifs <;> omega)
    exact b_oct_c q n s _ h' hs hn hodd
  · -- (ii) for t: leave out the matrix of weight s, then the proposition on the types
    -- `(1_{8q+7}, t)` to `(1_{8q+9}, t)`, part (c)
    let f : Fin (8 * q + 9) → Fin (8 * q + 10) :=
      fun i => ⟨if (i : ℕ) < 8 * q + 8 then i else 8 * q + 9, by split_ifs <;> omega⟩
    have hf : Function.Injective f := by
      intro i j hij
      have hv := congrArg Fin.val hij
      have := i.isLt
      have := j.isLt
      simp only [f] at hv
      apply Fin.ext
      split_ifs at hv <;> omega
    have h' := h.restrict f hf (fun i => if (i : ℕ) < 8 * q + 8 then 1 else t) (fun i => by
      have := i.isLt
      simp only [f]
      split_ifs <;> omega)
    exact b_oct_c q n t _ h' ht hn hodd

/-- If an `OD(n;1_8,s,t)` exists with `n ≡ 32 (mod 64)` and `s, t > 0`, then `s t` is a square or
twice a square, and each of `s`, `t` is of the form `x² + y²` or `x² + 2y²`. -/
theorem eightst_0 (n s t : ℕ) (M : Fin 10 → Matrix (Fin n) (Fin n) ℤ)
    (h : IsOD n 10 ![1, 1, 1, 1, 1, 1, 1, 1, s, t] M) (hs : 0 < s) (ht : 0 < t)
    (hn : n % 64 = 32) :
    (∃ z : ℤ, ((s * t : ℕ) : ℤ) = z ^ 2 ∨ ((s * t : ℕ) : ℤ) = 2 * z ^ 2) ∧
    (∃ x y : ℤ, (s : ℤ) = x ^ 2 + y ^ 2 ∨ (s : ℤ) = x ^ 2 + 2 * y ^ 2) ∧
    (∃ x y : ℤ, (t : ℤ) = x ^ 2 + y ^ 2 ∨ (t : ℤ) = x ^ 2 + 2 * y ^ 2) := by
  have h' : IsOD n (8 * 0 + 10)
      (fun i => if (i : ℕ) < 8 * 0 + 8 then 1 else if (i : ℕ) = 8 * 0 + 8 then s else t)
      (fun i => M (id i)) :=
    h.restrict id Function.injective_id _ (fun i => by fin_cases i <;> rfl)
  exact eightst 0 n s t _ h' hs ht (by norm_num; omega) (by rw [Nat.odd_iff]; norm_num; omega)

/-- There is no `OD(n;1_8,3,5)` with `n ≡ 32 (mod 64)`: `15` is neither a square nor twice a
square. -/
theorem no_od_eight_3_5 (n : ℕ) (hn : n % 64 = 32) :
    ¬ ∃ M : Fin 10 → Matrix (Fin n) (Fin n) ℤ, IsOD n 10 ![1, 1, 1, 1, 1, 1, 1, 1, 3, 5] M := by
  rintro ⟨M, h⟩
  obtain ⟨⟨z, hz⟩, -, -⟩ := eightst_0 n 3 5 M h (by norm_num) (by norm_num) hn
  have h15 : ((3 * 5 : ℕ) : ℤ) = 15 := by norm_num
  rw [h15] at hz
  exact not_sq_or_two_sq_15 ⟨z, hz⟩

end OD3.Statement
