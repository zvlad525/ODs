import Mathlib

/-!
# The arithmetic of the pair case

From `P Pᵀ = diag(s)` with `s 0 * s 1` a square: `s = (g r x², g r y², g r' z², g r' w²)` with
`r`, `r'` sums of two squares. The last step is a direct descent: a prime `q ≡ 3 (mod 4)` cannot
divide `t` exactly once and not divide `t'` if there is a rational `4 × 4` matrix `U` with
`U Uᵀ = diag(t, t, t', t')`.
-/

open Matrix Finset

namespace OD4.Pairs

lemma two_sq_dvd {q : ℕ} [Fact q.Prime] (h3 : q % 4 = 3) (a b : ℤ) (h : (q : ℤ) ∣ a ^ 2 + b ^ 2) :
    (q : ℤ) ∣ a ∧ (q : ℤ) ∣ b := by
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  push_cast at h
  have hb : (b : ZMod q) = 0 := by
    by_contra hb
    have : IsSquare (-1 : ZMod q) := by
      refine ⟨(a : ZMod q) / b, ?_⟩
      field_simp
      linear_combination -h
    exact (ZMod.exists_sq_eq_neg_one_iff.1 this) h3
  refine ⟨?_, hb⟩
  rw [hb, zero_pow two_ne_zero, add_zero] at h
  exact pow_eq_zero_iff two_ne_zero |>.1 h

/-- The descent. -/
lemma no_integral {q : ℕ} [hq : Fact q.Prime] (h3 : q % 4 = 3) (τ t' : ℕ) (hτ : ¬ q ∣ τ)
    (ht' : ¬ q ∣ t') :
    ∀ N : ℕ, 0 < N → ∀ W : Matrix (Fin 4) (Fin 4) ℤ,
      ∑ j, W 0 j ^ 2 = ((q * τ : ℕ) : ℤ) * (N : ℤ) ^ 2 →
      (∀ j, (t' : ℤ) * (W 0 j ^ 2 + W 1 j ^ 2) + ((q * τ : ℕ) : ℤ) * (W 2 j ^ 2 + W 3 j ^ 2)
        = ((q * τ : ℕ) : ℤ) * t' * (N : ℤ) ^ 2) → False := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro hN W hrow hcol
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq.out
  have hq0 : (q : ℤ) ≠ 0 := hqp.ne_zero
  have hτ' : ¬ (q : ℤ) ∣ τ := fun h => hτ (Int.natCast_dvd_natCast.1 h)
  have ht'' : ¬ (q : ℤ) ∣ t' := fun h => ht' (Int.natCast_dvd_natCast.1 h)
  push_cast at hrow hcol
  have d01 : ∀ j, (q : ℤ) ∣ W 0 j ∧ (q : ℤ) ∣ W 1 j := by
    intro j
    apply two_sq_dvd h3
    have : (q : ℤ) ∣ (t' : ℤ) * (W 0 j ^ 2 + W 1 j ^ 2) :=
      ⟨(τ : ℤ) * t' * (N : ℤ) ^ 2 - τ * (W 2 j ^ 2 + W 3 j ^ 2), by linear_combination hcol j⟩
    exact (hqp.dvd_or_dvd this).resolve_left ht''
  choose V0 h0 using fun j => (d01 j).1
  choose V1 h1 using fun j => (d01 j).2
  have hqN : q ∣ N := by
    have e : (q : ℤ) * (∑ j, V0 j ^ 2) = τ * (N : ℤ) ^ 2 := by
      apply mul_left_cancel₀ hq0
      have : ∑ j, W 0 j ^ 2 = (q : ℤ) ^ 2 * ∑ j, V0 j ^ 2 := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [h0]; ring
      linear_combination hrow - this
    have : (q : ℤ) ∣ (τ : ℤ) * (N : ℤ) ^ 2 := ⟨_, e.symm⟩
    have h := (hqp.dvd_or_dvd this).resolve_left hτ'
    exact Int.natCast_dvd_natCast.1 (hqp.dvd_of_dvd_pow h)
  obtain ⟨M, rfl⟩ := hqN
  have d23 : ∀ j, (q : ℤ) ∣ W 2 j ∧ (q : ℤ) ∣ W 3 j := by
    intro j
    apply two_sq_dvd h3
    have : (q : ℤ) ∣ (τ : ℤ) * (W 2 j ^ 2 + W 3 j ^ 2) := by
      refine ⟨(q : ℤ) * τ * t' * (M : ℤ) ^ 2 - t' * (V0 j ^ 2 + V1 j ^ 2), ?_⟩
      apply mul_left_cancel₀ hq0
      have h := hcol j
      rw [h0, h1] at h
      push_cast at h
      linear_combination h
    exact (hqp.dvd_or_dvd this).resolve_left hτ'
  choose V2 h2 using fun j => (d23 j).1
  choose V3 h3' using fun j => (d23 j).2
  have hM : 0 < M := Nat.pos_of_mul_pos_left hN
  have hlt : M < q * M := lt_mul_of_one_lt_left hM hq.out.one_lt
  refine ih M hlt hM (Matrix.of ![V0, V1, V2, V3]) ?_ ?_
  · change ∑ j, V0 j ^ 2 = _
    apply mul_left_cancel₀ (pow_ne_zero 2 hq0)
    have : ∑ j, W 0 j ^ 2 = (q : ℤ) ^ 2 * ∑ j, V0 j ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [h0]; ring
    rw [← this, hrow]; push_cast; ring
  · intro j
    change (t' : ℤ) * (V0 j ^ 2 + V1 j ^ 2) + ((q * τ : ℕ) : ℤ) * (V2 j ^ 2 + V3 j ^ 2) = _
    apply mul_left_cancel₀ (pow_ne_zero 2 hq0)
    have h := hcol j
    rw [h0, h1, h2, h3'] at h
    push_cast at h ⊢
    linear_combination h

/-- A rational `U` with `U Uᵀ = diag(t, t, t', t')` excludes a prime `q ≡ 3 (mod 4)` that divides
`t` exactly once and does not divide `t'`. -/
lemma no_prime (t t' q : ℕ) (hq : q.Prime) (h3 : q % 4 = 3) (ht : 0 < t) (ht'0 : 0 < t')
    (hsf : Squarefree t) (hqt : q ∣ t) (hqt' : ¬ q ∣ t') (U : Matrix (Fin 4) (Fin 4) ℚ)
    (hU : U * Uᵀ = Matrix.diagonal (fun i => ((![t, t, t', t'] i : ℕ) : ℚ))) : False := by
  haveI := Fact.mk hq
  obtain ⟨τ, hτt⟩ := hqt
  have hτ : ¬ q ∣ τ := by
    intro h
    have : q * q ∣ t := hτt ▸ Nat.mul_dvd_mul_left q h
    exact hq.not_isUnit (hsf q this)
  have htq : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  have htq' : (t' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 ht'0.ne'
  -- the columns
  set d : Fin 4 → ℚ := fun i => ((![t, t, t', t'] i : ℕ) : ℚ) with hd
  have hd0 : ∀ i, d i ≠ 0 := by
    intro i; fin_cases i <;> simp [hd, ht.ne', ht'0.ne']
  have hcolQ : Uᵀ * Matrix.diagonal (fun i => (d i)⁻¹) * U = 1 := by
    have h1 : U * (Uᵀ * Matrix.diagonal (fun i => (d i)⁻¹)) = 1 := by
      rw [← Matrix.mul_assoc, hU, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      exact mul_inv_cancel₀ (hd0 i)
    exact mul_eq_one_comm.1 h1
  -- clearing denominators
  set N : ℕ := ∏ p : Fin 4 × Fin 4, (U p.1 p.2).den with hNdef
  have hN : 0 < N := prod_pos fun p _ => Rat.den_pos _
  have hint : ∀ i j, ∃ w : ℤ, (w : ℚ) = N * U i j := by
    intro i j
    obtain ⟨m, hm⟩ : (U i j).den ∣ N :=
      dvd_prod_of_mem (fun p : Fin 4 × Fin 4 => (U p.1 p.2).den) (mem_univ (i, j))
    refine ⟨m * (U i j).num, ?_⟩
    rw [hm]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose W hW using hint
  refine no_integral h3 τ t' hτ hqt' N hN (Matrix.of W) ?_ ?_
  · have h := congrFun (congrFun hU 0) 0
    rw [Matrix.mul_apply, diagonal_apply_eq] at h
    simp only [transpose_apply] at h
    have h0 : d 0 = t := rfl
    rw [h0] at h
    rw [← hτt]
    have : ∑ j, (W 0 j : ℚ) ^ 2 = (t : ℚ) * (N : ℚ) ^ 2 := by
      rw [← h, sum_mul]
      exact sum_congr rfl fun j _ => by rw [hW]; ring
    exact_mod_cast this
  · intro j
    have h := congrFun (congrFun hcolQ j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    simp only [mul_diagonal, transpose_apply, Fin.sum_univ_four] at h
    have e0 : d 0 = t := rfl
    have e1 : d 1 = t := rfl
    have e2 : d 2 = t' := rfl
    have e3 : d 3 = t' := rfl
    rw [e0, e1, e2, e3] at h
    rw [← hτt]
    have : (t' : ℚ) * ((W 0 j : ℚ) ^ 2 + (W 1 j : ℚ) ^ 2)
        + (t : ℚ) * ((W 2 j : ℚ) ^ 2 + (W 3 j : ℚ) ^ 2) = (t : ℚ) * t' * (N : ℚ) ^ 2 := by
      rw [hW, hW, hW, hW]
      field_simp at h
      linear_combination (N : ℚ) ^ 2 * h
    exact_mod_cast this

lemma isSquare_of_sq_mul {m k : ℕ} (hm : m ≠ 0) (h : IsSquare (m * m * k)) : IsSquare k := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨c, rfl⟩ : m ∣ n := by
    refine (Nat.pow_dvd_pow_iff two_ne_zero).1 ⟨k, ?_⟩
    rw [sq, sq, ← hn]
  refine ⟨c, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hm))
  rw [hn]; ring

/-- Two positive numbers with a square product have the same squarefree part. -/
lemma same_part {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : IsSquare (a * b)) :
    ∃ t x y : ℕ, Squarefree t ∧ 0 < t ∧ 0 < x ∧ 0 < y ∧ a = t * x ^ 2 ∧ b = t * y ^ 2 := by
  obtain ⟨t, x, ht, hx, hax, hsf⟩ := Nat.sq_mul_squarefree_of_pos ha
  obtain ⟨u, y, hu, hy, hby, hsf'⟩ := Nat.sq_mul_squarefree_of_pos hb
  have h2 : IsSquare (t * u) := by
    refine isSquare_of_sq_mul (m := x * y) (Nat.mul_ne_zero hx.ne' hy.ne') ?_
    have e : x * y * (x * y) * (t * u) = a * b := by rw [← hax, ← hby]; ring
    rw [e]; exact h
  obtain ⟨n, hn⟩ := h2
  obtain ⟨k, hk⟩ : t ∣ n :=
    (hsf.dvd_pow_iff_dvd two_ne_zero).1 ⟨u, by rw [sq, ← hn]⟩
  have hu' : u = t * (k * k) := by
    apply Nat.eq_of_mul_eq_mul_left ht
    rw [hn, hk]; ring
  have hk1 : k = 1 := Nat.isUnit_iff.1 (hsf' k ⟨t, by rw [hu']; ring⟩)
  refine ⟨t, x, y, hsf, ht, hx, hy, by rw [← hax]; ring, ?_⟩
  rw [← hby, hu', hk1]; ring

/-- A squarefree number without prime divisors `≡ 3 (mod 4)` is a sum of two squares. -/
lemma two_sq_of_primes (r : ℕ) (h : ∀ q, q.Prime → q % 4 = 3 → ¬ q ∣ r) :
    ∃ a b : ℕ, r = a ^ 2 + b ^ 2 := by
  refine Nat.eq_sq_add_sq_iff.2 fun q hq h3 => ?_
  have hq' := Nat.prime_of_mem_primeFactors hq
  exact absurd (Nat.dvd_of_mem_primeFactors hq) (h q hq' h3)

/-- **The arithmetic of the pair case.** -/
theorem pair_form (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) (P : Matrix (Fin 4) (Fin 4) ℚ)
    (hP : P * Pᵀ = Matrix.diagonal (fun i => ((s i : ℕ) : ℚ))) (h01 : IsSquare (s 0 * s 1)) :
    ∃ g r r' x y z w : ℕ, (∃ a b : ℕ, r = a ^ 2 + b ^ 2) ∧ (∃ c d : ℕ, r' = c ^ 2 + d ^ 2) ∧
      s = ![g * r * x ^ 2, g * r * y ^ 2, g * r' * z ^ 2, g * r' * w ^ 2] := by
  have h23 : IsSquare (s 2 * s 3) := by
    have hprod : IsSquare (∏ i, s i) := by
      rw [← Rat.isSquare_natCast_iff]
      refine ⟨P.det, ?_⟩
      have h := congrArg Matrix.det hP
      rw [det_mul, det_transpose, det_diagonal] at h
      rw [Nat.cast_prod]; exact h.symm
    obtain ⟨m, hm⟩ := h01
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact (Nat.mul_pos (hs 0) (hs 1)).ne' hm
    refine isSquare_of_sq_mul (m := m) hm0 ?_
    have e : m * m * (s 2 * s 3) = ∏ i, s i := by
      rw [Fin.prod_univ_four, ← hm]; ring
    rw [e]; exact hprod
  obtain ⟨t, x, y, hsf, ht, hx, hy, e0, e1⟩ := same_part (hs 0) (hs 1) h01
  obtain ⟨t', z, w, hsf', ht', hz, hw, e2, e3⟩ := same_part (hs 2) (hs 3) h23
  -- rows divided by the square roots
  set c : Fin 4 → ℕ := ![x, y, z, w] with hc
  have hc0 : ∀ i, (c i : ℚ) ≠ 0 := by
    intro i; fin_cases i <;> simp [hc, hx.ne', hy.ne', hz.ne', hw.ne']
  set U : Matrix (Fin 4) (Fin 4) ℚ := Matrix.diagonal (fun i => ((c i : ℚ))⁻¹) * P with hUdef
  have hsc : ∀ i, s i = (![t, t, t', t'] : Fin 4 → ℕ) i * c i ^ 2 := by
    intro i; fin_cases i <;> assumption
  have hU : U * Uᵀ = Matrix.diagonal (fun i => (((![t, t, t', t'] : Fin 4 → ℕ) i : ℕ) : ℚ)) := by
    rw [hUdef, transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc P, hP,
      diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    rw [hsc i]
    push_cast
    field_simp [hc0 i]
  -- the two parts
  set g := Nat.gcd t t' with hg
  obtain ⟨r, hr⟩ : g ∣ t := Nat.gcd_dvd_left _ _
  obtain ⟨r', hr'⟩ : g ∣ t' := Nat.gcd_dvd_right _ _
  have coprime : ∀ (a b q : ℕ), Squarefree a → q.Prime → ∀ r, a = Nat.gcd a b * r → q ∣ r →
      ¬ q ∣ b := by
    intro a b q ha hq r hr hqr hqb
    have hqa : q ∣ a := by rw [hr]; exact hqr.mul_left _
    have hqg : q ∣ Nat.gcd a b := Nat.dvd_gcd hqa hqb
    have : q * q ∣ a := by
      have h := Nat.mul_dvd_mul hqg hqr
      rwa [← hr] at h
    exact hq.not_isUnit (ha q this)
  have rsum : ∃ a b : ℕ, r = a ^ 2 + b ^ 2 := by
    refine two_sq_of_primes r fun q hq h3 hqr => ?_
    have hqt : q ∣ t := by rw [hr]; exact hqr.mul_left _
    exact no_prime t t' q hq h3 ht ht' hsf hqt (coprime t t' q hsf hq r hr hqr) U hU
  have rsum' : ∃ a b : ℕ, r' = a ^ 2 + b ^ 2 := by
    refine two_sq_of_primes r' fun q hq h3 hqr => ?_
    have hqt : q ∣ t' := by rw [hr']; exact hqr.mul_left _
    have hnt : ¬ q ∣ t :=
      coprime t' t q hsf' hq r' (by rw [Nat.gcd_comm, ← hg]; exact hr') hqr
    let σ : Fin 4 ≃ Fin 4 := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
    refine no_prime t' t q hq h3 ht' ht hsf' hqt hnt (U.submatrix σ (Equiv.refl _)) ?_
    rw [transpose_submatrix, submatrix_mul_equiv, hU, submatrix_diagonal_equiv]
    congr 1
    funext i
    have : (![t, t, t', t'] : Fin 4 → ℕ) (σ i) = (![t', t', t, t] : Fin 4 → ℕ) i := by
      fin_cases i <;> rfl
    exact congrArg (fun n : ℕ => (n : ℚ)) this
  refine ⟨g, r, r', x, y, z, w, rsum, rsum', ?_⟩
  funext i
  fin_cases i <;> simp [← hr, ← hr', e0, e1, e2, e3]

end OD4.Pairs
