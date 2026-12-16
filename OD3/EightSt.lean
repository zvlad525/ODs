import OD3.Oct

/-!
# The proposition on `OD(n;1_{8q+8},s,t)`, part (i), matrix form

`N 1, …, N (8q+7)` have weight `1` and entries in `Zh`, `S = N (8q+8)` has weight `s` and
`T = N (8q+9)` has weight `t`. With `E = e⁺` of the idempotent lemma, part (c), for `Q_i = N_i`
and the invertible matrix `S`, and `Y = S T` (skew, `Y² = -st`, commuting with every `N_i`),
the key lattice lemma, part (b), for `d = st` gives: `st` is a square or twice a square. This is
the argument of `laddernec_c` with `(B, C)` replaced by `(S, T)`.
-/

open Matrix

namespace OD3

variable {n : ℕ}

/-- The proposition on `OD(n;1_{8q+8},s,t)`, part (i), matrix form. -/
theorem eightst_mat (q s t : ℕ) (hs : 0 < s) (ht : 0 < t) (N : ℕ → Matrix (Fin n) (Fin n) ℚ)
    (hN : RatFam N (fun i => if i < 8 * q + 8 then 1 else if i = 8 * q + 8 then s else t)
      (8 * q + 9))
    (hZ : ∀ i, 1 ≤ i → i ≤ 8 * q + 7 → ∀ a b, N i a b ∈ Zh)
    (hn : 2 * 16 ^ (q + 1) ∣ n) (hodd : Odd (n / (2 * 16 ^ (q + 1)))) :
    ∃ z : ℤ, ((s * t : ℕ) : ℤ) = z ^ 2 ∨ ((s * t : ℕ) : ℤ) = 2 * z ^ 2 := by
  have hQ0 : CliffordFamily N (8 * q + 7) :=
    ⟨fun i h1 h2 => ⟨hN.skew i h1 (by omega),
      by rw [hN.sq i h1 (by omega), if_pos (by omega)]; simp⟩,
     fun i j h1 h2 h3 h4 h5 => hN.anti i j h1 (by omega) h3 (by omega) h5⟩
  have hSS : N (8 * q + 8) * N (8 * q + 8) = (-(s : ℚ)) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    rw [hN.sq _ (by omega) (by omega), if_neg (by omega), if_pos rfl]
  have hTT : N (8 * q + 9) * N (8 * q + 9) = (-(t : ℚ)) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    rw [hN.sq _ (by omega) le_rfl, if_neg (by omega), if_neg (by omega)]
  have hSs : (N (8 * q + 8))ᵀ = -N (8 * q + 8) := hN.skew _ (by omega) (by omega)
  have hTs : (N (8 * q + 9))ᵀ = -N (8 * q + 9) := hN.skew _ (by omega) le_rfl
  have hTS : N (8 * q + 9) * N (8 * q + 8) = -(N (8 * q + 8) * N (8 * q + 9)) :=
    hN.anti _ _ (by omega) le_rfl (by omega) (by omega) (by omega)
  have hNS : ∀ i, 1 ≤ i → i ≤ 8 * q + 7 → N i * N (8 * q + 8) = -(N (8 * q + 8) * N i) :=
    fun i h1 h2 => hN.anti _ _ h1 (by omega) (by omega) (by omega) (by omega)
  have hNT : ∀ i, 1 ≤ i → i ≤ 8 * q + 7 → N i * N (8 * q + 9) = -(N (8 * q + 9) * N i) :=
    fun i h1 h2 => hN.anti _ _ h1 (by omega) (by omega) le_rfl (by omega)
  -- replace `N i` by `0` outside `1, …, 8q+7` (only to have entries in `Zh` everywhere)
  let A' : ℕ → Matrix (Fin n) (Fin n) ℚ := fun i => if 1 ≤ i ∧ i ≤ 8 * q + 7 then N i else 0
  have hA' : ∀ i, 1 ≤ i → i ≤ 8 * q + 7 → A' i = N i := fun i h1 h2 => if_pos ⟨h1, h2⟩
  have hQ : CliffordFamily A' (8 * q + 7) :=
    ⟨fun i h1 h2 => by rw [hA' i h1 h2]; exact hQ0.1 i h1 h2,
     fun i j h1 h2 h3 h4 h5 => by rw [hA' i h1 h2, hA' j h3 h4]; exact hQ0.2 i j h1 h2 h3 h4 h5⟩
  have hZ' : ∀ i a b, A' i a b ∈ Zh := by
    intro i a b
    by_cases hi : 1 ≤ i ∧ i ≤ 8 * q + 7
    · rw [hA' i hi.1 hi.2]; exact hZ i hi.1 hi.2 a b
    · simp only [A', if_neg hi, Matrix.zero_apply]; exact Zh.zero_mem
  have hSA : ∀ i, 1 ≤ i → i ≤ 8 * q + 7 → N (8 * q + 8) * A' i = -(A' i * N (8 * q + 8)) :=
    fun i h1 h2 => by
      rw [hA' i h1 h2]
      exact hN.anti _ _ (by omega) (by omega) h1 (by omega) (by omega)
  have hs0 : (-(s : ℚ)) ≠ 0 := neg_ne_zero.2 (by exact_mod_cast hs.ne')
  have hSunit : IsUnit (N (8 * q + 8)) := ⟨⟨N (8 * q + 8), (-(s : ℚ))⁻¹ • N (8 * q + 8),
    by rw [Matrix.mul_smul, hSS, smul_smul, inv_mul_cancel₀ hs0, one_smul],
    by rw [Matrix.smul_mul, hSS, smul_smul, inv_mul_cancel₀ hs0, one_smul]⟩, rfl⟩
  obtain ⟨E1, E2, Etr⟩ := eidem_c_plus A' q hQ (N (8 * q + 8)) hSunit hSA
  have EZ := (eidem_Zh A' hZ').2.2.2 q
  -- Y = S T
  have hYT : (N (8 * q + 8) * N (8 * q + 9))ᵀ = -(N (8 * q + 8) * N (8 * q + 9)) := by
    rw [transpose_mul, hTs, hSs, neg_mul_neg, hTS]
  have hY2 : (N (8 * q + 8) * N (8 * q + 9)) * (N (8 * q + 8) * N (8 * q + 9)) =
      (-((s * t : ℕ) : ℚ)) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (N (8 * q + 9)) (N (8 * q + 8)) (N (8 * q + 9)), hTS,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc (N (8 * q + 8)) (N (8 * q + 9)),
      ← Matrix.mul_assoc (N (8 * q + 8)) (N (8 * q + 8)), hTT, hSS, Matrix.smul_mul,
      Matrix.one_mul, smul_smul, ← neg_smul]
    congr 1
    push_cast
    ring
  have hYA : ∀ i, 1 ≤ i → i ≤ 8 * q + 7 →
      (N (8 * q + 8) * N (8 * q + 9)) * A' i = A' i * (N (8 * q + 8) * N (8 * q + 9)) := by
    intro i h1 h2
    rw [hA' i h1 h2, ← Matrix.mul_assoc (N i) (N (8 * q + 8)) (N (8 * q + 9)), hNS i h1 h2,
      Matrix.neg_mul, Matrix.mul_assoc (N (8 * q + 8)) (N i) (N (8 * q + 9)), hNT i h1 h2,
      Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have hYe := (eidem_commute A' (8 * q + 7) _ hYA).2.2.2 q le_rfl
  obtain ⟨sb, b, j, hj⟩ := latgen_exists_basis _ E1 E2 EZ
  obtain ⟨k, hk, hodd'⟩ := key_b _ E1 E2 EZ b j hj (s * t) (by positivity) _ hYT hYe hY2
  have hk' : Odd k := by
    apply odd_of_dim (D := 16 ^ (q + 1)) (by positivity) hn hodd
    rw [← hk, finrank_rng E2, Etr, Fintype.card_fin]
    push_cast; rfl
  obtain ⟨hev, hod⟩ := hodd' hk'
  rcases Int.even_or_odd j with hj' | hj'
  · obtain ⟨x, hx⟩ := hev hj'; exact ⟨x, Or.inl hx⟩
  · obtain ⟨x, hx⟩ := hod hj'; exact ⟨x, Or.inr hx⟩

end OD3
