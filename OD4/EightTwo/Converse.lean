import OD3.Statement
import OD4.EightTwo.ConvLocal
import OD4.EightTwo.Final

/-!
# The converse: the weights of a design `(1_{8q+8}, s, t)` in an order `2 * 16^(q+1) * k`, `k` odd

One matrix `E = e⁺` is built from the matrices `N_1, ..., N_{8q+7}` of weight `1`, and one basis of `E Zh^n`. The parity
of the exponent of its Gram determinant gives `δ`. Both further weights are of the form `x² + δ y²`, and `s t` is `δ`
times a square.
-/

open Matrix

namespace OD3

variable {n : ℕ}

/-- one of the two further weights, for a fixed `E` and a fixed basis of its lattice -/
lemma weight_form (q t w : ℕ) (ht : 0 < t) (hw : Odd w) (A : ℕ → Matrix (Fin n) (Fin n) ℚ)
    (hQ : CliffordFamily A (8 * q + 7)) (hZ : ∀ i a b, A i a b ∈ Zh)
    (T : Matrix (Fin n) (Fin n) ℚ) (hTZ : ∀ a b, T a b ∈ Zh) (hTs : Tᵀ = -T)
    (hT2 : T * T = (-(t : ℚ)) • (1 : Matrix (Fin n) (Fin n) ℚ))
    (hTA : ∀ i, 1 ≤ i → i ≤ 8 * q + 7 → T * A i = -(A i * T))
    (hk : Module.finrank ℚ (rng (eplus A q)) = 2 * w)
    {κ : Type} [Fintype κ] [DecidableEq κ] (b0 : Module.Basis κ Zh (lat (eplus A q))) (j0 : ℤ)
    (hj0 : (gram fun i => (b0 i : Fin n → ℚ)).det = (2 : ℚ) ^ j0) :
    ∃ x y : ℤ, (t : ℤ) = x ^ 2 + ((if Even j0 then 1 else 2 : ℕ) : ℤ) * y ^ 2 := by
  have ht0 : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  have hTunit : IsUnit T := ⟨⟨T, (-(t : ℚ))⁻¹ • T,
      by rw [Matrix.mul_smul, hT2, smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 ht0), one_smul],
      by rw [Matrix.smul_mul, hT2, smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 ht0), one_smul]⟩, rfl⟩
  obtain ⟨E1, E2, -⟩ := eidem_c_plus A q hQ T hTunit hTA
  have EZ := (eidem_Zh A hZ).2.2.2 q
  let Q0 : ℕ → Matrix (Fin n) (Fin n) ℚ := fun i => A (8 * q + i)
  let Q1 : ℕ → Matrix (Fin n) (Fin n) ℚ := fun i => -A (8 * q + i)
  have hQ0 : CliffordFamily Q0 7 := hQ.shift (8 * q) 7 (by omega)
  have hQ1 : CliffordFamily Q1 7 := hQ0.neg
  obtain ⟨he1, he2, -, -⟩ := eidem_c A (8 * q + 7) q hQ (by omega)
  have hQe : ∀ i, 1 ≤ i → i ≤ 7 → eQ A q * Q1 i = Q1 i * eQ A q := by
    intro i h1 h2
    simp only [Q1, Matrix.mul_neg, Matrix.neg_mul]
    rw [eQ_commute_Q A (8 * q + 7) q hQ (8 * q + i) (by omega) (by omega)]
  have hc : eQ A q * e7 Q1 = e7 Q1 * eQ A q := (eidem_commute Q1 7 _ hQe).2.1 le_rfl
  have hE' := sym_idem_mul ⟨he1, he2⟩ (e7_sym_idem Q1 hQ1) hc
  have E'Z : ∀ a b, (eQ A q * e7 Q1) a b ∈ Zh :=
    ZhMat.mul ((eidem_Zh A hZ).2.2.1 q) (eidem_Zh Q1 (fun i a b => by
      simp only [Q1, Matrix.neg_apply]; exact Zh.neg_mem (hZ _ a b))).2.1
  have hTeQ : T * eQ A q = eQ A q * T := eQ_commute_anti A q _ (fun i h1 h2 => hTA i h1 (by omega))
  have h7a : T * e7 Q1 = e7 Q0 * T :=
    e7_intertwine Q0 Q1 _ (fun i _ _ => rfl) (fun i h1 h2 => hTA (8 * q + i) (by omega) (by omega))
  have h7b : T * e7 Q0 = e7 Q1 * T :=
    e7_intertwine Q1 Q0 _ (fun i _ _ => by simp only [Q0, Q1, neg_neg])
      (fun i h1 h2 => by
        simp only [Q1, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
        rw [hTA (8 * q + i) (by omega) (by omega), neg_neg])
  have hNE : T * (eQ A q * e7 Q1) = eplus A q * T := by
    show T * (eQ A q * e7 Q1) = (eQ A q * e7 Q0) * T
    rw [← Matrix.mul_assoc, hTeQ, Matrix.mul_assoc, h7a, ← Matrix.mul_assoc]
  have hNE' : T * eplus A q = (eQ A q * e7 Q1) * T := by
    show T * (eQ A q * e7 Q0) = (eQ A q * e7 Q1) * T
    rw [← Matrix.mul_assoc, hTeQ, Matrix.mul_assoc, h7b, ← Matrix.mul_assoc]
  have hloc := octc_fixed (eplus A q) (eQ A q * e7 Q1) T t ht E1 E2 EZ hE'.1 hE'.2 E'Z hTZ hTs hT2
    hNE hNE' w hk hw b0 j0 hj0
  exact rep_of_local _ (by split_ifs <;> simp) t ht hloc

/-- the statement in matrix form -/
theorem conv_mat (q s t w : ℕ) (hs : 0 < s) (ht : 0 < t) (hw : Odd w)
    (N : ℕ → Matrix (Fin n) (Fin n) ℚ)
    (hN : RatFam N (fun i => if i < 8 * q + 8 then 1 else if i = 8 * q + 8 then s else t) (8 * q + 9))
    (hZ : ∀ i, 1 ≤ i → i ≤ 8 * q + 9 → ∀ a b, N i a b ∈ Zh) (hn : n = 2 * 16 ^ (q + 1) * w) :
    ∃ δ : ℤ, (δ = 1 ∨ δ = 2) ∧ (∃ z : ℤ, ((s * t : ℕ) : ℤ) = δ * z ^ 2) ∧
      (∃ x y : ℤ, (s : ℤ) = x ^ 2 + δ * y ^ 2) ∧ (∃ x y : ℤ, (t : ℤ) = x ^ 2 + δ * y ^ 2) := by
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
  let A' : ℕ → Matrix (Fin n) (Fin n) ℚ := fun i => if 1 ≤ i ∧ i ≤ 8 * q + 7 then N i else 0
  have hA' : ∀ i, 1 ≤ i → i ≤ 8 * q + 7 → A' i = N i := fun i h1 h2 => if_pos ⟨h1, h2⟩
  have hQ : CliffordFamily A' (8 * q + 7) :=
    ⟨fun i h1 h2 => by rw [hA' i h1 h2]; exact hQ0.1 i h1 h2,
     fun i j h1 h2 h3 h4 h5 => by rw [hA' i h1 h2, hA' j h3 h4]; exact hQ0.2 i j h1 h2 h3 h4 h5⟩
  have hZ' : ∀ i a b, A' i a b ∈ Zh := by
    intro i a b
    by_cases hi : 1 ≤ i ∧ i ≤ 8 * q + 7
    · rw [hA' i hi.1 hi.2]; exact hZ i hi.1 (by omega) a b
    · simp only [A', if_neg hi, Matrix.zero_apply]; exact Zh.zero_mem
  have hSA : ∀ i, 1 ≤ i → i ≤ 8 * q + 7 → N (8 * q + 8) * A' i = -(A' i * N (8 * q + 8)) :=
    fun i h1 h2 => by
      rw [hA' i h1 h2]
      exact hN.anti _ _ (by omega) (by omega) h1 (by omega) (by omega)
  have hTA : ∀ i, 1 ≤ i → i ≤ 8 * q + 7 → N (8 * q + 9) * A' i = -(A' i * N (8 * q + 9)) :=
    fun i h1 h2 => by
      rw [hA' i h1 h2]
      exact hN.anti _ _ (by omega) le_rfl h1 (by omega) (by omega)
  have hs0 : (-(s : ℚ)) ≠ 0 := neg_ne_zero.2 (by exact_mod_cast hs.ne')
  have hSunit : IsUnit (N (8 * q + 8)) := ⟨⟨N (8 * q + 8), (-(s : ℚ))⁻¹ • N (8 * q + 8),
    by rw [Matrix.mul_smul, hSS, smul_smul, inv_mul_cancel₀ hs0, one_smul],
    by rw [Matrix.smul_mul, hSS, smul_smul, inv_mul_cancel₀ hs0, one_smul]⟩, rfl⟩
  obtain ⟨E1, E2, Etr⟩ := eidem_c_plus A' q hQ (N (8 * q + 8)) hSunit hSA
  have EZ := (eidem_Zh A' hZ').2.2.2 q
  have hnq : (n : ℚ) = 2 * 16 ^ (q + 1) * w := by exact_mod_cast hn
  have hk : Module.finrank ℚ (rng (eplus A' q)) = 2 * w := by
    have h := finrank_rng E2
    rw [Etr, Fintype.card_fin, hnq] at h
    have h' : (Module.finrank ℚ (rng (eplus A' q)) : ℚ) = 2 * (w : ℚ) := by
      rw [h, mul_comm (2 : ℚ), mul_assoc, mul_div_cancel_left₀ _ (by positivity)]
    exact_mod_cast h'
  obtain ⟨sb, b, j, hj⟩ := latgen_exists_basis _ E1 E2 EZ
  have hS := weight_form q s w hs hw A' hQ hZ' (N (8 * q + 8))
    (fun a b => hZ _ (by omega) (by omega) a b) hSs hSS hSA hk b j hj
  have hT := weight_form q t w ht hw A' hQ hZ' (N (8 * q + 9))
    (fun a b => hZ _ (by omega) le_rfl a b) hTs hTT hTA hk b j hj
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
  obtain ⟨k, hk2, hodd'⟩ := key_b _ E1 E2 EZ b j hj (s * t) (by positivity) _ hYT hYe hY2
  have hkw : k = w := by omega
  obtain ⟨hev, hod⟩ := hodd' (hkw ▸ hw)
  refine ⟨((if Even j then 1 else 2 : ℕ) : ℤ), by split_ifs <;> simp, ?_, hS, hT⟩
  by_cases hj' : Even j
  · obtain ⟨x, hx⟩ := hev hj'
    exact ⟨x, by rw [if_pos hj']; simpa using hx⟩
  · obtain ⟨x, hx⟩ := hod (Int.not_even_iff_odd.1 hj')
    exact ⟨x, by rw [if_neg hj']; simpa using hx⟩

end OD3

namespace OD4.EightTwo

open OD3 OD3.Statement

/-- from the form with integers to the form with natural numbers -/
lemma nat_form {s c : ℕ} (x y : ℤ) (h : (s : ℤ) = x ^ 2 + c * y ^ 2) : ∃ a b : ℕ, s = a ^ 2 + c * b ^ 2 := by
  refine ⟨x.natAbs, y.natAbs, ?_⟩
  have : (s : ℤ) = ((x.natAbs ^ 2 + c * y.natAbs ^ 2 : ℕ) : ℤ) := by
    push_cast
    rw [sq_abs, sq_abs]
    exact h
  exact_mod_cast this

lemma nat_sq {m c : ℕ} (z : ℤ) (h : (m : ℤ) = c * z ^ 2) : ∃ a : ℕ, m = c * a ^ 2 := by
  refine ⟨z.natAbs, ?_⟩
  have : (m : ℤ) = ((c * z.natAbs ^ 2 : ℕ) : ℤ) := by
    push_cast
    rw [sq_abs]
    exact h
  exact_mod_cast this

theorem cond_of_hasEight' (q s t : ℕ) (hs : 0 < s) (ht : 0 < t) (h : HasEight q s t) :
    ((∃ z : ℕ, s * t = z ^ 2) ∧ ∃ x y : ℕ, s = x ^ 2 + y ^ 2) ∨
      ((∃ z : ℕ, s * t = 2 * z ^ 2) ∧ ∃ x y : ℕ, s = x ^ 2 + 2 * y ^ 2) := by
  obtain ⟨k, hk, M, hM⟩ := h
  obtain ⟨N, hN0, hint⟩ := normal_form_gen (u := 8 * q + 9) _ M hM.entries hM.disjoint hM.orth
    hM.anti (by simp [ty])
  have hN := hN0.congr_weights
    (s' := fun i => if i < 8 * q + 8 then 1 else if i = 8 * q + 8 then s else t)
    (fun i h1 h2 => by
      dsimp only [ty]
      rw [dif_pos (by omega)])
  obtain ⟨δ, hδ, ⟨z, hz⟩, ⟨x, y, hxy⟩, -⟩ := conv_mat q s t k hs ht hk N hN
    (fun i _ _ a b => by obtain ⟨c, hc⟩ := hint i a b; rw [hc]; exact intCast_mem_Zh c) rfl
  rcases hδ with rfl | rfl
  · left
    refine ⟨?_, ?_⟩
    · obtain ⟨a, ha⟩ := nat_sq (c := 1) (m := s * t) z (by simpa using hz)
      exact ⟨a, by simpa using ha⟩
    · obtain ⟨a, b, hab⟩ := nat_form (c := 1) x y (by simpa using hxy)
      exact ⟨a, b, by simpa using hab⟩
  · right
    exact ⟨nat_sq (c := 2) z (by exact_mod_cast hz), nat_form (c := 2) x y (by exact_mod_cast hxy)⟩

end OD4.EightTwo
