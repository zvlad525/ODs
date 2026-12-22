import OD4.TenVar.Restrict
import OD4.TenVar.SkewDet
import OD4.TenVar.Signs

/-!
# Three anticommuting self-adjoint operators on a space of rank `4k`
-/

open Matrix

namespace OD4.TenVar

variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [CharZero R]

/-- A skew matrix over a principal ideal domain has a square determinant. -/
lemma skew_det_sq_pid (h2 : (2 : R) ≠ 0) {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι R) (hS : Sᵀ = -S) : ∃ z : R, S.det = z ^ 2 := by
  let K := FractionRing R
  let φ : R →+* K := algebraMap R K
  have hφ : Function.Injective φ := IsFractionRing.injective R K
  have h2K : (2 : K) ≠ 0 := fun h => h2 (hφ (by rw [map_zero, map_ofNat]; exact h))
  have hSK : (φ.mapMatrix S)ᵀ = -φ.mapMatrix S := by
    rw [← map_neg, ← hS]; rfl
  obtain ⟨w, hw⟩ := skew_det_sq_aux h2K (Fintype.card ι) ι rfl (φ.mapMatrix S) hSK
  rw [← RingHom.map_det] at hw
  have hint : IsIntegral R (w ^ 2) := by rw [← hw]; exact isIntegral_algebraMap
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by norm_num) hint
  refine ⟨z, hφ ?_⟩
  rw [hw, map_pow]
  exact congrArg (· ^ 2) hz.symm

/-- `A`, `B`, `C` are self-adjoint for the unimodular form `G` of rank `4k`, anticommute, and
`A² = t²`, `B² = β`, `C² = γ` with `t` a unit. Then `(β γ)^k` is a unit times a square. -/
theorem second_step (h2 : IsUnit (2 : R)) {k : ℕ} (G A B C : Matrix (Fin (4 * k)) (Fin (4 * k)) R)
    (hG : Gᵀ = G) (hGu : IsUnit G.det)
    (hA : Aᵀ * G = G * A) (hB : Bᵀ * G = G * B) (hC : Cᵀ * G = G * C)
    (hAB : AC A B) (hAC : AC A C) (hBC : AC B C)
    (t β γ : R) (ht : IsUnit t) (hβ : β ≠ 0)
    (hA2 : A * A = (t * t) • 1) (hB2 : B * B = β • 1) (hC2 : C * C = γ • 1) :
    ∃ w z : R, IsUnit w ∧ (β * γ) ^ k * w = z ^ 2 := by
  have h20 : (2 : R) ≠ 0 := h2.ne_zero
  obtain ⟨half, hhalf⟩ := h2.exists_right_inv
  obtain ⟨ti, hti⟩ := ht.exists_right_inv
  set d : Matrix (Fin (4 * k)) (Fin (4 * k)) R := ti • A with hd
  have hdd : d * d = 1 := by
    rw [hd, Matrix.smul_mul, Matrix.mul_smul, hA2, smul_smul, smul_smul]
    rw [show ti * ti * (t * t) = 1 by linear_combination (t * ti + 1) * hti, one_smul]
  have htrd : d.trace = 0 := by
    have hdB : d * B = -(B * d) := by
      rw [hd, Matrix.smul_mul, Matrix.mul_smul, hAB, smul_neg]
    have e1 : B * d * B = (-β) • d := by
      rw [Matrix.mul_assoc, hdB, Matrix.mul_neg, ← Matrix.mul_assoc, hB2, Matrix.smul_mul,
        Matrix.one_mul, neg_smul]
    have e2 : (B * d * B).trace = β * d.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hB2, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul]
    rw [e1, Matrix.trace_smul, smul_eq_mul] at e2
    have e3 : (2 * β) * d.trace = 0 := by linear_combination -e2
    exact (mul_eq_zero.1 e3).resolve_left (mul_ne_zero h20 hβ)
  set f : Matrix (Fin (4 * k)) (Fin (4 * k)) R := half • (1 + d) with hf
  have hff : f * f = f := by
    have : (1 + d) * (1 + d) = (2 : R) • (1 + d) := by
      rw [add_mul, one_mul, mul_add, mul_one, hdd, two_smul, add_comm d 1]
    rw [hf, Matrix.smul_mul, Matrix.mul_smul, this, smul_smul, smul_smul,
      show half * half * 2 = half by linear_combination half * hhalf]
  have hfG : fᵀ * G = G * f := by
    have hdG : dᵀ * G = G * d := by
      rw [hd, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hA]
    rw [hf, transpose_smul, transpose_add, transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      add_mul, one_mul, mul_add, mul_one, hdG]
  have hftr : f.trace = ((2 * k : ℕ) : R) := by
    rw [hf, Matrix.trace_smul, Matrix.trace_add, htrd, add_zero, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul]
    push_cast
    linear_combination (2 * (k : R)) * hhalf
  obtain ⟨V, X, hXV, hVX, hG2, hG2u⟩ := exists_restrict G f hG hGu hff hfG (2 * k) hftr
  have hcomm : Commute d (B * C) := by
    have h1 : AC B d := by
      show B * d = -(d * B)
      rw [hd, Matrix.smul_mul, Matrix.mul_smul, hAB.symm, smul_neg]
    have h3 : AC C d := by
      show C * d = -(d * C)
      rw [hd, Matrix.smul_mul, Matrix.mul_smul, hAC.symm, smul_neg]
    exact (h1.mul_AC h3).symm
  have hfBC : f * (B * C) = (B * C) * f := by
    rw [hf, Matrix.smul_mul, Matrix.mul_smul, add_mul, one_mul, mul_add, mul_one, hcomm.eq]
  have hBCBC : (B * C) * (B * C) = (-(β * γ)) • 1 := by
    have : (B * C) * (B * C) = -((B * B) * (C * C)) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, hBC.symm, Matrix.neg_mul, Matrix.mul_neg]
      simp only [Matrix.mul_assoc]
    rw [this, hB2, hC2, Matrix.smul_mul, Matrix.one_mul, smul_smul, neg_smul]
  set x := X * (B * C) * V with hx
  have hxx : x * x = (-(β * γ)) • 1 := by
    rw [hx, restrict_mul hXV hVX hfBC, hBCBC, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hXV]
  set S := (Vᵀ * G * V) * x with hSdef
  have hS : Sᵀ = -S := by
    have e : (G * (B * C))ᵀ = -(G * (B * C)) := by
      rw [transpose_mul, transpose_mul, hG, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hC,
        Matrix.mul_assoc, hBC.symm, Matrix.mul_neg]
    rw [hSdef, hx, gram_restrict hXV hVX hfBC, transpose_mul, transpose_mul, transpose_transpose,
      e, Matrix.neg_mul, Matrix.mul_neg]
    simp only [Matrix.mul_assoc]
  obtain ⟨z, hz⟩ := skew_det_sq_pid h20 S hS
  have hdetx : x.det ^ 2 = ((β * γ) ^ k) ^ 2 := by
    have h := congrArg Matrix.det hxx
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      (even_two_mul k).neg_pow] at h
    rw [sq, h, ← pow_mul, mul_comm k 2]
  rw [hSdef, Matrix.det_mul] at hz
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hdetx with h | h
  · exact ⟨_, z, hG2u, by rw [← hz, h]; ring⟩
  · exact ⟨-(Vᵀ * G * V).det, z, hG2u.neg, by rw [← hz, h]; ring⟩

end OD4.TenVar
