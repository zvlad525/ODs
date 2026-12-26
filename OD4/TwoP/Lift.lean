import OD4.TwoP.Space

/-!
# From integer matrices to matrices over `ZMod p`

`P`, `Q` are integer matrices with `P² = p u₁`, `Q² = p u₂`, `Q P = - P Q`, and `p` does not divide `u₁`. A bar is the
reduction modulo `p`.

* `red_ker`: if `P̄ y = 0`, then `y = P̄ z` for some `z`.
* `red_star`: if `P̄ Q̄ y = 0`, there is a `y'` with `P̄ y' = - Q̄ y` and `Q̄ y' = (u₂ / u₁) P̄ y`.

`mat_int` is the theorem `mat_core` for integer matrices.
-/

open Matrix

namespace OD4.TwoP

variable {n : ℕ} (p : ℕ)

/-- the reduction modulo `p` of an integer matrix -/
def red (M : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) (ZMod p) := M.map fun z => (z : ZMod p)

/-- the reduction modulo `p` of an integer vector -/
def redv (v : Fin n → ℤ) : Fin n → ZMod p := fun i => (v i : ZMod p)

lemma red_mul (A B : Matrix (Fin n) (Fin n) ℤ) : red p (A * B) = red p A * red p B := by
  ext i j
  simp only [red, map_apply, mul_apply]
  push_cast
  rfl

lemma red_neg (A : Matrix (Fin n) (Fin n) ℤ) : red p (-A) = -red p A := by
  ext i j
  simp only [red, map_apply, neg_apply]
  push_cast
  rfl

lemma red_transpose (A : Matrix (Fin n) (Fin n) ℤ) : red p Aᵀ = (red p A)ᵀ := rfl

lemma red_smul_one (z : ℤ) : red p (z • (1 : Matrix (Fin n) (Fin n) ℤ)) = (z : ZMod p) • 1 := by
  ext i j
  show (((z • (1 : Matrix (Fin n) (Fin n) ℤ)) i j : ℤ) : ZMod p) = ((z : ZMod p) • (1 : Matrix (Fin n) (Fin n) (ZMod p))) i j
  rw [Matrix.smul_apply, Matrix.smul_apply, one_apply, one_apply]
  split_ifs <;> simp

lemma red_ac {A B : Matrix (Fin n) (Fin n) ℤ} (h : AC A B) : AC (red p A) (red p B) := by
  unfold AC at *
  rw [← red_mul, h, red_neg, red_mul]

lemma red_commute {A B : Matrix (Fin n) (Fin n) ℤ} (h : Commute A B) : Commute (red p A) (red p B) := by
  have h' : A * B = B * A := h
  show red p A * red p B = red p B * red p A
  rw [← red_mul, h', red_mul]

lemma redv_mulVec (A : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) : redv p (A *ᵥ v) = red p A *ᵥ redv p v := by
  ext i
  simp only [redv, red, mulVec, dotProduct, map_apply]
  push_cast
  rfl

lemma redv_smul (z : ℤ) (v : Fin n → ℤ) : redv p (z • v) = (z : ZMod p) • redv p v := by
  ext i
  simp only [redv, Pi.smul_apply, smul_eq_mul]
  push_cast
  rfl

lemma redv_surj (y : Fin n → ZMod p) : ∃ v, redv p v = y := by
  choose v hv using fun i => ZMod.intCast_surjective (y i)
  exact ⟨v, funext hv⟩

lemma redv_zero (v : Fin n → ℤ) (h : redv p v = 0) : ∃ w : Fin n → ℤ, v = (p : ℤ) • w := by
  have h1 : ∀ i, ∃ w : ℤ, v i = (p : ℤ) * w := fun i =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) p).1 (congrFun h i)
  choose w hw using h1
  exact ⟨w, funext hw⟩

variable [hp : Fact p.Prime]

lemma cancel_p (v w : Fin n → ℤ) (h : (p : ℤ) • v = (p : ℤ) • w) : v = w := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  funext i
  have h1 := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  exact mul_left_cancel₀ hp0 h1

lemma red_ker {P : Matrix (Fin n) (Fin n) ℤ} {u : ℤ} (hu : (u : ZMod p) ≠ 0)
    (hPP : P * P = ((p : ℤ) * u) • (1 : Matrix (Fin n) (Fin n) ℤ)) (y : Fin n → ZMod p) (hy : red p P *ᵥ y = 0) :
    ∃ z, red p P *ᵥ z = y := by
  obtain ⟨v, rfl⟩ := redv_surj p y
  rw [← redv_mulVec] at hy
  obtain ⟨w, hw⟩ := redv_zero p _ hy
  have h1 : P *ᵥ w = u • v := by
    apply cancel_p p
    rw [← mulVec_smul, ← hw, mulVec_mulVec, hPP, smul_mulVec, one_mulVec, smul_smul]
  refine ⟨(u : ZMod p)⁻¹ • redv p w, ?_⟩
  rw [mulVec_smul, ← redv_mulVec, h1, redv_smul, smul_smul, inv_mul_cancel₀ hu, one_smul]

lemma red_star {P Q : Matrix (Fin n) (Fin n) ℤ} {u v : ℤ} (hu : (u : ZMod p) ≠ 0)
    (hPP : P * P = ((p : ℤ) * u) • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hQQ : Q * Q = ((p : ℤ) * v) • (1 : Matrix (Fin n) (Fin n) ℤ)) (hQP : AC Q P)
    (y : Fin n → ZMod p) (hy : red p P *ᵥ (red p Q *ᵥ y) = 0) :
    ∃ y', red p P *ᵥ y' = -(red p Q *ᵥ y) ∧
      red p Q *ᵥ y' = ((u : ZMod p)⁻¹ * (v : ZMod p)) • (red p P *ᵥ y) := by
  obtain ⟨x, rfl⟩ := redv_surj p y
  rw [← redv_mulVec, ← redv_mulVec] at hy
  obtain ⟨w, hw⟩ := redv_zero p _ hy
  unfold AC at hQP
  have h1 : P *ᵥ w = u • (Q *ᵥ x) := by
    apply cancel_p p
    rw [← mulVec_smul, ← hw, mulVec_mulVec, hPP, smul_mulVec, one_mulVec, smul_smul]
  have h2 : Q *ᵥ w = (-v) • (P *ᵥ x) := by
    apply cancel_p p
    have e : Q * (P * Q) = ((p : ℤ) * -v) • P := by
      rw [← mul_assoc, hQP, neg_mul, mul_assoc, hQQ, mul_smul_comm, mul_one, ← neg_smul, mul_neg]
    rw [← mulVec_smul, ← hw, mulVec_mulVec, mulVec_mulVec, mul_assoc, e, smul_mulVec, smul_smul]
  refine ⟨(-(u : ZMod p)⁻¹) • redv p w, ?_, ?_⟩
  · rw [mulVec_smul, ← redv_mulVec, h1, redv_smul, smul_smul, neg_mul, inv_mul_cancel₀ hu, neg_smul, one_smul,
      redv_mulVec]
  · rw [mulVec_smul, ← redv_mulVec, h2, redv_smul, smul_smul, redv_mulVec]
    congr 1
    push_cast
    ring

/-- the theorem `mat_core` for the reductions of integer matrices -/
theorem mat_int (hp2 : p ≠ 2) {k : ℕ} (hk : Odd k) (N : Fin 6 → Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ)
    (a : Fin 6 → ℤ) (ha : ∀ i, (a i : ZMod p) ≠ 0) (hsk : ∀ i, (N i)ᵀ = -N i)
    (hsq : ∀ i, N i * N i = (-(a i)) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ))
    (hac : ∀ i j, i ≠ j → AC (N i) (N j))
    (P Q T : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ) (hP : Pᵀ = P) (hQ : Qᵀ = Q) (hT : Tᵀ = T)
    (cP : ∀ i, Commute P (N i)) (cQ : ∀ i, Commute Q (N i)) (cT : ∀ i, Commute T (N i))
    (hQP : AC Q P) (hTP : AC T P) (hTQ : AC T Q) (u v w : ℤ) (hu : (u : ZMod p) ≠ 0) (hv : (v : ZMod p) ≠ 0)
    (hw : (w : ZMod p) ≠ 0) (hPP : P * P = ((p : ℤ) * u) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ))
    (hQQ : Q * Q = ((p : ℤ) * v) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ))
    (hTT : T * T = w • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ)) :
    IsSquare (-((u : ZMod p)⁻¹ * (v : ZMod p))) := by
  have p0 : ∀ z : ℤ, (((p : ℤ) * z : ℤ) : ZMod p) = 0 := by
    intro z
    push_cast
    rw [CharP.cast_eq_zero, zero_mul]
  refine mat_core p hp2 hk (fun i => red p (N i)) (fun i => (a i : ZMod p)) ha (fun i => ⟨?_, ?_⟩)
    (fun i j hij => red_ac p (hac i j hij)) (red p P) (red p Q) (red p T) ?_ ?_ ?_ (fun i => red_commute p (cP i))
    (fun i => red_commute p (cQ i)) (fun i => red_commute p (cT i)) (red_ac p hQP) (red_ac p hTP) (red_ac p hTQ)
    ?_ ?_ (w : ZMod p) hw ?_ (red_ker p hu hPP) (red_ker p hv hQQ) _ (red_star p hu hPP hQQ hQP)
  · rw [← red_transpose, hsk, red_neg]
  · rw [← red_mul, hsq, red_smul_one]
    push_cast
    rfl
  · rw [← red_transpose, hP]
  · rw [← red_transpose, hQ]
  · rw [← red_transpose, hT]
  · rw [← red_mul, hPP, red_smul_one, p0, zero_smul]
  · rw [← red_mul, hQQ, red_smul_one, p0, zero_smul]
  · rw [← red_mul, hTT, red_smul_one]

end OD4.TwoP
