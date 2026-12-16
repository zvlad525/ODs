import Mathlib

/-!
# A scalar lemma (used in part (a) of the row weight lemma)

Let `G 0, ..., G 4` be rational square matrices of order `card T < 10` such that
`(G a)ᵀ * G b` is skew for `a ≠ b` and `(G a)ᵀ * G a = c a • 1` with `c a > 0`
(in the application `G 0 = 1` and `G 1, ..., G 4` are the four anticommuting skew matrices
`(A_1)_T, (A_2)_T, (A_3)_T, B_T`).  Then every symmetric matrix `M` that commutes with all `G a`
is a scalar matrix.

Proof: for a vector `w` the five vectors `G a w` are pairwise orthogonal for the inner products
`x ⬝ᵥ y` and `x ⬝ᵥ M y`, so on their span the quadratic form of `M` is `q(w)/|w|^2` times the
square norm.  Two such 5-dimensional spans have a nonzero common vector, because `card T < 10`, so the
quotient `q(w)/|w|^2` does not depend on `w`, and `M` is scalar by polarization.
-/

open Matrix

namespace ODs

section Scalar

variable {T : Type*} [Fintype T]

lemma dot_mulVec_eq (P : Matrix T T ℚ) (v w : T → ℚ) : v ⬝ᵥ (P *ᵥ w) = (Pᵀ *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, mulVec_transpose]

lemma dot_skew_self {K : Matrix T T ℚ} (hK : Kᵀ = -K) (w : T → ℚ) : w ⬝ᵥ (K *ᵥ w) = 0 := by
  have h := dot_mulVec_eq K w w
  rw [hK, neg_mulVec, neg_dotProduct, dotProduct_comm (K *ᵥ w) w] at h
  linarith

lemma dot_self_nonneg (w : T → ℚ) : 0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (w i))

variable [DecidableEq T] (G : Fin 5 → Matrix T T ℚ) (c : Fin 5 → ℚ)

/-- the bilinear form of a symmetric `P` that commutes with the `G a` on the vectors `G a w` -/
lemma pair_form
    (hskew : ∀ a b, a ≠ b → ((G a)ᵀ * G b)ᵀ = -((G a)ᵀ * G b))
    (hsq : ∀ a, (G a)ᵀ * G a = c a • (1 : Matrix T T ℚ))
    (P : Matrix T T ℚ) (hP : Pᵀ = P) (hcomm : ∀ a, G a * P = P * G a) (w : T → ℚ)
    (a b : Fin 5) :
    (G a *ᵥ w) ⬝ᵥ (P *ᵥ (G b *ᵥ w)) = if a = b then c a * (w ⬝ᵥ (P *ᵥ w)) else 0 := by
  have hT : ∀ a, (G a)ᵀ * P = P * (G a)ᵀ := by
    intro a
    have h := congrArg Matrix.transpose (hcomm a)
    rw [transpose_mul, transpose_mul, hP] at h
    exact h.symm
  have h1 : (G a *ᵥ w) ⬝ᵥ (P *ᵥ (G b *ᵥ w)) = w ⬝ᵥ ((P * ((G a)ᵀ * G b)) *ᵥ w) := by
    rw [dotProduct_comm (G a *ᵥ w) (P *ᵥ (G b *ᵥ w)), dot_mulVec_eq (G a),
      dotProduct_comm _ w, mulVec_mulVec, mulVec_mulVec, hT a, mul_assoc]
  rw [h1]
  split_ifs with hab
  · subst hab
    rw [hsq a, Matrix.mul_smul, mul_one, smul_mulVec, dotProduct_smul, smul_eq_mul]
  · apply dot_skew_self
    have hKP : (G a)ᵀ * G b * P = P * ((G a)ᵀ * G b) := by
      rw [mul_assoc, hcomm b, ← mul_assoc, hT a, mul_assoc]
    rw [transpose_mul, hP, hskew a b hab, neg_mul, hKP]

/-- the two forms on a combination of the vectors `G a w` -/
lemma comb_form
    (hskew : ∀ a b, a ≠ b → ((G a)ᵀ * G b)ᵀ = -((G a)ᵀ * G b))
    (hsq : ∀ a, (G a)ᵀ * G a = c a • (1 : Matrix T T ℚ))
    (P : Matrix T T ℚ) (hP : Pᵀ = P) (hcomm : ∀ a, G a * P = P * G a) (w : T → ℚ)
    (α : Fin 5 → ℚ) :
    (∑ a, α a • (G a *ᵥ w)) ⬝ᵥ (P *ᵥ (∑ a, α a • (G a *ᵥ w)))
      = (∑ a, α a * α a * c a) * (w ⬝ᵥ (P *ᵥ w)) := by
  simp only [mulVec_sum, mulVec_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, pair_form G c hskew hsq P hP hcomm w]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem scalar_of_commute (hT : Fintype.card T < 10)
    (hc : ∀ a, 0 < c a)
    (hskew : ∀ a b, a ≠ b → ((G a)ᵀ * G b)ᵀ = -((G a)ᵀ * G b))
    (hsq : ∀ a, (G a)ᵀ * G a = c a • (1 : Matrix T T ℚ))
    (M : Matrix T T ℚ) (hM : Mᵀ = M) (hcomm : ∀ a, G a * M = M * G a) (j0 : T) :
    M = M j0 j0 • (1 : Matrix T T ℚ) := by
  have h1c : ∀ a, G a * (1 : Matrix T T ℚ) = 1 * G a := fun a => by rw [mul_one, one_mul]
  -- the square norm of a combination
  have hnorm : ∀ (w : T → ℚ) (α : Fin 5 → ℚ),
      (∑ a, α a • (G a *ᵥ w)) ⬝ᵥ (∑ a, α a • (G a *ᵥ w))
        = (∑ a, α a * α a * c a) * (w ⬝ᵥ w) := by
    intro w α
    have h := comb_form G c hskew hsq 1 (transpose_one) h1c w α
    simpa only [one_mulVec] using h
  have hform : ∀ (w : T → ℚ) (α : Fin 5 → ℚ),
      (∑ a, α a • (G a *ᵥ w)) ⬝ᵥ (M *ᵥ (∑ a, α a • (G a *ᵥ w)))
        = (∑ a, α a * α a * c a) * (w ⬝ᵥ (M *ᵥ w)) :=
    comb_form G c hskew hsq M hM hcomm
  -- a nonzero coefficient vector gives a positive weight
  have hpos : ∀ α : Fin 5 → ℚ, (∃ a, α a ≠ 0) → 0 < ∑ a, α a * α a * c a := by
    rintro α ⟨a, ha⟩
    have hnn : ∀ b ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ α b * α b * c b :=
      fun b _ => mul_nonneg (mul_self_nonneg _) (hc b).le
    have hlt : 0 < α a * α a * c a := mul_pos (mul_self_pos.mpr ha) (hc a)
    exact lt_of_lt_of_le hlt (Finset.single_le_sum hnn (Finset.mem_univ a))
  have hzero : ∀ α : Fin 5 → ℚ, ¬ (∃ a, α a ≠ 0) → ∑ a, α a * α a * c a = 0 := by
    intro α h
    simp only [not_exists, not_not] at h
    simp [h]
  -- the key step: q(w) |w'|^2 = q(w') |w|^2
  have key : ∀ w w' : T → ℚ, 0 < w ⬝ᵥ w → 0 < w' ⬝ᵥ w' →
      (w ⬝ᵥ (M *ᵥ w)) * (w' ⬝ᵥ w') = (w' ⬝ᵥ (M *ᵥ w')) * (w ⬝ᵥ w) := by
    intro w w' hw hw'
    let v : Fin 5 ⊕ Fin 5 → (T → ℚ) := Sum.elim (fun a => G a *ᵥ w) (fun a => G a *ᵥ w')
    have hnli : ¬ LinearIndependent ℚ v := by
      intro hli
      have := hli.fintype_card_le_finrank
      rw [Module.finrank_fintype_fun_eq_card] at this
      simp at this
      omega
    obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hnli
    rw [Fintype.sum_sum_type] at hg
    set α : Fin 5 → ℚ := fun a => g (Sum.inl a) with hα
    set β : Fin 5 → ℚ := fun a => -g (Sum.inr a) with hβ
    have hu : ∑ a, α a • (G a *ᵥ w) = ∑ a, β a • (G a *ᵥ w') := by
      have : ∑ a, β a • (G a *ᵥ w') = -∑ a, g (Sum.inr a) • (G a *ᵥ w') := by
        simp only [hβ, neg_smul, Finset.sum_neg_distrib]
      rw [this, eq_neg_iff_add_eq_zero]
      simpa [v] using hg
    set s := ∑ a, α a * α a * c a with hs
    set s' := ∑ a, β a * β a * c a with hs'
    have hnorm_eq : s * (w ⬝ᵥ w) = s' * (w' ⬝ᵥ w') := by
      rw [← hnorm w α, ← hnorm w' β, hu]
    have hform_eq : s * (w ⬝ᵥ (M *ᵥ w)) = s' * (w' ⬝ᵥ (M *ᵥ w')) := by
      rw [← hform w α, ← hform w' β, hu]
    -- both weights are positive
    have hne : (∃ a, α a ≠ 0) ∨ (∃ a, β a ≠ 0) := by
      rcases i0 with a | a
      · exact Or.inl ⟨a, hi0⟩
      · exact Or.inr ⟨a, by simpa [hβ] using hi0⟩
    have hs_pos : 0 < s ∧ 0 < s' := by
      rcases hne with h | h
      · have hsp : 0 < s := hpos α h
        have : 0 < s' * (w' ⬝ᵥ w') := by rw [← hnorm_eq]; exact mul_pos hsp hw
        exact ⟨hsp, pos_of_mul_pos_left this hw'.le⟩
      · have hsp : 0 < s' := hpos β h
        have : 0 < s * (w ⬝ᵥ w) := by rw [hnorm_eq]; exact mul_pos hsp hw'
        exact ⟨pos_of_mul_pos_left this hw.le, hsp⟩
    have h3 : ((w ⬝ᵥ (M *ᵥ w)) * (w' ⬝ᵥ w') - (w' ⬝ᵥ (M *ᵥ w')) * (w ⬝ᵥ w)) * s' = 0 := by
      linear_combination (w ⬝ᵥ (M *ᵥ w)) * hnorm_eq.symm - (w ⬝ᵥ w) * hform_eq.symm
    have := (mul_eq_zero.mp h3).resolve_right hs_pos.2.ne'
    linarith
  -- the quadratic form is mu |w|^2
  set μ := M j0 j0 with hμ
  have e0 : (Pi.single j0 (1 : ℚ)) ⬝ᵥ (Pi.single j0 1) = 1 := by simp
  have q0 : (Pi.single j0 (1 : ℚ)) ⬝ᵥ (M *ᵥ Pi.single j0 1) = μ := by
    simp [hμ]
  have hq : ∀ w : T → ℚ, w ⬝ᵥ (M *ᵥ w) = μ * (w ⬝ᵥ w) := by
    intro w
    rcases (dot_self_nonneg w).lt_or_eq with hw | hw
    · have := key w (Pi.single j0 1) hw (by rw [e0]; norm_num)
      rw [e0, q0] at this
      linarith
    · have : w = 0 := dotProduct_self_eq_zero.mp hw.symm
      subst this
      simp
  -- polarization
  ext j k
  have hjj : ∀ j, M j j = μ := by
    intro j
    have := hq (Pi.single j 1)
    simpa [mulVec_single_one] using this
  by_cases hjk : j = k
  · subst hjk
    simp [hjj]
  · have h := hq (Pi.single j 1 + Pi.single k 1)
    have hsym : M k j = M j k := by
      have := congrFun (congrFun hM j) k
      simpa [transpose_apply] using this
    simp only [mulVec_add, add_dotProduct, dotProduct_add, mulVec_single_one, single_dotProduct,
      dotProduct_single, col_apply, Pi.add_apply, Pi.single_apply, hjk, Ne.symm hjk,
      if_true, if_false] at h
    simp only [Matrix.smul_apply, one_apply, hjk, if_false, smul_eq_mul, mul_zero]
    have hjj' := hjj j
    have hkk' := hjj k
    nlinarith [h, hsym, hjj', hkk']

/-- the scalar lemma for four anticommuting skew matrices -/
theorem scalar_of_anticomm (hT : Fintype.card T < 10) (J : Fin 4 → Matrix T T ℚ) (c : Fin 4 → ℚ)
    (hc : ∀ i, 0 < c i) (hsk : ∀ i, (J i)ᵀ = -J i)
    (hac : ∀ i l, i ≠ l → J i * J l = -(J l * J i))
    (hsq : ∀ i, J i * J i = -(c i • (1 : Matrix T T ℚ)))
    (M : Matrix T T ℚ) (hM : Mᵀ = M) (hcomm : ∀ i, J i * M = M * J i) (j0 : T) :
    M = M j0 j0 • (1 : Matrix T T ℚ) := by
  refine scalar_of_commute (Fin.cons 1 J) (Fin.cons 1 c) hT ?_ ?_ ?_ M hM ?_ j0
  · intro a
    refine Fin.cases ?_ (fun i => ?_) a
    · simp
    · simpa using hc i
  · intro a b
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun l => ?_) b <;> intro hab
    · exact absurd rfl hab
    · simp only [Fin.cons_zero, Fin.cons_succ, transpose_one, Matrix.one_mul]
      exact hsk l
    · simp only [Fin.cons_zero, Fin.cons_succ, Matrix.mul_one, transpose_transpose]
      rw [hsk i, neg_neg]
    · have hil : i ≠ l := fun h => hab (by rw [h])
      simp only [Fin.cons_succ]
      rw [transpose_mul, transpose_transpose, hsk i, hsk l, Matrix.neg_mul, Matrix.neg_mul,
        neg_neg, hac i l hil]
  · intro a
    refine Fin.cases ?_ (fun i => ?_) a
    · simp
    · simp only [Fin.cons_succ]
      rw [hsk i, Matrix.neg_mul, hsq i, neg_neg]
  · intro a
    refine Fin.cases ?_ (fun i => ?_) a
    · simp
    · simpa using hcomm i

end Scalar

end ODs
