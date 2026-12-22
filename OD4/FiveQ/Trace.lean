import OD3.Lattice.Eidem

/-!
# A lower bound for the trace of a symmetric idempotent matrix

`F` is a symmetric idempotent rational matrix. If the space `F ℚ^ι` contains `k` pairwise orthogonal
vectors of the same positive norm, then `k ≤ trace F` (`card_le_trace`). If `F ≠ 0` commutes with `k`
skew matrices that anticommute pairwise and have the square `-1` on this space, then `k + 1 ≤ trace F`
(`succ_card_le_trace`): take the vectors `w, S_1 w, ..., S_k w` for one vector `w ≠ 0` of the space.
This is the only fact on the dimensions of spaces with anticommuting maps that the proof needs.
`eQ_trace_mul` is the trace statement of the idempotent lemma, part (c), on a subspace.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace OD4.FiveQ

open OD3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `trace (E e) = trace E / 16^q` for the matrix `e` of the idempotent lemma, part (c), and a matrix
`E` that commutes with all `Q i`. -/
lemma eQ_trace_mul (Q : ℕ → Matrix ι ι ℚ) (r : ℕ) (hQ : CliffordFamily Q r) (E : Matrix ι ι ℚ)
    (hE : ∀ i, 1 ≤ i → i ≤ r → E * Q i = Q i * E) :
    ∀ q, 8 * q ≤ r → (E * eQ Q q).trace = E.trace / 16 ^ q := by
  intro q
  induction q with
  | zero => intro _; simp [eQ]
  | succ q ih =>
    intro hq
    have hQ' : CliffordFamily (fun i => Q (8 * q + i)) 8 := hQ.shift (8 * q) 8 (by omega)
    have hEe : ∀ i, 1 ≤ i → i ≤ 8 →
        (E * eQ Q q) * Q (8 * q + i) = Q (8 * q + i) * (E * eQ Q q) := by
      intro i h1 h2
      rw [Matrix.mul_assoc, eQ_commute_Q Q r q hQ (8 * q + i) (by omega) (by omega),
        ← Matrix.mul_assoc, hE _ (by omega) (by omega), Matrix.mul_assoc]
    rw [eQ_succ, ← Matrix.mul_assoc, blk8, b8_trace _ hQ' _ hEe, ih (by omega), pow_succ, div_div]

lemma trace_transpose_mul_self_nonneg (H : Matrix ι ι ℚ) : 0 ≤ (Hᵀ * H).trace := by
  simp only [trace, diag_apply, mul_apply, transpose_apply]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

/-- If `F v_a = v_a` for pairwise orthogonal vectors `v_a` of the same norm `c > 0`, then the number
of these vectors is at most `trace F`. -/
theorem card_le_trace (F : Matrix ι ι ℚ) (hF : Fᵀ = F) (hF2 : F * F = F)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (v : κ → ι → ℚ) (c : ℚ) (hc : 0 < c)
    (hv : ∀ a b, v a ⬝ᵥ v b = if a = b then c else 0) (hFv : ∀ a, F *ᵥ v a = v a) :
    (Fintype.card κ : ℚ) ≤ F.trace := by
  let V : Matrix ι κ ℚ := Matrix.of fun i a => v a i
  have hVV : Vᵀ * V = c • (1 : Matrix κ κ ℚ) := by
    ext a b
    have h := hv a b
    simp only [dotProduct] at h
    rw [mul_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
    simp only [V, transpose_apply, of_apply]
    rw [h]
    split_ifs <;> simp
  have hFV : F * V = V := by
    ext i a
    have h := congrFun (hFv a) i
    simp only [mulVec, dotProduct] at h
    rw [mul_apply]
    simp only [V, of_apply]
    exact h
  -- the projection onto the span of the vectors
  let G : Matrix ι ι ℚ := c⁻¹ • (V * Vᵀ)
  have hFG : F * G = G := by
    show F * (c⁻¹ • (V * Vᵀ)) = c⁻¹ • (V * Vᵀ)
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hFV]
  have hGt : Gᵀ = G := by
    show (c⁻¹ • (V * Vᵀ))ᵀ = c⁻¹ • (V * Vᵀ)
    rw [transpose_smul, transpose_mul, transpose_transpose]
  have hGF : G * F = G := by
    have h := congrArg transpose hFG
    rwa [transpose_mul, hF, hGt] at h
  have hGG : G * G = G := by
    have h : V * Vᵀ * (V * Vᵀ) = c • (V * Vᵀ) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hVV, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul]
    show (c⁻¹ • (V * Vᵀ)) * (c⁻¹ • (V * Vᵀ)) = c⁻¹ • (V * Vᵀ)
    rw [Matrix.smul_mul, Matrix.mul_smul, h, smul_smul c⁻¹ c, inv_mul_cancel₀ hc.ne', one_smul]
  have htrG : G.trace = (Fintype.card κ : ℚ) := by
    show (c⁻¹ • (V * Vᵀ)).trace = _
    rw [trace_smul, trace_mul_comm, hVV, trace_smul, trace_one, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have h := trace_transpose_mul_self_nonneg (F - G)
  have e : (F - G)ᵀ * (F - G) = F - G := by
    rw [transpose_sub, hF, hGt, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hF2, hFG, hGF,
      hGG, sub_self, sub_zero]
  rw [e, trace_sub, htrG] at h
  linarith

lemma skew_dot {S : Matrix ι ι ℚ} (hS : Sᵀ = -S) (u w : ι → ℚ) :
    (S *ᵥ u) ⬝ᵥ w = -(u ⬝ᵥ (S *ᵥ w)) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hS, neg_mulVec, neg_dotProduct, neg_neg]

/-- A symmetric idempotent matrix `F ≠ 0` that commutes with `k` skew matrices, which anticommute
pairwise and have the square `-1` on the space of `F`, has a trace of at least `k + 1`. -/
theorem succ_card_le_trace (F : Matrix ι ι ℚ) (hF : Fᵀ = F) (hF2 : F * F = F) (hF0 : F ≠ 0)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (S : κ → Matrix ι ι ℚ)
    (hS : ∀ a, (S a)ᵀ = -S a) (hS2 : ∀ a, S a * S a * F = -F)
    (hSS : ∀ a b, a ≠ b → S a * S b = -(S b * S a)) (hSF : ∀ a, S a * F = F * S a) :
    ((Fintype.card κ + 1 : ℕ) : ℚ) ≤ F.trace := by
  -- a vector w ≠ 0 with F w = w
  obtain ⟨i0, j0, hij⟩ : ∃ i j, F i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hF0 (by ext i j; exact h i j)
  let w : ι → ℚ := fun i => F i j0
  have hFw : F *ᵥ w = w := by
    funext i
    have h := congrFun (congrFun hF2 i) j0
    rw [mul_apply] at h
    exact h
  have hc : 0 < w ⬝ᵥ w :=
    Finset.sum_pos' (fun i _ => mul_self_nonneg (w i))
      ⟨i0, Finset.mem_univ _, mul_self_pos.2 hij⟩
  have hSw : ∀ a, S a *ᵥ (S a *ᵥ w) = -w := by
    intro a
    rw [mulVec_mulVec]
    conv_lhs => rw [← hFw]
    rw [mulVec_mulVec, hS2 a, neg_mulVec, hFw]
  have h0 : ∀ a, w ⬝ᵥ (S a *ᵥ w) = 0 := by
    intro a
    have h1 := skew_dot (hS a) w w
    rw [dotProduct_comm] at h1
    linarith
  have h1 : ∀ a b, (S a *ᵥ w) ⬝ᵥ (S b *ᵥ w) = if a = b then w ⬝ᵥ w else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, skew_dot (hS a), hSw, dotProduct_neg, neg_neg]
    · rw [if_neg hab]
      have e1 := skew_dot (hS a) w (S b *ᵥ w)
      have e2 := skew_dot (hS b) w (S a *ᵥ w)
      rw [mulVec_mulVec] at e1 e2
      rw [hSS a b hab, neg_mulVec, dotProduct_neg, neg_neg] at e1
      rw [dotProduct_comm] at e2
      linarith
  let v : Option κ → ι → ℚ := fun a => a.elim w (fun a => S a *ᵥ w)
  have key := card_le_trace F hF hF2 v (w ⬝ᵥ w) hc ?_ ?_
  · rwa [Fintype.card_option] at key
  · intro a b
    cases a with
    | none =>
      cases b with
      | none => simp [v]
      | some b =>
        show w ⬝ᵥ (S b *ᵥ w) = _
        rw [h0 b]; simp
    | some a =>
      cases b with
      | none =>
        show (S a *ᵥ w) ⬝ᵥ w = _
        rw [dotProduct_comm, h0 a]; simp
      | some b =>
        show (S a *ᵥ w) ⬝ᵥ (S b *ᵥ w) = _
        rw [h1 a b]
        simp
  · intro a
    cases a with
    | none => exact hFw
    | some a =>
      show F *ᵥ (S a *ᵥ w) = S a *ᵥ w
      rw [mulVec_mulVec, ← hSF a, ← mulVec_mulVec, hFw]

/-- The form in which the bound is used. `Q 1, ..., Q (8q+4)` are skew, anticommute pairwise and have
the square `-1`. `E` is a symmetric idempotent matrix with `trace E ≠ 0` that commutes with them, and
`Y_a` are `m` further skew matrices that commute with `E`, anticommute with the `Q i` and with each
other, and have the square `-1` on the space of `E`. Then `m + 5 ≤ trace E / 16^q`. -/
theorem trace_bound (q : ℕ) (Q : ℕ → Matrix ι ι ℚ) (hQ : CliffordFamily Q (8 * q + 4))
    (E : Matrix ι ι ℚ) (hE : Eᵀ = E) (hE2 : E * E = E) (hE0 : E.trace ≠ 0)
    (hEQ : ∀ i, 1 ≤ i → i ≤ 8 * q + 4 → E * Q i = Q i * E)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (Y : κ → Matrix ι ι ℚ)
    (hY : ∀ a, (Y a)ᵀ = -Y a) (hY2 : ∀ a, Y a * Y a * E = -E)
    (hYY : ∀ a b, a ≠ b → Y a * Y b = -(Y b * Y a)) (hYE : ∀ a, Y a * E = E * Y a)
    (hYQ : ∀ a i, 1 ≤ i → i ≤ 8 * q + 4 → Y a * Q i = -(Q i * Y a)) :
    ((Fintype.card κ + 5 : ℕ) : ℚ) ≤ E.trace / 16 ^ q := by
  obtain ⟨e1, e2, -, -⟩ := eidem_c Q (8 * q + 4) q hQ (by omega)
  have hc : E * eQ Q q = eQ Q q * E :=
    (eidem_commute Q (8 * q + 4) E hEQ).2.2.1 q (by omega)
  have hsi := sym_idem_mul ⟨hE, hE2⟩ ⟨e1, e2⟩ hc
  have htr := eQ_trace_mul Q (8 * q + 4) hQ E hEQ q (by omega)
  have hF0 : E * eQ Q q ≠ 0 := by
    intro h
    rw [h, trace_zero] at htr
    have h16 : (16 : ℚ) ^ q ≠ 0 := by positivity
    exact hE0 ((div_eq_zero_iff.1 htr.symm).resolve_right h16)
  let S : Fin 4 ⊕ κ → Matrix ι ι ℚ := Sum.elim (fun i => Q (8 * q + 1 + (i : ℕ))) Y
  have key := succ_card_le_trace (E * eQ Q q) hsi.1 hsi.2 hF0 S ?_ ?_ ?_ ?_
  · rw [htr] at key
    have hcard : Fintype.card (Fin 4 ⊕ κ) + 1 = Fintype.card κ + 5 := by
      rw [Fintype.card_sum, Fintype.card_fin]; omega
    rwa [hcard] at key
  · rintro (i | a)
    · exact (hQ.1 _ (by omega) (by omega)).1
    · exact hY a
  · rintro (i | a)
    · show Q (8 * q + 1 + (i : ℕ)) * Q (8 * q + 1 + (i : ℕ)) * _ = _
      rw [(hQ.1 _ (by omega) (by omega)).2, Matrix.neg_mul, Matrix.one_mul]
    · show Y a * Y a * (E * eQ Q q) = _
      rw [← Matrix.mul_assoc, hY2 a, Matrix.neg_mul]
  · rintro (i | a) (j | b) hab
    · refine hQ.2 _ _ (by omega) (by omega) (by omega) (by omega) ?_
      intro h
      exact hab (congrArg Sum.inl (Fin.ext (by omega)))
    · show Q (8 * q + 1 + (i : ℕ)) * Y b = -(Y b * Q (8 * q + 1 + (i : ℕ)))
      rw [hYQ b _ (by omega) (by omega), neg_neg]
    · exact hYQ a _ (by omega) (by omega)
    · exact hYY a b (fun h => hab (congrArg Sum.inr h))
  · rintro (i | a)
    · show Q (8 * q + 1 + (i : ℕ)) * (E * eQ Q q) = E * eQ Q q * Q (8 * q + 1 + (i : ℕ))
      rw [← Matrix.mul_assoc, ← hEQ _ (by omega) (by omega), Matrix.mul_assoc, Matrix.mul_assoc,
        eQ_commute_Q Q (8 * q + 4) q hQ _ (by omega) (by omega)]
    · show Y a * (E * eQ Q q) = E * eQ Q q * Y a
      rw [← Matrix.mul_assoc, hYE a, Matrix.mul_assoc, Matrix.mul_assoc,
        eQ_commute_anti Q q (Y a) (fun i h1 h2 => hYQ a i h1 (by omega))]

end OD4.FiveQ
