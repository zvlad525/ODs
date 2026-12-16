import OD3.Lattice.Basic

/-!
# The orthogonal planes lemma

The space `V` of the lemma is a subspace `F` of ℚ^ι with the standard inner product, and the
linear map `ζ` of `V` is given by a matrix `ζ` that maps `F` into itself. The hypotheses
(symmetric or skew, `ζ² = ±d`) are only required on `F`.

The proof: `F` is the orthogonal sum of planes spanned by `w_i` and `ζ w_i`
(`planes_core`, by induction on the dimension), and the Gram matrix of the basis
`w_1, ζ w_1, …, w_k, ζ w_k` is block diagonal with the blocks `[[x_i, y_i], [y_i, d x_i]]`.
The family is indexed by `Fin 2 × Fin k`.
-/

open Matrix

namespace OD3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the doubled family: `(0, i) ↦ w i` and `(1, i) ↦ ζ (w i)` -/
def dbl (ζ : Matrix ι ι ℚ) {k : ℕ} (w : Fin k → ι → ℚ) : Fin 2 × Fin k → ι → ℚ :=
  fun p => if p.1 = 0 then w p.2 else ζ *ᵥ w p.2

lemma dotProduct_self_pos {w : ι → ℚ} (hw : w ≠ 0) : 0 < w ⬝ᵥ w := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra h; push Not at h; exact hw (funext h)
  have h1 : w i * w i ≤ w ⬝ᵥ w :=
    Finset.single_le_sum (f := fun j => w j * w j) (fun j _ => mul_self_nonneg (w j))
      (Finset.mem_univ i)
  have h2 : 0 < w i * w i := mul_self_pos.2 hi
  linarith

/-- A family whose Gram matrix is invertible is linearly independent. -/
lemma linIndep_of_gram_det_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ] (v : κ → ι → ℚ)
    (h : (gram v).det ≠ 0) : LinearIndependent ℚ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : gram v *ᵥ c = 0 := by
    ext i
    simp only [mulVec, dotProduct, gram, of_apply, Pi.zero_apply]
    have : v i ⬝ᵥ (∑ l, c l • v l) = 0 := by rw [hc]; simp
    rw [dotProduct_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dotProduct_smul, smul_eq_mul, mul_comm]
    rfl
  have := Matrix.eq_zero_of_mulVec_eq_zero h h0
  exact fun i => congrFun this i

lemma planes_core (ζ : Matrix ι ι ℚ) (d σ : ℚ) (hσ : σ * σ = 1) :
    ∀ (m : ℕ) (F : Submodule ℚ (ι → ℚ)), Module.finrank ℚ F = m →
    (∀ u ∈ F, ζ *ᵥ u ∈ F) →
    (∀ u ∈ F, ∀ v ∈ F, (ζ *ᵥ u) ⬝ᵥ v = σ * (u ⬝ᵥ (ζ *ᵥ v))) →
    (∀ u ∈ F, ζ *ᵥ (ζ *ᵥ u) = (σ * d) • u) →
    (∀ w ∈ F, w ≠ 0 → d * (w ⬝ᵥ w) ^ 2 - (w ⬝ᵥ (ζ *ᵥ w)) ^ 2 ≠ 0) →
    ∃ (k : ℕ) (w : Fin k → ι → ℚ), (∀ i, w i ∈ F) ∧ (∀ i, w i ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ a b : Fin 2, dbl ζ w (a, i) ⬝ᵥ dbl ζ w (b, j) = 0) ∧
      ∀ u ∈ F, u ∈ Submodule.span ℚ (Set.range (dbl ζ w)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro F hm hmap hsg hsq hdisc
  by_cases hF : F = ⊥
  · subst hF
    refine ⟨0, finZeroElim, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun u hu => ?_⟩
    rw [Submodule.mem_bot] at hu; rw [hu]; exact Submodule.zero_mem _
  obtain ⟨w0, hw0F, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF
  -- the complement F'
  let F' : Submodule ℚ (ι → ℚ) :=
    { carrier := {u | u ∈ F ∧ u ⬝ᵥ w0 = 0 ∧ u ⬝ᵥ (ζ *ᵥ w0) = 0}
      add_mem' := fun {a b} ha hb => ⟨F.add_mem ha.1 hb.1, by rw [add_dotProduct, ha.2.1, hb.2.1,
        add_zero], by rw [add_dotProduct, ha.2.2, hb.2.2, add_zero]⟩
      zero_mem' := ⟨F.zero_mem, by simp, by simp⟩
      smul_mem' := fun c {a} ha => ⟨F.smul_mem c ha.1, by rw [smul_dotProduct, ha.2.1, smul_zero],
        by rw [smul_dotProduct, ha.2.2, smul_zero]⟩ }
  have hF'F : F' ≤ F := fun u hu => hu.1
  have hz : (ζ *ᵥ w0) ⬝ᵥ (ζ *ᵥ w0) = d * (w0 ⬝ᵥ w0) := by
    rw [hsg w0 hw0F _ (hmap w0 hw0F), hsq w0 hw0F, dotProduct_smul, smul_eq_mul, ← mul_assoc,
      ← mul_assoc, hσ, one_mul]
  have hmap' : ∀ u ∈ F', ζ *ᵥ u ∈ F' := by
    intro u hu
    refine ⟨hmap u hu.1, ?_, ?_⟩
    · rw [hsg u hu.1 w0 hw0F, dotProduct_comm u, ← dotProduct_comm, hu.2.2, mul_zero]
    · rw [hsg u hu.1 _ (hmap w0 hw0F), hsq w0 hw0F, dotProduct_smul, hu.2.1, smul_zero, mul_zero]
  have hlt : Module.finrank ℚ F' < m := by
    rw [← hm]
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne hF'F fun h => ?_
    have : w0 ∈ F' := h ▸ hw0F
    exact (dotProduct_self_pos hw0).ne' this.2.1
  obtain ⟨k', w', hw'F, hw'0, hw'orth, hw'span⟩ := ih _ hlt F' rfl hmap'
    (fun u hu v hv => hsg u (hF'F hu) v (hF'F hv)) (fun u hu => hsq u (hF'F hu))
    (fun w hw hw0' => hdisc w (hF'F hw) hw0')
  -- every vector of the planes of w' is orthogonal to w0 and ζ w0
  have horth0 : ∀ i (a : Fin 2), dbl ζ w' (a, i) ∈ F' := by
    intro i a
    by_cases ha : a = 0
    · simp only [dbl, ha, if_true]; exact hw'F i
    · simp only [dbl, ha, if_false]; exact hmap' _ (hw'F i)
  let w : Fin (k' + 1) → ι → ℚ := Fin.cons w0 w'
  refine ⟨k' + 1, w, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hw0F
    · exact hF'F (hw'F i)
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hw0
    · exact hw'0 i
  · -- orthogonality of different planes
    have key : ∀ (i : Fin k') (a b : Fin 2), dbl ζ w (a, 0) ⬝ᵥ dbl ζ w (b, i.succ) = 0 := by
      intro i a b
      have hb := horth0 i b
      have e2 : dbl ζ w (b, i.succ) = dbl ζ w' (b, i) := by simp [dbl, w]
      rw [e2]
      by_cases ha : a = 0
      · simp only [dbl, w, ha, if_true, Fin.cons_zero]
        rw [dotProduct_comm]; exact hb.2.1
      · simp only [dbl, w, ha, if_false, Fin.cons_zero]
        rw [dotProduct_comm]; exact hb.2.2
    intro i j hij a b
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => exact key j a b
    | succ i =>
      induction j using Fin.cases with
      | zero => rw [dotProduct_comm]; exact key i b a
      | succ j =>
        have e1 : dbl ζ w (a, i.succ) = dbl ζ w' (a, i) := by simp [dbl, w]
        have e2 : dbl ζ w (b, j.succ) = dbl ζ w' (b, j) := by simp [dbl, w]
        rw [e1, e2]
        exact hw'orth i j (fun h => hij (by rw [h])) a b
  · -- spanning
    intro u hu
    set x := w0 ⬝ᵥ w0
    set y := w0 ⬝ᵥ (ζ *ᵥ w0)
    set α := u ⬝ᵥ w0
    set β := u ⬝ᵥ (ζ *ᵥ w0)
    have hΔ : d * x ^ 2 - y ^ 2 ≠ 0 := hdisc w0 hw0F hw0
    have hyx : (ζ *ᵥ w0) ⬝ᵥ w0 = y := dotProduct_comm _ _
    set a := (α * (d * x) - β * y) / (d * x ^ 2 - y ^ 2)
    set b := (β * x - α * y) / (d * x ^ 2 - y ^ 2)
    have hu' : u - a • w0 - b • (ζ *ᵥ w0) ∈ F' := by
      refine ⟨F.sub_mem (F.sub_mem hu (F.smul_mem _ hw0F)) (F.smul_mem _ (hmap w0 hw0F)), ?_, ?_⟩
      · rw [sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, hyx]
        simp only [smul_eq_mul, a, b]
        field_simp
        ring
      · rw [sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, hz]
        simp only [smul_eq_mul, a, b]
        field_simp
        ring
    have hsub : Submodule.span ℚ (Set.range (dbl ζ w')) ≤ Submodule.span ℚ (Set.range (dbl ζ w)) := by
      apply Submodule.span_mono
      rintro _ ⟨⟨c, i⟩, rfl⟩
      exact ⟨(c, i.succ), by simp [dbl, w]⟩
    have h1 : w0 ∈ Submodule.span ℚ (Set.range (dbl ζ w)) :=
      Submodule.subset_span ⟨(0, 0), by simp [dbl, w]⟩
    have h2 : ζ *ᵥ w0 ∈ Submodule.span ℚ (Set.range (dbl ζ w)) :=
      Submodule.subset_span ⟨(1, 0), by simp [dbl, w]⟩
    have h3 := hsub (hw'span _ hu')
    have : u = (u - a • w0 - b • (ζ *ᵥ w0)) + a • w0 + b • (ζ *ᵥ w0) := by abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.add_mem _ h3 (Submodule.smul_mem _ _ h1))
      (Submodule.smul_mem _ _ h2)

/-- The Gram matrix of the doubled family is block diagonal. -/
lemma gram_dbl (ζ : Matrix ι ι ℚ) (d σ : ℚ) (hσ : σ * σ = 1) (F : Submodule ℚ (ι → ℚ))
    (hmap : ∀ u ∈ F, ζ *ᵥ u ∈ F)
    (hsg : ∀ u ∈ F, ∀ v ∈ F, (ζ *ᵥ u) ⬝ᵥ v = σ * (u ⬝ᵥ (ζ *ᵥ v)))
    (hsq : ∀ u ∈ F, ζ *ᵥ (ζ *ᵥ u) = (σ * d) • u)
    {k : ℕ} (w : Fin k → ι → ℚ) (hwF : ∀ i, w i ∈ F)
    (horth : ∀ i j, i ≠ j → ∀ a b : Fin 2, dbl ζ w (a, i) ⬝ᵥ dbl ζ w (b, j) = 0) :
    (gram (dbl ζ w)).det =
      ∏ i, (d * (w i ⬝ᵥ w i) ^ 2 - (w i ⬝ᵥ (ζ *ᵥ w i)) ^ 2) := by
  have hz : ∀ i, (ζ *ᵥ w i) ⬝ᵥ (ζ *ᵥ w i) = d * (w i ⬝ᵥ w i) := by
    intro i
    rw [hsg _ (hwF i) _ (hmap _ (hwF i)), hsq _ (hwF i), dotProduct_smul, smul_eq_mul,
      ← mul_assoc, ← mul_assoc, hσ, one_mul]
  have hg : gram (dbl ζ w) = blockDiagonal fun i =>
      !![w i ⬝ᵥ w i, w i ⬝ᵥ (ζ *ᵥ w i); w i ⬝ᵥ (ζ *ᵥ w i), d * (w i ⬝ᵥ w i)] := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [blockDiagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      fin_cases a <;> fin_cases b <;> simp [gram, dbl, hz, dotProduct_comm]
    · rw [if_neg hij]
      exact horth i j hij a b
  rw [hg, det_blockDiagonal]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [det_fin_two_of]
  ring

/-- The orthogonal planes lemma, part (a). -/
theorem planes2_a (F : Submodule ℚ (ι → ℚ)) (ζ : Matrix ι ι ℚ) (d : ℚ) (_hd : 0 < d)
    (hns : ¬ ∃ r : ℚ, r ^ 2 = d)
    (hmap : ∀ u ∈ F, ζ *ᵥ u ∈ F)
    (hsym : ∀ u ∈ F, ∀ v ∈ F, (ζ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (ζ *ᵥ v))
    (hsq : ∀ u ∈ F, ζ *ᵥ (ζ *ᵥ u) = d • u) :
    ∃ (k : ℕ) (w : Fin 2 × Fin k → ι → ℚ) (x y : Fin k → ℚ),
      Module.finrank ℚ F = 2 * k ∧ IsBasisOf F w ∧ (∀ i, x i ≠ 0) ∧
      (gram w).det = ∏ i, (d * x i ^ 2 - y i ^ 2) := by
  have hsg : ∀ u ∈ F, ∀ v ∈ F, (ζ *ᵥ u) ⬝ᵥ v = 1 * (u ⬝ᵥ (ζ *ᵥ v)) := by
    intro u hu v hv; rw [one_mul]; exact hsym u hu v hv
  have hsq' : ∀ u ∈ F, ζ *ᵥ (ζ *ᵥ u) = (1 * d) • u := by
    intro u hu; rw [one_mul]; exact hsq u hu
  have hdisc : ∀ w ∈ F, w ≠ 0 → d * (w ⬝ᵥ w) ^ 2 - (w ⬝ᵥ (ζ *ᵥ w)) ^ 2 ≠ 0 := by
    intro w _ hw h
    apply hns
    have hx := dotProduct_self_pos hw
    refine ⟨(w ⬝ᵥ (ζ *ᵥ w)) / (w ⬝ᵥ w), ?_⟩
    field_simp
    linarith
  obtain ⟨k, w, hwF, hw0, horth, hspan⟩ :=
    planes_core ζ d 1 (by norm_num) _ F rfl hmap hsg hsq' hdisc
  have hdet := gram_dbl ζ d 1 (by norm_num) F hmap hsg hsq' w hwF horth
  have hne : (gram (dbl ζ w)).det ≠ 0 := by
    rw [hdet, Finset.prod_ne_zero_iff]
    exact fun i _ => hdisc (w i) (hwF i) (hw0 i)
  have hli := linIndep_of_gram_det_ne_zero _ hne
  have hbasis : IsBasisOf F (dbl ζ w) := by
    refine ⟨hli, le_antisymm ?_ (fun u hu => hspan u hu)⟩
    rw [Submodule.span_le]
    rintro _ ⟨⟨a, i⟩, rfl⟩
    by_cases ha : a = 0
    · simp only [dbl, ha, if_true]; exact hwF i
    · simp only [dbl, ha, if_false]; exact hmap _ (hwF i)
  refine ⟨k, dbl ζ w, fun i => w i ⬝ᵥ w i, fun i => w i ⬝ᵥ (ζ *ᵥ w i), ?_, hbasis,
    fun i => (dotProduct_self_pos (hw0 i)).ne', hdet⟩
  have := finrank_span_eq_card hli
  rw [hbasis.2] at this
  rw [this]
  simp [Fintype.card_prod]

/-- The orthogonal planes lemma, part (b). -/
theorem planes2_b (F : Submodule ℚ (ι → ℚ)) (ζ : Matrix ι ι ℚ) (d : ℚ) (hd : 0 < d)
    (hmap : ∀ u ∈ F, ζ *ᵥ u ∈ F)
    (hskew : ∀ u ∈ F, ∀ v ∈ F, (ζ *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ (ζ *ᵥ v)))
    (hsq : ∀ u ∈ F, ζ *ᵥ (ζ *ᵥ u) = (-d) • u) :
    ∃ k : ℕ, Module.finrank ℚ F = 2 * k ∧
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (w : κ → ι → ℚ), IsBasisOf F w →
        ∃ c : ℚ, c ≠ 0 ∧ (gram w).det = d ^ k * c ^ 2 := by
  have hsg : ∀ u ∈ F, ∀ v ∈ F, (ζ *ᵥ u) ⬝ᵥ v = (-1) * (u ⬝ᵥ (ζ *ᵥ v)) := by
    intro u hu v hv; rw [neg_one_mul]; exact hskew u hu v hv
  have hsq' : ∀ u ∈ F, ζ *ᵥ (ζ *ᵥ u) = ((-1) * d) • u := by
    intro u hu; rw [neg_one_mul]; exact hsq u hu
  have hy0 : ∀ w ∈ F, w ⬝ᵥ (ζ *ᵥ w) = 0 := by
    intro w hw
    have h := hskew w hw w hw
    rw [dotProduct_comm] at h
    linarith
  have hdisc : ∀ w ∈ F, w ≠ 0 → d * (w ⬝ᵥ w) ^ 2 - (w ⬝ᵥ (ζ *ᵥ w)) ^ 2 ≠ 0 := by
    intro w hw hw0 h
    rw [hy0 w hw] at h
    have hx := dotProduct_self_pos hw0
    have : 0 < d * (w ⬝ᵥ w) ^ 2 := mul_pos hd (pow_pos hx 2)
    nlinarith
  obtain ⟨k, w, hwF, hw0, horth, hspan⟩ :=
    planes_core ζ d (-1) (by norm_num) _ F rfl hmap hsg hsq' hdisc
  have hdet := gram_dbl ζ d (-1) (by norm_num) F hmap hsg hsq' w hwF horth
  have hne : (gram (dbl ζ w)).det ≠ 0 := by
    rw [hdet, Finset.prod_ne_zero_iff]
    exact fun i _ => hdisc (w i) (hwF i) (hw0 i)
  have hli := linIndep_of_gram_det_ne_zero _ hne
  have hbasis : IsBasisOf F (dbl ζ w) := by
    refine ⟨hli, le_antisymm ?_ (fun u hu => hspan u hu)⟩
    rw [Submodule.span_le]
    rintro _ ⟨⟨a, i⟩, rfl⟩
    by_cases ha : a = 0
    · simp only [dbl, ha, if_true]; exact hwF i
    · simp only [dbl, ha, if_false]; exact hmap _ (hwF i)
  have hk : Module.finrank ℚ F = 2 * k := by
    have := finrank_span_eq_card hli
    rw [hbasis.2] at this
    rw [this]
    simp [Fintype.card_prod]
  refine ⟨k, hk, fun {κ} _ _ u hu => ?_⟩
  obtain ⟨c, hc, hcu⟩ := gram_det_basis_change hbasis hu
  have hdet' : (gram (dbl ζ w)).det = d ^ k * (∏ i, (w i ⬝ᵥ w i)) ^ 2 := by
    rw [hdet]
    simp only [hy0 _ (hwF _), sq, mul_zero, sub_zero]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    try ring
  refine ⟨c * ∏ i, (w i ⬝ᵥ w i), mul_ne_zero hc
    (Finset.prod_ne_zero_iff.2 fun i _ => (dotProduct_self_pos (hw0 i)).ne'), ?_⟩
  rw [hcu, hdet']
  ring

end OD3
