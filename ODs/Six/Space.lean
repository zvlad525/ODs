import ODs.Six.L8

/-!
# Orthogonal bases of `F_P` of any dimension, and the trace formula
-/

open Matrix Finset

namespace ODs

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma orth_cons {d : ℕ} (w : ι → ℚ) (b : Fin d → ι → ℚ) (hw : w ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hwb : ∀ i, w ⬝ᵥ b i = 0) (horth : ∀ i j, i ≠ j → b i ⬝ᵥ b j = 0) :
    LinearIndependent ℚ (Fin.cons w b : Fin (d + 1) → ι → ℚ) := by
  refine orth_linInd _ (fun i => ?_) (fun i j hij => ?_)
  · refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hw
    · simpa using hb i
  · induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => simpa using hwb j
    | succ i =>
      induction j using Fin.cases with
      | zero => simp only [Fin.cons_succ, Fin.cons_zero]; rw [dotProduct_comm]; exact hwb i
      | succ j =>
        simp only [Fin.cons_succ]
        exact horth i j (fun h => hij (by rw [h]))

/-- a vector orthogonal to an orthogonal family that does not span `W` -/
lemma ob_extend {W : Submodule ℚ (ι → ℚ)} {d : ℕ} (b : Fin d → ι → ℚ) (hbW : ∀ i, b i ∈ W)
    (hb : ∀ i, b i ≠ 0) (horth : ∀ i j, i ≠ j → b i ⬝ᵥ b j = 0)
    (hd : d < Module.finrank ℚ W) :
    ∃ w ∈ W, w ≠ 0 ∧ ∀ i, w ⬝ᵥ b i = 0 := by
  have hli : LinearIndependent ℚ b := orth_linInd b hb horth
  have hlt : Submodule.span ℚ (Set.range b) < W := by
    refine lt_of_le_of_ne (by rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hbW i) ?_
    intro h
    have := finrank_span_eq_card hli
    rw [h, Fintype.card_fin] at this
    omega
  obtain ⟨x, hxW, hx⟩ := SetLike.exists_of_lt hlt
  refine ⟨x - ∑ i, (x ⬝ᵥ b i / (b i ⬝ᵥ b i)) • b i,
    W.sub_mem hxW (W.sum_mem (fun i _ => W.smul_mem _ (hbW i))), fun h0 => hx ?_, fun j => ?_⟩
  · rw [sub_eq_zero.mp h0]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  · rw [sub_dotProduct, sum_dotProduct, Finset.sum_eq_single j (fun i _ hij => by
      rw [smul_dotProduct, horth i j hij, smul_zero]) (fun h => absurd (Finset.mem_univ j) h),
      smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ (dot_self_ne_zero (hb j)), sub_self]

/-- the expansion in an orthogonal basis -/
lemma orth_expand {W : Submodule ℚ (ι → ℚ)} {d : ℕ} (hW : Module.finrank ℚ W = d)
    (b : Fin d → ι → ℚ) (hbW : ∀ i, b i ∈ W) (hb : ∀ i, b i ≠ 0)
    (horth : ∀ i j, i ≠ j → b i ⬝ᵥ b j = 0) {v : ι → ℚ} (hv : v ∈ W) :
    v = ∑ i, (v ⬝ᵥ b i / (b i ⬝ᵥ b i)) • b i := by
  set w := v - ∑ i, (v ⬝ᵥ b i / (b i ⬝ᵥ b i)) • b i with hwdef
  have hwb : ∀ j, w ⬝ᵥ b j = 0 := by
    intro j
    rw [hwdef, sub_dotProduct, sum_dotProduct, Finset.sum_eq_single j (fun i _ hij => by
      rw [smul_dotProduct, horth i j hij, smul_zero]) (fun h => absurd (Finset.mem_univ j) h),
      smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ (dot_self_ne_zero (hb j)), sub_self]
  by_contra hne
  have hw0 : w ≠ 0 := fun h => hne (sub_eq_zero.mp h)
  have hwW : w ∈ W := W.sub_mem hv (W.sum_mem (fun i _ => W.smul_mem _ (hbW i)))
  have hli := orth_cons w b hw0 hb hwb horth
  have hspan : Submodule.span ℚ (Set.range (Fin.cons w b : Fin (d + 1) → ι → ℚ)) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hwW
    · simpa using hbW i
  have := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hli, Fintype.card_fin, hW] at this
  omega

end General

namespace Set53

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

/-- the trace of an equivariant matrix in `P × P` in an orthogonal basis of `F_P` -/
theorem trace_obd {P : Finset ι} (hP : S.IsUnion P) {d : ℕ}
    (hd : Module.finrank ℚ (S.Fsp P) = d) {X : Matrix ι ι ℚ} (hE : S.IsEquiv X)
    (hX : X * ind P = X) (b : Fin d → ι → ℚ) (hbW : ∀ i, b i ∈ S.Fsp P) (hb : ∀ i, b i ≠ 0)
    (horth : ∀ i j, i ≠ j → b i ⬝ᵥ b j = 0) :
    X.trace / 8 = ∑ i, (b i ⬝ᵥ X *ᵥ b i) / (b i ⬝ᵥ b i) := by
  rw [← S.trace_mul_e hE]
  set E := S.e * ind P with hEdef
  have hXE : X * S.e = X * E := by
    calc X * S.e = X * ind P * S.e := by rw [hX]
      _ = X * (ind P * S.e) := Matrix.mul_assoc _ _ _
      _ = X * E := by rw [hEdef, S.e_ind_comm hP]
  have hEs : Eᵀ = E := S.e_ind_symm hP
  have hcol : ∀ m, (fun k => E k m) = ∑ i, (b i m / (b i ⬝ᵥ b i)) • b i := by
    intro m
    have hmem : (fun k => E k m) ∈ S.Fsp P := by
      have := S.eind_mem hP (Pi.single m 1)
      rwa [mulVec_single_one] at this
    have hdt : ∀ w ∈ S.Fsp P, (fun k => E k m) ⬝ᵥ w = w m := by
      intro w hw
      have h1 : (fun k => E k m) ⬝ᵥ w = (Eᵀ *ᵥ w) m := by
        simp only [dotProduct, mulVec, transpose_apply]
      rw [h1, hEs, S.eind_fix hw]
    conv_lhs => rw [orth_expand hd b hbW hb horth hmem]
    exact Finset.sum_congr rfl (fun i _ => by rw [hdt _ (hbW i)])
  rw [hXE, Matrix.trace]
  simp only [Matrix.diag, mul_apply]
  have hm : ∀ m, ∑ k, X m k * E k m = ∑ i, b i m / (b i ⬝ᵥ b i) * (X *ᵥ b i) m := by
    intro m
    have := congrFun (congrArg (fun w => X *ᵥ w) (hcol m)) m
    simp only [mulVec_sum, mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    rfl
  rw [Finset.sum_congr rfl (fun m _ => hm m), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [dotProduct, Finset.sum_div]
  exact Finset.sum_congr rfl (fun m _ => by ring)

lemma finrank_card {P : Finset ι} (hP : S.IsUnion P) {m : ℕ} (h : P.card = 8 * m) :
    Module.finrank ℚ (S.Fsp P) = m := by
  have := S.finrank_Fsp hP
  rw [h] at this
  exact_mod_cast (show (Module.finrank ℚ (S.Fsp P) : ℚ) = m by rw [this]; push_cast; ring)

end

end Set53
end ODs
