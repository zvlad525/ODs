import ODs.Six.Parity6

/-!
# The lemma on blocks of dimension `8`
-/

open Matrix Finset

namespace ODs
namespace Set53

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

lemma not_isSquare_of {n : ℕ} (h : ∀ r ≤ n, r * r ≠ n) : ¬ IsSquare n := by
  rintro ⟨r, hr⟩
  have hle : r ≤ n := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · omega
    · nlinarith
  exact h r hle hr.symm

lemma rat_sq_ne {n : ℕ} (hn : ∀ r ≤ n, r * r ≠ n) (q : ℚ) : q * q ≠ n := by
  intro h
  exact not_isSquare_of hn (Rat.isSquare_natCast_iff.mp ⟨q, h.symm⟩)

lemma dot_mulVec_Zm (P Q : Finset ι) (v w : ι → ℚ) :
    (S.Zm P Q *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (S.Zm Q P *ᵥ w) := by
  rw [S.Zm_symm P Q, dotProduct_mulVec, vecMul_transpose]

/-- `κ_TQ = 8 x_TQ` -/
lemma kap_eight {t : ι} (h8 : (S.blk t).card = 8) (q : ι) :
    S.kap (S.blk t) (S.blk q) = 8 * S.wt t (S.blk q) := by
  unfold kap
  rw [Finset.sum_congr rfl (fun j hj => S.wt_const (S.isUnion_blk t) h8 (S.isUnion_blk q) hj
    (S.self_mem_blk t)), Finset.sum_const, h8, smul_eq_mul]

/-- `C_TQ C_TQᵀ = x_TQ I_T` (part (b) of the row weight lemma) as an `ι × ι` matrix -/
lemma Xi_eight {t : ι} (h8 : (S.blk t).card = 8) {Q : Finset ι} (hQ : S.IsUnion Q) :
    S.Xi (S.blk t) Q = (S.wt t Q : ℚ) • ind (S.blk t) := by
  have hn := S.norm_scalar (S.isUnion_blk t) h8 hQ ⟨t, S.self_mem_blk t⟩
  ext j k
  rw [Xi_apply, Matrix.smul_apply, ind_apply]
  by_cases hj : j ∈ S.blk t
  · by_cases hk : k ∈ S.blk t
    · have e := congrFun (congrFun hn ⟨j, hj⟩) ⟨k, hk⟩
      have lhs : (sub S.C (S.blk t) Q * (sub S.C (S.blk t) Q)ᵀ) ⟨j, hj⟩ ⟨k, hk⟩ =
          ∑ m : Q, S.C j m.1 * S.C k m.1 := by rw [mul_apply]; rfl
      have rhs : ((S.wt t Q : ℤ) • (1 : Matrix (S.blk t) (S.blk t) ℤ)) ⟨j, hj⟩ ⟨k, hk⟩ =
          if j = k then (S.wt t Q : ℤ) else 0 := by
        rw [Matrix.smul_apply, one_apply]
        by_cases hjk : j = k
        · subst hjk; simp
        · have : (⟨j, hj⟩ : S.blk t) ≠ ⟨k, hk⟩ := fun h => hjk (congrArg Subtype.val h)
          simp [this, hjk]
      rw [lhs, rhs] at e
      have e' : ∑ m, restr (qz S.C) (S.blk t) Q j m * restr (qz S.C) (S.blk t) Q k m =
          ((∑ m : Q, S.C j m.1 * S.C k m.1 : ℤ) : ℚ) := by
        push_cast
        rw [← Finset.sum_subset (Finset.subset_univ Q) (fun m _ hm => ?_)]
        · rw [← Finset.sum_coe_sort Q]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [restr_apply, restr_apply, if_pos ⟨hj, m.2⟩, if_pos ⟨hk, m.2⟩, qz_apply, qz_apply]
        · rw [restr_apply, if_neg (fun h => hm h.2), zero_mul]
      rw [e', e]
      by_cases hjk : j = k
      · subst hjk; simp [hj]
      · simp [hjk]
    · rw [if_neg (fun h : j = k ∧ j ∈ S.blk t => hk (h.1 ▸ h.2))]
      simp only [smul_zero]
      exact Finset.sum_eq_zero (fun m _ => by rw [restr_apply (qz S.C) _ _ k,
        if_neg (fun h => hk h.1), mul_zero])
  · rw [if_neg (fun h : j = k ∧ j ∈ S.blk t => hj h.2)]
    simp only [smul_zero]
    exact Finset.sum_eq_zero (fun m _ => by rw [restr_apply, if_neg (fun h => hj h.1), zero_mul])

/-- part (a) of the lemma on blocks of dimension `8`: `C_TT = 0` -/
theorem eight_CTT {t : ι} (h8 : (S.blk t).card = 8) :
    ∀ j ∈ S.blk t, ∀ k ∈ S.blk t, S.C j k = 0 := by
  intro j hj k hk
  have hsub : S.eight j ⊆ S.blk t := by rw [← S.blk_eq_of_mem hj]; exact S.eight_sub_blk j
  have heq : S.eight j = S.blk t :=
    Finset.eq_of_subset_of_card_le hsub (by rw [h8, S.card_eight])
  exact S.C_eight (heq ▸ hk)

/-- part (a) of the lemma on blocks of dimension `8`: `T` is linked to at most one block of
dimension `16` -/
theorem eight_one16 {t u u' : ι} (h8 : (S.blk t).card = 8) (hu : (S.blk u).card = 16)
    (hu' : (S.blk u').card = 16) (hl : S.Linked (S.blk t) (S.blk u))
    (hl' : S.Linked (S.blk t) (S.blk u')) : S.blk u = S.blk u' := by
  by_contra hne
  have h1 := S.om_T h8 hl
  have h2 := S.om_T h8 hl'
  rw [hu] at h1; rw [hu'] at h2
  have e1 : S.wt t (S.blk u) = 2 := by
    rcases h1 with h | ⟨-, h⟩
    · omega
    · rw [S.kap_eight h8] at h; omega
  have e2 : S.wt t (S.blk u') = 2 := by
    rcases h2 with h | ⟨-, h⟩
    · omega
    · rw [S.kap_eight h8] at h; omega
  have hd := S.blk_eq_or_disjoint u u'
  have := S.wt_union t (hd.resolve_left hne)
  have := S.wt_le_three t (S.blk u ∪ S.blk u')
  omega

/-- part (b) of the lemma on blocks of dimension `8`, existence -/
theorem eight_basis {t : ι} (h8 : (S.blk t).card = 8) :
    ∃ f : ι → ℚ, S.IsDBasis (S.blk t) ![f] ∧ (f ⬝ᵥ f = 1 ∨ f ⬝ᵥ f = 2) := by
  obtain ⟨d, b, hb, j, hj⟩ := S.lat_basis (S.isUnion_blk t)
  have hd : d = 1 := by
    rw [qbasis_card (S.dbasis_qbasis hb), S.finrank_blk (m := 1) (by rw [h8])]
  subst hd
  set f : ι → ℚ := ((2 : ℚ) ^ (-(j / 2))) • b 0 with hf
  have hb0 : b 0 ⬝ᵥ b 0 = 2 ^ j := by rw [← hj, det_fin_one]; rfl
  have hff : f ⬝ᵥ f = 2 ^ (j % 2) := by
    rw [hf, smul_dotProduct, dotProduct_smul, hb0, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    congr 1
    omega
  have hunit : IsDy ((2 : ℚ) ^ (-(j / 2))) := by
    rcases (le_or_gt 0 (-(j / 2))) with h | h
    · lift (-(j / 2)) to ℕ using h with m hm
      exact ⟨2 ^ m, 0, by rw [zpow_natCast]; push_cast; ring⟩
    · refine ⟨1, (-(-(j / 2))).toNat, ?_⟩
      rw [Int.cast_one, ← zpow_natCast, Int.toNat_of_nonneg (by omega), _root_.zpow_neg, neg_neg,
        one_div]
  have hunit' : IsDy ((2 : ℚ) ^ (j / 2)) := by
    rcases (le_or_gt 0 (j / 2)) with h | h
    · lift (j / 2) to ℕ using h with m hm
      exact ⟨2 ^ m, 0, by rw [zpow_natCast]; push_cast; ring⟩
    · refine ⟨1, (-(j / 2)).toNat, ?_⟩
      rw [Int.cast_one, ← zpow_natCast, Int.toNat_of_nonneg (by omega), one_div, ← _root_.zpow_neg,
        neg_neg]
  refine ⟨f, ⟨fun i => ?_, ?_, fun v hv => ?_⟩, ?_⟩
  · fin_cases i
    refine ⟨Submodule.smul_mem _ _ (hb.1 0).1, fun k => ?_⟩
    simp only [Fin.zero_eta, Matrix.cons_val_fin_one, hf, Pi.smul_apply, smul_eq_mul]
    exact isDy_mul hunit ((hb.1 0).2 k)
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    have hb0' : b 0 ≠ 0 := by
      intro h0
      rw [h0, dotProduct_zero] at hb0
      exact zpow_ne_zero j (by norm_num : (2 : ℚ) ≠ 0) hb0.symm
    simp only [Fin.sum_univ_one, Matrix.cons_val_fin_one, hf, smul_smul] at hc
    have := (smul_eq_zero.mp hc).resolve_right hb0'
    simp only [Fin.zero_eta]
    exact (mul_eq_zero.mp this).resolve_right (zpow_ne_zero _ (by norm_num))
  · obtain ⟨c, hc, hv'⟩ := hb.2.2 v hv
    refine ⟨fun _ => c 0 * 2 ^ (j / 2), fun _ => isDy_mul (hc 0) hunit', ?_⟩
    rw [hv']
    simp only [Fin.sum_univ_one, Matrix.cons_val_fin_one, hf, smul_smul]
    congr 1
    rw [mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
  · rw [hff]
    rcases Int.emod_two_eq_zero_or_one j with h | h <;> rw [h] <;> norm_num

theorem eight_basis' {T : Finset ι} (h : ∃ t, S.blk t = T ∧ T.card = 8) :
    ∃ f : ι → ℚ, S.IsDBasis T ![f] ∧ (f ⬝ᵥ f = 1 ∨ f ⬝ᵥ f = 2) := by
  obtain ⟨t, rfl, h8⟩ := h
  exact S.eight_basis h8

/-- the vector `f_T` of part (b) of the lemma on blocks of dimension `8` -/
def fT (T : Finset ι) : ι → ℚ :=
  if h : ∃ t, S.blk t = T ∧ T.card = 8 then Classical.choose (S.eight_basis' h) else 0

/-- `ν_T = ⟨f_T, f_T⟩` -/
def nu (T : Finset ι) : ℚ := S.fT T ⬝ᵥ S.fT T

/-- `u_T = ζ_UT f_T` -/
def uT (U T : Finset ι) : ι → ℚ := S.Zm U T *ᵥ S.fT T

theorem fT_spec {t : ι} (h8 : (S.blk t).card = 8) :
    S.IsDBasis (S.blk t) ![S.fT (S.blk t)] ∧ (S.nu (S.blk t) = 1 ∨ S.nu (S.blk t) = 2) := by
  have h : ∃ t', S.blk t' = S.blk t ∧ (S.blk t).card = 8 := ⟨t, rfl, h8⟩
  unfold nu fT
  rw [dif_pos h]
  exact Classical.choose_spec (S.eight_basis' h)

lemma fT_mem {t : ι} (h8 : (S.blk t).card = 8) : S.fT (S.blk t) ∈ S.Fsp (S.blk t) :=
  ((S.fT_spec h8).1.1 0).1

lemma nu_pos {t : ι} (h8 : (S.blk t).card = 8) : 0 < S.nu (S.blk t) := by
  rcases (S.fT_spec h8).2 with h | h <;> rw [h] <;> norm_num

/-- `F_T` is the line of `f_T` -/
lemma line_T {t : ι} (h8 : (S.blk t).card = 8) {v : ι → ℚ} (hv : v ∈ S.Fsp (S.blk t)) :
    ∃ c : ℚ, v = c • S.fT (S.blk t) := by
  have hq := S.dbasis_qbasis (S.fT_spec h8).1
  rw [← hq.2] at hv
  have : Set.range ![S.fT (S.blk t)] = {S.fT (S.blk t)} := by
    ext x; simp [Fin.exists_fin_one]
  rw [this, Submodule.mem_span_singleton] at hv
  obtain ⟨c, hc⟩ := hv
  exact ⟨c, hc.symm⟩

/-- part (b) of the lemma on blocks of dimension `8`: `T` is odd exactly when `ν_T = 2` -/
theorem odd_T_iff {t : ι} (h8 : (S.blk t).card = 8) :
    S.IsOdd (S.blk t) ↔ S.nu (S.blk t) = 2 := by
  have hq := S.dbasis_qbasis (S.fT_spec h8).1
  unfold IsOdd
  rw [qodd_iff hq]
  have hdet : (gram ![S.fT (S.blk t)]).det = S.nu (S.blk t) := by rw [det_fin_one]; rfl
  rw [hdet]
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    have := padicValRat.self (p := 2) (by norm_num)
    simpa using this
  rcases (S.fT_spec h8).2 with h | h <;> rw [h]
  · norm_num
  · rw [h2]; norm_num

/-- part (c) of the lemma on blocks of dimension `8` -/
theorem eight_c {t t' : ι} (h8 : (S.blk t).card = 8) (h8' : (S.blk t').card = 8)
    (hl : S.Linked (S.blk t) (S.blk t')) :
    ∃ γ γ' : ℚ, S.Zm (S.blk t) (S.blk t') *ᵥ S.fT (S.blk t') = γ • S.fT (S.blk t) ∧
      S.Zm (S.blk t') (S.blk t) *ᵥ S.fT (S.blk t) = γ' • S.fT (S.blk t') ∧
      γ * S.nu (S.blk t) = γ' * S.nu (S.blk t') ∧
      γ * γ' = 2 * (S.wt t (S.blk t') : ℚ) ∧
      ((S.wt t (S.blk t') = 1 ∧ S.nu (S.blk t) ≠ S.nu (S.blk t')) ∨
        (S.wt t (S.blk t') = 2 ∧ S.nu (S.blk t) = S.nu (S.blk t'))) := by
  set T := S.blk t with hT
  set T' := S.blk t' with hT'
  have hTU := S.isUnion_blk t
  have hT'U := S.isUnion_blk t'
  obtain ⟨γ, hγ⟩ := S.line_T h8 (S.mulVec_Fsp (S.Zm_equiv hTU hT'U) (S.Zm_lies T T')
    (S.fT_mem h8'))
  obtain ⟨γ', hγ'⟩ := S.line_T h8' (S.mulVec_Fsp (S.Zm_equiv hT'U hTU) (S.Zm_lies T' T)
    (S.fT_mem h8))
  have hrel : γ * S.nu T = γ' * S.nu T' := by
    have := S.dot_mulVec_Zm T T' (S.fT T') (S.fT T)
    rw [hγ, hγ', smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm (S.fT T') (S.fT T')] at this
    unfold nu; linarith
  have hprod : γ * γ' = 2 * (S.wt t T' : ℚ) := by
    have h1 : S.Zm T T' *ᵥ (S.Zm T' T *ᵥ S.fT T) = (γ' * γ) • S.fT T := by
      rw [hγ', mulVec_smul, hγ, smul_smul]
    rw [mulVec_mulVec, S.ZZ_eq hTU hT'U, S.Xi_eight h8 hT'U, smul_smul, smul_mulVec,
      ind_mulVec_of_supp (S.fT_mem h8).2] at h1
    have hne : S.fT T ≠ 0 := by
      intro h0; have := S.nu_pos h8; unfold nu at this; rw [h0, dotProduct_zero] at this
      exact lt_irrefl _ this
    have := smul_left_injective ℚ hne h1
    rw [mul_comm γ γ']; linarith
  refine ⟨γ, γ', hγ, hγ', hrel, hprod, ?_⟩
  have hx3 := S.wt_le_three t T'
  have hk8 : S.kap T T' = 8 * S.wt t T' := S.kap_eight h8 t'
  have hxpos : 0 < S.wt t T' := by
    have := hl.2; rw [hk8] at this; omega
  have hν := (S.fT_spec h8).2
  have hν' := (S.fT_spec h8').2
  -- `γ^2 ν_T / ν_T' = 2x`
  have key : γ * γ * S.nu T = 2 * (S.wt t T' : ℚ) * S.nu T' := by
    calc γ * γ * S.nu T = γ * (γ * S.nu T) := by ring
      _ = γ * (γ' * S.nu T') := by rw [hrel]
      _ = (γ * γ') * S.nu T' := by ring
      _ = 2 * (S.wt t T' : ℚ) * S.nu T' := by rw [hprod]
  have n2 : ∀ r ≤ 2, r * r ≠ 2 := by decide
  have n3 : ∀ r ≤ 3, r * r ≠ 3 := by decide
  have n6 : ∀ r ≤ 6, r * r ≠ 6 := by decide
  have n8 : ∀ r ≤ 8, r * r ≠ 8 := by decide
  have n12 : ∀ r ≤ 12, r * r ≠ 12 := by decide
  interval_cases hx : S.wt t T'
  · -- x = 1
    left; refine ⟨rfl, fun he => ?_⟩
    rw [he] at key
    have hpos : 0 < S.nu T' := S.nu_pos h8'
    have : γ * γ = 2 := by
      have h2 : γ * γ * S.nu T' = 2 * S.nu T' := by rw [key]; push_cast; ring
      exact mul_right_cancel₀ hpos.ne' h2
    exact rat_sq_ne n2 γ (by rw [this]; norm_num)
  · -- x = 2
    right; refine ⟨rfl, ?_⟩
    rcases hν with h1 | h1 <;> rcases hν' with h2 | h2 <;> rw [h1, h2] at key
    · rw [h1, h2]
    · exfalso; exact rat_sq_ne n8 γ (by push_cast at key ⊢; linarith)
    · exfalso
      have : γ * γ = 2 := by push_cast at key; linarith
      exact rat_sq_ne n2 γ (by rw [this]; norm_num)
    · rw [h1, h2]
  · -- x = 3
    exfalso
    rcases hν with h1 | h1 <;> rcases hν' with h2 | h2 <;> rw [h1, h2] at key
    · exact rat_sq_ne n6 γ (by push_cast at key ⊢; linarith)
    · exact rat_sq_ne n12 γ (by push_cast at key ⊢; linarith)
    · exact rat_sq_ne n3 γ (by push_cast at key ⊢; linarith)
    · exact rat_sq_ne n6 γ (by push_cast at key ⊢; linarith)

/-- part (d) of the lemma on blocks of dimension `8` -/
theorem eight_d {t u : ι} (h8 : (S.blk t).card = 8) (h16 : (S.blk u).card = 16)
    (hl : S.Linked (S.blk u) (S.blk t)) :
    (∀ v ∈ S.Fsp (S.blk u),
      S.Zm (S.blk t) (S.blk u) *ᵥ v =
        ((S.nu (S.blk t))⁻¹ * (S.uT (S.blk u) (S.blk t) ⬝ᵥ v)) • S.fT (S.blk t) ∧
      (2 : ℚ) • (S.Xi (S.blk u) (S.blk t) *ᵥ v) =
        ((S.nu (S.blk t))⁻¹ * (S.uT (S.blk u) (S.blk t) ⬝ᵥ v)) • S.uT (S.blk u) (S.blk t)) ∧
    S.uT (S.blk u) (S.blk t) ⬝ᵥ S.uT (S.blk u) (S.blk t) = 4 * S.nu (S.blk t) := by
  have hx : S.wt t (S.blk u) = 2 := by
    have h1 := S.om_T h8 (S.linked_symm hl)
    rw [h16] at h1
    rcases h1 with h | ⟨-, h⟩
    · omega
    · rw [S.kap_eight h8] at h; omega
  have hTU := S.isUnion_blk t
  have hUU := S.isUnion_blk u
  have hνpos := S.nu_pos h8
  have hZT : ∀ v ∈ S.Fsp (S.blk u), S.Zm (S.blk t) (S.blk u) *ᵥ v = ((S.nu (S.blk t))⁻¹ * (S.uT (S.blk u) (S.blk t) ⬝ᵥ v)) • S.fT (S.blk t) := by
    intro v hv
    obtain ⟨c, hc⟩ := S.line_T h8 (S.mulVec_Fsp (S.Zm_equiv hTU hUU) (S.Zm_lies (S.blk t) (S.blk u)) hv)
    rw [hc]
    congr 1
    have := S.dot_mulVec_Zm (S.blk t) (S.blk u) v (S.fT (S.blk t))
    rw [hc, smul_dotProduct, smul_eq_mul] at this
    unfold uT
    rw [dotProduct_comm (S.Zm (S.blk u) (S.blk t) *ᵥ S.fT (S.blk t)) v, ← this]
    have hne : S.fT (S.blk t) ⬝ᵥ S.fT (S.blk t) ≠ 0 := hνpos.ne'
    unfold nu
    field_simp
  refine ⟨fun v hv => ⟨hZT v hv, ?_⟩, ?_⟩
  · have : (2 : ℚ) • (S.Xi (S.blk u) (S.blk t) *ᵥ v) = S.Zm (S.blk u) (S.blk t) *ᵥ (S.Zm (S.blk t) (S.blk u) *ᵥ v) := by
      rw [mulVec_mulVec, S.ZZ_eq hUU hTU, smul_mulVec]
    rw [this, hZT v hv, mulVec_smul]
    rfl
  · unfold uT
    rw [S.dot_mulVec_Zm (S.blk u) (S.blk t), mulVec_mulVec, S.ZZ_eq hTU hUU, S.Xi_eight h8 hUU, hx,
      smul_smul, smul_mulVec, ind_mulVec_of_supp (S.fT_mem h8).2, dotProduct_smul,
      smul_eq_mul]
    unfold nu
    push_cast
    ring

end

end Set53
end ODs
