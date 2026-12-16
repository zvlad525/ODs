import ODs.Six.Mixed

/-!
# The chain lemma for dimensions `16` and `32`
-/

open Matrix Finset

namespace ODs
namespace Set53

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

/-- a union of blocks none of whose blocks is linked to a block outside is closed -/
lemma closed_of_links {P : Finset ι} (hP : S.IsUnion P)
    (h : ∀ j ∈ P, ∀ k ∉ P, S.kap (S.blk j) (S.blk k) = 0) : S.Closed P := by
  refine ⟨hP, fun j hj k hk => ?_⟩
  have h0 := S.restr_zero_of_kap (h j hj k hk)
  have := congrFun (congrFun h0 j) k
  rw [restr_apply, if_pos ⟨S.self_mem_blk j, S.self_mem_blk k⟩, qz_apply, Matrix.zero_apply,
    Int.cast_eq_zero] at this
  exact this

/-- `M Mᵀ = 0` forces `M = 0` -/
lemma eq_zero_of_mul_transpose {M : Matrix ι ι ℚ} (h : M * Mᵀ = 0) : M = 0 := by
  ext l m
  have hl := congrFun (congrFun h l) l
  rw [mul_apply, Matrix.zero_apply] at hl
  simp only [transpose_apply] at hl
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ M l k * M l k := fun k _ => mul_self_nonneg _
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hl m (Finset.mem_univ m)
  rw [Matrix.zero_apply]
  exact mul_self_eq_zero.mp this

/-- the invariant of the chain of the proof of part (a) of the chain lemma for dimensions `16` and
`32` -/
def ChainInv (u : ι) (i : ℕ) : Prop :=
  ∃ (Q : ℕ → Finset ι) (X : Matrix ι ι ℚ) (c1 c2 : ι → ℚ),
    Q 0 = S.blk u ∧ (∀ k ≤ i, Q k ∈ S.blocks) ∧
    (∀ k ≤ i, ∀ k' ≤ i, Q k = Q k' → k = k') ∧
    (∀ k ≤ i, S.Xi (Q k) (Q k) = ind (Q k)) ∧
    (∀ k, 1 ≤ k → k ≤ i → (Q k).card = 32) ∧
    (∀ k < i, ∀ R ∈ S.blocks, S.kap (Q k) R ≠ 0 → R = Q k ∨ R = Q (k + 1) ∨ R = Q (k - 1)) ∧
    S.IsEquiv X ∧ LiesIn X (Q i) (Q i) ∧ Xᵀ = X ∧ X * X = (2 : ℚ) • X ∧
    (∑ R ∈ (S.blocks.erase (Q i)).erase (Q (i - 1)), S.Xi (Q i) R) = (2 : ℚ) • ind (Q i) - X ∧
    (∑ R ∈ (S.blocks.erase (Q i)).erase (Q (i - 1)), S.kap (Q i) R) = 32 ∧
    (∀ R ∈ (S.blocks.erase (Q i)).erase (Q (i - 1)), S.kap (Q i) R ≠ 0 → S.kap (Q i) R = 32) ∧
    c1 ∈ S.Fsp (Q i) ∧ c2 ∈ S.Fsp (Q i) ∧ c1 ≠ 0 ∧ c2 ≠ 0 ∧ c1 ⬝ᵥ c2 = 0 ∧
    X *ᵥ c1 = 0 ∧ X *ᵥ c2 = 0

lemma chain_step {u : ι} (h16 : (S.blk u).card = 16) {i : ℕ} (h : S.ChainInv u i) :
    S.ChainInv u (i + 1) := by
  obtain ⟨Q, X, c1, c2, hQ0, hmem, hinj, hXi, hdim, hlink, hEX, hLX, hsX, hXX, hsum, hksum, hval,
    hc1, hc2, hc10, hc20, hc12, hXc1, hXc2⟩ := h
  have hQi := hmem i le_rfl
  obtain ⟨qi, hqi⟩ := S.mem_blocks.mp hQi
  have hUi : S.IsUnion (Q i) := hqi ▸ S.isUnion_blk qi
  have hdimi : (Q i).card = 16 ∨ (Q i).card = 32 := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · left; rw [hQ0, h16]
    · right; exact hdim i hpos le_rfl
  -- the next block
  obtain ⟨Rn, hRn, hkRn, hrest⟩ := unique_pos _ _ 32 (by norm_num) hksum hval
  have hRnb : Rn ∈ S.blocks := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hRn)
  have hRni : Rn ≠ Q i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hRn)
  have hRnp : Rn ≠ Q (i - 1) := Finset.ne_of_mem_erase hRn
  obtain ⟨rn, hrn⟩ := S.mem_blocks.mp hRnb
  have hURn : S.IsUnion Rn := hrn ▸ S.isUnion_blk rn
  have hRnnew : ∀ k ≤ i, Rn ≠ Q k := by
    intro k hk hRk
    rcases Nat.lt_or_ge k (i - 1) with hk' | hk'
    · have hne : S.kap (Q k) (Q i) ≠ 0 := by rw [S.kap_symm, ← hRk, hkRn]; norm_num
      rcases hlink k (by omega) (Q i) hQi hne with h1 | h1 | h1
      · have := hinj i le_rfl k hk h1; omega
      · have := hinj i le_rfl (k + 1) (by omega) h1; omega
      · have := hinj i le_rfl (k - 1) (by omega) h1; omega
    · rcases Nat.lt_or_ge k i with hk'' | hk''
      · have : k = i - 1 := by omega
        exact hRnp (this ▸ hRk)
      · have : k = i := by omega
        exact hRni (this ▸ hRk)
  -- `ξ_{Q_i R} = 2 - X`
  have hXiRn : S.Xi (Q i) Rn = (2 : ℚ) • ind (Q i) - X := by
    rw [← hsum, Finset.sum_eq_single Rn (fun R hR hne => S.Xi_zero_of_kap (hrest R hR hne))
      (fun h => absurd hRn h)]
  -- `σ = ζ_{Q_i R}`
  have hσT : S.Zm Rn (Q i) = (S.Zm (Q i) Rn)ᵀ := S.Zm_symm (Q i) Rn
  have hσσ : S.Zm (Q i) Rn * (S.Zm (Q i) Rn)ᵀ = (4 : ℚ) • ind (Q i) - (2 : ℚ) • X := by
    rw [← hσT, S.ZZ_eq hUi hURn, hXiRn, smul_sub, smul_smul]; norm_num
  have hXind : X * ind (Q i) = X := mul_ind_of_lies hLX
  have hXσ : X * S.Zm (Q i) Rn = 0 := by
    apply eq_zero_of_mul_transpose
    rw [transpose_mul, hsX, Matrix.mul_assoc, ← Matrix.mul_assoc (S.Zm (Q i) Rn), hσσ,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, ind_mul_of_lies hLX, Matrix.mul_sub,
      Matrix.mul_smul, Matrix.mul_smul, hXX, Matrix.mul_smul, hXX, smul_smul, smul_smul,
      smul_smul]
    norm_num
  -- `z_i σ + σ z_R = 0`
  have hzsum : S.Zm (Q i) (Q i) * S.Zm (Q i) Rn + S.Zm (Q i) Rn * S.Zm Rn Rn = 0 := by
    have hs := S.Zm_sum (p := qi) (q := rn) (by rw [hqi, hrn]; exact hRni.symm)
    rw [hqi, hrn] at hs
    rw [← hs, Finset.sum_eq_add (Q i) Rn hRni.symm (fun R hR hR' => ?_)
      (fun h => absurd hQi h) (fun h => absurd hRnb h)]
    by_cases hRp : R = Q (i - 1)
    · -- `Q_{i-1}` is not linked to `Rn`
      have hi : 1 ≤ i := by
        by_contra h0
        have : i = 0 := by omega
        rw [this] at hRp; exact hR'.1 (by rw [hRp, this])
      have hk0 : S.kap (Q (i - 1)) Rn = 0 := by
        by_contra hne
        rcases hlink (i - 1) (by omega) Rn hRnb hne with h1 | h1 | h1
        · exact hRnnew (i - 1) (by omega) h1
        · exact hRnnew (i - 1 + 1) (by omega) h1
        · exact hRnnew (i - 1 - 1) (by omega) h1
      rw [hRp, S.Zm_zero_of_kap (hmem (i - 1) (by omega) |> fun h =>
        (S.mem_blocks.mp h).choose_spec ▸ S.isUnion_blk _) hk0, Matrix.mul_zero]
    · have hRr : R ∈ (S.blocks.erase (Q i)).erase (Q (i - 1)) :=
        Finset.mem_erase.mpr ⟨hRp, Finset.mem_erase.mpr ⟨hR'.1, hR⟩⟩
      rw [S.Zm_zero_of_kap hUi (hrest R hRr hR'.2), Matrix.zero_mul]
  -- `ξ_R σᵀ = σᵀ`
  have hzi : S.Zm (Q i) (Q i) * S.Zm (Q i) (Q i) = (2 : ℚ) • ind (Q i) := by
    rw [S.ZZ_eq hUi hUi, hXi i le_rfl]
  have hziT : (S.Zm (Q i) (Q i))ᵀ = S.Zm (Q i) (Q i) := (S.Zm_symm _ _).symm
  have hznT : (S.Zm Rn Rn)ᵀ = S.Zm Rn Rn := (S.Zm_symm _ _).symm
  have hT' : S.Zm Rn Rn * (S.Zm (Q i) Rn)ᵀ = -((S.Zm (Q i) Rn)ᵀ * S.Zm (Q i) (Q i)) := by
    have h := congrArg Matrix.transpose hzsum
    rw [transpose_add, transpose_mul, transpose_mul, hziT, hznT, transpose_zero] at h
    rw [eq_neg_of_add_eq_zero_left h, neg_neg]
  have hσTi : (S.Zm (Q i) Rn)ᵀ * ind (Q i) = (S.Zm (Q i) Rn)ᵀ := by
    rw [← hσT]; exact mul_ind_of_lies (S.Zm_lies _ _)
  have hξσ : S.Xi Rn Rn * (S.Zm (Q i) Rn)ᵀ = (S.Zm (Q i) Rn)ᵀ := by
    have h2 : S.Zm Rn Rn * S.Zm Rn Rn * (S.Zm (Q i) Rn)ᵀ = (2 : ℚ) • (S.Zm (Q i) Rn)ᵀ := by
      rw [Matrix.mul_assoc, hT', Matrix.mul_neg, ← Matrix.mul_assoc, hT', Matrix.neg_mul,
        neg_neg, Matrix.mul_assoc, hzi, Matrix.mul_smul, hσTi]
    rw [S.ZZ_eq hURn hURn, Matrix.smul_mul] at h2
    exact smul_right_injective _ two_ne_zero h2
  -- the vectors `a_j = σᵀ c_j`
  have hdotσ : ∀ v w : ι → ℚ, ((S.Zm (Q i) Rn)ᵀ *ᵥ v) ⬝ᵥ ((S.Zm (Q i) Rn)ᵀ *ᵥ w) =
      v ⬝ᵥ ((S.Zm (Q i) Rn * (S.Zm (Q i) Rn)ᵀ) *ᵥ w) := by
    intro v w
    rw [show (S.Zm (Q i) Rn)ᵀ *ᵥ v = v ᵥ* S.Zm (Q i) Rn by
      rw [← vecMul_transpose, transpose_transpose], ← dotProduct_mulVec, mulVec_mulVec]
  have hσσc : ∀ c ∈ S.Fsp (Q i), X *ᵥ c = 0 →
      (S.Zm (Q i) Rn * (S.Zm (Q i) Rn)ᵀ) *ᵥ c = (4 : ℚ) • c := by
    intro c hc hXc
    rw [hσσ, sub_mulVec, smul_mulVec, smul_mulVec, ind_mulVec_of_supp hc.2, hXc, smul_zero,
      sub_zero]
  have ha11 : ((S.Zm (Q i) Rn)ᵀ *ᵥ c1) ⬝ᵥ ((S.Zm (Q i) Rn)ᵀ *ᵥ c1) = 4 * (c1 ⬝ᵥ c1) := by
    rw [hdotσ, hσσc c1 hc1 hXc1, dotProduct_smul, smul_eq_mul]
  have ha22 : ((S.Zm (Q i) Rn)ᵀ *ᵥ c2) ⬝ᵥ ((S.Zm (Q i) Rn)ᵀ *ᵥ c2) = 4 * (c2 ⬝ᵥ c2) := by
    rw [hdotσ, hσσc c2 hc2 hXc2, dotProduct_smul, smul_eq_mul]
  have ha12 : ((S.Zm (Q i) Rn)ᵀ *ᵥ c1) ⬝ᵥ ((S.Zm (Q i) Rn)ᵀ *ᵥ c2) = 0 := by
    rw [hdotσ, hσσc c2 hc2 hXc2, dotProduct_smul, smul_eq_mul, hc12, mul_zero]
  have ha1m : (S.Zm (Q i) Rn)ᵀ *ᵥ c1 ∈ S.Fsp Rn := by
    rw [← hσT]; exact S.mulVec_Fsp (S.Zm_equiv hURn hUi) (S.Zm_lies _ _) hc1
  have ha2m : (S.Zm (Q i) Rn)ᵀ *ᵥ c2 ∈ S.Fsp Rn := by
    rw [← hσT]; exact S.mulVec_Fsp (S.Zm_equiv hURn hUi) (S.Zm_lies _ _) hc2
  have ha10 : (S.Zm (Q i) Rn)ᵀ *ᵥ c1 ≠ 0 := by
    intro h0; rw [h0, zero_dotProduct] at ha11
    have := dot_self_pos hc10; linarith
  have ha20 : (S.Zm (Q i) Rn)ᵀ *ᵥ c2 ≠ 0 := by
    intro h0; rw [h0, zero_dotProduct] at ha22
    have := dot_self_pos hc20; linarith
  have hξa1 : S.Xi Rn Rn *ᵥ ((S.Zm (Q i) Rn)ᵀ *ᵥ c1) = (S.Zm (Q i) Rn)ᵀ *ᵥ c1 := by
    rw [mulVec_mulVec, hξσ]
  have hξa2 : S.Xi Rn Rn *ᵥ ((S.Zm (Q i) Rn)ᵀ *ᵥ c2) = (S.Zm (Q i) Rn)ᵀ *ᵥ c2 := by
    rw [mulVec_mulVec, hξσ]
  -- the dimension of `Rn`
  have hkRi : S.kap Rn (Q i) = 32 := by rw [S.kap_symm, hkRn]
  have hdimR : Rn.card = 16 ∨ Rn.card = 32 := by
    have hdvd : Rn.card ∣ 32 := by
      have := S.card_dvd_kap qi rn; rwa [hqi, hrn, hkRn] at this
    rcases S.card_blk rn with h | h | h | h | h <;> rw [hrn] at h
    · exfalso
      have hl : S.Linked (S.blk rn) (S.blk qi) := ⟨by rw [hqi, hrn]; exact hRni,
        by rw [hqi, hrn, hkRi]; norm_num⟩
      rcases S.om_T (by rw [hrn]; exact h) hl with h' | ⟨h', h''⟩ <;> rw [hqi] at h'
      · omega
      · rw [hqi, hrn, hkRi] at h''; omega
    · exact Or.inl h
    · exact Or.inr h
    · rw [h] at hdvd; norm_num at hdvd
    · rw [h] at hdvd; norm_num at hdvd
  have hQU : ∀ k ≤ i, S.IsUnion (Q k) := fun k hk => by
    obtain ⟨q, hq⟩ := S.mem_blocks.mp (hmem k hk); rw [← hq]; exact S.isUnion_blk q
  have hblkeq : ∀ B ∈ S.blocks, ∀ j ∈ B, S.blk j = B := fun B hB j hj => by
    obtain ⟨b, rfl⟩ := S.mem_blocks.mp hB; exact S.mem_blk_eq hj
  rcases hdimR with hR16 | hR32
  · -- `Rn` of dimension `16`: a closed set with `32 (i + 1)` coordinates
    exfalso
    have hob : S.IsOB Rn ((S.Zm (Q i) Rn)ᵀ *ᵥ c1) ((S.Zm (Q i) Rn)ᵀ *ᵥ c2) := ⟨ha1m, ha2m, ha10, ha20, ha12⟩
    have hXRR : S.Xi Rn Rn = ind Rn := S.lift_eq hURn (S.Xi_equiv hURn hURn) (S.ind_equiv hURn)
      (S.Xi_lies' _ _) (ind_mul_ind _) (fun v hv => by
        rw [hob.expand hURn hR16 hv]
        simp only [mulVec_add, mulVec_smul, hξa1, hξa2, ind_mulVec_of_supp ha1m.2,
          ind_mulVec_of_supp ha2m.2])
    have hkRR : S.kap Rn Rn = 16 := by
      have := S.Xi_trace Rn Rn
      rw [hXRR, trace_ind, hR16] at this
      exact_mod_cast this.symm
    have hpairb : ({Rn, Q i} : Finset (Finset ι)) ⊆ S.blocks := by
      intro B hB; simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl; exacts [hRnb, hQi]
    have hRonly := S.kap_rest_zero hURn {Rn, Q i} hpairb
      (by rw [Finset.sum_pair hRni, hkRR, hkRi, hR16])
    have hinP : ∀ B ∈ S.blocks, (B = Rn ∨ ∃ k ≤ i, B = Q k) →
        B ⊆ (Finset.range (i + 1)).biUnion Q ∪ Rn := by
      rintro B - (rfl | ⟨k, hk, rfl⟩)
      · exact Finset.subset_union_right
      · intro x hx
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, by
          rw [Finset.mem_range]; omega, hx⟩)
    have hPU : S.IsUnion ((Finset.range (i + 1)).biUnion Q ∪ Rn) := by
      intro j hj
      rcases Finset.mem_union.mp hj with hj | hj
      · obtain ⟨k, hk, hjk⟩ := Finset.mem_biUnion.mp hj
        rw [Finset.mem_range] at hk
        rw [hblkeq _ (hmem k (by omega)) j hjk]
        exact hinP _ (hmem k (by omega)) (Or.inr ⟨k, by omega, rfl⟩)
      · rw [hblkeq _ hRnb j hj]; exact Finset.subset_union_right
    have hlinks : ∀ j ∈ (Finset.range (i + 1)).biUnion Q ∪ Rn,
        ∀ k ∉ (Finset.range (i + 1)).biUnion Q ∪ Rn, S.kap (S.blk j) (S.blk k) = 0 := by
      intro j hj k hk
      by_contra hne
      have hkb := S.blk_mem_blocks k
      have hout : ∀ B, (B = Rn ∨ ∃ k' ≤ i, B = Q k') → S.blk k ≠ B := by
        intro B hB hkB
        exact hk (hinP _ (hkB ▸ hkb) (hkB ▸ hB) (S.self_mem_blk k))
      rcases Finset.mem_union.mp hj with hj | hj
      · obtain ⟨k0, hk0, hjk⟩ := Finset.mem_biUnion.mp hj
        rw [Finset.mem_range] at hk0
        rw [hblkeq _ (hmem k0 (by omega)) j hjk] at hne
        rcases Nat.lt_or_ge k0 i with hlt | hge
        · rcases hlink k0 hlt _ hkb hne with h1 | h1 | h1
          · exact hout _ (Or.inr ⟨k0, by omega, rfl⟩) h1
          · exact hout _ (Or.inr ⟨k0 + 1, by omega, rfl⟩) h1
          · exact hout _ (Or.inr ⟨k0 - 1, by omega, rfl⟩) h1
        · have hk0i : k0 = i := by omega
          rw [hk0i] at hne
          by_cases h1 : S.blk k = Q i
          · exact hout _ (Or.inr ⟨i, le_rfl, rfl⟩) h1
          · by_cases h2 : S.blk k = Q (i - 1)
            · exact hout _ (Or.inr ⟨i - 1, by omega, rfl⟩) h2
            · have hr : S.blk k ∈ (S.blocks.erase (Q i)).erase (Q (i - 1)) :=
                Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hkb⟩⟩
              by_cases h3 : S.blk k = Rn
              · exact hout _ (Or.inl rfl) h3
              · exact hne (hrest _ hr h3)
      · rw [hblkeq _ hRnb j hj] at hne
        by_cases h1 : S.blk k = Rn
        · exact hout _ (Or.inl rfl) h1
        · by_cases h2 : S.blk k = Q i
          · exact hout _ (Or.inr ⟨i, le_rfl, rfl⟩) h2
          · exact hne (hRonly _ hkb (by simp [h1, h2]))
    -- the number of coordinates
    have hdisj : ∀ k ≤ i, ∀ k' ≤ i, k ≠ k' → Disjoint (Q k) (Q k') := by
      intro k hk k' hk' hkk
      obtain ⟨a, ha⟩ := S.mem_blocks.mp (hmem k hk)
      obtain ⟨b, hb⟩ := S.mem_blocks.mp (hmem k' hk')
      rw [← ha, ← hb]
      exact S.blk_disj (by rw [ha, hb]; exact fun h => hkk (hinj k hk k' hk' h))
    have hcardU : ((Finset.range (i + 1)).biUnion Q).card = 16 + 32 * i := by
      rw [Finset.card_biUnion (fun k hk k' hk' hkk => hdisj k (by
        rw [Finset.coe_range, Set.mem_Iio] at hk; omega) k'
        (by rw [Finset.coe_range, Set.mem_Iio] at hk'; omega) hkk)]
      rw [Finset.sum_range_succ', hQ0, h16]
      rw [Finset.sum_congr rfl (fun k hk => hdim (k + 1) (by omega)
        (by rw [Finset.mem_range] at hk; omega))]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      ring
    have hdR : Disjoint ((Finset.range (i + 1)).biUnion Q) Rn := by
      rw [Finset.disjoint_biUnion_left]
      intro k hk
      rw [Finset.mem_range] at hk
      obtain ⟨a, ha⟩ := S.mem_blocks.mp (hmem k (by omega))
      rw [← ha, ← hrn]
      exact S.blk_disj (by rw [ha, hrn]; exact fun h => hRnnew k (by omega) h.symm)
    exact S.closed_32 (S.closed_of_links hPU hlinks)
      ⟨_, Finset.mem_union_right _ (S.self_mem_blk rn |> fun h => hrn ▸ h)⟩
      (by rw [Finset.card_union_of_disjoint hdR, hcardU, hR16]; exact ⟨i + 1, by ring⟩)
  -- `Rn` of dimension `32`
  have h4R : Module.finrank ℚ (S.Fsp Rn) = 4 := S.finrank_card hURn (by rw [hR32])
  have horthA : ∀ j k : Fin 2, j ≠ k → ![((S.Zm (Q i) Rn)ᵀ *ᵥ c1), ((S.Zm (Q i) Rn)ᵀ *ᵥ c2)] j ⬝ᵥ ![((S.Zm (Q i) Rn)ᵀ *ᵥ c1), ((S.Zm (Q i) Rn)ᵀ *ᵥ c2)] k = 0 := by
    intro j k hjk
    fin_cases j <;> fin_cases k <;> simp at hjk ⊢ <;>
      first | exact ha12 | (rw [dotProduct_comm]; exact ha12)
  have hA0 : ∀ j : Fin 2, ![((S.Zm (Q i) Rn)ᵀ *ᵥ c1), ((S.Zm (Q i) Rn)ᵀ *ᵥ c2)] j ≠ 0 := fun j => by fin_cases j; exacts [ha10, ha20]
  have hAm : ∀ j : Fin 2, ![((S.Zm (Q i) Rn)ᵀ *ᵥ c1), ((S.Zm (Q i) Rn)ᵀ *ᵥ c2)] j ∈ S.Fsp Rn := fun j => by fin_cases j; exacts [ha1m, ha2m]
  have hV2 : Module.finrank ℚ (Submodule.span ℚ (Set.range ![((S.Zm (Q i) Rn)ᵀ *ᵥ c1), ((S.Zm (Q i) Rn)ᵀ *ᵥ c2)])) = 2 := by
    rw [finrank_span_eq_card (orth_linInd _ hA0 horthA), Fintype.card_fin]
  have hVle : Submodule.span ℚ (Set.range ![((S.Zm (Q i) Rn)ᵀ *ᵥ c1), ((S.Zm (Q i) Rn)ᵀ *ᵥ c2)]) ≤ S.Fsp Rn := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hAm j
  have hVfix : ∀ w ∈ Submodule.span ℚ (Set.range ![((S.Zm (Q i) Rn)ᵀ *ᵥ c1), ((S.Zm (Q i) Rn)ᵀ *ᵥ c2)]), S.Xi Rn Rn *ᵥ w = w := by
    intro w hw
    obtain ⟨cf, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hw
    rw [Fin.sum_univ_two, mulVec_add, mulVec_smul, mulVec_smul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hξa1, hξa2]
  have hXRR : S.Xi Rn Rn = ind Rn := by
    have := (S.a6_mixed (y := rn) (by rw [hrn]; exact hR32) _ (by rw [hrn]; exact hVle) hV2
      (by rw [hrn]; exact hVfix)).1
    rwa [hrn] at this
  have hkRR : S.kap Rn Rn = 32 := by
    have := S.Xi_trace Rn Rn
    rw [hXRR, trace_ind, hR32] at this
    exact_mod_cast this.symm
  -- `X' = ξ_{R Q_i}`, `X'² = 2X'`
  have hX'2 : (2 : ℚ) • S.Xi Rn (Q i) = (S.Zm (Q i) Rn)ᵀ * S.Zm (Q i) Rn := by
    rw [← hσT]; exact (S.ZZ_eq hURn hUi).symm
  have hX'X' : S.Xi Rn (Q i) * S.Xi Rn (Q i) = (2 : ℚ) • S.Xi Rn (Q i) := by
    have h : ((2 : ℚ) • S.Xi Rn (Q i)) * ((2 : ℚ) • S.Xi Rn (Q i)) =
        (4 : ℚ) • ((2 : ℚ) • S.Xi Rn (Q i)) := by
      rw [hX'2]
      calc (S.Zm (Q i) Rn)ᵀ * S.Zm (Q i) Rn * ((S.Zm (Q i) Rn)ᵀ * S.Zm (Q i) Rn) = (S.Zm (Q i) Rn)ᵀ * (S.Zm (Q i) Rn * (S.Zm (Q i) Rn)ᵀ) * S.Zm (Q i) Rn := by simp only [Matrix.mul_assoc]
        _ = (S.Zm (Q i) Rn)ᵀ * ((4 : ℚ) • ind (Q i) - (2 : ℚ) • X) * S.Zm (Q i) Rn := by rw [hσσ]
        _ = (4 : ℚ) • ((S.Zm (Q i) Rn)ᵀ * S.Zm (Q i) Rn) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul, hσTi,
            Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc _ X (S.Zm (Q i) Rn), hXσ, Matrix.mul_zero,
            smul_zero, sub_zero]
    ext l m
    have := congrFun (congrFun h l) m
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, smul_smul]
      at this ⊢
    linear_combination (1 / 4 : ℚ) * this
  have hX'a : ∀ c ∈ S.Fsp (Q i), X *ᵥ c = 0 →
      S.Xi Rn (Q i) *ᵥ ((S.Zm (Q i) Rn)ᵀ *ᵥ c) = (2 : ℚ) • ((S.Zm (Q i) Rn)ᵀ *ᵥ c) := by
    intro c hc hXc
    have h : (2 : ℚ) • (S.Xi Rn (Q i) *ᵥ ((S.Zm (Q i) Rn)ᵀ *ᵥ c)) = (2 : ℚ) • ((2 : ℚ) • ((S.Zm (Q i) Rn)ᵀ *ᵥ c)) := by
      rw [← smul_mulVec, hX'2, mulVec_mulVec, Matrix.mul_assoc, ← mulVec_mulVec,
        hσσc c hc hXc, mulVec_smul, smul_smul]
      norm_num
    exact smul_right_injective _ two_ne_zero h
  -- an orthogonal basis `a₁, a₂, d₁, d₂` of `F_R`
  obtain ⟨d1, hd1, hd10, hd1b⟩ := ob_extend (W := S.Fsp Rn) ![((S.Zm (Q i) Rn)ᵀ *ᵥ c1), ((S.Zm (Q i) Rn)ᵀ *ᵥ c2)] hAm hA0 horthA
    (by rw [h4R]; norm_num)
  have hd1a1 : d1 ⬝ᵥ ((S.Zm (Q i) Rn)ᵀ *ᵥ c1) = 0 := by simpa using hd1b 0
  have hd1a2 : d1 ⬝ᵥ ((S.Zm (Q i) Rn)ᵀ *ᵥ c2) = 0 := by simpa using hd1b 1
  obtain ⟨d2, hd2, hd20, hd2b⟩ := ob_extend (W := S.Fsp Rn) ![((S.Zm (Q i) Rn)ᵀ *ᵥ c1), ((S.Zm (Q i) Rn)ᵀ *ᵥ c2), d1]
    (fun j => by fin_cases j; exacts [ha1m, ha2m, hd1])
    (fun j => by fin_cases j; exacts [ha10, ha20, hd10])
    (fun j k hjk => by
      fin_cases j <;> fin_cases k <;> simp at hjk ⊢ <;>
        first | assumption | (rw [dotProduct_comm]; assumption))
    (by rw [h4R]; norm_num)
  have hd2a1 : d2 ⬝ᵥ ((S.Zm (Q i) Rn)ᵀ *ᵥ c1) = 0 := by simpa using hd2b 0
  have hd2a2 : d2 ⬝ᵥ ((S.Zm (Q i) Rn)ᵀ *ᵥ c2) = 0 := by simpa using hd2b 1
  have hd2d1 : d2 ⬝ᵥ d1 = 0 := by simpa using hd2b 2
  have hb4W : ∀ j, ![((S.Zm (Q i) Rn)ᵀ *ᵥ c1), ((S.Zm (Q i) Rn)ᵀ *ᵥ c2), d1, d2] j ∈ S.Fsp Rn := fun j => by
    fin_cases j; exacts [ha1m, ha2m, hd1, hd2]
  have hb40 : ∀ j, ![((S.Zm (Q i) Rn)ᵀ *ᵥ c1), ((S.Zm (Q i) Rn)ᵀ *ᵥ c2), d1, d2] j ≠ 0 := fun j => by
    fin_cases j; exacts [ha10, ha20, hd10, hd20]
  have hb4o : ∀ j k, j ≠ k → ![((S.Zm (Q i) Rn)ᵀ *ᵥ c1), ((S.Zm (Q i) Rn)ᵀ *ᵥ c2), d1, d2] j ⬝ᵥ ![((S.Zm (Q i) Rn)ᵀ *ᵥ c1), ((S.Zm (Q i) Rn)ᵀ *ᵥ c2), d1, d2] k = 0 := by
    intro j k hjk
    fin_cases j <;> fin_cases k <;> simp at hjk ⊢ <;>
      first | assumption | (rw [dotProduct_comm]; assumption)
  -- `X' d_j = 0`
  have hEX' := S.Xi_equiv hURn hUi
  have hLX' := S.Xi_lies Rn (Q i)
  have hsX' := S.Xi_symm Rn (Q i)
  have htr := S.trace_obd hURn h4R hEX' (S.Xi_lies' _ _) _ hb4W hb40 hb4o
  rw [Fin.sum_univ_four] at htr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at htr
  rw [hX'a c1 hc1 hXc1, hX'a c2 hc2 hXc2, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, mul_div_cancel_right₀ _ (dot_self_ne_zero ha10),
    mul_div_cancel_right₀ _ (dot_self_ne_zero ha20), S.Xi_trace, hkRi] at htr
  have hr1 : 0 ≤ (d1 ⬝ᵥ S.Xi Rn (Q i) *ᵥ d1) / (d1 ⬝ᵥ d1) :=
    div_nonneg (S.Xi_psd _ _ _) (dot_self_nonneg d1)
  have hr2 : 0 ≤ (d2 ⬝ᵥ S.Xi Rn (Q i) *ᵥ d2) / (d2 ⬝ᵥ d2) :=
    div_nonneg (S.Xi_psd _ _ _) (dot_self_nonneg d2)
  have hz1 : d1 ⬝ᵥ S.Xi Rn (Q i) *ᵥ d1 = 0 := by
    have : (d1 ⬝ᵥ S.Xi Rn (Q i) *ᵥ d1) / (d1 ⬝ᵥ d1) = 0 := by push_cast at htr; linarith
    rcases div_eq_zero_iff.mp this with h | h
    · exact h
    · exact absurd h (dot_self_ne_zero hd10)
  have hz2 : d2 ⬝ᵥ S.Xi Rn (Q i) *ᵥ d2 = 0 := by
    have : (d2 ⬝ᵥ S.Xi Rn (Q i) *ᵥ d2) / (d2 ⬝ᵥ d2) = 0 := by push_cast at htr; linarith
    rcases div_eq_zero_iff.mp this with h | h
    · exact h
    · exact absurd h (dot_self_ne_zero hd20)
  have hX'd1 := S.psd_ker hEX' hLX' hsX' (S.Xi_psd' _ _) hd1 hz1
  have hX'd2 := S.psd_ker hEX' hLX' hsX' (S.Xi_psd' _ _) hd2 hz2
  -- the sums for `Rn`
  have hRim : Q i ∈ S.blocks.erase Rn := Finset.mem_erase.mpr ⟨hRni.symm, hQi⟩
  have hsumR : ∑ R ∈ (S.blocks.erase Rn).erase (Q i), S.Xi Rn R =
      (2 : ℚ) • ind Rn - S.Xi Rn (Q i) := by
    have hs := S.Xi_sum hURn
    rw [← Finset.add_sum_erase _ _ hRnb, ← Finset.add_sum_erase _ _ hRim, hXRR] at hs
    rw [show (2 : ℚ) • ind Rn - S.Xi Rn (Q i) =
      (3 : ℚ) • ind Rn - ind Rn - S.Xi Rn (Q i) by module, ← hs]
    abel
  have hksumR : ∑ R ∈ (S.blocks.erase Rn).erase (Q i), S.kap Rn R = 32 := by
    have hs := S.kap_sum hURn
    rw [← Finset.add_sum_erase _ _ hRnb, ← Finset.add_sum_erase _ _ hRim, hkRR, hkRi, hR32] at hs
    omega
  have hvalR : ∀ R ∈ (S.blocks.erase Rn).erase (Q i), S.kap Rn R ≠ 0 → S.kap Rn R = 32 := by
    intro R hR hpos
    obtain ⟨r, rfl⟩ := S.mem_blocks.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hR))
    have hdv := S.om_Y (y := rn) (q := r) (by rw [hrn]; exact hR32)
    rw [hrn] at hdv
    have hle : S.kap Rn (S.blk r) ≤ 32 := by
      rw [← hksumR]
      exact Finset.single_le_sum (f := fun R => S.kap Rn R) (fun _ _ => Nat.zero_le _) hR
    obtain ⟨t, ht⟩ := hdv
    omega
  -- the new chain
  have e1 : (if i + 1 = i + 1 then Rn else Q (i + 1)) = Rn := if_pos rfl
  have e2 : (if i + 1 - 1 = i + 1 then Rn else Q (i + 1 - 1)) = Q i := by
    rw [if_neg (by omega), Nat.add_sub_cancel]
  refine ⟨fun k => if k = i + 1 then Rn else Q k, S.Xi Rn (Q i), d1, d2, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hd10, hd20, ?_, ?_, ?_⟩
  · simp [hQ0]
  · intro k hk
    simp only
    split_ifs with hki
    · exact hRnb
    · exact hmem k (by omega)
  · intro k hk k' hk' hkk
    simp only at hkk
    split_ifs at hkk with h1 h2 h2
    · omega
    · exact absurd hkk (hRnnew k' (by omega))
    · exact absurd hkk.symm (hRnnew k (by omega))
    · exact hinj k (by omega) k' (by omega) hkk
  · intro k hk
    simp only
    split_ifs with h1
    · exact hXRR
    · exact hXi k (by omega)
  · intro k hk1 hk2
    simp only
    split_ifs with h1
    · exact hR32
    · exact hdim k hk1 (by omega)
  · intro k hk R hR hpos
    simp only [show k ≠ i + 1 by omega, if_false] at hpos ⊢
    rcases Nat.lt_or_ge k i with hlt | hge
    · rw [if_neg (show k + 1 ≠ i + 1 by omega), if_neg (show k - 1 ≠ i + 1 by omega)]
      exact hlink k hlt R hR hpos
    · have hki : k = i := by omega
      subst hki
      rw [if_pos rfl, if_neg (show k - 1 ≠ k + 1 by omega)]
      by_cases h1 : R = Q k
      · exact Or.inl h1
      · by_cases h2 : R = Q (k - 1)
        · exact Or.inr (Or.inr h2)
        · have hr : R ∈ (S.blocks.erase (Q k)).erase (Q (k - 1)) :=
            Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hR⟩⟩
          by_contra hno
          exact hpos (hrest R hr (fun h => hno (Or.inr (Or.inl h))))
  · exact hEX'
  · simp only [if_true]; exact hLX'
  · exact hsX'
  · exact hX'X'
  · simp only [if_true]; rw [e2]; exact hsumR
  · simp only [if_true]; rw [e2]; exact hksumR
  · simp only [if_true]; rw [e2]; exact hvalR
  · simp only [if_true]; exact hd1
  · simp only [if_true]; exact hd2
  · rw [dotProduct_comm]; exact hd2d1
  · exact hX'd1
  · exact hX'd2

lemma chain_base {u y : ι} (h16 : (S.blk u).card = 16) (h32 : (S.blk y).card = 32)
    (hl : S.Linked (S.blk u) (S.blk y)) (hXU : S.Xi (S.blk u) (S.blk u) = ind (S.blk u))
    (honly : ∀ R ∈ S.blocks, R ≠ S.blk u → S.kap (S.blk u) R ≠ 0 → R = S.blk y) :
    S.ChainInv u 0 := by
  have hU := S.isUnion_blk u
  obtain ⟨u1, u2, hob⟩ := S.exists_ob hU h16
  have hkUU : S.kap (S.blk u) (S.blk u) = 16 := by
    have := S.Xi_trace (S.blk u) (S.blk u)
    rw [hXU, trace_ind, h16] at this
    exact_mod_cast this.symm
  have hkUY : S.kap (S.blk u) (S.blk y) = 32 := by
    rcases S.om_U h16 hl with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ <;> omega
  refine ⟨fun _ => S.blk u, 0, u1, u2, rfl, fun _ _ => S.blk_mem_blocks u,
    fun k hk k' hk' _ => by omega, fun _ _ => hXU, fun k h1 h2 => by omega,
    fun k hk => by omega, ?_, fun _ _ h => by simp at h, by simp, by simp, ?_, ?_, ?_,
    hob.1, hob.2.1, hob.2.2.1, hob.2.2.2.1, hob.2.2.2.2, by simp, by simp⟩
  · exact ⟨fun i => by simp, by simp⟩
  · simp only [Nat.zero_sub, Finset.erase_idem, sub_zero]
    have hs := S.Xi_sum hU
    rw [← Finset.add_sum_erase _ _ (S.blk_mem_blocks u), hXU] at hs
    rw [← sub_eq_iff_eq_add'.mpr hs.symm]
    module
  · simp only [Nat.zero_sub, Finset.erase_idem]
    have hs := S.kap_sum hU
    rw [← Finset.add_sum_erase _ _ (S.blk_mem_blocks u), hkUU, h16] at hs
    omega
  · simp only [Nat.zero_sub, Finset.erase_idem]
    intro R hR hpos
    have := honly R (Finset.mem_of_mem_erase hR) (Finset.ne_of_mem_erase hR) hpos
    rw [this, hkUY]

/-- the chain cannot be continued forever -/
lemma chain_false {u : ι} (h16 : (S.blk u).card = 16) (h0 : S.ChainInv u 0) : False := by
  have hall : ∀ i, S.ChainInv u i := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih => exact S.chain_step h16 ih
  obtain ⟨Q, -, -, -, -, hmem, hinj, -⟩ := hall S.blocks.card
  have hsub : (Finset.range (S.blocks.card + 1)).image Q ⊆ S.blocks := by
    intro R hR
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hR
    exact hmem k (by rw [Finset.mem_range] at hk; omega)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn (fun a ha b hb hab => hinj a
    (by rw [Finset.coe_range, Set.mem_Iio] at ha; omega) b
    (by rw [Finset.coe_range, Set.mem_Iio] at hb; omega) hab), Finset.card_range] at hcard
  omega

/-- part (a) of the chain lemma for dimensions `16` and `32` -/
theorem a6_nine_a {u y : ι} (h16 : (S.blk u).card = 16) (h32 : (S.blk y).card = 32)
    (hl : S.Linked (S.blk u) (S.blk y)) :
    S.kap (S.blk u) (S.blk u) = 0 ∧
      ∃ u' : ι, (S.blk u').card = 16 ∧ S.Linked (S.blk u) (S.blk u') ∧
        S.kap (S.blk u) (S.blk u') = 16 ∧
        ∀ r : ι, S.Linked (S.blk u) (S.blk r) → S.blk r = S.blk y ∨ S.blk r = S.blk u' := by
  have hU := S.isUnion_blk u
  have hUY : S.blk u ≠ S.blk y := hl.1
  obtain ⟨hno8, -⟩ := S.a6_l32 h16 h32 hl
  have hkUY : S.kap (S.blk u) (S.blk y) = 32 := by
    rcases S.om_U h16 hl with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ <;> omega
  have hYmem : S.blk y ∈ S.blocks.erase (S.blk u) :=
    Finset.mem_erase.mpr ⟨hUY.symm, S.blk_mem_blocks y⟩
  have hks := S.kap_sum hU
  rw [← Finset.add_sum_erase _ _ (S.blk_mem_blocks u), ← Finset.add_sum_erase _ _ hYmem, hkUY,
    h16] at hks
  have hlinkedOf : ∀ R ∈ (S.blocks.erase (S.blk u)).erase (S.blk y), S.kap (S.blk u) R ≠ 0 →
      ∃ r, S.blk r = R ∧ S.Linked (S.blk u) (S.blk r) := by
    intro R hR hpos
    obtain ⟨r, rfl⟩ := S.mem_blocks.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hR))
    exact ⟨r, rfl, (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hR)).symm,
      Nat.pos_of_ne_zero hpos⟩
  rcases S.kap_self_le h16 with hk0 | hk16
  · refine ⟨hk0, ?_⟩
    rw [hk0] at hks
    have hval : ∀ R ∈ (S.blocks.erase (S.blk u)).erase (S.blk y), S.kap (S.blk u) R ≠ 0 →
        S.kap (S.blk u) R = 16 := by
      intro R hR hpos
      obtain ⟨r, rfl, hr⟩ := hlinkedOf R hR hpos
      have hle : S.kap (S.blk u) (S.blk r) ≤ 16 := by
        have := Finset.single_le_sum (f := fun R => S.kap (S.blk u) R)
          (fun _ _ => Nat.zero_le _) hR
        omega
      rcases S.om_U h16 hr with ⟨h8, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd hr (hno8 r h8)
      · omega
      · omega
    obtain ⟨U', hU', hkU', hrest⟩ := unique_pos _ _ 16 (by norm_num) (by omega) hval
    obtain ⟨u', rfl, hlu'⟩ := hlinkedOf U' hU' (by omega)
    have h16' : (S.blk u').card = 16 := by
      rcases S.om_U h16 hlu' with ⟨h8, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd hlu' (hno8 u' h8)
      · exact h
      · omega
    refine ⟨u', h16', hlu', hkU', fun r hr => ?_⟩
    by_cases h1 : S.blk r = S.blk y
    · exact Or.inl h1
    · right
      by_contra h2
      have hmem : S.blk r ∈ (S.blocks.erase (S.blk u)).erase (S.blk y) :=
        Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨hr.1.symm, S.blk_mem_blocks r⟩⟩
      exact absurd hr.2 (by rw [hrest _ hmem h2]; norm_num)
  · -- `w_U = 1`: the chain
    exfalso
    have hXU : S.Xi (S.blk u) (S.blk u) = ind (S.blk u) := by
      obtain ⟨-, hX, -⟩ := S.a6_self h16
      have hw : S.wU (S.blk u) = 1 := by unfold wU; rw [hk16]
      rw [hX, hw]; simp
    rw [hk16] at hks
    have honly : ∀ R ∈ S.blocks, R ≠ S.blk u → S.kap (S.blk u) R ≠ 0 → R = S.blk y := by
      intro R hR hRU hpos
      by_contra hRY
      have hmem : R ∈ (S.blocks.erase (S.blk u)).erase (S.blk y) :=
        Finset.mem_erase.mpr ⟨hRY, Finset.mem_erase.mpr ⟨hRU, hR⟩⟩
      have := Finset.single_le_sum (f := fun R => S.kap (S.blk u) R)
        (fun _ _ => Nat.zero_le _) hmem
      omega
    exact S.chain_false h16 (S.chain_base h16 h32 hl hXU honly)

/-- part (b) of the chain lemma for dimensions `16` and `32` -/
theorem a6_nine_b {u y u' : ι} (h16 : (S.blk u).card = 16) (h32 : (S.blk y).card = 32)
    (hl : S.Linked (S.blk u) (S.blk y)) (h16' : (S.blk u').card = 16)
    (hl' : S.Linked (S.blk u) (S.blk u')) :
    ∃ y' : ι, (S.blk y').card = 32 ∧ S.Linked (S.blk u') (S.blk y') := by
  by_contra hno
  push_neg at hno
  have hU := S.isUnion_blk u
  have hU' := S.isUnion_blk u'
  have hY := S.isUnion_blk y
  have hUU' : S.blk u ≠ S.blk u' := hl'.1
  have hU'Y : S.blk u' ≠ S.blk y := by intro h; rw [h] at h16'; omega
  have hUY : S.blk u ≠ S.blk y := hl.1
  obtain ⟨hk0, u'', h16'', hl'', hk'', hlinks⟩ := S.a6_nine_a h16 h32 hl
  have hu'' : S.blk u' = S.blk u'' := by
    rcases hlinks u' hl' with h | h
    · exact absurd h hU'Y
    · exact h
  rw [← hu''] at hk''
  obtain ⟨c, hc, hkc, hXc, hXc', -⟩ := S.a6_pair h16 h16' hl'
  have hc1 : c = 1 := by omega
  subst hc1
  simp only [Nat.cast_one, one_smul] at hXc hXc'
  have hσσ' : S.Zm (S.blk u) (S.blk u') * S.Zm (S.blk u') (S.blk u) = (2 : ℚ) • ind (S.blk u) := by
    rw [S.ZZ_eq hU hU', hXc]
  have hσ'σ : S.Zm (S.blk u') (S.blk u) * S.Zm (S.blk u) (S.blk u') = (2 : ℚ) • ind (S.blk u') := by
    rw [S.ZZ_eq hU' hU, hXc']
  have hzU : S.Zm (S.blk u) (S.blk u) = 0 := S.Zm_zero_of_kap hU hk0
  have hkYU' : S.kap (S.blk y) (S.blk u') = 0 := by
    by_contra hne
    exact hno y h32 (S.linked_symm ⟨hU'Y.symm, Nat.pos_of_ne_zero hne⟩)
  -- `σ` kills nothing: `σ M = 0` gives `M = 0` for `M` with rows in `U'`
  have hσinj : ∀ M : Matrix ι ι ℚ, ind (S.blk u') * M = M →
      S.Zm (S.blk u) (S.blk u') * M = 0 → M = 0 := by
    intro M hM h0
    have h2 := congrArg (fun N => S.Zm (S.blk u') (S.blk u) * N) h0
    simp only [Matrix.mul_zero, ← Matrix.mul_assoc, hσ'σ, Matrix.smul_mul, hM] at h2
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  -- `z_U' = 0`
  have hzU' : S.Zm (S.blk u') (S.blk u') = 0 := by
    have hs := S.Zm_sum (p := u) (q := u') hUU'
    rw [Finset.sum_eq_single (S.blk u') (fun R hR hne => by
        by_cases hRU : R = S.blk u
        · rw [hRU, hzU, Matrix.zero_mul]
        · by_cases hRY : R = S.blk y
          · rw [hRY, S.Zm_zero_of_kap hY hkYU', Matrix.mul_zero]
          · obtain ⟨r, rfl⟩ := S.mem_blocks.mp hR
            have : S.kap (S.blk u) (S.blk r) = 0 := by
              by_contra hpos
              rcases hlinks r ⟨fun h => hRU h.symm, Nat.pos_of_ne_zero hpos⟩ with h | h
              · exact hRY h
              · exact hne (h.trans hu''.symm)
            rw [S.Zm_zero_of_kap hU this, Matrix.zero_mul])
      (fun h => absurd (S.blk_mem_blocks u') h)] at hs
    exact hσinj _ (ind_mul_of_lies (S.Zm_lies _ _)) hs
  have hkU'U' : S.kap (S.blk u') (S.blk u') = 0 := by
    have h := S.ZZ_eq hU' hU'
    rw [hzU', Matrix.zero_mul] at h
    have hX : S.Xi (S.blk u') (S.blk u') = 0 :=
      (smul_eq_zero.mp h.symm).resolve_left two_ne_zero
    have := S.Xi_trace (S.blk u') (S.blk u')
    rw [hX, trace_zero] at this
    exact_mod_cast this.symm
  -- a block `R ≠ U` linked to `U'`
  have hRfacts : ∀ r, S.Linked (S.blk u') (S.blk r) → S.blk r ≠ S.blk u →
      S.Linked (S.blk y) (S.blk r) ∧ (S.blk r).card = 16 ∧ S.kap (S.blk u') (S.blk r) = 16 ∧
      S.kap (S.blk r) (S.blk y) = 32 ∧
      ∀ r', S.Linked (S.blk r) (S.blk r') → S.blk r' = S.blk y ∨ S.blk r' = S.blk u' := by
    intro r hr hrU
    have hrY : S.blk r ≠ S.blk y := fun h => hno y h32 (h ▸ hr)
    -- `σ ζ_{U'R} + ζ_{UY} ζ_{YR} = 0`
    have hs := S.Zm_sum (p := u) (q := r) (Ne.symm hrU)
    rw [Finset.sum_eq_add (S.blk u') (S.blk y) hU'Y (fun R hR hR' => by
        by_cases hRU : R = S.blk u
        · rw [hRU, hzU, Matrix.zero_mul]
        · obtain ⟨r0, rfl⟩ := S.mem_blocks.mp hR
          have : S.kap (S.blk u) (S.blk r0) = 0 := by
            by_contra hpos
            rcases hlinks r0 ⟨fun h => hRU h.symm, Nat.pos_of_ne_zero hpos⟩ with h | h
            · exact hR'.2 h
            · exact hR'.1 (h.trans hu''.symm)
          rw [S.Zm_zero_of_kap hU this, Matrix.zero_mul])
      (fun h => absurd (S.blk_mem_blocks u') h) (fun h => absurd (S.blk_mem_blocks y) h)] at hs
    have hYr : S.Linked (S.blk y) (S.blk r) := by
      refine ⟨hrY.symm, ?_⟩
      by_contra hpos
      push_neg at hpos
      have h0 : S.kap (S.blk y) (S.blk r) = 0 := by omega
      rw [S.Zm_zero_of_kap hY h0, Matrix.mul_zero, add_zero] at hs
      have := hσinj _ (ind_mul_of_lies (S.Zm_lies _ _)) hs
      exact ((S.Zm_ne_zero_iff u' r).mpr hr.2) this
    have h16r : (S.blk r).card = 16 := by
      rcases S.om_U h16' hr with ⟨h8, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · rcases S.om_T h8 (S.linked_symm hYr) with h | ⟨h, -⟩ <;> omega
      · exact h
      · exact absurd hr (hno r h)
    obtain ⟨hkr0, r'', h16r'', hlr'', hkr'', hlinksr⟩ := S.a6_nine_a h16r h32 (S.linked_symm hYr)
    have hr'' : S.blk u' = S.blk r'' := by
      rcases hlinksr u' (S.linked_symm hr) with h | h
      · exact absurd h hU'Y
      · exact h
    have hkrY : S.kap (S.blk r) (S.blk y) = 32 := by
      rcases S.om_U h16r (S.linked_symm hYr) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ <;> omega
    refine ⟨hYr, h16r, ?_, hkrY, fun r' h' => ?_⟩
    · rw [S.kap_symm, hr'', hkr'']
    · rcases hlinksr r' h' with h | h
      · exact Or.inl h
      · exact Or.inr (h.trans hr''.symm)
  -- exactly two such blocks
  have hU'mem : S.blk u ∈ S.blocks.erase (S.blk u') :=
    Finset.mem_erase.mpr ⟨hUU', S.blk_mem_blocks u⟩
  have hks := S.kap_sum hU'
  rw [← Finset.add_sum_erase _ _ (S.blk_mem_blocks u'), ← Finset.add_sum_erase _ _ hU'mem,
    hkU'U', S.kap_symm, hk'', h16'] at hks
  have hlinkedOf : ∀ R ∈ (S.blocks.erase (S.blk u')).erase (S.blk u), S.kap (S.blk u') R ≠ 0 →
      ∃ r, S.blk r = R ∧ S.Linked (S.blk u') (S.blk r) ∧ S.blk r ≠ S.blk u := by
    intro R hR hpos
    obtain ⟨r, rfl⟩ := S.mem_blocks.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hR))
    exact ⟨r, rfl, ⟨(Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hR)).symm,
      Nat.pos_of_ne_zero hpos⟩, Finset.ne_of_mem_erase hR⟩
  have hsum2 : ∑ R ∈ (S.blocks.erase (S.blk u')).erase (S.blk u), S.kap (S.blk u') R = 2 * 16 := by
    omega
  obtain ⟨R1, hR1, R2, hR2, h12, hk1, hk2, hrest⟩ := two_pos _ _ 16 (by norm_num) hsum2
    (fun R hR hpos => by
      obtain ⟨r, rfl, hr, hrU⟩ := hlinkedOf R hR hpos
      exact (hRfacts r hr hrU).2.2.1)
  obtain ⟨r1, rfl, hr1, hr1U⟩ := hlinkedOf R1 hR1
    (by rw [show S.kap (S.blk u') R1 = 16 from hk1]; norm_num)
  obtain ⟨r2, rfl, hr2, hr2U⟩ := hlinkedOf R2 hR2
    (by rw [show S.kap (S.blk u') R2 = 16 from hk2]; norm_num)
  obtain ⟨hYr1, h161, -, hk1Y, hl1⟩ := hRfacts r1 hr1 hr1U
  obtain ⟨hYr2, h162, -, hk2Y, hl2⟩ := hRfacts r2 hr2 hr2U
  -- `Y` is linked only to `U, R₁, R₂`
  have hkYU : S.kap (S.blk y) (S.blk u) = 32 := by
    rw [S.kap_symm]; rcases S.om_U h16 hl with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ <;> omega
  have hF : ({S.blk u, S.blk r1, S.blk r2} : Finset (Finset ι)) ⊆ S.blocks := S.blocks_triple
  have hr1u : S.blk r1 ≠ S.blk u := hr1U
  have hr2u : S.blk r2 ≠ S.blk u := hr2U
  have hYonly := S.kap_rest_zero hY {S.blk u, S.blk r1, S.blk r2} hF (by
    rw [Finset.sum_insert (by simp [hr1u.symm, hr2u.symm]), Finset.sum_pair h12, hkYU,
      S.kap_symm, hk1Y, S.kap_symm, hk2Y, h32]; norm_num)
  -- the closed set `U ∪ U' ∪ R₁ ∪ R₂ ∪ Y`
  have hR1U' : S.blk r1 ≠ S.blk u' := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hR1)
  have hR2U' : S.blk r2 ≠ S.blk u' := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hR2)
  have hR1Y : S.blk r1 ≠ S.blk y := fun h => hYr1.1 h.symm
  have hR2Y : S.blk r2 ≠ S.blk y := fun h => hYr2.1 h.symm
  set P := S.blk u ∪ S.blk u' ∪ S.blk r1 ∪ S.blk r2 ∪ S.blk y with hP
  have hPU : S.IsUnion P :=
    S.isUnion_union (S.isUnion_union (S.isUnion_union (S.isUnion_union hU hU')
      (S.isUnion_blk r1)) (S.isUnion_blk r2)) hY
  have hin : ∀ k, S.blk k = S.blk u ∨ S.blk k = S.blk u' ∨ S.blk k = S.blk r1 ∨
      S.blk k = S.blk r2 ∨ S.blk k = S.blk y → k ∈ P := by
    intro k hk
    have hkk := S.self_mem_blk k
    simp only [hP, Finset.mem_union]
    rcases hk with h | h | h | h | h <;> rw [h] at hkk
    · exact Or.inl (Or.inl (Or.inl (Or.inl hkk)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hkk)))
    · exact Or.inl (Or.inl (Or.inr hkk))
    · exact Or.inl (Or.inr hkk)
    · exact Or.inr hkk
  have hlinks : ∀ j ∈ P, ∀ k ∉ P, S.kap (S.blk j) (S.blk k) = 0 := by
    intro j hj k hk
    by_contra hne
    have hk5 : ¬ (S.blk k = S.blk u ∨ S.blk k = S.blk u' ∨ S.blk k = S.blk r1 ∨
        S.blk k = S.blk r2 ∨ S.blk k = S.blk y) := fun h => hk (hin k h)
    push_neg at hk5
    obtain ⟨k1, k2, k3, k4, k5⟩ := hk5
    simp only [hP, Finset.mem_union] at hj
    rcases hj with (((hj | hj) | hj) | hj) | hj <;> rw [S.mem_blk_eq hj] at hne
    · rcases hlinks k ⟨k1.symm, Nat.pos_of_ne_zero hne⟩ with h | h
      · exact k5 h
      · exact k2 (h.trans hu''.symm)
    · have hr : S.blk k ∈ (S.blocks.erase (S.blk u')).erase (S.blk u) :=
        Finset.mem_erase.mpr ⟨k1, Finset.mem_erase.mpr ⟨k2, S.blk_mem_blocks k⟩⟩
      exact hne (hrest _ hr k3 k4)
    · rcases hl1 k ⟨k3.symm, Nat.pos_of_ne_zero hne⟩ with h | h
      · exact k5 h
      · exact k2 h
    · rcases hl2 k ⟨k4.symm, Nat.pos_of_ne_zero hne⟩ with h | h
      · exact k5 h
      · exact k2 h
    · exact hne (hYonly _ (S.blk_mem_blocks k) (by simp [k1, k3, k4]))
  have hcard : P.card = 96 := by
    have d1 : Disjoint (S.blk u) (S.blk u') := S.blk_disj hUU'
    have d2 : Disjoint (S.blk u ∪ S.blk u') (S.blk r1) :=
      Finset.disjoint_union_left.mpr ⟨S.blk_disj hr1u.symm, S.blk_disj hR1U'.symm⟩
    have d3 : Disjoint (S.blk u ∪ S.blk u' ∪ S.blk r1) (S.blk r2) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨S.blk_disj hr2u.symm, S.blk_disj hR2U'.symm⟩, S.blk_disj h12⟩
    have d4 : Disjoint (S.blk u ∪ S.blk u' ∪ S.blk r1 ∪ S.blk r2) (S.blk y) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨S.blk_disj hUY, S.blk_disj hU'Y⟩, S.blk_disj hR1Y⟩,
        S.blk_disj hR2Y⟩
    rw [hP, Finset.card_union_of_disjoint d4, Finset.card_union_of_disjoint d3,
      Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, h16, h16', h161,
      h162, h32]
  exact S.closed_32 (S.closed_of_links hPU hlinks) ⟨u, by simp [hP, S.self_mem_blk u]⟩
    (by rw [hcard]; norm_num)

end

end Set53
end ODs
