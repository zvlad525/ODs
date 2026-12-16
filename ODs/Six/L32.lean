import ODs.Six.Self

/-!
# The link lemma for dimensions `16` and `32`
-/

open Matrix Finset

namespace ODs
namespace Set53

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

/-- `Σ_R ⟨v, ξ_PR v⟩ = 3 ⟨v, v⟩` on `F_P` (part (c) of the lemma on the maps `ζ_PQ` and `ξ_PQ`) -/
lemma Xi_dot_sum {P : Finset ι} (hP : S.IsUnion P) {v : ι → ℚ} (hv : v ∈ S.Fsp P) :
    ∑ R ∈ S.blocks, v ⬝ᵥ S.Xi P R *ᵥ v = 3 * (v ⬝ᵥ v) := by
  have hs := congrArg (fun M => v ⬝ᵥ M *ᵥ v) (S.Xi_sum hP)
  simp only [Matrix.sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul,
    ind_mulVec_of_supp hv.2] at hs
  exact hs

/-- a map of a plane with the roots `μ ≠ μ'` of `ρ² - tρ + δ` has an eigenvector for `μ` -/
theorem exists_eig {U : Finset ι} (hU : S.IsUnion U) (h16 : U.card = 16) {X : Matrix ι ι ℚ}
    (hE : S.IsEquiv X) (hL : LiesIn X U U) {μ μ' : ℚ} (hsum : μ + μ' = tq X)
    (hprod : μ * μ' = dq X) (hne : μ ≠ μ') :
    ∃ v ∈ S.Fsp U, v ≠ 0 ∧ X *ᵥ v = μ • v := by
  by_contra hno
  push_neg at hno
  have hch := S.ch2 hU h16 hE hL
  have hall : ∀ w ∈ S.Fsp U, X *ᵥ w = (μ' • ind U) *ᵥ w := by
    intro w hw
    have hvm : X *ᵥ w - μ' • w ∈ S.Fsp U :=
      (S.Fsp U).sub_mem (S.mulVec_Fsp hE hL hw) ((S.Fsp U).smul_mem _ hw)
    have heig : X *ᵥ (X *ᵥ w - μ' • w) = μ • (X *ᵥ w - μ' • w) := by
      have := congrArg (fun M => M *ᵥ w) hch
      simp only [add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec, zero_mulVec,
        ind_mulVec_of_supp hw.2] at this
      rw [mulVec_sub, mulVec_smul, smul_sub, smul_smul, ← hsum, ← hprod] at *
      rw [← sub_eq_zero]
      rw [← this]
      module
    by_contra hneq
    have h0 : X *ᵥ w - μ' • w ≠ 0 := by
      intro h0; apply hneq; rw [smul_mulVec, ind_mulVec_of_supp hw.2]; exact sub_eq_zero.mp h0
    exact hno _ hvm h0 heig
  have hX := S.lift_eq hU hE (S.equiv_smul _ (S.ind_equiv hU)) (mul_ind_of_lies hL)
    (by rw [Matrix.smul_mul, ind_mul_ind]) hall
  have ht : tq X = 2 * μ' := by
    rw [hX, tq_smul]; unfold tq; rw [trace_ind, h16]; norm_num; ring
  exact hne (by linarith)

/-- the eigenvalue argument: a sum of positive semidefinite maps `ξ_PR` with
`⟨v, Σ ξ_PR v⟩ = 0` kills `v` termwise -/
lemma Xi_ker_of_sum {P : Finset ι} (hP : S.IsUnion P) (F : Finset (Finset ι)) (hF : F ⊆ S.blocks)
    {v : ι → ℚ} (hv : v ∈ S.Fsp P) (h : ∑ R ∈ F, v ⬝ᵥ S.Xi P R *ᵥ v = 0) :
    ∀ R ∈ F, S.Xi P R *ᵥ v = 0 := by
  intro R hR
  have hnn : ∀ R ∈ F, 0 ≤ v ⬝ᵥ S.Xi P R *ᵥ v := fun R _ => S.Xi_psd P R v
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h R hR
  obtain ⟨r, rfl⟩ := S.mem_blocks.mp (hF hR)
  exact S.psd_ker (S.Xi_equiv hP (S.isUnion_blk r)) (S.Xi_lies P _) (S.Xi_symm P _)
    (S.Xi_psd' P _) hv h0

/-- a block of dimension `16` linked to a block of dimension `8`: the map `ξ_UY` for a linked
`Y` of dimension `32` has a kernel vector -/
lemma l32_part1 {u y t : ι} (h16 : (S.blk u).card = 16) (h32 : (S.blk y).card = 32)
    (hl : S.Linked (S.blk u) (S.blk y)) (h8 : (S.blk t).card = 8)
    (hlt : S.Linked (S.blk u) (S.blk t)) : False := by
  have hU := S.isUnion_blk u
  have hY := S.isUnion_blk y
  have hT := S.isUnion_blk t
  have hYT : S.blk y ≠ S.blk t := by intro h; rw [h] at h32; omega
  have hTlink := S.linked_symm hlt
  -- `ζ_YU ζ_UT = 0`
  have hsum := S.Zm_sum (p := y) (q := t) hYT
  have hterm : ∀ R ∈ S.blocks, R ≠ S.blk u → S.Zm (S.blk y) R * S.Zm R (S.blk t) = 0 := by
    intro R hR hRU
    obtain ⟨r, rfl⟩ := S.mem_blocks.mp hR
    by_cases hRT : S.kap (S.blk r) (S.blk t) = 0
    · rw [S.Zm_zero_of_kap (S.isUnion_blk r) hRT, Matrix.mul_zero]
    · by_cases hrt : S.blk r = S.blk t
      · rw [hrt] at hRT ⊢
        exfalso; apply hRT
        unfold kap
        exact Finset.sum_eq_zero (fun j hj => (S.wt_eq_zero_iff j _).mpr
          (fun k hk => S.eight_CTT h8 j hj k hk))
      · have hl' : S.Linked (S.blk t) (S.blk r) := S.linked_symm ⟨hrt, Nat.pos_of_ne_zero hRT⟩
        rcases S.om_T h8 hl' with h8r | ⟨h16r, -⟩
        · -- `R` has dimension `8`, so `Y` is not linked to `R`
          have hYR : S.kap (S.blk y) (S.blk r) = 0 := by
            by_contra hne
            by_cases hyr : S.blk y = S.blk r
            · rw [hyr] at h32; omega
            · rcases S.om_T h8r (S.linked_symm ⟨hyr, Nat.pos_of_ne_zero hne⟩) with h | ⟨h, -⟩ <;>
                omega
          rw [S.Zm_zero_of_kap hY hYR, Matrix.zero_mul]
        · exact absurd (S.eight_one16 h8 h16r h16 hl' hTlink) hRU
  rw [Finset.sum_eq_single (S.blk u) hterm (fun h => absurd (S.blk_mem_blocks u) h)] at hsum
  -- `ξ_UY u_T = 0`
  obtain ⟨hd, hn⟩ := S.eight_d h8 h16 hlt
  have hfT := S.fT_mem h8
  have huT : S.uT (S.blk u) (S.blk t) ∈ S.Fsp (S.blk u) :=
    S.mulVec_Fsp (S.Zm_equiv hU hT) (S.Zm_lies _ _) hfT
  have hker : S.Xi (S.blk u) (S.blk y) *ᵥ S.uT (S.blk u) (S.blk t) = 0 := by
    have h2 : (2 : ℚ) • S.Xi (S.blk u) (S.blk y) = S.Zm (S.blk u) (S.blk y) * S.Zm (S.blk y) (S.blk u) :=
      (S.ZZ_eq hU hY).symm
    have : (2 : ℚ) • (S.Xi (S.blk u) (S.blk y) *ᵥ S.uT (S.blk u) (S.blk t)) = 0 := by
      rw [← smul_mulVec, h2]
      unfold uT
      rw [mulVec_mulVec, Matrix.mul_assoc, hsum, Matrix.mul_zero, zero_mulVec]
    simpa using this
  have hnu := S.nu_pos h8
  have hu0 : S.uT (S.blk u) (S.blk t) ≠ 0 := by
    intro h0; rw [h0, zero_dotProduct] at hn; linarith
  have hkUY : S.kap (S.blk u) (S.blk y) = 32 := by
    rcases S.om_U h16 hl with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ <;> omega
  have hdq := S.dq_of_ker hU h16 (S.Xi_equiv hU hY) (S.Xi_lies _ _) huT hu0 hker
  rcases S.first_fact' h16 hkUY with h | h
  · rw [h, smul_mulVec, ind_mulVec_of_supp huT.2] at hker
    exact hu0 (by simpa using hker)
  · rw [hdq] at h; norm_num at h

/-- the link lemma for dimensions `16` and `32` -/
theorem a6_l32 {u y : ι} (h16 : (S.blk u).card = 16) (h32 : (S.blk y).card = 32)
    (hl : S.Linked (S.blk u) (S.blk y)) :
    (∀ t : ι, (S.blk t).card = 8 → ¬ S.Linked (S.blk u) (S.blk t)) ∧
      S.Xi (S.blk u) (S.blk y) = (2 : ℚ) • ind (S.blk u) := by
  have part1 : ∀ t : ι, (S.blk t).card = 8 → ¬ S.Linked (S.blk u) (S.blk t) :=
    fun t h8 hlt => S.l32_part1 h16 h32 hl h8 hlt
  refine ⟨part1, ?_⟩
  have hU := S.isUnion_blk u
  have hY := S.isUnion_blk y
  have hUY : S.blk u ≠ S.blk y := hl.1
  have hkUY : S.kap (S.blk u) (S.blk y) = 32 := by
    rcases S.om_U h16 hl with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ <;> omega
  rcases S.first_fact' h16 hkUY with h | hd
  · exact h
  exfalso
  have hE := S.Xi_equiv hU hY
  have hL := S.Xi_lies (S.blk u) (S.blk y)
  have ht : tq (S.Xi (S.blk u) (S.blk y)) = 4 := by rw [S.tq_Xi, hkUY]; norm_num
  obtain ⟨v, hv, hv0, hv3⟩ := S.exists_eig hU h16 hE hL (μ := 3) (μ' := 1) (by rw [ht]; norm_num)
    (by rw [hd]; norm_num) (by norm_num)
  obtain ⟨hw, hXU, -⟩ := S.a6_self h16
  have hvv := dot_self_pos hv0
  -- the sum over the other blocks
  have hdot := S.Xi_dot_sum hU hv
  rw [← Finset.add_sum_erase _ _ (S.blk_mem_blocks u),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hUY.symm, S.blk_mem_blocks y⟩), hXU, hv3,
    smul_mulVec, ind_mulVec_of_supp hv.2, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul] at hdot
  have hnn : 0 ≤ ∑ R ∈ (S.blocks.erase (S.blk u)).erase (S.blk y), v ⬝ᵥ S.Xi (S.blk u) R *ᵥ v :=
    Finset.sum_nonneg (fun R _ => S.Xi_psd _ R v)
  have hw0 : S.wU (S.blk u) = 0 := by
    have : ((S.wU (S.blk u) : ℕ) : ℚ) * (v ⬝ᵥ v) ≤ 0 := by linarith
    have : ((S.wU (S.blk u) : ℕ) : ℚ) ≤ 0 := by
      by_contra hc; push_neg at hc; nlinarith
    exact_mod_cast le_antisymm (by exact_mod_cast this) (Nat.zero_le _)
  rw [hw0, Nat.cast_zero, zero_mul, zero_add] at hdot
  have hrest0 : ∑ R ∈ (S.blocks.erase (S.blk u)).erase (S.blk y), v ⬝ᵥ S.Xi (S.blk u) R *ᵥ v = 0 := by
    linarith
  have hsub : (S.blocks.erase (S.blk u)).erase (S.blk y) ⊆ S.blocks :=
    (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hkill := S.Xi_ker_of_sum hU _ hsub hv hrest0
  -- some other block is linked to `U`
  have hkU : S.kap (S.blk u) (S.blk u) = 0 := by
    have : S.kap (S.blk u) (S.blk u) / 16 = 0 := hw0
    rcases S.kap_self_le h16 with h | h <;> [exact h; (rw [h] at this; norm_num at this)]
  have hks := S.kap_sum hU
  rw [← Finset.add_sum_erase _ _ (S.blk_mem_blocks u),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hUY.symm, S.blk_mem_blocks y⟩), hkU,
    hkUY, h16] at hks
  obtain ⟨Q, hQ, hQpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by omega : ∑ R ∈ (S.blocks.erase (S.blk u)).erase (S.blk y), S.kap (S.blk u) R ≠ 0)
  have hQle : S.kap (S.blk u) Q ≤ 16 := by
    have := Finset.single_le_sum (f := fun R => S.kap (S.blk u) R) (fun _ _ => Nat.zero_le _) hQ
    omega
  obtain ⟨hQY, hQ'⟩ := Finset.mem_erase.mp hQ
  obtain ⟨hQU, hQb⟩ := Finset.mem_erase.mp hQ'
  obtain ⟨q, rfl⟩ := S.mem_blocks.mp hQb
  have hlq : S.Linked (S.blk u) (S.blk q) := ⟨hQU.symm, Nat.pos_of_ne_zero hQpos⟩
  rcases S.om_U h16 hlq with ⟨h8, -⟩ | ⟨h16', -⟩ | ⟨-, h⟩
  · exact part1 q h8 hlq
  · obtain ⟨c, hc, -, hXc, -⟩ := S.a6_pair h16 h16' hlq
    have := hkill _ hQ
    rw [hXc, smul_mulVec, ind_mulVec_of_supp hv.2] at this
    have hc0 : (c : ℚ) ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
    exact hv0 ((smul_eq_zero.mp this).resolve_left hc0)
  · omega

end

end Set53
end ODs
