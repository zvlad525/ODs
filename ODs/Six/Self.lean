import ODs.Six.SLem

/-!
# The self-link lemma

For `w_U = 2` with the eigenvalues `1, 3` of `ξ_UU`, the equation `z_U² = 2 ξ_UU` gives `δ(ξ_UU) = δ(z_U)²/4`, so
`δ(z_U)² = 12`.  For `w_U = 3` the equation `z_U² = 6` is
applied to `f₁` of part (b) of the lemma on odd blocks of dimension `16`:
`(α² + 2β²) f₁ + 2αβ f₂ = 6 f₁`, so `αβ = 0` and `α² = 6` or `β² = 3`.
-/

open Matrix Finset

namespace ODs
namespace Set53

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

/-- `w_U = 3` is impossible -/
lemma self_three {u : ι} (h16 : (S.blk u).card = 16)
    (h3 : S.kap (S.blk u) (S.blk u) = 48) : False := by
  have hU := S.isUnion_blk u
  have hcl : ∀ j ∈ S.blk u, ∀ k ∉ S.blk u, S.C j k = 0 := S.full_row (by rw [h3, h16])
  have huniv : S.blk u = Finset.univ := S.hmin _ hU hcl ⟨u, S.self_mem_blk u⟩
  have hodd : S.IsOdd (S.blk u) := by rw [huniv]; exact S.univ_odd
  have hrest := S.kap_rest_zero hU {S.blk u} S.blocks_single (by simp [h3, h16])
  have hX : S.Xi (S.blk u) (S.blk u) = (3 : ℚ) • ind (S.blk u) := by
    have hs := S.Xi_sum hU
    rw [Finset.sum_eq_single (S.blk u)
      (fun R hR hne => S.Xi_zero_of_kap (hrest R hR (by simpa using hne)))
      (fun h => absurd (S.blk_mem_blocks u) h)] at hs
    exact hs
  have hZZ : S.Zm (S.blk u) (S.blk u) * S.Zm (S.blk u) (S.blk u) = (6 : ℚ) • ind (S.blk u) := by
    rw [S.ZZ_eq hU hU, hX, smul_smul]; norm_num
  obtain ⟨f1, f2, hb, h12, h11, h22, α, β, -, -, hz1, hz2⟩ := S.S_b h16 hodd
  have hf1 : f1 ∈ S.Fsp (S.blk u) := by have := (hb.1 0).1; simpa using this
  have hZf1 : S.Zm (S.blk u) (S.blk u) *ᵥ (S.Zm (S.blk u) (S.blk u) *ᵥ f1) = (6 : ℚ) • f1 := by
    rw [mulVec_mulVec, hZZ, smul_mulVec, ind_mulVec_of_supp hf1.2]
  rw [hz1, mulVec_add, mulVec_smul, mulVec_smul, hz1, hz2] at hZf1
  have e1 := congrArg (fun v => v ⬝ᵥ f1) hZf1
  have e2 := congrArg (fun v => v ⬝ᵥ f2) hZf1
  have h21 : f2 ⬝ᵥ f1 = 0 := by rw [dotProduct_comm]; exact h12
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, h11, h22, h12, h21] at e1 e2
  have hab : α * β = 0 := by nlinarith
  rcases mul_eq_zero.mp hab with ha | hb'
  · rw [ha] at e1
    exact rat_sq_ne (n := 3) (by decide) β (by push_cast; nlinarith)
  · rw [hb'] at e1
    exact rat_sq_ne (n := 6) (by decide) α (by push_cast; nlinarith)

/-- `w_U = 2` is impossible -/
lemma self_two {u : ι} (h16 : (S.blk u).card = 16)
    (h2 : S.kap (S.blk u) (S.blk u) = 32) : False := by
  have hU := S.isUnion_blk u
  have hZZ : S.Zm (S.blk u) (S.blk u) * S.Zm (S.blk u) (S.blk u) =
      (2 : ℚ) • S.Xi (S.blk u) (S.blk u) := S.ZZ_eq hU hU
  rcases S.first_fact' h16 h2 with hX | hd
  swap
  · -- the eigenvalues `1, 3`: `δ(ξ) = δ(z)²/4`
    have hdq := S.dq_sq hU h16 (S.Zm_equiv hU hU) (S.Zm_lies (S.blk u) (S.blk u))
    rw [hZZ, dq_smul, hd] at hdq
    exact rat_sq_ne (n := 12) (by decide) (dq (S.Zm (S.blk u) (S.blk u)))
      (by rw [← sq, ← hdq]; norm_num)
  -- `ξ_UU = 2`: `U` is linked to exactly one block `Q`
  have hks := S.kap_sum hU
  rw [← Finset.add_sum_erase _ _ (S.blk_mem_blocks u), h2, h16] at hks
  have hrest : ∑ R ∈ S.blocks.erase (S.blk u), S.kap (S.blk u) R = 16 := by omega
  obtain ⟨Q, hQ, hQpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [hrest]; norm_num : ∑ R ∈ S.blocks.erase (S.blk u), S.kap (S.blk u) R ≠ 0)
  obtain ⟨hQne, hQb⟩ := Finset.mem_erase.mp hQ
  obtain ⟨q, rfl⟩ := S.mem_blocks.mp hQb
  have hl : S.Linked (S.blk u) (S.blk q) := ⟨hQne.symm, Nat.pos_of_ne_zero hQpos⟩
  have hkQ : S.kap (S.blk u) (S.blk q) = 16 := by
    have : S.kap (S.blk u) (S.blk q) ≤ 16 := by
      rw [← hrest]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hQ
    rcases S.om_U h16 hl with ⟨_, h⟩ | ⟨_, h | h | h⟩ | ⟨_, h⟩ <;> omega
  have hzero := S.kap_rest_zero hU {S.blk u, S.blk q} S.blocks_pair
    (by rw [Finset.sum_pair hQne.symm, h2, hkQ, h16])
  have hXQ : S.Xi (S.blk u) (S.blk q) = ind (S.blk u) := by
    have hs := S.Xi_sum hU
    rw [Finset.sum_eq_add (S.blk u) (S.blk q) hQne.symm
      (fun R hR hR' => S.Xi_zero_of_kap (hzero R hR (by simp [hR'.1, hR'.2])))
      (fun h => absurd (S.blk_mem_blocks u) h) (fun h => absurd hQb h), hX] at hs
    have : S.Xi (S.blk u) (S.blk q) = (3 : ℚ) • ind (S.blk u) - (2 : ℚ) • ind (S.blk u) := by
      rw [← hs]; abel
    rw [this, ← sub_smul]; norm_num
  obtain ⟨u1, u2, hob⟩ := S.exists_ob hU h16
  rcases S.om_U h16 hl with ⟨h8, -⟩ | ⟨h16', -⟩ | ⟨h32, h⟩
  · -- `Q` of dimension `8`: `ξ_UQ` has the eigenvalue `0`
    obtain ⟨hd, hn⟩ := S.eight_d h8 h16 hl
    have e1 := (hd u1 hob.1).2
    have e2 := (hd u2 hob.2.1).2
    rw [hXQ, ind_mulVec_of_supp hob.1.2] at e1
    rw [hXQ, ind_mulVec_of_supp hob.2.1.2] at e2
    have hd12 := congrArg₂ (fun x y => x ⬝ᵥ y) e1 e2
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hob.2.2.2.2, hn] at hd12
    have hnu := S.nu_pos h8
    have hab : ((S.nu (S.blk q))⁻¹ * (S.uT (S.blk u) (S.blk q) ⬝ᵥ u1)) *
        ((S.nu (S.blk q))⁻¹ * (S.uT (S.blk u) (S.blk q) ⬝ᵥ u2)) = 0 := by
      have h4 : 4 * S.nu (S.blk q) ≠ 0 := by positivity
      have : (((S.nu (S.blk q))⁻¹ * (S.uT (S.blk u) (S.blk q) ⬝ᵥ u1)) *
          ((S.nu (S.blk q))⁻¹ * (S.uT (S.blk u) (S.blk q) ⬝ᵥ u2))) *
          (4 * S.nu (S.blk q)) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right h4
    rcases mul_eq_zero.mp hab with ha | hb
    · rw [ha, zero_smul] at e1
      exact hob.2.2.1 (by
        have := congrArg (fun v => (1 / 2 : ℚ) • v) e1
        simpa [smul_smul] using this)
    · rw [hb, zero_smul] at e2
      exact hob.2.2.2.1 (by
        have := congrArg (fun v => (1 / 2 : ℚ) • v) e2
        simpa [smul_smul] using this)
  · -- `Q = U'` of dimension `16`
    have hU' := S.isUnion_blk q
    obtain ⟨c, hc, hkc, hXc, hXc', -⟩ := S.a6_pair h16 h16' hl
    have hc1 : c = 1 := by omega
    subst hc1
    simp only [Nat.cast_one, one_smul] at hXc hXc'
    -- `z_U σ + σ z_U' = 0`
    have hsum := S.Zm_sum (p := u) (q := q) hQne.symm
    rw [Finset.sum_eq_add (S.blk u) (S.blk q) hQne.symm
      (fun R hR hR' => by rw [S.Zm_zero_of_kap hU (hzero R hR (by simp [hR'.1, hR'.2])),
        Matrix.zero_mul])
      (fun h => absurd (S.blk_mem_blocks u) h) (fun h => absurd hQb h)] at hsum
    have hσσ' : S.Zm (S.blk u) (S.blk q) * S.Zm (S.blk q) (S.blk u) =
        (2 : ℚ) • ind (S.blk u) := by rw [S.ZZ_eq hU hU', hXc]
    have hσ'σ : S.Zm (S.blk q) (S.blk u) * S.Zm (S.blk u) (S.blk q) =
        (2 : ℚ) • ind (S.blk q) := by rw [S.ZZ_eq hU' hU, hXc']
    have hzz : S.Zm (S.blk u) (S.blk u) * S.Zm (S.blk u) (S.blk u) =
        (4 : ℚ) • ind (S.blk u) := by rw [hZZ, hX, smul_smul]; norm_num
    have hiσ : ind (S.blk u) * S.Zm (S.blk u) (S.blk q) = S.Zm (S.blk u) (S.blk q) :=
      ind_mul_of_lies (S.Zm_lies _ _)
    have hzi : S.Zm (S.blk u) (S.blk u) * ind (S.blk u) = S.Zm (S.blk u) (S.blk u) :=
      mul_ind_of_lies (S.Zm_lies _ _)
    have hiz' : ind (S.blk q) * S.Zm (S.blk q) (S.blk q) = S.Zm (S.blk q) (S.blk q) :=
      ind_mul_of_lies (S.Zm_lies _ _)
    have hz' : S.Zm (S.blk q) (S.blk q) = (-(1 / 2 : ℚ)) •
        (S.Zm (S.blk q) (S.blk u) * S.Zm (S.blk u) (S.blk u) * S.Zm (S.blk u) (S.blk q)) := by
      have h1 : S.Zm (S.blk u) (S.blk q) * S.Zm (S.blk q) (S.blk q) =
          -(S.Zm (S.blk u) (S.blk u) * S.Zm (S.blk u) (S.blk q)) :=
        eq_neg_of_add_eq_zero_right hsum
      have h2 : S.Zm (S.blk q) (S.blk u) * (S.Zm (S.blk u) (S.blk q) * S.Zm (S.blk q) (S.blk q))
          = S.Zm (S.blk q) (S.blk u) * -(S.Zm (S.blk u) (S.blk u) * S.Zm (S.blk u) (S.blk q)) := by
        rw [h1]
      rw [← Matrix.mul_assoc, hσ'σ, Matrix.smul_mul, hiz', Matrix.mul_neg, ← Matrix.mul_assoc]
        at h2
      rw [neg_smul, ← smul_neg, ← h2, smul_smul]; norm_num
    have hz'z' : S.Zm (S.blk q) (S.blk q) * S.Zm (S.blk q) (S.blk q) =
        (4 : ℚ) • ind (S.blk q) := by
      rw [hz', Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have e : S.Zm (S.blk q) (S.blk u) * S.Zm (S.blk u) (S.blk u) * S.Zm (S.blk u) (S.blk q) *
          (S.Zm (S.blk q) (S.blk u) * S.Zm (S.blk u) (S.blk u) * S.Zm (S.blk u) (S.blk q)) =
          (16 : ℚ) • ind (S.blk q) := by
        calc S.Zm (S.blk q) (S.blk u) * S.Zm (S.blk u) (S.blk u) * S.Zm (S.blk u) (S.blk q) *
              (S.Zm (S.blk q) (S.blk u) * S.Zm (S.blk u) (S.blk u) * S.Zm (S.blk u) (S.blk q))
            = S.Zm (S.blk q) (S.blk u) * S.Zm (S.blk u) (S.blk u) *
              (S.Zm (S.blk u) (S.blk q) * S.Zm (S.blk q) (S.blk u)) *
              S.Zm (S.blk u) (S.blk u) * S.Zm (S.blk u) (S.blk q) := by
                simp only [Matrix.mul_assoc]
          _ = (2 : ℚ) • (S.Zm (S.blk q) (S.blk u) *
              (S.Zm (S.blk u) (S.blk u) * S.Zm (S.blk u) (S.blk u)) *
              S.Zm (S.blk u) (S.blk q)) := by
                rw [hσσ', Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
                  Matrix.mul_assoc (S.Zm (S.blk q) (S.blk u)) (S.Zm (S.blk u) (S.blk u)) (ind _),
                  hzi]
                simp only [Matrix.mul_assoc]
          _ = (16 : ℚ) • ind (S.blk q) := by
                rw [hzz, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hiσ, hσ'σ,
                  smul_smul, smul_smul]
                norm_num
      rw [e, smul_smul]; norm_num
    -- `κ_U'U' = 32`, so `{U, U'}` is closed
    have hXU' : S.Xi (S.blk q) (S.blk q) = (2 : ℚ) • ind (S.blk q) := by
      have := S.ZZ_eq hU' hU'
      rw [hz'z'] at this
      ext l m
      have h := congrFun (congrFun this l) m
      simp only [Matrix.smul_apply, smul_eq_mul] at h ⊢
      linarith
    have hkU'U' : S.kap (S.blk q) (S.blk q) = 32 := by
      have := S.Xi_trace (S.blk q) (S.blk q)
      rw [hXU', trace_smul, trace_ind, h16', smul_eq_mul] at this
      have h' : (S.kap (S.blk q) (S.blk q) : ℚ) = 32 := by rw [← this]; norm_num
      exact_mod_cast h'
    have hkU'U : S.kap (S.blk q) (S.blk u) = 16 := by rw [S.kap_symm, hkQ]
    have hd : Disjoint (S.blk u) (S.blk q) := S.blk_disj hQne.symm
    have hcl : S.Closed (S.blk u ∪ S.blk q) := by
      refine S.closed_of_kap (S.isUnion_union hU hU') (fun j hj => ?_)
      rcases Finset.mem_union.mp hj with hj | hj
      · rw [S.mem_blk_eq hj, S.kap_union_right _ hd, h2, hkQ, h16]
      · rw [S.mem_blk_eq hj, S.kap_union_right _ hd, hkU'U, hkU'U', h16']
    exact S.closed_32 hcl ⟨u, Finset.mem_union_left _ (S.self_mem_blk u)⟩
      (by rw [Finset.card_union_of_disjoint hd, h16, h16'])
  · omega

/-- the self-link lemma -/
theorem a6_self {u : ι} (h16 : (S.blk u).card = 16) :
    S.wU (S.blk u) ≤ 1 ∧ S.Xi (S.blk u) (S.blk u) = (S.wU (S.blk u) : ℚ) • ind (S.blk u) ∧
      S.Zm (S.blk u) (S.blk u) * S.Zm (S.blk u) (S.blk u) =
        (2 * (S.wU (S.blk u) : ℚ)) • ind (S.blk u) := by
  have hU := S.isUnion_blk u
  have hZZ := S.ZZ_eq hU hU
  rcases S.om_UU h16 with h0 | h1 | h2 | h3
  · have hw : S.wU (S.blk u) = 0 := by unfold wU; rw [h0]
    rw [hw, hZZ, S.Xi_zero_of_kap h0]; simp
  · have hw : S.wU (S.blk u) = 1 := by unfold wU; rw [h1]
    have hX : S.Xi (S.blk u) (S.blk u) = ind (S.blk u) :=
      S.Xi_eq_ind (S.a6_col h16 h1) (S.a6_col h16 h1)
    rw [hw, hZZ, hX]; norm_num
  · exact (S.self_two h16 h2).elim
  · exact (S.self_three h16 h3).elim

/-- `w_U ≤ 1` in terms of `κ_UU` -/
lemma kap_self_le {u : ι} (h16 : (S.blk u).card = 16) :
    S.kap (S.blk u) (S.blk u) = 0 ∨ S.kap (S.blk u) (S.blk u) = 16 := by
  rcases S.om_UU h16 with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (S.self_two h16 h).elim
  · exact (S.self_three h16 h).elim

end

end Set53
end ODs
