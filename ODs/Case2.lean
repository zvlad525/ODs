import ODs.Link

/-!
# The closed set lemma for `d_T = 1`, Case 2: `T` is linked to exactly two blocks `Q1, Q2`, both of dimension `8`
-/

open Matrix Finset

namespace ODs
namespace Fam

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Fam ι)

theorem case2 {t q1 q2 : ι} (hT8 : (F.blk t).card = 8) (h18 : (F.blk q1).card = 8)
    (h28 : (F.blk q2).card = 8) (hT1 : F.blk t ≠ F.blk q1) (hT2 : F.blk t ≠ F.blk q2)
    (h12 : F.blk q1 ≠ F.blk q2) (hd : F.wt t (F.blk t) = 1) (hx1 : F.wt t (F.blk q1) = 1)
    (hx2 : F.wt t (F.blk q2) = 1)
    (honly : ∀ k ∉ F.blk t ∪ F.blk q1 ∪ F.blk q2, F.C t k = 0) :
    ∃ S : Finset ι, F.IsUnion S ∧ (∀ j ∈ S, ∀ k ∉ S, F.C j k = 0) ∧ S.card = 32 := by
  set T := F.blk t with hTdef
  set Q1 := F.blk q1 with hQ1def
  set Q2 := F.blk q2 with hQ2def
  set L := T ∪ Q1 ∪ Q2 with hLdef
  have hTU : F.IsUnion T := F.isUnion_blk t
  have hQ1U : F.IsUnion Q1 := F.isUnion_blk q1
  have hQ2U : F.IsUnion Q2 := F.isUnion_blk q2
  have hLU : F.IsUnion L := F.isUnion_union (F.isUnion_union hTU hQ1U) hQ2U
  have dT1 : Disjoint T Q1 := F.blk_disjoint_of_ne hT1
  have dT2 : Disjoint T Q2 := F.blk_disjoint_of_ne hT2
  have d12 : Disjoint Q1 Q2 := F.blk_disjoint_of_ne h12
  have dT12 : Disjoint (T ∪ Q1) Q2 := Finset.disjoint_union_left.mpr ⟨dT2, d12⟩
  have htT : t ∈ T := F.self_mem_blk t
  have hq1 : q1 ∈ Q1 := F.self_mem_blk q1
  have hq2 : q2 ∈ Q2 := F.self_mem_blk q2
  have hTL : T ⊆ L := Finset.subset_union_left.trans Finset.subset_union_left
  have wtL : ∀ m, F.wt m L = F.wt m T + F.wt m Q1 + F.wt m Q2 := by
    intro m; rw [hLdef, F.wt_union m dT12, F.wt_union m dT1]
  -- `C̄ 1_T = 1_T + 1_{Q1} + 1_{Q2}`
  have hmod : ∀ m, (F.wt m T : ZMod 2) = if m ∈ L then 1 else 0 := by
    intro m
    by_cases hm : m ∈ L
    · rw [if_pos hm]
      have : F.wt m T = 1 := by
        rcases Finset.mem_union.mp hm with hm' | hm'
        · rcases Finset.mem_union.mp hm' with hm'' | hm''
          · rw [F.wt_const hTU hT8 hTU hm'' htT, hd]
          · rw [F.wt_symm hQ1U h18 hTU hT8 hm'' htT, hx1]
        · rw [F.wt_symm hQ2U h28 hTU hT8 hm' htT, hx2]
      rw [this, Nat.cast_one]
    · rw [if_neg hm]
      have : F.wt m T = 0 := by
        rw [F.wt_eq_zero_iff]
        intro k hk
        exact F.only_link' hT8 hLU honly hk hm
      rw [this, Nat.cast_zero]
  -- applying `C̄`: every row of `Q1 ∪ Q2` has exactly one nonzero entry outside `L`
  have hcompl : ∀ m, m ∈ Q1 ∪ Q2 → F.wt m Lᶜ = 1 := by
    intro m hm
    have hmT : F.wt m T = 1 := by
      rcases Finset.mem_union.mp hm with h | h
      · rw [F.wt_symm hQ1U h18 hTU hT8 h htT, hx1]
      · rw [F.wt_symm hQ2U h28 hTU hT8 h htT, hx2]
    have hmnT : m ∉ T := by
      rcases Finset.mem_union.mp hm with h | h
      · exact Finset.disjoint_right.mp dT1 h
      · exact Finset.disjoint_right.mp dT2 h
    have h2 := F.mod2_step T L hmod m
    rw [if_neg hmnT, zmod_zero_iff, wtL m, hmT] at h2
    have h3 := F.wt_compl m L
    rw [wtL m, hmT] at h3
    omega
  -- the block `Q3`
  obtain ⟨k3, hk3L, hk3C, hk3u⟩ := F.unique_link (hcompl q1 (Finset.mem_union_left _ hq1))
  set Q3 := F.blk k3 with hQ3def
  have hQ3U : F.IsUnion Q3 := F.isUnion_blk k3
  have hq3 : k3 ∈ Q3 := F.self_mem_blk k3
  have hx13 : F.wt q1 Q3 = 1 :=
    F.wt_eq_one_of_link hLU (hcompl q1 (Finset.mem_union_left _ hq1)) hk3L hk3C
  have h38 : Q3.card = 8 := F.card8_of_wt_one h18 hx13
  have dLQ3 : Disjoint L Q3 := F.disjoint_blk_of_not_mem hLU hk3L
  have dTQ3 : Disjoint T Q3 := Finset.disjoint_of_subset_left hTL dLQ3
  set L' := L ∪ Q3 with hL'def
  have hL'U : F.IsUnion L' := F.isUnion_union hLU hQ3U
  have honly1 : ∀ k ∉ L', F.C q1 k = 0 := by
    intro k hk
    by_contra hC
    rw [hL'def, Finset.mem_union, not_or] at hk
    have := hk3u k hk.1 hC
    rw [this] at hk
    exact hk.2 hq3
  obtain ⟨k3', hk3'L, hk3'C, hk3'u⟩ := F.unique_link (hcompl q2 (Finset.mem_union_right _ hq2))
  -- `C_{T Q1} C_{Q1 Q3} + C_{T Q2} C_{Q2 Q3} = 0`
  have hsum : sub F.C T Q1 * sub F.C Q1 Q3 + sub F.C T Q2 * sub F.C Q2 Q3 = 0 := by
    have e := sub_mul_eq₂ F.C F.C T Q1 Q2 Q3 d12 (fun j hj k hk m hm1 hm2 => by
      by_cases hmT : m ∈ T
      · have hkL : k ∉ L := Finset.disjoint_right.mp dLQ3 hk
        rw [F.only_link hT8 hLU honly hmT hkL, mul_zero]
      · have hmL : m ∉ L := fun h => by
          rcases Finset.mem_union.mp h with h' | h'
          · rcases Finset.mem_union.mp h' with h'' | h''
            · exact hmT h''
            · exact hm1 h''
          · exact hm2 h'
        rw [F.only_link hT8 hLU honly hj hmL, zero_mul])
    rw [F.sub_CC_zero dTQ3] at e
    exact e.symm
  have hP1 : sub F.C T Q1 * sub F.C Q1 Q3 ≠ 0 :=
    mul_ne_zero_of_orth ⟨t, htT⟩ (F.orth_of_one hT8 hQ1U hx1) (F.orth_of_one h18 hQ3U hx13)
  have hQ2Q3 : sub F.C Q2 Q3 ≠ 0 := by
    intro h0
    apply hP1
    rw [h0, Matrix.mul_zero, add_zero] at hsum
    exact hsum
  obtain ⟨a, b, hab⟩ := exists_ne_zero_of_ne hQ2Q3
  have hx23pos : 0 < F.wt q2 Q3 := by
    rw [F.wt_const hQ2U h28 hQ3U hq2 a.2]
    exact F.wt_pos_of a.1 b.2 hab
  have hblk3' : F.blk k3' = Q3 := by
    obtain ⟨k', hk'Q3, hk'C⟩ : ∃ k' ∈ Q3, F.C q2 k' ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_and, not_not] at hc
      have : F.wt q2 Q3 = 0 := (F.wt_eq_zero_iff q2 Q3).mpr hc
      omega
    have hk'L : k' ∉ L := Finset.disjoint_right.mp dLQ3 hk'Q3
    have := hk3'u k' hk'L hk'C
    rw [← this]
    exact F.blk_eq_of_mem hk'Q3
  have honly2 : ∀ k ∉ L', F.C q2 k = 0 := by
    intro k hk
    by_contra hC
    rw [hL'def, Finset.mem_union, not_or] at hk
    have := hk3'u k hk.1 hC
    rw [this] at hk
    apply hk.2
    rw [← hblk3']
    exact F.self_mem_blk k3'
  have hx23 : F.wt q2 Q3 = 1 := by
    rw [← hblk3']
    exact F.wt_eq_one_of_link hLU (hcompl q2 (Finset.mem_union_right _ hq2)) hk3'L hk3'C
  -- the row `k3` of `Q3`
  have h3T : F.wt k3 T = 0 := by
    rw [F.wt_symm hQ3U h38 hTU hT8 hq3 htT, F.wt_eq_zero_iff]
    intro k hk
    exact honly k (Finset.disjoint_right.mp dLQ3 hk)
  have h31 : F.wt k3 Q1 = 1 := by rw [F.wt_symm hQ3U h38 hQ1U h18 hq3 hq1, hx13]
  have h32 : F.wt k3 Q2 = 1 := by rw [F.wt_symm hQ3U h38 hQ2U h28 hq3 hq2, hx23]
  have hc3 := F.wt_compl k3 L'
  have hL'w : F.wt k3 L' = F.wt k3 L + F.wt k3 Q3 := F.wt_union k3 dLQ3
  rw [hL'w, wtL, h3T, h31, h32] at hc3
  have hrest3 : F.wt k3 L'ᶜ = 0 := by
    by_contra hne
    have h1' : F.wt k3 L'ᶜ = 1 := by omega
    obtain ⟨k4, hk4L, hk4C, -⟩ := F.unique_link h1'
    have hx34 : F.wt k3 (F.blk k4) = 1 := F.wt_eq_one_of_link hL'U h1' hk4L hk4C
    have dL'4 := F.disjoint_blk_of_not_mem hL'U hk4L
    have d14 : Disjoint Q1 (F.blk k4) :=
      Finset.disjoint_of_subset_left
        ((Finset.subset_union_right.trans Finset.subset_union_left).trans
          Finset.subset_union_left) dL'4
    have e := sub_mul_eq F.C F.C Q1 Q3 (F.blk k4) (fun i hi k hk m hm => by
      have hkL' : k ∉ L' := Finset.disjoint_right.mp dL'4 hk
      by_cases hmL : m ∈ L
      · rcases Finset.mem_union.mp hmL with hm' | hm'
        · rcases Finset.mem_union.mp hm' with hm'' | hm''
          · rw [F.only_link hT8 hLU honly hm''
              (fun h => hkL' (Finset.mem_union_left _ h)), mul_zero]
          · rw [F.only_link h18 hL'U honly1 hm'' hkL', mul_zero]
        · rw [F.only_link h28 hL'U honly2 hm' hkL', mul_zero]
      · have hmL' : m ∉ L' := fun h => (Finset.mem_union.mp h).elim hmL hm
        rw [F.only_link h18 hL'U honly1 hi hmL', zero_mul])
    rw [F.sub_CC_zero d14] at e
    exact mul_ne_zero_of_orth ⟨q1, hq1⟩ (F.orth_of_one h18 hQ3U hx13)
      (F.orth_of_one h38 (F.isUnion_blk k4) hx34) e.symm
  have honly3 : ∀ k ∉ L', F.C k3 k = 0 := F.zero_of_wt_compl hrest3
  refine ⟨L', hL'U, ?_, ?_⟩
  · intro j hj k hk
    rcases Finset.mem_union.mp hj with hj' | hj'
    · rcases Finset.mem_union.mp hj' with hj'' | hj''
      · rcases Finset.mem_union.mp hj'' with h3 | h3
        · exact F.only_link hT8 hL'U
            (fun k hk => honly k (fun h => hk (Finset.mem_union_left _ h))) h3 hk
        · exact F.only_link h18 hL'U honly1 h3 hk
      · exact F.only_link h28 hL'U honly2 hj'' hk
    · exact F.only_link h38 hL'U honly3 hj' hk
  · rw [hL'def, Finset.card_union_of_disjoint dLQ3, hLdef, Finset.card_union_of_disjoint dT12,
      Finset.card_union_of_disjoint dT1, hT8, h18, h28, h38]

end

end Fam
end ODs
