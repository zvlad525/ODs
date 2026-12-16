import ODs.Case3a

/-!
# The closed set lemma for `d_T = 1`, Case 3: `T` is linked to exactly one block `U`, of dimension `16`
-/

open Matrix Finset

namespace ODs
namespace Fam

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Fam ι)

theorem case3 {t u : ι} (hT8 : (F.blk t).card = 8) (hU16 : (F.blk u).card = 16)
    (hd : F.wt t (F.blk t) = 1) (hx : F.wt t (F.blk u) = 2)
    (hsum : ∀ l ∈ F.blk u, F.wt l (F.blk t) + F.wt (F.star l) (F.blk t) = 2)
    (honly : ∀ k ∉ F.blk t ∪ F.blk u, F.C t k = 0) :
    ∃ S : Finset ι, F.IsUnion S ∧ (∀ j ∈ S, ∀ k ∉ S, F.C j k = 0) ∧ S.card = 32 := by
  have hcol := F.case3_col hT8 hU16 hd hx hsum honly
  set T := F.blk t with hTdef
  set U := F.blk u with hUdef
  have hTU : F.IsUnion T := F.isUnion_blk t
  have hUU : F.IsUnion U := F.isUnion_blk u
  have hSU : F.IsUnion (T ∪ U) := F.isUnion_union hTU hUU
  have hdisj : Disjoint T U := F.blk_disjoint_of_ne (F.blk_ne_of_card (by rw [hT8, hU16]; decide))
  have htT : t ∈ T := F.self_mem_blk t
  have huU : u ∈ U := F.self_mem_blk u
  set Y := (T ∪ U)ᶜ with hYdef
  have hYU : F.IsUnion Y := F.isUnion_compl hSU
  have wtTU : ∀ m, F.wt m (T ∪ U) = F.wt m T + F.wt m U := fun m => F.wt_union m hdisj
  have hzT : ∀ z, z ∉ T ∪ U → F.wt z T = 0 := by
    intro z hz
    rw [F.wt_eq_zero_iff]
    intro k hk
    exact F.only_link' hT8 hSU honly hk hz
  -- `C̄ 1_T = 1_T + 1_U`
  have hmod : ∀ m, (F.wt m T : ZMod 2) = if m ∈ T ∪ U then 1 else 0 := by
    intro m
    by_cases hm : m ∈ T ∪ U
    · rw [if_pos hm]
      have : F.wt m T = 1 := by
        rcases Finset.mem_union.mp hm with h | h
        · rw [F.wt_const hTU hT8 hTU h htT, hd]
        · exact hcol m h
      rw [this, Nat.cast_one]
    · rw [if_neg hm, hzT m hm, Nat.cast_zero]
  have h2 := F.mod2_step T (T ∪ U) hmod
  have hrowU : ∀ i ∈ U, F.wt i U = 1 ∧ F.wt i Y = 1 := by
    intro i hi
    have hiT : i ∉ T := Finset.disjoint_right.mp hdisj hi
    have e := h2 i
    rw [if_neg hiT, zmod_zero_iff, wtTU, hcol i hi] at e
    have c : F.wt i (T ∪ U) + F.wt i Y = 3 := F.wt_compl i (T ∪ U)
    rw [wtTU, hcol i hi] at c
    have hle := F.wt_le_three i U
    omega
  have hYeven : ∀ z ∈ Y, F.wt z U % 2 = 0 := by
    intro z hz
    have hz' : z ∉ T ∪ U := Finset.mem_compl.mp hz
    have hzT' : z ∉ T := fun h => hz' (Finset.mem_union_left _ h)
    have e := h2 z
    rw [if_neg hzT', zmod_zero_iff, wtTU, hzT z hz'] at e
    simpa using e
  have huniqY : ∀ i ∈ U, ∀ m ∈ Y, ∀ m' ∈ Y, F.C i m ≠ 0 → F.C i m' ≠ 0 → m = m' := by
    intro i hi m hm m' hm' hC hC'
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hrowU i hi).2
    have h1 : m ∈ Y.filter (fun k => F.C i k ≠ 0) := Finset.mem_filter.mpr ⟨hm, hC⟩
    have h1' : m' ∈ Y.filter (fun k => F.C i k ≠ 0) := Finset.mem_filter.mpr ⟨hm', hC'⟩
    rw [ha, Finset.mem_singleton] at h1 h1'
    rw [h1, h1']
  -- the set `Z` of the coordinates `z ∈ Y` with `wt z U > 0`
  set Zs := Y.filter (fun z => 0 < F.wt z U) with hZsdef
  have hsum16 : ∑ z ∈ Zs, F.wt z U = 16 := by
    have e1 : ∑ i ∈ U, F.wt i Y = 16 := by
      rw [Finset.sum_congr rfl (fun i hi => (hrowU i hi).2), Finset.sum_const, hU16, smul_eq_mul]
    rw [F.sum_wt_comm U Y] at e1
    rw [hZsdef, Finset.sum_filter_of_ne (fun z _ hz => Nat.pos_of_ne_zero hz)]
    exact e1
  have hZs8 : Zs.card ≤ 8 := by
    have e : Zs.card • 2 ≤ ∑ z ∈ Zs, F.wt z U := by
      apply Finset.card_nsmul_le_sum
      intro z hz
      obtain ⟨hzY, hzpos⟩ := Finset.mem_filter.mp hz
      have := hYeven z hzY
      omega
    rw [hsum16, smul_eq_mul] at e
    omega
  -- `Z` is a union of blocks
  have hp : ∀ j k, F.B j k ≠ 0 → j ∈ Zs → k ∈ Zs := by
    intro j k hB hj
    obtain ⟨hjY, hjpos⟩ := Finset.mem_filter.mp hj
    have hkY : k ∈ Y := F.mem_of_blk_eq hYU hjY (F.blk_of_B hB)
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hjpos
    obtain ⟨hcU, hjc⟩ := Finset.mem_filter.mp hc
    have hcj : F.C c j ≠ 0 := (skew_ne_zero_iff F.skC c j).mp hjc
    have hBC : (F.B * F.C) k c = F.B k j * F.C j c := by
      rw [mul_apply]
      apply Finset.sum_eq_single j
      · intro m _ hmj
        by_cases hBm : F.B k m = 0
        · rw [hBm, zero_mul]
        · have hmY : m ∈ Y := F.mem_of_blk_eq hYU hkY (F.blk_of_B hBm)
          have : F.C m c = 0 := by
            rw [skew_apply F.skC c m]
            by_contra hC
            rw [neg_eq_zero] at hC
            exact hmj (huniqY c hcU m hmY j hjY hC hcj)
          rw [this, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hBkj : F.B k j ≠ 0 := (skew_ne_zero_iff F.skB j k).mpr hB
    have hne : F.B k j * F.C j c ≠ 0 := mul_ne_zero hBkj hjc
    have hCB : (F.C * F.B) k c ≠ 0 := by
      have e := congrFun (congrFun F.acBC k) c
      rw [Matrix.neg_apply, hBC] at e
      intro h0
      rw [h0, neg_zero] at e
      exact hne e
    rw [mul_apply] at hCB
    obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hCB
    have hCkm : F.C k m ≠ 0 := left_ne_zero_of_mul hm
    have hBmc : F.B m c ≠ 0 := right_ne_zero_of_mul hm
    have hmU : m ∈ U := F.mem_of_blk_eq hUU hcU (F.blk_of_B hBmc).symm
    exact Finset.mem_filter.mpr ⟨hkY, F.wt_pos_of k hmU hCkm⟩
  have hZsblk : ∀ z ∈ Zs, F.blk z ⊆ Zs := by
    intro z hz k hk
    have e := F.const_on_blk (fun x => x ∈ Zs)
      (fun i j => by
        apply propext
        simp only [hZsdef, Finset.mem_filter]
        rw [F.pi_mem_iff hYU, F.wt_pi hUU])
      (fun j k hB => propext ⟨fun hk' => hp k j ((skew_ne_zero_iff F.skB j k).mpr hB) hk',
        fun hj' => hp j k hB hj'⟩) hk
    rw [e]
    exact hz
  have hZsne : Zs.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    rw [Nat.not_lt, Nat.le_zero, Finset.card_eq_zero] at h0
    rw [h0, Finset.sum_empty] at hsum16
    omega
  obtain ⟨z0, hz0⟩ := hZsne
  have hT'eq : F.blk z0 = Zs := by
    apply Finset.eq_of_subset_of_card_le (hZsblk z0 hz0)
    have := F.card_blk z0
    omega
  have h'8 : (F.blk z0).card = 8 := by
    have := F.card_blk z0
    rw [hT'eq] at this ⊢
    omega
  set T' := F.blk z0 with hT'def
  have hT'U : F.IsUnion T' := F.isUnion_blk z0
  have hz0T' : z0 ∈ T' := F.self_mem_blk z0
  have hT'Y : T' ⊆ Y := by rw [hT'eq, hZsdef]; exact Finset.filter_subset _ _
  have dTU_T' : Disjoint (T ∪ U) T' := by
    rw [Finset.disjoint_left]
    intro m hm hm'
    exact Finset.mem_compl.mp (hT'Y hm') hm
  have dTT' : Disjoint T T' := Finset.disjoint_of_subset_left Finset.subset_union_left dTU_T'
  have dUT' : Disjoint U T' := Finset.disjoint_of_subset_left Finset.subset_union_right dTU_T'
  have hS'U : F.IsUnion (T ∪ U ∪ T') := F.isUnion_union hSU hT'U
  -- `x_{T'U} = 2`
  have hx' : F.wt z0 U = 2 := by
    rw [← hT'eq] at hsum16
    rw [Finset.sum_congr rfl (fun z hz => F.wt_const hT'U h'8 hUU hz hz0T'), Finset.sum_const,
      h'8, smul_eq_mul] at hsum16
    omega
  -- the rows of `U` have their nonzero entries in `T ∪ U ∪ T'`
  have honlyU : ∀ i ∈ U, ∀ k ∉ T ∪ U ∪ T', F.C i k = 0 := by
    intro i hi k hk
    by_contra hC
    have hkTU : k ∉ T ∪ U := fun h => hk (Finset.mem_union_left _ h)
    have hkZ : k ∈ Zs := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hkTU,
      F.wt_pos_of k hi ((skew_ne_zero_iff F.skC i k).mpr hC)⟩
    rw [← hT'eq] at hkZ
    exact hk (Finset.mem_union_right _ hkZ)
  have hUT' : ∀ i ∈ U, F.wt i T' = 1 := by
    intro i hi
    rw [← (hrowU i hi).2]
    unfold wt
    congr 1
    ext k
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hk, hC⟩
      exact ⟨hT'Y hk, hC⟩
    · rintro ⟨hk, hC⟩
      refine ⟨?_, hC⟩
      by_contra hk'
      apply hC
      apply honlyU i hi
      intro h
      rcases Finset.mem_union.mp h with h1 | h1
      · exact Finset.mem_compl.mp hk h1
      · exact hk' h1
  -- the row `z0` of `T'`
  have hz0T : F.wt z0 T = 0 := hzT z0 (Finset.mem_compl.mp (hT'Y hz0T'))
  have dT'U : Disjoint T' U := dUT'.symm
  have hL2U : F.IsUnion (T' ∪ U) := F.isUnion_union hT'U hUU
  have hc := F.wt_compl z0 (T' ∪ U)
  rw [F.wt_union z0 dT'U, hx'] at hc
  have hrest : F.wt z0 (T' ∪ U)ᶜ = 0 := by
    by_contra hne
    have h1 : F.wt z0 (T' ∪ U)ᶜ = 1 := by omega
    have hd'0 : F.wt z0 T' = 0 := by omega
    obtain ⟨k'', hk''L, hk''C, hk''u⟩ := F.unique_link h1
    set R := F.blk k'' with hRdef
    have hRU' : F.IsUnion R := F.isUnion_blk k''
    have hxR : F.wt z0 R = 1 := F.wt_eq_one_of_link hL2U h1 hk''L hk''C
    have hR8 : R.card = 8 := F.card8_of_wt_one h'8 hxR
    have hk''R : k'' ∈ R := F.self_mem_blk k''
    have dL2R : Disjoint (T' ∪ U) R := F.disjoint_blk_of_not_mem hL2U hk''L
    have dTR : Disjoint T R := by
      apply F.blk_disjoint_of_ne
      intro h
      have : F.wt z0 T = F.wt z0 R := by rw [hTdef, h]
      omega
    have dUR : Disjoint U R :=
      Finset.disjoint_of_subset_left Finset.subset_union_right dL2R
    have dT'R : Disjoint T' R :=
      Finset.disjoint_of_subset_left Finset.subset_union_left dL2R
    have hL3U : F.IsUnion (T' ∪ U ∪ R) := F.isUnion_union hL2U hRU'
    have honlyT' : ∀ k ∉ T' ∪ U ∪ R, F.C z0 k = 0 := by
      intro k hk
      by_contra hC
      have hkL : k ∉ T' ∪ U := fun h => hk (Finset.mem_union_left _ h)
      have := hk''u k hkL hC
      rw [this] at hk
      exact hk (Finset.mem_union_right _ hk''R)
    have hmod' : ∀ m, (F.wt m T' : ZMod 2) = if m ∈ U ∪ R then 1 else 0 := by
      intro m
      by_cases hmT' : m ∈ T'
      · have hm' : m ∉ U ∪ R := by
          intro h
          rcases Finset.mem_union.mp h with h1 | h1
          · exact Finset.disjoint_left.mp dT'U hmT' h1
          · exact Finset.disjoint_left.mp dT'R hmT' h1
        rw [if_neg hm', F.wt_const hT'U h'8 hT'U hmT' hz0T', hd'0, Nat.cast_zero]
      · by_cases hm : m ∈ U ∪ R
        · rw [if_pos hm]
          rcases Finset.mem_union.mp hm with h1 | h1
          · rw [hUT' m h1, Nat.cast_one]
          · rw [F.wt_symm hRU' hR8 hT'U h'8 h1 hz0T', hxR, Nat.cast_one]
        · rw [if_neg hm]
          have : F.wt m T' = 0 := by
            rw [F.wt_eq_zero_iff]
            intro k hk
            apply F.only_link' h'8 hL3U honlyT' hk
            intro h
            rcases Finset.mem_union.mp h with h1 | h1
            · rcases Finset.mem_union.mp h1 with h2 | h2
              · exact hmT' h2
              · exact hm (Finset.mem_union_left _ h2)
            · exact hm (Finset.mem_union_right _ h1)
          rw [this, Nat.cast_zero]
    have e := F.mod2_step T' (U ∪ R) hmod' u
    have huT' : u ∉ T' := Finset.disjoint_left.mp dUT' huU
    have huR : F.wt u R = 0 := by
      rw [F.wt_eq_zero_iff]
      intro k hk
      apply honlyU u huU
      intro h
      rcases Finset.mem_union.mp h with h1 | h1
      · rcases Finset.mem_union.mp h1 with h2 | h2
        · exact Finset.disjoint_left.mp dTR h2 hk
        · exact Finset.disjoint_left.mp dUR h2 hk
      · exact Finset.disjoint_left.mp dT'R h1 hk
    rw [if_neg huT', F.wt_union u dUR, (hrowU u huU).1, huR] at e
    exact absurd e (by decide)
  have honlyT'' : ∀ k ∉ T' ∪ U, F.C z0 k = 0 := F.zero_of_wt_compl hrest
  refine ⟨T ∪ U ∪ T', hS'U, ?_, ?_⟩
  · intro j hj k hk
    rcases Finset.mem_union.mp hj with hj' | hj'
    · rcases Finset.mem_union.mp hj' with hj'' | hj''
      · exact F.only_link hT8 hS'U
          (fun k hk => honly k (fun h => hk (Finset.mem_union_left _ h))) hj'' hk
      · exact honlyU j hj'' k hk
    · apply F.only_link h'8 hS'U _ hj' hk
      intro k hk
      apply honlyT'' k
      intro h
      rcases Finset.mem_union.mp h with h1 | h1
      · exact hk (Finset.mem_union_right _ h1)
      · exact hk (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
  · rw [Finset.card_union_of_disjoint dTU_T', Finset.card_union_of_disjoint hdisj, hT8, hU16,
      h'8]

end

end Fam
end ODs
