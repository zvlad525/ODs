import ODs.Case1
import ODs.Case2
import ODs.Case3

/-!
# The closed set lemma for `d_T = 1`

A block `T` of dimension `8` with `d_T = 1` lies in a closed set of blocks with `16` or `32`
coordinates.  Row `t` of `C` has `d_T = 1` nonzero entry in `T` and two more, in the columns
`k1, k2`.  If `k1, k2` lie in one block `Q`, then `x_TQ = 2` and `Q` has dimension `8` (Case 1) or
`16` (Case 3, by the lemma on links to larger blocks); otherwise the two blocks have `x = 1`, so
they have dimension `8` (Case 2).
-/

open Matrix Finset

namespace ODs
namespace Fam

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Fam ι)

/-- the closed set lemma for `d_T = 1`: a block of dimension `8` with `d_T = 1` lies in a closed set
of blocks with `16` or `32` coordinates -/
theorem a_one {t : ι} (hT8 : (F.blk t).card = 8) (hd : F.wt t (F.blk t) = 1) :
    ∃ S : Finset ι, F.IsUnion S ∧ (∀ j ∈ S, ∀ k ∉ S, F.C j k = 0) ∧
      (S.card = 16 ∨ S.card = 32) := by
  set T := F.blk t with hTdef
  have hTU : F.IsUnion T := F.isUnion_blk t
  have hc : F.wt t Tᶜ = 2 := by have := F.wt_compl t T; omega
  obtain ⟨k1, k2, hk12, hR⟩ := Finset.card_eq_two.mp hc
  have hk1 : k1 ∈ Tᶜ.filter (fun k => F.C t k ≠ 0) := by rw [hR]; simp
  have hk2 : k2 ∈ Tᶜ.filter (fun k => F.C t k ≠ 0) := by rw [hR]; simp
  rw [Finset.mem_filter, Finset.mem_compl] at hk1 hk2
  have hsupp : ∀ k, k ∉ T → F.C t k ≠ 0 → k = k1 ∨ k = k2 := by
    intro k hk hC
    have : k ∈ Tᶜ.filter (fun k => F.C t k ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hk, hC⟩
    rw [hR] at this
    simpa using this
  have hT1 : F.blk t ≠ F.blk k1 := fun h => hk1.1 (by rw [hTdef, h]; exact F.self_mem_blk k1)
  have hT2 : F.blk t ≠ F.blk k2 := fun h => hk2.1 (by rw [hTdef, h]; exact F.self_mem_blk k2)
  have hsub1 : F.blk k1 ⊆ Tᶜ := F.blk_sub_compl hTU hk1.1
  have hsub2 : F.blk k2 ⊆ Tᶜ := F.blk_sub_compl hTU hk2.1
  by_cases h12 : F.blk k1 = F.blk k2
  · -- one linked block `Q = blk k1`
    have hk2Q : k2 ∈ F.blk k1 := by rw [h12]; exact F.self_mem_blk k2
    have hxQ : F.wt t (F.blk k1) = 2 := by
      have hle : F.wt t (F.blk k1) ≤ 2 := by rw [← hc]; exact F.wt_mono t hsub1
      have hge : 2 ≤ F.wt t (F.blk k1) := by
        have hsub : ({k1, k2} : Finset ι) ⊆ (F.blk k1).filter (fun k => F.C t k ≠ 0) := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨F.self_mem_blk k, hk1.2⟩
          · exact Finset.mem_filter.mpr ⟨hk2Q, hk2.2⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hk12] at this
        exact this
      omega
    have honly : ∀ k ∉ T ∪ F.blk k1, F.C t k = 0 := by
      intro k hk
      by_contra hC
      have hkT : k ∉ T := fun h => hk (Finset.mem_union_left _ h)
      rcases hsupp k hkT hC with rfl | rfl
      · exact hk (Finset.mem_union_right _ (F.self_mem_blk k))
      · exact hk (Finset.mem_union_right _ hk2Q)
    by_cases hQ8 : (F.blk k1).card = 8
    · obtain ⟨S, hS1, hS2, hS3⟩ := F.case1 hT8 hQ8 hT1 hd hxQ honly
      exact ⟨S, hS1, hS2, Or.inl hS3⟩
    · rcases F.big_wt hT8 hQ8 (F.self_mem_blk t) with h0 | ⟨-, hQ16, hsum⟩
      · omega
      · obtain ⟨S, hS1, hS2, hS3⟩ := F.case3 hT8 hQ16 hd hxQ hsum honly
        exact ⟨S, hS1, hS2, Or.inr hS3⟩
  · -- two linked blocks
    have hd12 : Disjoint (F.blk k1) (F.blk k2) := F.blk_disjoint_of_ne h12
    have hpos1 : 0 < F.wt t (F.blk k1) := F.wt_pos_of t (F.self_mem_blk k1) hk1.2
    have hpos2 : 0 < F.wt t (F.blk k2) := F.wt_pos_of t (F.self_mem_blk k2) hk2.2
    have hle : F.wt t (F.blk k1) + F.wt t (F.blk k2) ≤ 2 := by
      rw [← F.wt_union t hd12, ← hc]
      exact F.wt_mono t (Finset.union_subset hsub1 hsub2)
    have hx1 : F.wt t (F.blk k1) = 1 := by omega
    have hx2 : F.wt t (F.blk k2) = 1 := by omega
    have h18 := F.card8_of_wt_one hT8 hx1
    have h28 := F.card8_of_wt_one hT8 hx2
    have honly : ∀ k ∉ T ∪ F.blk k1 ∪ F.blk k2, F.C t k = 0 := by
      intro k hk
      by_contra hC
      have hkT : k ∉ T := fun h => hk (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      rcases hsupp k hkT hC with rfl | rfl
      · exact hk (Finset.mem_union_left _ (Finset.mem_union_right _ (F.self_mem_blk k)))
      · exact hk (Finset.mem_union_right _ (F.self_mem_blk k))
    obtain ⟨S, hS1, hS2, hS3⟩ := F.case2 hT8 h18 h28 hT1 hT2 h12 hd hx1 hx2 honly
    exact ⟨S, hS1, hS2, Or.inr hS3⟩

end

end Fam
end ODs
