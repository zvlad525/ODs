import ODs.Col
import ODs.Mod2

/-!
# The parity lemma and the count `n ≡ 8a (mod 16)`

If no block `T` of dimension `8` has `d_T = 1`, then the number `a` of the blocks of dimension
`8` is even, and `16` divides the order.
-/

open Matrix Finset

namespace ODs
namespace Fam

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Fam ι)

lemma blk_eq_or_disjoint (a b : ι) : F.blk a = F.blk b ∨ Disjoint (F.blk a) (F.blk b) := by
  by_cases h : ∃ m, m ∈ F.blk a ∧ m ∈ F.blk b
  · obtain ⟨m, ha, hb⟩ := h
    left; rw [← F.blk_eq_of_mem ha, F.blk_eq_of_mem hb]
  · right
    rw [Finset.disjoint_left]
    intro m ha hb
    exact h ⟨m, ha, hb⟩

lemma sum_over_blocks {M : Type*} [AddCommMonoid M] (f : ι → M) :
    ∑ P ∈ F.blocks, ∑ k ∈ P, f k = ∑ k, f k := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := F.blk) (t := F.blocks)
    (fun k _ => F.blk_mem_blocks k)]
  apply Finset.sum_congr rfl
  intro P hP
  obtain ⟨j, rfl⟩ := F.mem_blocks.mp hP
  rw [F.filter_blk_eq j]

lemma wt_sum_blocks (j : ι) : ∑ P ∈ F.blocks, F.wt j P = 3 := by
  simp only [wt, Finset.card_filter]
  rw [F.sum_over_blocks (fun k => if F.C j k ≠ 0 then 1 else 0), ← Finset.card_filter]
  exact F.wt_univ j

/-- `d_T ≤ 2` (the six columns of `I, A_1, A_2, A_3, B` in a row of `T`) -/
lemma wt_self_le_two {t j : ι} (hT8 : (F.blk t).card = 8) (hj : j ∈ F.blk t) :
    F.wt j (F.blk t) ≤ 2 := by
  have hsix : F.six j ⊆ F.blk t := by rw [← F.blk_eq_of_mem hj]; exact F.six_sub_blk j
  have hsub : (F.blk t).filter (fun k => F.C j k ≠ 0) ⊆ F.blk t \ F.six j := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_sdiff.mpr ⟨hk1, fun h6 => hk2 (F.C_six h6)⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hsix, hT8, F.card_six] at this
  exact this

/-- the number `x_TQ`, defined without a choice of a row -/
def xx (T Q : Finset ι) : ℕ := (∑ j ∈ T, F.wt j Q) / 8

lemma xx_eq {t : ι} (hT8 : (F.blk t).card = 8) (Q : Finset ι) (hQ : F.IsUnion Q) :
    F.xx (F.blk t) Q = F.wt t Q := by
  unfold xx
  rw [Finset.sum_congr rfl (fun j hj => F.wt_const (F.isUnion_blk t) hT8 hQ hj (F.self_mem_blk t)),
    Finset.sum_const, hT8, smul_eq_mul]
  omega

lemma xx_symm (T Q : Finset ι) : F.xx T Q = F.xx Q T := by
  unfold xx; rw [F.sum_wt_comm]

/-- the parity lemma, in the form needed: if no block of dimension `8` has `d_T = 1`, then
the number of the blocks of dimension `8` is even -/
theorem even_a (h : ∀ t, (F.blk t).card = 8 → F.wt t (F.blk t) ≠ 1) :
    Even (F.blocks.filter (fun P => P.card = 8)).card := by
  set B8 := F.blocks.filter (fun P => P.card = 8) with hB8
  have memB8 : ∀ T ∈ B8, ∃ t, F.blk t = T ∧ (F.blk t).card = 8 := by
    intro T hT
    obtain ⟨hTb, hT8⟩ := Finset.mem_filter.mp hT
    obtain ⟨t, rfl⟩ := F.mem_blocks.mp hTb
    exact ⟨t, rfl, hT8⟩
  have hrow : ∀ T ∈ B8, ∑ Q ∈ F.blocks, (F.xx T Q : ZMod 2) = 1 := by
    intro T hT
    obtain ⟨t, rfl, ht8⟩ := memB8 T hT
    have e : ∀ Q ∈ F.blocks, F.xx (F.blk t) Q = F.wt t Q := by
      intro Q hQ
      obtain ⟨q, rfl⟩ := F.mem_blocks.mp hQ
      exact F.xx_eq ht8 _ (F.isUnion_blk q)
    rw [Finset.sum_congr rfl (fun Q hQ => by rw [e Q hQ]), ← Nat.cast_sum, F.wt_sum_blocks]
    decide
  have hbig : ∀ T ∈ B8,
      ∑ Q ∈ F.blocks.filter (fun P => ¬P.card = 8), (F.xx T Q : ZMod 2) = 0 := by
    intro T hT
    obtain ⟨t, rfl, ht8⟩ := memB8 T hT
    apply Finset.sum_eq_zero
    intro Q hQ
    obtain ⟨hQb, hQ8⟩ := Finset.mem_filter.mp hQ
    obtain ⟨q, rfl⟩ := F.mem_blocks.mp hQb
    rw [F.xx_eq ht8 _ (F.isUnion_blk q)]
    rcases F.big_wt ht8 hQ8 (F.self_mem_blk t) with h0 | ⟨h2, -, -⟩
    · rw [h0]; rfl
    · rw [h2]; decide
  have hdiag : ∀ T ∈ B8, (F.xx T T : ZMod 2) = 0 := by
    intro T hT
    obtain ⟨t, rfl, ht8⟩ := memB8 T hT
    rw [F.xx_eq ht8 _ (F.isUnion_blk t)]
    have h1 := h t ht8
    have h2 := F.wt_self_le_two ht8 (F.self_mem_blk t)
    have : F.wt t (F.blk t) = 0 ∨ F.wt t (F.blk t) = 2 := by omega
    rcases this with h0 | h0 <;> rw [h0] <;> decide
  have hsplit : ∀ T ∈ B8, ∑ Q ∈ B8, (F.xx T Q : ZMod 2)
      = (F.xx T T : ZMod 2) + ∑ Q ∈ B8, (if T = Q then 0 else (F.xx T Q : ZMod 2)) := by
    intro T hT
    rw [← Finset.add_sum_erase B8 (fun Q => (F.xx T Q : ZMod 2)) hT,
      ← Finset.add_sum_erase B8 (fun Q => if T = Q then (0 : ZMod 2) else (F.xx T Q : ZMod 2)) hT]
    rw [if_pos rfl, zero_add]
    congr 1
    apply Finset.sum_congr rfl
    intro Q hQ
    rw [if_neg (Finset.ne_of_mem_erase hQ).symm]
  have hoff : ∑ p ∈ B8 ×ˢ B8,
      (if p.1 = p.2 then (0 : ZMod 2) else (F.xx p.1 p.2 : ZMod 2)) = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p _
      by_cases hpe : p.1 = p.2
      · have hpe' : p.swap.1 = p.swap.2 := by simp [hpe]
        rw [if_pos hpe, if_pos hpe', add_zero]
      · have hne : ¬ p.swap.1 = p.swap.2 := by simpa [eq_comm] using hpe
        rw [if_neg hpe, if_neg hne]
        simp only [Prod.fst_swap, Prod.snd_swap]
        rw [F.xx_symm p.2 p.1]
        exact zmod2_add_self _
    · intro p _ hp heq
      apply hp
      have : p.1 = p.2 := by
        have := congrArg Prod.fst heq
        simpa using this.symm
      rw [if_pos this]
    · intro p hp
      rw [Finset.mem_product] at hp ⊢
      exact ⟨hp.2, hp.1⟩
    · intro p _
      exact Prod.swap_swap p
  have key : (B8.card : ZMod 2) = 0 := by
    calc (B8.card : ZMod 2) = ∑ T ∈ B8, (1 : ZMod 2) := by simp
      _ = ∑ T ∈ B8, ∑ Q ∈ F.blocks, (F.xx T Q : ZMod 2) :=
          Finset.sum_congr rfl (fun T hT => (hrow T hT).symm)
      _ = ∑ T ∈ B8, (∑ Q ∈ B8, (F.xx T Q : ZMod 2)
            + ∑ Q ∈ F.blocks.filter (fun P => ¬P.card = 8), (F.xx T Q : ZMod 2)) := by
          apply Finset.sum_congr rfl
          intro T _
          rw [hB8, Finset.sum_filter_add_sum_filter_not]
      _ = ∑ T ∈ B8, ∑ Q ∈ B8, (F.xx T Q : ZMod 2) := by
          apply Finset.sum_congr rfl
          intro T hT
          rw [hbig T hT, add_zero]
      _ = ∑ T ∈ B8, ((F.xx T T : ZMod 2)
            + ∑ Q ∈ B8, (if T = Q then 0 else (F.xx T Q : ZMod 2))) :=
          Finset.sum_congr rfl hsplit
      _ = ∑ p ∈ B8 ×ˢ B8, (if p.1 = p.2 then (0 : ZMod 2) else (F.xx p.1 p.2 : ZMod 2)) := by
          rw [Finset.sum_add_distrib, Finset.sum_eq_zero hdiag, zero_add, Finset.sum_product]
      _ = 0 := hoff
  exact (ZMod.natCast_eq_zero_iff_even).mp key

/-- the count: if no block of dimension `8` has `d_T = 1`, then `16 ∣ n` -/
theorem sixteen_dvd_of_no_one (h : ∀ t, (F.blk t).card = 8 → F.wt t (F.blk t) ≠ 1) :
    16 ∣ Fintype.card ι := by
  have hn : Fintype.card ι = (F.blocks.filter (fun P => P.card = 8)).card * 8
      + ∑ P ∈ F.blocks.filter (fun P => ¬P.card = 8), P.card := by
    rw [F.card_eq_sum_blocks, ← Finset.sum_filter_add_sum_filter_not F.blocks (fun P => P.card = 8)]
    congr 1
    rw [Finset.sum_congr rfl (fun P hP => (Finset.mem_filter.mp hP).2), Finset.sum_const,
      smul_eq_mul]
  have hbig : 16 ∣ ∑ P ∈ F.blocks.filter (fun P => ¬P.card = 8), P.card := by
    apply Finset.dvd_sum
    intro P hP
    obtain ⟨hPb, hP8⟩ := Finset.mem_filter.mp hP
    obtain ⟨j, rfl⟩ := F.mem_blocks.mp hPb
    rcases F.card_blk j with h' | h' | h'
    · exact absurd h' hP8
    · rw [h']
    · rw [h']; norm_num
  obtain ⟨r, hr⟩ := F.even_a h
  rw [hn, hr]
  exact dvd_add ⟨r, by ring⟩ hbig

end

end Fam
end ODs
