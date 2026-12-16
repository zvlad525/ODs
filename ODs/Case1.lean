import ODs.Link

/-!
# The closed set lemma for `d_T = 1`, Case 1: `T` is linked to exactly one block `Q`, of dimension `8`
-/

open Matrix Finset

namespace ODs
namespace Fam

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Fam ι)

theorem case1 {t q : ι} (hT8 : (F.blk t).card = 8) (hQ8 : (F.blk q).card = 8)
    (hne : F.blk t ≠ F.blk q) (hd : F.wt t (F.blk t) = 1) (hx : F.wt t (F.blk q) = 2)
    (honly : ∀ k ∉ F.blk t ∪ F.blk q, F.C t k = 0) :
    ∃ S : Finset ι, F.IsUnion S ∧ (∀ j ∈ S, ∀ k ∉ S, F.C j k = 0) ∧ S.card = 16 := by
  set T := F.blk t with hTdef
  set Q := F.blk q with hQdef
  have hTU : F.IsUnion T := F.isUnion_blk t
  have hQU : F.IsUnion Q := F.isUnion_blk q
  have hSU : F.IsUnion (T ∪ Q) := F.isUnion_union hTU hQU
  have hdisj : Disjoint T Q := F.blk_disjoint_of_ne hne
  have htT : t ∈ T := F.self_mem_blk t
  have hqQ : q ∈ Q := F.self_mem_blk q
  set X := sub F.C T Q with hX
  set Y := sub F.C T T with hY
  set Z := sub F.C Q Q with hZ
  have hXX : X * Xᵀ = (2 : ℤ) • (1 : Matrix T T ℤ) := F.orth_of_two hT8 hQU hx
  have hXtX : Xᵀ * X = (2 : ℤ) • (1 : Matrix Q Q ℤ) := by
    rw [F.transpose_mul_scalar hTU hT8 hQU hQ8 htT, hx, Nat.cast_ofNat]
  have hYY : Y * Yᵀ = 1 := F.orth_of_one hT8 hTU hd
  have hYX : Y * X + X * Z = 0 := by
    have e := sub_mul_eq₂ F.C F.C T T Q Q hdisj (fun j hj k _ m hm1 hm2 => by
      rw [F.only_link hT8 hSU honly hj (by simp [hm1, hm2]), zero_mul])
    rw [F.sub_CC_zero hdisj] at e
    exact e.symm
  have h2Z : (2 : ℤ) • Z = -(Xᵀ * Y * X) := by
    have e := congrArg (fun M => Xᵀ * M) hYX
    simp only [Matrix.mul_add, Matrix.mul_zero] at e
    rw [← Matrix.mul_assoc Xᵀ X Z, hXtX, Matrix.smul_mul, Matrix.one_mul,
      ← Matrix.mul_assoc] at e
    exact eq_neg_of_add_eq_zero_right e
  have hW : (Xᵀ * Y * X) * (Xᵀ * Y * X)ᵀ = (4 : ℤ) • (1 : Matrix Q Q ℤ) := by
    calc (Xᵀ * Y * X) * (Xᵀ * Y * X)ᵀ = Xᵀ * Y * (X * Xᵀ) * Yᵀ * X := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = (2 : ℤ) • (Xᵀ * (Y * Yᵀ) * X) := by
          rw [hXX]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = (2 : ℤ) • (Xᵀ * X) := by rw [hYY, Matrix.mul_one]
      _ = (4 : ℤ) • (1 : Matrix Q Q ℤ) := by
          rw [hXtX, smul_smul]; norm_num
  have hZZ : Z * Zᵀ = 1 := by
    have e : ((2 : ℤ) • Z) * ((2 : ℤ) • Z)ᵀ = (4 : ℤ) • (1 : Matrix Q Q ℤ) := by
      rw [h2Z, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hW]
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show (2 : ℤ) * 2 = 4 by norm_num] at e
    exact smul_right_injective _ (by norm_num : (4 : ℤ) ≠ 0) e
  have hdQ : F.wt q Q = 1 := by
    have := F.diag_sub hqQ hZZ
    rw [Matrix.one_apply_eq] at this
    exact_mod_cast this.symm
  have hxQT : F.wt q T = 2 := by
    rw [F.wt_symm hQU hQ8 hTU hT8 hqQ htT, hx]
  have hrestQ : ∀ k ∉ T ∪ Q, F.C q k = 0 := by
    apply F.zero_of_wt_compl
    have h1 := F.wt_compl q (T ∪ Q)
    rw [F.wt_union q hdisj, hxQT, hdQ] at h1
    omega
  refine ⟨T ∪ Q, hSU, ?_, ?_⟩
  · intro j hj k hk
    rcases Finset.mem_union.mp hj with hj | hj
    · exact F.only_link hT8 hSU honly hj hk
    · exact F.only_link hQ8 hSU hrestQ hj hk
  · rw [Finset.card_union_of_disjoint hdisj, hT8, hQ8]

end

end Fam
end ODs
