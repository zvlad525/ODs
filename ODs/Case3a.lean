import ODs.Link

/-!
# The closed set lemma for `d_T = 1`, Case 3, first part

`T` (dimension 8, `d_T = 1`) is linked only to `U` (dimension 16) with `x_TU = 2`.  Then every
column of `C_TU` has weight `1`.
-/

open Matrix Finset

namespace ODs
namespace Fam

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Fam ι)

theorem case3_col {t u : ι} (hT8 : (F.blk t).card = 8) (hU16 : (F.blk u).card = 16)
    (hd : F.wt t (F.blk t) = 1) (hx : F.wt t (F.blk u) = 2)
    (hsum : ∀ l ∈ F.blk u, F.wt l (F.blk t) + F.wt (F.star l) (F.blk t) = 2)
    (honly : ∀ k ∉ F.blk t ∪ F.blk u, F.C t k = 0) :
    ∀ l ∈ F.blk u, F.wt l (F.blk t) = 1 := by
  set T := F.blk t with hTdef
  set U := F.blk u with hUdef
  have hTU : F.IsUnion T := F.isUnion_blk t
  have hUU : F.IsUnion U := F.isUnion_blk u
  have hSU : F.IsUnion (T ∪ U) := F.isUnion_union hTU hUU
  have hdisj : Disjoint T U := F.blk_disjoint_of_ne (F.blk_ne_of_card (by rw [hT8, hU16]; decide))
  suffices h2 : ∀ l ∈ U, F.wt l T ≠ 2 by
    intro l hl
    have e1 := hsum l hl
    have e2 := h2 l hl
    have e3 := h2 (F.star l) ((F.star_mem_iff hUU l).mpr hl)
    omega
  intro l hl hl2
  set X := sub F.C T U with hX
  set Y := sub F.C T T with hY
  set Z := sub F.C U U with hZ
  have hXX : X * Xᵀ = (2 : ℤ) • (1 : Matrix T T ℤ) := F.orth_of_two hT8 hUU hx
  have hYY : Y * Yᵀ = 1 := F.orth_of_one hT8 hTU hd
  have hYtY : Yᵀ * Y = 1 := mul_eq_one_comm.mp hYY
  have hYskew : Yᵀ = -Y := sub_transpose_of_skew F.skC T T
  have hZskew : Zᵀ = -Z := sub_transpose_of_skew F.skC U U
  have hYX : Y * X + X * Z = 0 := by
    have e := sub_mul_eq₂ F.C F.C T T U U hdisj (fun j hj k _ m hm1 hm2 => by
      rw [F.only_link hT8 hSU honly hj (fun h => (Finset.mem_union.mp h).elim hm1 hm2),
        zero_mul])
    rw [F.sub_CC_zero hdisj] at e
    exact e.symm
  have hXZ : X * Z = -(Y * X) := eq_neg_of_add_eq_zero_right hYX
  have hZXt : Z * Xᵀ = -(Xᵀ * Y) := by
    have e := congrArg Matrix.transpose hXZ
    rw [transpose_mul, transpose_neg, transpose_mul, hZskew, hYskew, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg] at e
    calc Z * Xᵀ = -(-(Z * Xᵀ)) := (neg_neg _).symm
      _ = -(Xᵀ * Y) := by rw [e]
  have hΦZ : Xᵀ * X * Z = Z * (Xᵀ * X) := by
    rw [Matrix.mul_assoc, hXZ, ← Matrix.mul_assoc Z, hZXt, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc]
  have hΦΦ : (Xᵀ * X) * (Xᵀ * X) = (2 : ℤ) • (Xᵀ * X) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc X Xᵀ X, hXX, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul]
  have hΦsym : ∀ a b : U, (Xᵀ * X) a b = (Xᵀ * X) b a := by
    intro a b
    have := congrFun (congrFun (show (Xᵀ * X)ᵀ = Xᵀ * X by
      rw [transpose_mul, transpose_transpose]) b) a
    rw [transpose_apply] at this
    exact this
  have hΦdiag : ∀ m : U, (Xᵀ * X) m m = (F.wt m.1 T : ℤ) := fun m => F.tmul_sub_diag T U m
  set lU : U := ⟨l, hl⟩ with hlU
  have hΦll : (Xᵀ * X) lU lU = 2 := by rw [hΦdiag lU, hl2]; rfl
  -- the column `l` of `Xᵀ X` is `2 e_l`
  have hΦcol : ∀ m : U, m ≠ lU → (Xᵀ * X) m lU = 0 := by
    have e := congrFun (congrFun hΦΦ lU) lU
    rw [mul_apply, Matrix.smul_apply, hΦll, smul_eq_mul] at e
    simp only [hΦsym lU] at e
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lU), hΦll] at e
    have e2 : ∑ m ∈ Finset.univ.erase lU, (Xᵀ * X) m lU * (Xᵀ * X) m lU = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun m _ => mul_self_nonneg _)] at e2
    intro m hm
    exact mul_self_eq_zero.mp (e2 m (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩))
  -- `Zᵀ Z Xᵀ X = Xᵀ X`
  have hZtZ : Zᵀ * Z * (Xᵀ * X) = Xᵀ * X := by
    calc Zᵀ * Z * (Xᵀ * X) = Zᵀ * (Z * (Xᵀ * X)) := Matrix.mul_assoc _ _ _
      _ = Zᵀ * (Xᵀ * X * Z) := by rw [hΦZ]
      _ = (X * Z)ᵀ * (X * Z) := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (Y * X)ᵀ * (Y * X) := by rw [hXZ, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      _ = Xᵀ * X := by
          rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Yᵀ, hYtY, Matrix.one_mul]
  have hwlU : F.wt l U = 1 := by
    have e := congrFun (congrFun hZtZ lU) lU
    rw [mul_apply, Finset.sum_eq_single lU, hΦll] at e
    · rw [F.tmul_sub_diag U U lU] at e
      have : (F.wt l U : ℤ) = 1 := by linarith
      exact_mod_cast this
    · intro m _ hm; rw [hΦcol m hm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ lU) h
  -- the unique `m ∈ U` with `C_{ml} ≠ 0`
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hwlU
  have hmmem : m ∈ U.filter (fun k => F.C l k ≠ 0) := by rw [hm]; exact Finset.mem_singleton_self m
  rw [Finset.mem_filter] at hmmem
  obtain ⟨hmU, hlm⟩ := hmmem
  set mU : U := ⟨m, hmU⟩ with hmUdef
  have hZml : Z mU lU ≠ 0 := by
    show F.C m l ≠ 0
    rw [skew_apply F.skC l m, neg_ne_zero]; exact hlm
  have hZcol : ∀ m' : U, m' ≠ mU → Z m' lU = 0 := by
    intro m' hm'
    show F.C m'.1 l = 0
    rw [skew_apply F.skC l m'.1]
    by_contra hC
    rw [neg_eq_zero] at hC
    have : m'.1 ∈ U.filter (fun k => F.C l k ≠ 0) := Finset.mem_filter.mpr ⟨m'.2, hC⟩
    rw [hm, Finset.mem_singleton] at this
    exact hm' (Subtype.ext this)
  have e2 := congrFun (congrFun hΦZ mU) lU
  rw [mul_apply, mul_apply, Finset.sum_eq_single mU, Finset.sum_eq_single lU, hΦll] at e2
  · have hmm : (Xᵀ * X) mU mU = 2 := by
      have := mul_right_cancel₀ hZml (e2.trans (mul_comm _ _))
      exact this
    have hm2 : F.wt m T = 2 := by
      have := hΦdiag mU
      rw [hmm] at this
      exact_mod_cast this.symm
    exact hZml (by
      show F.C m l = 0
      exact F.big_zero hT8 hU16 hsum hl hmU hl2 hm2)
  · intro b _ hb; rw [hΦcol b hb, mul_zero]
  · intro h; exact absurd (Finset.mem_univ lU) h
  · intro b _ hb; rw [hZcol b hb, mul_zero]
  · intro h; exact absurd (Finset.mem_univ mU) h

end

end Fam
end ODs
