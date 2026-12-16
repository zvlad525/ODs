import ODs.Parity

/-!
# Helpers for the closed set lemma for `d_T = 1`: linked blocks
-/

open Matrix Finset

namespace ODs
namespace Fam

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Fam ι)

lemma blk_disjoint_of_ne {a b : ι} (h : F.blk a ≠ F.blk b) : Disjoint (F.blk a) (F.blk b) :=
  (F.blk_eq_or_disjoint a b).resolve_left h

lemma not_mem_blk_of_ne {a b : ι} (h : F.blk a ≠ F.blk b) : a ∉ F.blk b :=
  fun h' => h (F.blk_eq_of_mem h')

lemma mem_of_mem_union {L : Finset ι} (hL : F.IsUnion L) {k m : ι} (hm : m ∈ F.blk k)
    (hmL : m ∈ L) : k ∈ L :=
  F.mem_of_blk_eq hL hmL (F.blk_eq_of_mem hm).symm

/-- if row `t` of a block of dimension `8` has its nonzero entries in a union `L` of blocks,
then so has every row of this block -/
lemma only_link {t : ι} (hT8 : (F.blk t).card = 8) {L : Finset ι} (hL : F.IsUnion L)
    (h : ∀ k ∉ L, F.C t k = 0) {j : ι} (hj : j ∈ F.blk t) {k : ι} (hk : k ∉ L) :
    F.C j k = 0 := by
  have h0 : F.wt t (F.blk k) = 0 := by
    rw [F.wt_eq_zero_iff]
    intro m hm
    apply h
    intro hmL
    exact hk (F.mem_of_mem_union hL hm hmL)
  have h1 : F.wt j (F.blk k) = 0 := by
    rw [F.wt_const (F.isUnion_blk t) hT8 (F.isUnion_blk k) hj (F.self_mem_blk t), h0]
  exact (F.wt_eq_zero_iff j _).mp h1 k (F.self_mem_blk k)

lemma only_link' {t : ι} (hT8 : (F.blk t).card = 8) {L : Finset ι} (hL : F.IsUnion L)
    (h : ∀ k ∉ L, F.C t k = 0) {j : ι} (hj : j ∈ F.blk t) {k : ι} (hk : k ∉ L) :
    F.C k j = 0 := by
  rw [skew_apply F.skC j k, F.only_link hT8 hL h hj hk, neg_zero]

lemma zero_of_wt_compl {j : ι} {L : Finset ι} (h : F.wt j Lᶜ = 0) : ∀ k ∉ L, F.C j k = 0 := by
  intro k hk
  exact (F.wt_eq_zero_iff j _).mp h k (Finset.mem_compl.mpr hk)

/-- a product of two matrices with `X Xᵀ = 1` and `Y Yᵀ = 1` is not zero -/
lemma mul_ne_zero_of_orth {P Q R : Type*} [Fintype P] [Fintype Q] [Fintype R] [DecidableEq P]
    [DecidableEq Q] (p : P) {X : Matrix P Q ℤ} {Y : Matrix Q R ℤ} (hX : X * Xᵀ = 1)
    (hY : Y * Yᵀ = 1) : X * Y ≠ 0 := by
  intro h
  have e : (X * Y) * (X * Y)ᵀ = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Y, hY, Matrix.one_mul, hX]
  rw [h, Matrix.zero_mul] at e
  have := congrFun (congrFun e p) p
  simp at this

/-- `C_TQ C_TQᵀ = 1` when `x_TQ = 1` -/
lemma orth_of_one {t : ι} (hT8 : (F.blk t).card = 8) {Q : Finset ι} (hQ : F.IsUnion Q)
    (h1 : F.wt t Q = 1) : sub F.C (F.blk t) Q * (sub F.C (F.blk t) Q)ᵀ = 1 := by
  rw [F.norm_scalar (F.isUnion_blk t) hT8 hQ ⟨t, F.self_mem_blk t⟩, h1, Nat.cast_one, one_smul]

lemma orth_of_two {t : ι} (hT8 : (F.blk t).card = 8) {Q : Finset ι} (hQ : F.IsUnion Q)
    (h2 : F.wt t Q = 2) :
    sub F.C (F.blk t) Q * (sub F.C (F.blk t) Q)ᵀ = (2 : ℤ) • (1 : Matrix (F.blk t) (F.blk t) ℤ) := by
  rw [F.norm_scalar (F.isUnion_blk t) hT8 hQ ⟨t, F.self_mem_blk t⟩, h2, Nat.cast_ofNat]

lemma sub_CC_zero {P Q : Finset ι} (h : Disjoint P Q) : sub (F.C * F.C) P Q = 0 := by
  rw [F.sqC, sub_smul_one_of_disjoint _ h]

/-- the diagonal of `C_QQ C_QQᵀ` -/
lemma diag_sub {Q : Finset ι} {q : ι} (hq : q ∈ Q) {M : Matrix Q Q ℤ}
    (hM : sub F.C Q Q * (sub F.C Q Q)ᵀ = M) : M ⟨q, hq⟩ ⟨q, hq⟩ = F.wt q Q := by
  rw [← hM, F.mul_transpose_sub_diag]

lemma card_union_blk {a b : ι} (h : F.blk a ≠ F.blk b) :
    (F.blk a ∪ F.blk b).card = (F.blk a).card + (F.blk b).card :=
  Finset.card_union_of_disjoint (F.blk_disjoint_of_ne h)

lemma exists_ne_zero_of_ne {P Q : Type*} {M : Matrix P Q ℤ} (h : M ≠ 0) : ∃ a b, M a b ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  exact h (Matrix.ext hc)

lemma disjoint_blk_of_not_mem {L : Finset ι} (hL : F.IsUnion L) {k : ι} (hk : k ∉ L) :
    Disjoint L (F.blk k) := by
  rw [Finset.disjoint_left]
  intro m hmL hm
  exact hk (F.mem_of_mem_union hL hm hmL)

lemma blk_sub_compl {L : Finset ι} (hL : F.IsUnion L) {k : ι} (hk : k ∉ L) : F.blk k ⊆ Lᶜ := by
  intro m hm
  rw [Finset.mem_compl]
  intro hmL
  exact hk (F.mem_of_mem_union hL hm hmL)

/-- the unique nonzero entry of a row outside a union of blocks -/
lemma unique_link {q : ι} {L : Finset ι} (h : F.wt q Lᶜ = 1) :
    ∃ k, k ∉ L ∧ F.C q k ≠ 0 ∧ ∀ k', k' ∉ L → F.C q k' ≠ 0 → k' = k := by
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h
  have hkm : k ∈ Lᶜ.filter (fun k => F.C q k ≠ 0) := by rw [hk]; exact Finset.mem_singleton_self k
  rw [Finset.mem_filter, Finset.mem_compl] at hkm
  refine ⟨k, hkm.1, hkm.2, fun k' hk' hC => ?_⟩
  have : k' ∈ Lᶜ.filter (fun k => F.C q k ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hk', hC⟩
  rw [hk] at this
  exact Finset.mem_singleton.mp this

lemma card8_of_wt_one {t k : ι} (hT8 : (F.blk t).card = 8) (h : F.wt t (F.blk k) = 1) :
    (F.blk k).card = 8 := by
  by_contra hne
  rcases F.big_wt hT8 hne (F.self_mem_blk t) with h0 | ⟨h2, -⟩ <;> omega

lemma wt_eq_one_of_link {q k : ι} {L : Finset ι} (hL : F.IsUnion L) (h : F.wt q Lᶜ = 1)
    (hk : k ∉ L) (hC : F.C q k ≠ 0) : F.wt q (F.blk k) = 1 := by
  have h1 := F.wt_mono q (F.blk_sub_compl hL hk)
  have h2 := F.wt_pos_of q (F.self_mem_blk k) hC
  omega

/-- the diagonal of `C_PQᵀ C_PQ`: the weights of the columns -/
lemma tmul_sub_diag (P Q : Finset ι) (l : Q) :
    ((sub F.C P Q)ᵀ * sub F.C P Q) l l = (F.wt l.1 P : ℤ) := by
  rw [mul_apply, ← F.colT_dot]
  rfl

lemma blk_ne_of_card {a b : ι} (h : (F.blk a).card ≠ (F.blk b).card) : F.blk a ≠ F.blk b :=
  fun h' => h (by rw [h'])

end

end Fam
end ODs
