import ODs.Norm

/-!
# The column weight lemma and the lemma on links to larger blocks

`T` is a block of dimension `8`.  For a coordinate `l`, `wt l T` is the weight of the column `l`
of `C_{T,*}` (the number `c_l`, by skewness of `C`).
-/

open Matrix Finset

namespace ODs
namespace Fam

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Fam ι)

/-! ### Invariance of the weights under `pi i` (part (a) of the column weight lemma) -/

lemma wt_pi {S : Finset ι} (hS : F.IsUnion S) (i : Fin 3) (l : ι) :
    F.wt (F.pi i l) S = F.wt l S := by
  unfold wt
  have : S.filter (fun k => F.C (F.pi i l) k ≠ 0)
      = (S.filter (fun k => F.C l k ≠ 0)).image (F.pi i) := by
    ext k
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hk, hC⟩
      refine ⟨F.pi i k, ⟨(F.pi_mem_iff hS i k).mpr hk, ?_⟩, F.pi_pi i k⟩
      rw [← F.C_conj_ne_zero_iff i l (F.pi i k), F.pi_pi]; exact hC
    · rintro ⟨m, ⟨hm, hC⟩, rfl⟩
      exact ⟨(F.pi_mem_iff hS i m).mpr hm, (F.C_conj_ne_zero_iff i l m).mpr hC⟩
  rw [this, Finset.card_image_of_injective _ (F.pi_injective i)]

/-! ### Columns of `C_{T,*}` as vectors -/

/-- the column `l` of `C` restricted to the rows in `T` -/
def colT (T : Finset ι) (l : ι) : T → ℤ := fun m => F.C m.1 l

lemma colT_dot (T : Finset ι) (l : ι) : F.colT T l ⬝ᵥ F.colT T l = (F.wt l T : ℤ) := by
  rw [F.wt_eq_sum]
  unfold colT dotProduct
  rw [← Finset.sum_coe_sort T]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  show F.C m.1 l * F.C m.1 l = F.C l m.1 * F.C l m.1
  rw [skew_apply F.skC l m.1]
  ring

lemma colT_eq_zero {T : Finset ι} {l : ι} (h : F.wt l T = 0) : F.colT T l = 0 := by
  have h1 : F.colT T l ⬝ᵥ F.colT T l = 0 := by rw [F.colT_dot, h]; rfl
  exact dotProduct_self_eq_zero.mp h1

lemma B_colT {T : Finset ι} (hT : F.IsUnion T) {l k : ι} (hk : k ∈ F.N l) :
    sub F.B T T *ᵥ F.colT T k
      = -(F.B l k • F.colT T l + F.B (F.star l) k • F.colT T (F.star l)) := by
  funext m
  have h1 : ∑ m' : T, F.B m.1 m'.1 * F.C m'.1 k = (F.B * F.C) m.1 k := by
    rw [mul_apply, Finset.sum_coe_sort T (fun m' => F.B m.1 m' * F.C m' k)]
    exact Finset.sum_subset (subset_univ T)
      (fun m' _ hm' => by rw [F.B_zero_cross hT m.2 hm', zero_mul])
  simp only [mulVec, dotProduct, sub_apply, colT, Pi.neg_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [h1, F.acBC, neg_apply, mul_apply]
  congr 1
  rw [Fintype.sum_eq_add l (F.star l) (F.star_ne l).symm]
  · ring
  · rintro x ⟨hx1, hx2⟩
    have : F.B x k = 0 := by
      by_contra h
      have hx : x ∈ F.N k := F.mem_N_comm.mp (F.mem_N.mpr h)
      rw [F.N_of_mem_N hk] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      tauto
    rw [this, mul_zero]

lemma subB_sq {T : Finset ι} (hT : F.IsUnion T) :
    sub F.B T T * sub F.B T T = -((2 : ℤ) • (1 : Matrix T T ℤ)) :=
  F.subG_sq hT 3

lemma subB_skew (T : Finset ι) : (sub F.B T T)ᵀ = -sub F.B T T :=
  sub_transpose_of_skew F.skB T T

lemma normB {T : Finset ι} (hT : F.IsUnion T) (v : T → ℤ) :
    (sub F.B T T *ᵥ v) ⬝ᵥ (sub F.B T T *ᵥ v) = 2 * (v ⬝ᵥ v) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, F.subB_skew,
    Matrix.neg_mul, F.subB_sq hT, neg_neg, smul_mulVec, one_mulVec, smul_dotProduct,
    smul_eq_mul]

lemma B_sq_of_ne {j k : ι} (h : F.B j k ≠ 0) : F.B j k * F.B j k = 1 := ent_sq_of_ne F.entB h

/-- part (b) of the column weight lemma, the basic identity: for `k ∈ N(l)`,
`2 c_k = c_l + c_{l*} + 2 B_{lk} B_{l*k} (col_l . col_{l*})` -/
lemma two_wt {T : Finset ι} (hT : F.IsUnion T) {l k : ι} (hk : k ∈ F.N l) :
    2 * (F.wt k T : ℤ) = F.wt l T + F.wt (F.star l) T
      + 2 * (F.B l k * F.B (F.star l) k) * (F.colT T l ⬝ᵥ F.colT T (F.star l)) := by
  have h1 : F.B l k * F.B l k = 1 := F.B_sq_of_ne (F.mem_N.mp hk)
  have h2 : F.B (F.star l) k * F.B (F.star l) k = 1 := by
    apply F.B_sq_of_ne; rw [← F.mem_N, F.N_star]; exact hk
  have e := F.normB hT (F.colT T k)
  rw [F.B_colT hT hk, neg_dotProduct_neg, F.colT_dot] at e
  rw [← F.colT_dot T l, ← F.colT_dot T (F.star l), ← e]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (F.colT T (F.star l)) (F.colT T l)]
  linear_combination (F.colT T l ⬝ᵥ F.colT T l) * h1
    + (F.colT T (F.star l) ⬝ᵥ F.colT T (F.star l)) * h2

lemma sign_rel {l k : ι} (hk : k ∈ F.N l) :
    F.B l k * F.B (F.star l) k + F.B l (F.star k) * F.B (F.star l) (F.star k) = 0 := by
  have h0 : (F.B * F.Bᵀ) l (F.star l) = 0 := by
    rw [F.skB, Matrix.mul_neg, F.sqB, neg_apply, Matrix.smul_apply,
      one_apply_ne (F.star_ne l).symm, smul_zero, neg_zero]
  rw [mul_apply, Fintype.sum_eq_add k (F.star k) (F.star_ne k).symm] at h0
  · simpa only [transpose_apply] using h0
  · rintro x ⟨hx1, hx2⟩
    have : F.B l x = 0 := by
      by_contra h
      have hx : x ∈ F.N l := F.mem_N.mpr h
      rw [F.N_eq_pair hk] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      tauto
    rw [this, zero_mul]

lemma star_mem_N {l k : ι} (hk : k ∈ F.N l) : F.star k ∈ F.N l := by
  rw [F.N_eq_pair hk]; simp

/-- part (b) of the column weight lemma: `c_k + c_{k*} = c_l + c_{l*}` for `k ∈ N(l)` -/
lemma col_sum {T : Finset ι} (hT : F.IsUnion T) {l k : ι} (hk : k ∈ F.N l) :
    F.wt k T + F.wt (F.star k) T = F.wt l T + F.wt (F.star l) T := by
  have e1 := F.two_wt hT hk
  have e2 := F.two_wt hT (F.star_mem_N hk)
  have e3 := F.sign_rel hk
  have : (2 : ℤ) * (F.wt k T + F.wt (F.star k) T) = 2 * (F.wt l T + F.wt (F.star l) T) := by
    linear_combination e1 + e2 + 2 * (F.colT T l ⬝ᵥ F.colT T (F.star l)) * e3
  have : (F.wt k T : ℤ) + F.wt (F.star k) T = F.wt l T + F.wt (F.star l) T := by linarith
  exact_mod_cast this

lemma col_even {T : Finset ι} (hT : F.IsUnion T) (l : ι) :
    Even (F.wt l T + F.wt (F.star l) T) := by
  obtain ⟨k, hk⟩ : (F.N l).Nonempty := by
    rw [← Finset.card_pos, F.card_N]; norm_num
  have e := F.two_wt hT hk
  refine ⟨F.wt k T - (F.B l k * F.B (F.star l) k) * (F.colT T l ⬝ᵥ F.colT T (F.star l)) |>.toNat,
    ?_⟩
  have hnn : 0 ≤ (F.wt k T : ℤ) - (F.B l k * F.B (F.star l) k) *
      (F.colT T l ⬝ᵥ F.colT T (F.star l)) := by
    have : (0 : ℤ) ≤ F.wt l T + F.wt (F.star l) T := by positivity
    linarith
  have : ((F.wt l T + F.wt (F.star l) T : ℕ) : ℤ)
      = ((F.wt k T - (F.B l k * F.B (F.star l) k) * (F.colT T l ⬝ᵥ F.colT T (F.star l))).toNat
        + (F.wt k T - (F.B l k * F.B (F.star l) k) * (F.colT T l ⬝ᵥ F.colT T (F.star l))).toNat
          : ℕ) := by
    push_cast
    rw [Int.toNat_of_nonneg hnn]
    linarith
  exact_mod_cast this

/-- `c_l + c_{l*}` is the same for all `l` in a block -/
lemma col_const {T : Finset ι} (hT : F.IsUnion T) {q l : ι} (hl : l ∈ F.blk q) :
    F.wt l T + F.wt (F.star l) T = F.wt q T + F.wt (F.star q) T := by
  apply F.const_on_blk (fun l => F.wt l T + F.wt (F.star l) T) _ _ hl
  · intro i j
    show F.wt (F.pi i j) T + F.wt (F.star (F.pi i j)) T = F.wt j T + F.wt (F.star j) T
    rw [F.star_pi, F.wt_pi hT, F.wt_pi hT]
  · intro j k hjk
    exact F.col_sum hT (F.mem_N.mpr hjk)

lemma sum_star {Q : Finset ι} (hQ : F.IsUnion Q) (f : ι → ℕ) :
    ∑ l ∈ Q, f (F.star l) = ∑ l ∈ Q, f l :=
  Finset.sum_nbij' F.star F.star (fun a ha => (F.star_mem_iff hQ a).mpr ha)
    (fun a ha => (F.star_mem_iff hQ a).mpr ha) (fun a _ => F.star_star a)
    (fun a _ => F.star_star a) (fun _ _ => rfl)

/-! ### The lemma on links to larger blocks -/

/-- part (a) of the lemma on links to larger blocks -/
theorem big_wt {t q : ι} (hT8 : (F.blk t).card = 8) (hQ8 : (F.blk q).card ≠ 8) {j : ι}
    (hj : j ∈ F.blk t) :
    F.wt j (F.blk q) = 0 ∨ (F.wt j (F.blk q) = 2 ∧ (F.blk q).card = 16 ∧
      ∀ l ∈ F.blk q, F.wt l (F.blk t) + F.wt (F.star l) (F.blk t) = 2) := by
  set T := F.blk t with hTdef
  set Q := F.blk q with hQdef
  have hT : F.IsUnion T := F.isUnion_blk t
  have hQ : F.IsUnion Q := F.isUnion_blk q
  set x := F.wt j Q with hx
  set p := F.wt q T + F.wt (F.star q) T with hp
  have hκ1 : ∑ j' ∈ T, F.wt j' Q = 8 * x := by
    rw [Finset.sum_congr rfl (fun j' hj' => F.wt_const hT hT8 hQ hj' hj), Finset.sum_const, hT8,
      smul_eq_mul]
  have hκ2 := F.sum_wt_comm T Q
  have h2 : 2 * ∑ l ∈ Q, F.wt l T = Q.card * p := by
    have : ∑ l ∈ Q, (F.wt l T + F.wt (F.star l) T) = ∑ l ∈ Q, p :=
      Finset.sum_congr rfl (fun l hl => F.col_const hT hl)
    rw [Finset.sum_add_distrib, F.sum_star hQ (fun l => F.wt l T), Finset.sum_const,
      smul_eq_mul] at this
    linarith
  have hpe : Even p := F.col_even hT q
  have hx3 : x ≤ 3 := F.wt_le_three j Q
  obtain ⟨r, hr⟩ := hpe
  rcases F.card_blk q with h | h | h
  · exact absurd h hQ8
  · rw [← hQdef] at h
    rw [h] at h2
    have hxp : x = p := by omega
    by_cases hx0 : x = 0
    · left; exact hx0
    · right
      refine ⟨by omega, h, fun l hl => ?_⟩
      rw [F.col_const hT hl]; omega
  · rw [← hQdef] at h
    rw [h] at h2
    left; omega

lemma wt_star_zero {T : Finset ι} (_hT : F.IsUnion T) {m : ι} (hm : F.wt m T = 2)
    (hsum : F.wt m T + F.wt (F.star m) T = 2) : F.colT T (F.star m) = 0 :=
  F.colT_eq_zero (by omega)

/-- in a four-cycle `cyc m` with `c_m = 2` and `c_m + c_{m*} = 2`, only `m` has weight `2` -/
lemma cyc_unique {T : Finset ι} (hT : F.IsUnion T) {m k : ι}
    (hsum : ∀ l, l ∈ F.cyc m → F.wt l T + F.wt (F.star l) T = 2)
    (hm : F.wt m T = 2) (hk : k ∈ F.cyc m) (hk2 : F.wt k T = 2) : k = m := by
  have hm0 : F.colT T (F.star m) = 0 := F.wt_star_zero hT hm (hsum m (F.self_mem_cyc m))
  rcases F.mem_cyc.mp hk with rfl | rfl | hkN
  · rfl
  · have := hsum m (F.self_mem_cyc m); omega
  · have e := F.two_wt hT hkN
    rw [hm0, dotProduct_zero, mul_zero, add_zero, hk2, hm] at e
    have := hsum m (F.self_mem_cyc m)
    omega

/-- part (b) of the lemma on links to larger blocks -/
theorem big_zero {t q : ι} (_hT8 : (F.blk t).card = 8) (hQ16 : (F.blk q).card = 16)
    (hsum : ∀ l ∈ F.blk q, F.wt l (F.blk t) + F.wt (F.star l) (F.blk t) = 2)
    {l m : ι} (hl : l ∈ F.blk q) (hm : m ∈ F.blk q) (hl2 : F.wt l (F.blk t) = 2)
    (hm2 : F.wt m (F.blk t) = 2) : F.C m l = 0 := by
  set T := F.blk t with hTdef
  set Q := F.blk q with hQdef
  have hT : F.IsUnion T := F.isUnion_blk t
  have hQ : F.IsUnion Q := F.isUnion_blk q
  set H := Q.filter (fun m => F.wt m T = 2) with hH
  have hcycQ : ∀ m ∈ Q, F.cyc m ⊆ Q := fun m hm' => (F.cyc_sub_blk m).trans (hQ m hm')
  have huniq : ∀ m ∈ H, ∀ k ∈ H, k ∈ F.cyc m → k = m := by
    intro m' hm' k hk hkc
    rw [hH, Finset.mem_filter] at hm' hk
    exact F.cyc_unique hT (fun l hl => hsum l (hcycQ m' hm'.1 hl)) hm'.2 hkc hk.2
  have hdisj : ∀ m ∈ H, ∀ m' ∈ H, m ≠ m' → Disjoint (F.cyc m) (F.cyc m') := by
    intro m hmH m' hm'H hne
    rw [Finset.disjoint_left]
    intro k hk hk'
    have e1 := F.cyc_eq_of_mem hk
    have e2 := F.cyc_eq_of_mem hk'
    have : m' ∈ F.cyc m := by rw [← e1, e2]; exact F.self_mem_cyc m'
    exact hne (huniq m hmH m' hm'H this).symm
  have hcard : 4 * H.card ≤ 16 := by
    have hsub : H.biUnion F.cyc ⊆ Q := by
      intro k hk
      obtain ⟨m', hm', hk'⟩ := Finset.mem_biUnion.mp hk
      exact hcycQ m' (Finset.mem_filter.mp hm').1 hk'
    have := Finset.card_le_card hsub
    rw [Finset.card_biUnion (fun a ha b hb hab => hdisj a ha b hb hab), hQ16] at this
    rw [Finset.sum_congr rfl (fun m' _ => F.card_cyc m'), Finset.sum_const, smul_eq_mul] at this
    linarith
  have hlH : ∀ i : Fin 3, F.pi i l ∈ H := by
    intro i
    rw [hH, Finset.mem_filter]
    exact ⟨(F.pi_mem_iff hQ i l).mpr hl, by rw [F.wt_pi hT]; exact hl2⟩
  have hl' : l ∈ H := by rw [hH, Finset.mem_filter]; exact ⟨hl, hl2⟩
  have hm' : m ∈ H := by rw [hH, Finset.mem_filter]; exact ⟨hm, hm2⟩
  -- H = {l, pi 0 l, pi 1 l, pi 2 l}
  have d0 : l ≠ F.pi 0 l := (F.pi_ne 0 l).symm
  have d1 : l ≠ F.pi 1 l := (F.pi_ne 1 l).symm
  have d2 : l ≠ F.pi 2 l := (F.pi_ne 2 l).symm
  have d01 : F.pi 0 l ≠ F.pi 1 l := F.pi_ne_pi (by decide) l
  have d02 : F.pi 0 l ≠ F.pi 2 l := F.pi_ne_pi (by decide) l
  have d12 : F.pi 1 l ≠ F.pi 2 l := F.pi_ne_pi (by decide) l
  have hS4 : ({l, F.pi 0 l, F.pi 1 l, F.pi 2 l} : Finset ι).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair d12]
    all_goals simp [d0, d1, d2, d01, d02]
  have hsubH : ({l, F.pi 0 l, F.pi 1 l, F.pi 2 l} : Finset ι) ⊆ H := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact hl'
    · exact hlH 0
    · exact hlH 1
    · exact hlH 2
  have hHeq : ({l, F.pi 0 l, F.pi 1 l, F.pi 2 l} : Finset ι) = H :=
    Finset.eq_of_subset_of_card_le hsubH (by omega)
  have hmS : m ∈ ({l, F.pi 0 l, F.pi 1 l, F.pi 2 l} : Finset ι) := by rw [hHeq]; exact hm'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmS
  rcases hmS with rfl | rfl | rfl | rfl
  · exact skew_diag F.skC _
  · exact (F.dAC 0 _ _).resolve_left ((F.A_ne_zero_iff 0 _ _).mpr (F.pi_pi 0 l).symm)
  · exact (F.dAC 1 _ _).resolve_left ((F.A_ne_zero_iff 1 _ _).mpr (F.pi_pi 1 l).symm)
  · exact (F.dAC 2 _ _).resolve_left ((F.A_ne_zero_iff 2 _ _).mpr (F.pi_pi 2 l).symm)
end

end Fam
end ODs
