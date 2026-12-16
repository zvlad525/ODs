import ODs.Six.Space

/-!
# The lemma on `ξ_YY`

An orthogonal basis `v₁, v₂, w₁, w₂` of `F_Y` with `v₁, v₂ ∈ F'` is used; `ξ = ξ_YY` maps
`w₁, w₂` into their span (`ξ` is symmetric and is `1` on `F'`).

In the case `μ₁ + μ₂ = 2`, put `p = μ₁μ₂ ∈ [0, 1]`.  The integer
symmetric matrix `Φ₁ = Φ(2I_Y - Φ)` satisfies `Φ₁² - (1 + p)Φ₁ + p I_Y = 0` (it is `1` on `F'` and
`p` on the plane of `w₁, w₂`); the diagonal entries `d` of `Φ₁` then satisfy `(d - 1)(d - p) ≤ 0`,
hence `(d - 1)(d - p) = 0` for an integer `d`, so `Φ₁` is diagonal, constant on the block, and
`p = 1`.  In the case `μ₁ + μ₂ = 6` a parity argument is used: if
`c_l = 2` and `Φ_ll* = 0`, all rows of `C_YY` have weight `2`, and the entry `(l, l)` of
`Φ² = C Φ Cᵀ` is even, while `Φ² = 4Φ - 3` makes it `5`.
-/

open Matrix Finset

namespace ODs
namespace Set53

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

lemma Xi_int_entry (P Q : Finset ι) (l m : ι) : ∃ z : ℤ, S.Xi P Q l m = z :=
  ⟨(restr S.C P Q * (restr S.C P Q)ᵀ) l m, rfl⟩

lemma Xi_diag {P : Finset ι} {l : ι} (hl : l ∈ P) : S.Xi P P l l = S.wt l P := by
  rw [S.Xi_apply, S.wt_eq_sum_q]
  rw [← Finset.sum_subset (Finset.subset_univ P) (fun k _ hk => by
    rw [restr_apply, if_neg (fun h => hk h.2), zero_mul])]
  exact Finset.sum_congr rfl (fun k hk => by rw [restr_apply, if_pos ⟨hl, hk⟩])

lemma Xi_entry {P : Finset ι} {l m : ι} (hl : l ∈ P) (hm : m ∈ P) :
    S.Xi P P l m = ∑ k ∈ P, qz S.C l k * qz S.C m k := by
  rw [S.Xi_apply]
  rw [← Finset.sum_subset (Finset.subset_univ P) (fun k _ hk => by
    rw [restr_apply, if_neg (fun h => hk h.2), zero_mul])]
  exact Finset.sum_congr rfl (fun k hk => by rw [restr_apply, if_pos ⟨hl, hk⟩, restr_apply,
    if_pos ⟨hm, hk⟩])

/-- `Φ² = C Φ Cᵀ` for `Φ = C_YY C_YYᵀ` -/
lemma Xi_sq_eq (P : Finset ι) :
    S.Xi P P * S.Xi P P = restr (qz S.C) P P * S.Xi P P * (restr (qz S.C) P P)ᵀ := by
  have hX : S.Xi P P = restr (qz S.C) P P * (restr (qz S.C) P P)ᵀ := by
    unfold Xi; rw [qz_mul, qz_transpose, qz_restr]
  have hT : (restr (qz S.C) P P)ᵀ = -restr (qz S.C) P P := by
    rw [restr_transpose, ← qz_transpose, S.skC, qz_neg, restr_neg]
  have hTT : (restr (qz S.C) P P)ᵀ * restr (qz S.C) P P = S.Xi P P := by
    rw [hX, hT, Matrix.neg_mul, Matrix.mul_neg]
  calc S.Xi P P * S.Xi P P = restr (qz S.C) P P * (restr (qz S.C) P P)ᵀ *
        (restr (qz S.C) P P * (restr (qz S.C) P P)ᵀ) := by rw [hX]
    _ = restr (qz S.C) P P * ((restr (qz S.C) P P)ᵀ * restr (qz S.C) P P) *
        (restr (qz S.C) P P)ᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hTT]

/-- two equivariant matrices in `P × P` that agree on an orthogonal basis of `F_P` are equal -/
lemma eq_of_basis {P : Finset ι} (hP : S.IsUnion P) {d : ℕ}
    (hd : Module.finrank ℚ (S.Fsp P) = d) (b : Fin d → ι → ℚ) (hbW : ∀ i, b i ∈ S.Fsp P)
    (hb : ∀ i, b i ≠ 0) (horth : ∀ i j, i ≠ j → b i ⬝ᵥ b j = 0) {X Y : Matrix ι ι ℚ}
    (hX : S.IsEquiv X) (hY : S.IsEquiv Y) (hXP : X * ind P = X) (hYP : Y * ind P = Y)
    (h : ∀ i, X *ᵥ b i = Y *ᵥ b i) : X = Y := by
  refine S.lift_eq hP hX hY hXP hYP (fun v hv => ?_)
  rw [orth_expand hd b hbW hb horth hv]
  simp only [mulVec_sum, mulVec_smul, h]

/-- a diagonal equivariant matrix in `Y × Y` (`Y` a block) is a multiple of `I_Y` -/
lemma diag_equiv_const {y : ι} {Z : Matrix ι ι ℚ} (hE : S.IsEquiv Z)
    (hL : LiesIn Z (S.blk y) (S.blk y)) (hd : ∀ l m, l ≠ m → Z l m = 0) :
    Z = Z y y • ind (S.blk y) := by
  have hpi : ∀ i l, Z (S.pi i l) (S.pi i l) = Z l l := by
    intro i l
    have h := congrFun (congrFun (hE.1 i) l) (S.pi i l)
    rw [mul_apply, mul_apply] at h
    rw [Finset.sum_eq_single (S.pi i l) (fun k _ hk => by
      rw [qz_apply, S.A_eq_zero_of_ne i (Ne.symm hk).symm, Int.cast_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)] at h
    rw [Finset.sum_eq_single l (fun k _ hk => by rw [hd l k (Ne.symm hk), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)] at h
    have hs : (S.A i l (S.pi i l) : ℚ) ≠ 0 := by exact_mod_cast S.A_pi_ne_zero i l
    rw [mul_comm] at h
    exact mul_right_cancel₀ hs h
  have hB : ∀ l k, S.B l k ≠ 0 → Z k k = Z l l := by
    intro l k hlk
    have h := congrFun (congrFun hE.2 l) k
    rw [mul_apply, mul_apply] at h
    rw [Finset.sum_eq_single k (fun m _ hm => by rw [hd m k hm, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)] at h
    rw [Finset.sum_eq_single l (fun m _ hm => by rw [hd l m (Ne.symm hm), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)] at h
    have hs : (S.B l k : ℚ) ≠ 0 := by exact_mod_cast hlk
    rw [mul_comm (Z l l)] at h
    exact (mul_left_cancel₀ hs h)
  ext l m
  rw [Matrix.smul_apply, ind_apply, smul_eq_mul]
  by_cases hlm : l = m
  · subst hlm
    by_cases hl : l ∈ S.blk y
    · rw [if_pos ⟨rfl, hl⟩, mul_one]
      exact S.const_on_blk (fun x => Z x x) hpi hB hl
    · rw [if_neg (fun h => hl h.2), mul_zero]
      by_contra hne; exact hl (hL l l hne).1
  · rw [hd l m hlm, if_neg (fun h => hlm h.1), mul_zero]

/-- an integer symmetric matrix `F` in `P × P` with `F² = (1 + p) F - p I_P`, `0 ≤ p ≤ 1`, is
diagonal -/
lemma diag_zero_of_rel {κ : Type*} [Fintype κ] [DecidableEq κ] (F : Matrix κ κ ℚ)
    (hsym : Fᵀ = F) (hint : ∀ l m, ∃ z : ℤ, F l m = z) (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : Finset κ) (hR : F * F = (1 + p) • F - p • ind P) (hL : LiesIn F P P) :
    ∀ l m, l ≠ m → F l m = 0 := by
  intro l m hlm
  by_cases hl : l ∈ P
  swap
  · by_contra h0; exact hl (hL l m h0).1
  have hll := congrFun (congrFun hR l) l
  rw [mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, ind_apply,
    if_pos ⟨rfl, hl⟩, smul_eq_mul, smul_eq_mul, mul_one] at hll
  have hsq : ∀ k, F l k * F k l = F l k ^ 2 := fun k => by
    rw [sq]; congr 1; rw [← transpose_apply F l k, hsym]
  rw [Finset.sum_congr rfl (fun k _ => hsq k), ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    at hll
  have hrest : 0 ≤ ∑ k ∈ Finset.univ.erase l, F l k ^ 2 :=
    Finset.sum_nonneg (fun k _ => sq_nonneg _)
  obtain ⟨d, hd⟩ := hint l l
  rw [hd] at hll
  set R := ∑ k ∈ Finset.univ.erase l, F l k ^ 2 with hRdef
  have hzero : ((d : ℚ) - 1) * (d - p) = 0 := by
    rcases le_or_gt d 0 with h | h
    · have hd0 : d = 0 := by
        by_contra hne
        have h1 : d ≤ -1 := by omega
        have h2 : (d : ℚ) ≤ -1 := by exact_mod_cast h1
        nlinarith
      rw [hd0] at hll ⊢; push_cast at hll ⊢; nlinarith
    · rcases le_or_gt d 1 with h' | h'
      · have : d = 1 := by omega
        rw [this]; push_cast; ring
      · have h2 : (d : ℚ) ≥ 2 := by exact_mod_cast h'
        nlinarith
  have hR0 : R = 0 := by nlinarith
  rw [hRdef] at hR0
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (F l k))).mp hR0 m
    (Finset.mem_erase.mpr ⟨Ne.symm hlm, Finset.mem_univ m⟩)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this

/-- the case `μ₁ = μ₂ = 3` is impossible -/
lemma mixed64 {y : ι} (h32 : (S.blk y).card = 32) (b : Fin 4 → ι → ℚ)
    (hbW : ∀ i, b i ∈ S.Fsp (S.blk y)) (hb : ∀ i, b i ≠ 0)
    (horth : ∀ i j, i ≠ j → b i ⬝ᵥ b j = 0)
    (h1 : ∀ i : Fin 4, i.val < 2 → S.Xi (S.blk y) (S.blk y) *ᵥ b i = b i)
    (h3 : ∀ i : Fin 4, 2 ≤ i.val → S.Xi (S.blk y) (S.blk y) *ᵥ b i = (3 : ℚ) • b i)
    (hk : S.kap (S.blk y) (S.blk y) = 64) : False := by
  have hY := S.isUnion_blk y
  have h4 : Module.finrank ℚ (S.Fsp (S.blk y)) = 4 := S.finrank_card hY (by rw [h32])
  have hE := S.Xi_equiv hY hY
  have hL := S.Xi_lies (S.blk y) (S.blk y)
  have hs := S.Xi_symm (S.blk y) (S.blk y)
  have hXi : S.Xi (S.blk y) (S.blk y) * ind (S.blk y) = S.Xi (S.blk y) (S.blk y) := mul_ind_of_lies hL
  have hiX : ind (S.blk y) * S.Xi (S.blk y) (S.blk y) = S.Xi (S.blk y) (S.blk y) := ind_mul_of_lies hL
  -- `M = Φ - 2 I_Y`, `M² = I_Y`
  have hEM : S.IsEquiv (S.Xi (S.blk y) (S.blk y) - (2 : ℚ) • ind (S.blk y)) :=
    S.equiv_sub hE (S.equiv_smul _ (S.ind_equiv hY))
  have hMi : (S.Xi (S.blk y) (S.blk y) - (2 : ℚ) • ind (S.blk y)) * ind (S.blk y) = S.Xi (S.blk y) (S.blk y) - (2 : ℚ) • ind (S.blk y) := by
    rw [Matrix.sub_mul, Matrix.smul_mul, hXi, ind_mul_ind]
  have hMb : ∀ i, (S.Xi (S.blk y) (S.blk y) - (2 : ℚ) • ind (S.blk y)) *ᵥ b i =
      (if i.val < 2 then (-1 : ℚ) else 1) • b i := by
    intro i
    rw [sub_mulVec, smul_mulVec, ind_mulVec_of_supp (hbW i).2]
    split_ifs with hi
    · rw [h1 i hi]; module
    · rw [h3 i (by omega)]; module
  have hMM : (S.Xi (S.blk y) (S.blk y) - (2 : ℚ) • ind (S.blk y)) * (S.Xi (S.blk y) (S.blk y) - (2 : ℚ) • ind (S.blk y)) = ind (S.blk y) := by
    refine S.eq_of_basis hY h4 b hbW hb horth (S.equiv_mul hEM hEM) (S.ind_equiv hY)
      (by rw [Matrix.mul_assoc, hMi]) (ind_mul_ind _) (fun i => ?_)
    rw [← mulVec_mulVec, hMb, mulVec_smul, hMb, smul_smul, ind_mulVec_of_supp (hbW i).2]
    split_ifs <;> norm_num
  have hPhi2 : S.Xi (S.blk y) (S.blk y) * S.Xi (S.blk y) (S.blk y) = (4 : ℚ) • S.Xi (S.blk y) (S.blk y) - (3 : ℚ) • ind (S.blk y) := by
    have h := hMM
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hXi, hiX,
      ind_mul_ind, smul_smul] at h
    rw [← sub_eq_zero] at h ⊢
    rw [← h]; module
  -- integer entries, the rows of `M`
  have hint : ∀ l m, ∃ z : ℤ, (S.Xi (S.blk y) (S.blk y) - (2 : ℚ) • ind (S.blk y)) l m = z := by
    intro l m
    obtain ⟨z, hz⟩ := S.Xi_int_entry (S.blk y) (S.blk y) l m
    rw [Matrix.sub_apply, Matrix.smul_apply, ind_apply, hz, smul_eq_mul]
    split_ifs
    · exact ⟨z - 2, by push_cast; ring⟩
    · exact ⟨z, by ring⟩
  have hMs : (S.Xi (S.blk y) (S.blk y) - (2 : ℚ) • ind (S.blk y))ᵀ = S.Xi (S.blk y) (S.blk y) - (2 : ℚ) • ind (S.blk y) := by
    rw [transpose_sub, transpose_smul, hs]
    unfold ind; rw [diagonal_transpose]
  have hrow : ∀ l ∈ S.blk y, ∀ k m, (S.Xi (S.blk y) (S.blk y) - (2 : ℚ) • ind (S.blk y)) l k ≠ 0 →
      (S.Xi (S.blk y) (S.blk y) - (2 : ℚ) • ind (S.blk y)) l m ≠ 0 → m = k := by
    intro l hl k m hk hm
    by_contra hmk
    have h := congrFun (congrFun hMM l) l
    rw [mul_apply, ind_apply, if_pos ⟨rfl, hl⟩] at h
    have hsq : ∀ j, (S.Xi (S.blk y) (S.blk y) - (2 : ℚ) • ind (S.blk y)) l j * (S.Xi (S.blk y) (S.blk y) - (2 : ℚ) • ind (S.blk y)) j l =
        (S.Xi (S.blk y) (S.blk y) - (2 : ℚ) • ind (S.blk y)) l j ^ 2 := fun j => by
      rw [sq]; congr 1; rw [← transpose_apply (S.Xi (S.blk y) (S.blk y) - (2 : ℚ) • ind (S.blk y)) l j, hMs]
    rw [Finset.sum_congr rfl (fun j _ => hsq j)] at h
    have hge : ∑ j ∈ ({k, m} : Finset ι), (S.Xi (S.blk y) (S.blk y) - (2 : ℚ) • ind (S.blk y)) l j ^ 2 ≤ 1 := by
      rw [← h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => sq_nonneg _)
    rw [Finset.sum_pair (Ne.symm hmk)] at hge
    obtain ⟨zk, hzk⟩ := hint l k
    obtain ⟨zm, hzm⟩ := hint l m
    rw [hzk] at hk hge
    rw [hzm] at hm hge
    have hk' : zk ≠ 0 := by exact_mod_cast hk
    have hm' : zm ≠ 0 := by exact_mod_cast hm
    have e1 : 1 ≤ zk ^ 2 := by nlinarith [Int.one_le_abs hk', sq_abs zk]
    have e2 : 1 ≤ zm ^ 2 := by nlinarith [Int.one_le_abs hm', sq_abs zm]
    have : ((zk ^ 2 + zm ^ 2 : ℤ) : ℚ) ≤ 1 := by push_cast; exact hge
    have : zk ^ 2 + zm ^ 2 ≤ 1 := by exact_mod_cast this
    omega
  -- the weights `c_l`
  have hcsum : ∀ l ∈ S.blk y, S.wt l (S.blk y) + S.wt (S.star l) (S.blk y) = 4 := by
    intro l hl
    have h1 := S.col_const hY hl
    have h2 := S.two_kap y y
    rw [hk, h32] at h2
    omega
  have hcyc : ∀ l m, (S.Xi (S.blk y) (S.blk y) - (2 : ℚ) • ind (S.blk y)) l m ≠ 0 → l ∈ S.cyc m := by
    intro l m hlm
    have hlY : l ∈ S.blk y := by
      by_contra hl
      apply hlm
      rw [Matrix.sub_apply, Matrix.smul_apply, ind_apply, if_neg (fun h => hl h.2), smul_zero,
        sub_zero]
      by_contra h0; exact hl (hL l m h0).1
    by_cases hc : S.wt l (S.blk y) = 2
    · -- `Φ_ll* ≠ 0`
      have hstar : S.star l ≠ l := S.star_ne l
      have hll : S.Xi (S.blk y) (S.blk y) l (S.star l) ≠ 0 := by
        intro h0
        -- all weights are `2`
        have hlsY : S.star l ∈ S.blk y := (S.star_mem_iff hY l).mpr hlY
        have hdot : S.colT (S.blk y) l ⬝ᵥ S.colT (S.blk y) (S.star l) = 0 := by
          have e : ((S.colT (S.blk y) l ⬝ᵥ S.colT (S.blk y) (S.star l) : ℤ) : ℚ) =
              S.Xi (S.blk y) (S.blk y) l (S.star l) := by
            rw [S.Xi_entry hlY hlsY]
            unfold FamR.colT dotProduct
            push_cast
            rw [← Finset.sum_coe_sort (S.blk y)]
            refine Finset.sum_congr rfl (fun m _ => ?_)
            have h1 := congrFun (congrFun S.skC l) m
            have h2 := congrFun (congrFun S.skC (S.star l)) m
            rw [transpose_apply, Matrix.neg_apply] at h1 h2
            rw [qz_apply, qz_apply, h1, h2]; push_cast; ring
          rw [h0] at e; exact_mod_cast e
        have hcyc2 : ∀ x ∈ S.cyc l, S.wt x (S.blk y) = 2 := by
          intro x hx
          rcases S.mem_cyc.mp hx with rfl | rfl | hxN
          · exact hc
          · have := hcsum l hlY; omega
          · have h2w := S.two_wt hY hxN
            rw [hdot, mul_zero, add_zero] at h2w
            have := hcsum l hlY
            omega
        have hall : ∀ m ∈ S.blk y, S.wt m (S.blk y) = 2 := by
          intro m hm
          rw [← S.blk_eq_of_mem hlY] at hm
          obtain ⟨g, hg⟩ := S.mem_blk.mp hm
          rw [S.cyc_act] at hg
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
          rw [S.act_const (fun j => S.wt j (S.blk y)) (fun i j => S.wt_pi hY i j) g x]
          exact hcyc2 x hx
        -- the parity of the entry `(l, l)` of `Φ²`
        obtain ⟨a, a', haa, hpair⟩ := Finset.card_eq_two.mp
          (show ((S.blk y).filter (fun k => S.C l k ≠ 0)).card = 2 from hc)
        have ha0 : a ∈ (S.blk y).filter (fun k => S.C l k ≠ 0) := by rw [hpair]; simp
        have ha0' : a' ∈ (S.blk y).filter (fun k => S.C l k ≠ 0) := by rw [hpair]; simp
        have ha : a ∈ S.blk y ∧ S.C l a ≠ 0 := Finset.mem_filter.mp ha0
        have ha' : a' ∈ S.blk y ∧ S.C l a' ≠ 0 := Finset.mem_filter.mp ha0'
        have hsupp : ∀ x ∉ ({a, a'} : Finset ι), restr (qz S.C) (S.blk y) (S.blk y) l x = 0 := by
          intro x hx
          rw [restr_apply]
          split_ifs with h
          · rw [qz_apply]
            by_contra hne
            have : x ∈ (S.blk y).filter (fun k => S.C l k ≠ 0) :=
              Finset.mem_filter.mpr ⟨h.2, by exact_mod_cast hne⟩
            rw [hpair] at this; exact hx this
          · rfl
        have key := congrFun (congrFun (S.Xi_sq_eq (S.blk y)) l) l
        rw [hPhi2, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, ind_apply,
          if_pos ⟨rfl, hlY⟩, S.Xi_diag hlY, hc, mul_apply] at key
        rw [← Finset.sum_subset (Finset.subset_univ ({a, a'} : Finset ι)) (fun x _ hx => by
          rw [transpose_apply, hsupp x hx, mul_zero]), Finset.sum_pair haa] at key
        simp only [mul_apply, transpose_apply] at key
        rw [← Finset.sum_subset (Finset.subset_univ ({a, a'} : Finset ι)) (fun x _ hx => by
          rw [hsupp x hx, zero_mul]), Finset.sum_pair haa,
          ← Finset.sum_subset (Finset.subset_univ ({a, a'} : Finset ι)) (fun x _ hx => by
          rw [hsupp x hx, zero_mul]), Finset.sum_pair haa] at key
        rw [restr_apply, if_pos ⟨hlY, ha.1⟩, restr_apply, if_pos ⟨hlY, ha'.1⟩, qz_apply, qz_apply,
          S.Xi_diag ha.1, S.Xi_diag ha'.1, hall a ha.1, hall a' ha'.1,
          ← transpose_apply (S.Xi (S.blk y) (S.blk y)) a a', hs] at key
        obtain ⟨z, hz⟩ := S.Xi_int_entry (S.blk y) (S.blk y) a a'
        rw [hz] at key
        have e1 : (S.C l a : ℚ) * S.C l a = 1 := by exact_mod_cast ent_sq_of_ne S.entC ha.2
        have e2 : (S.C l a' : ℚ) * S.C l a' = 1 := by exact_mod_cast ent_sq_of_ne S.entC ha'.2
        have key' : ((5 : ℤ) : ℚ) = ((4 + 2 * (z * S.C l a * S.C l a') : ℤ) : ℚ) := by
          push_cast
          linear_combination key + 2 * e1 + 2 * e2
        have := Int.cast_injective key'
        omega
      have hM : (S.Xi (S.blk y) (S.blk y) - (2 : ℚ) • ind (S.blk y)) l (S.star l) ≠ 0 := by
        rw [Matrix.sub_apply, Matrix.smul_apply, ind_apply, if_neg (fun h => hstar h.1.symm),
          smul_zero, sub_zero]
        exact hll
      have := hrow l hlY _ _ hM hlm
      rw [this, S.cyc_star]
      exact S.self_mem_cyc l
    · have hM : (S.Xi (S.blk y) (S.blk y) - (2 : ℚ) • ind (S.blk y)) l l ≠ 0 := by
        rw [Matrix.sub_apply, Matrix.smul_apply, ind_apply, if_pos ⟨rfl, hlY⟩, S.Xi_diag hlY,
          smul_eq_mul, mul_one]
        intro h0
        apply hc
        have : (S.wt l (S.blk y) : ℚ) = 2 := by linarith
        exact_mod_cast this
      have := hrow l hlY _ _ hM hlm
      rw [this]; exact S.self_mem_cyc l
  -- `Υ` commutes with `M`
  obtain ⟨Υ, hEΥ, hLΥ, hsΥ, hsqΥ, hcomm⟩ := S.even_bc (γ := y) (Or.inl (by rw [h32]))
  have hΥM := hcomm _ hEM hcyc
  -- the plane `F''` of `b 2, b 3`
  have hli2 : LinearIndependent ℚ ![b 2, b 3] := orth_linInd _
    (fun i => by fin_cases i; exacts [hb 2, hb 3])
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> exact horth _ _ (by decide))
  have hF2le : Submodule.span ℚ (Set.range ![b 2, b 3]) ≤ S.Fsp (S.blk y) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i; exacts [hbW 2, hbW 3]
  have hF2rank : Module.finrank ℚ (Submodule.span ℚ (Set.range ![b 2, b 3])) = 2 := by
    rw [finrank_span_eq_card hli2, Fintype.card_fin]
  have hMF2 : ∀ u ∈ Submodule.span ℚ (Set.range ![b 2, b 3]), (S.Xi (S.blk y) (S.blk y) - (2 : ℚ) • ind (S.blk y)) *ᵥ u = u := by
    intro u hu
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hu
    rw [Fin.sum_univ_two, mulVec_add, mulVec_smul, mulVec_smul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hMb 2, hMb 3]
    simp
  have hF2mem : ∀ u ∈ S.Fsp (S.blk y), (S.Xi (S.blk y) (S.blk y) - (2 : ℚ) • ind (S.blk y)) *ᵥ u = u →
      u ∈ Submodule.span ℚ (Set.range ![b 2, b 3]) := by
    intro u hu hMu
    have hcoef : ∀ i : Fin 4, i.val < 2 → u ⬝ᵥ b i = 0 := by
      intro i hi
      have h := congrArg (fun w => w ⬝ᵥ b i) hMu
      rw [dotProduct_comm, dot_symm hMs, hMb i, if_pos hi, dotProduct_smul, smul_eq_mul] at h
      linarith
    rw [orth_expand h4 b hbW hb horth hu, Fin.sum_univ_four, hcoef 0 (by decide),
      hcoef 1 (by decide), zero_div, zero_div, zero_smul, zero_smul, zero_add, zero_add]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩))
  have hΥmap : ∀ u ∈ Submodule.span ℚ (Set.range ![b 2, b 3]),
      Υ *ᵥ u ∈ Submodule.span ℚ (Set.range ![b 2, b 3]) := by
    intro u hu
    apply hF2mem _ (S.mulVec_Fsp hEΥ hLΥ (hF2le hu))
    rw [mulVec_mulVec, ← hΥM, ← mulVec_mulVec, hMF2 u hu]
  -- the matrix `z_Y`
  have hzs : (S.Zm (S.blk y) (S.blk y))ᵀ = S.Zm (S.blk y) (S.blk y) := (S.Zm_symm _ _).symm
  have hzz : S.Zm (S.blk y) (S.blk y) * S.Zm (S.blk y) (S.blk y) = (2 : ℚ) • (S.Xi (S.blk y) (S.blk y)) :=
    S.ZZ_eq hY hY
  have hzΦ : S.Zm (S.blk y) (S.blk y) * (S.Xi (S.blk y) (S.blk y)) = (S.Xi (S.blk y) (S.blk y)) * S.Zm (S.blk y) (S.blk y) := by
    have h : S.Zm (S.blk y) (S.blk y) * (S.Zm (S.blk y) (S.blk y) * S.Zm (S.blk y) (S.blk y)) =
        (S.Zm (S.blk y) (S.blk y) * S.Zm (S.blk y) (S.blk y)) * S.Zm (S.blk y) (S.blk y) := by
      simp only [Matrix.mul_assoc]
    rw [hzz, Matrix.mul_smul, Matrix.smul_mul] at h
    exact smul_right_injective _ (two_ne_zero) h
  have hzM : S.Zm (S.blk y) (S.blk y) * (S.Xi (S.blk y) (S.blk y) - (2 : ℚ) • ind (S.blk y)) = (S.Xi (S.blk y) (S.blk y) - (2 : ℚ) • ind (S.blk y)) * S.Zm (S.blk y) (S.blk y) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hzΦ, Matrix.mul_smul, Matrix.smul_mul,
      mul_ind_of_lies (S.Zm_lies _ _), ind_mul_of_lies (S.Zm_lies _ _)]
  have hzmap : ∀ u ∈ Submodule.span ℚ (Set.range ![b 2, b 3]),
      S.Zm (S.blk y) (S.blk y) *ᵥ u ∈ Submodule.span ℚ (Set.range ![b 2, b 3]) := by
    intro u hu
    apply hF2mem _ (S.mulVec_Fsp (S.Zm_equiv hY hY) (S.Zm_lies _ _) (hF2le hu))
    rw [mulVec_mulVec, ← hzM, ← mulVec_mulVec, hMF2 u hu]
  have hz6 : ∀ u ∈ Submodule.span ℚ (Set.range ![b 2, b 3]),
      S.Zm (S.blk y) (S.blk y) *ᵥ (S.Zm (S.blk y) (S.blk y) *ᵥ u) = (6 : ℚ) • u := by
    intro u hu
    have hΦu : (S.Xi (S.blk y) (S.blk y)) *ᵥ u = (3 : ℚ) • u := by
      have h := hMF2 u hu
      rw [sub_mulVec, smul_mulVec, ind_mulVec_of_supp (hF2le hu).2] at h
      rw [show (S.Xi (S.blk y) (S.blk y)) *ᵥ u = ((S.Xi (S.blk y) (S.blk y)) *ᵥ u - (2 : ℚ) • u) + (2 : ℚ) • u by abel, h]
      module
    rw [mulVec_mulVec, hzz, smul_mulVec, hΦu, smul_smul]; norm_num
  have hns6 : ¬ IsSquare (6 : ℚ) := by
    rintro ⟨r, hr⟩
    exact rat_sq_ne (n := 6) (by decide) r (by rw [← hr]; norm_num)
  obtain ⟨bb, x, yy, hbb, hx, hdet⟩ := Lat.planes2a_plane _ hF2rank
    (S.Zm (S.blk y) (S.blk y)) hzs hzmap 6 (by norm_num) hz6 hns6
  obtain ⟨r, hr⟩ := S.even_a Υ hsΥ hsqΥ _ hF2le hΥmap bb hbb
  exact Lat.twoforms_six x yy r hx (by rw [← hdet, hr]; ring)

/-- the lemma on `ξ_YY` -/
theorem a6_mixed {y : ι} (h32 : (S.blk y).card = 32) (V : Submodule ℚ (ι → ℚ))
    (hV : V ≤ S.Fsp (S.blk y)) (hV2 : Module.finrank ℚ V = 2)
    (hfix : ∀ w ∈ V, S.Xi (S.blk y) (S.blk y) *ᵥ w = w) :
    S.Xi (S.blk y) (S.blk y) = ind (S.blk y) ∧ S.kap (S.blk y) (S.blk y) = 32 := by
  have hY := S.isUnion_blk y
  have h4 : Module.finrank ℚ (S.Fsp (S.blk y)) = 4 := S.finrank_card hY (by rw [h32])
  have hE := S.Xi_equiv hY hY
  have hL := S.Xi_lies (S.blk y) (S.blk y)
  have hs := S.Xi_symm (S.blk y) (S.blk y)
  obtain ⟨v1, v2, hv1V, hv2V, hv1, hv2, h12⟩ := exists_ob2 hV2
  have h21 : v2 ⬝ᵥ v1 = 0 := by rw [dotProduct_comm]; exact h12
  obtain ⟨w1, hw1, hw10, hw1b⟩ := ob_extend (W := S.Fsp (S.blk y)) ![v1, v2]
    (fun i => by fin_cases i; exacts [hV hv1V, hV hv2V])
    (fun i => by fin_cases i; exacts [hv1, hv2])
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> assumption)
    (by rw [h4]; norm_num)
  have hw1v1 : w1 ⬝ᵥ v1 = 0 := by simpa using hw1b 0
  have hw1v2 : w1 ⬝ᵥ v2 = 0 := by simpa using hw1b 1
  obtain ⟨w2, hw2, hw20, hw2b⟩ := ob_extend (W := S.Fsp (S.blk y)) ![v1, v2, w1]
    (fun i => by fin_cases i; exacts [hV hv1V, hV hv2V, hw1])
    (fun i => by fin_cases i; exacts [hv1, hv2, hw10])
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
        first | assumption | (rw [dotProduct_comm]; assumption))
    (by rw [h4]; norm_num)
  have hw2v1 : w2 ⬝ᵥ v1 = 0 := by simpa using hw2b 0
  have hw2v2 : w2 ⬝ᵥ v2 = 0 := by simpa using hw2b 1
  have hw2w1 : w2 ⬝ᵥ w1 = 0 := by simpa using hw2b 2
  set b : Fin 4 → ι → ℚ := ![v1, v2, w1, w2] with hbdef
  have hbW : ∀ i, b i ∈ S.Fsp (S.blk y) := fun i => by
    fin_cases i; exacts [hV hv1V, hV hv2V, hw1, hw2]
  have hb0 : ∀ i, b i ≠ 0 := fun i => by fin_cases i; exacts [hv1, hv2, hw10, hw20]
  have horth : ∀ i j, i ≠ j → b i ⬝ᵥ b j = 0 := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp [hbdef] at hij ⊢ <;>
      first | assumption | (rw [dotProduct_comm]; assumption)
  -- `ξ w_i` lies in the span of `w₁, w₂`
  have hperp : ∀ w ∈ S.Fsp (S.blk y), w ⬝ᵥ v1 = 0 → w ⬝ᵥ v2 = 0 →
      (S.Xi (S.blk y) (S.blk y) *ᵥ w) ⬝ᵥ v1 = 0 ∧ (S.Xi (S.blk y) (S.blk y) *ᵥ w) ⬝ᵥ v2 = 0 := by
    intro w _ h1 h2
    constructor
    · rw [dotProduct_comm, dot_symm hs, hfix v1 hv1V, h1]
    · rw [dotProduct_comm, dot_symm hs, hfix v2 hv2V, h2]
  have hspan : ∀ w ∈ S.Fsp (S.blk y), w ⬝ᵥ v1 = 0 → w ⬝ᵥ v2 = 0 →
      S.Xi (S.blk y) (S.blk y) *ᵥ w =
        ((S.Xi (S.blk y) (S.blk y) *ᵥ w) ⬝ᵥ w1 / (w1 ⬝ᵥ w1)) • w1 +
        ((S.Xi (S.blk y) (S.blk y) *ᵥ w) ⬝ᵥ w2 / (w2 ⬝ᵥ w2)) • w2 := by
    intro w hw h1 h2
    obtain ⟨p1, p2⟩ := hperp w hw h1 h2
    conv_lhs => rw [orth_expand h4 b hbW hb0 horth (S.mulVec_Fsp hE hL hw)]
    simp [Fin.sum_univ_four, hbdef, p1, p2]
  -- the numbers `a, b, g`
  have hm1 := dot_self_pos hw10
  have hm2 := dot_self_pos hw20
  have hw12 : w1 ⬝ᵥ w2 = 0 := by rw [dotProduct_comm]; exact hw2w1
  have hΦw1 : S.Xi (S.blk y) (S.blk y) *ᵥ w1 = ((w1 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w1) / (w1 ⬝ᵥ w1)) • w1 +
      ((w1 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w2) / (w2 ⬝ᵥ w2)) • w2 := by
    conv_lhs => rw [hspan w1 hw1 hw1v1 hw1v2]
    rw [dotProduct_comm (S.Xi (S.blk y) (S.blk y) *ᵥ w1) w1, dotProduct_comm (S.Xi (S.blk y) (S.blk y) *ᵥ w1) w2, dot_symm hs w2 w1]
  have hΦw2 : S.Xi (S.blk y) (S.blk y) *ᵥ w2 = ((w1 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w2) / (w1 ⬝ᵥ w1)) • w1 +
      ((w2 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w2) / (w2 ⬝ᵥ w2)) • w2 := by
    conv_lhs => rw [hspan w2 hw2 hw2v1 hw2v2]
    rw [dotProduct_comm (S.Xi (S.blk y) (S.blk y) *ᵥ w2) w1, dotProduct_comm (S.Xi (S.blk y) (S.blk y) *ᵥ w2) w2]
  have hmem : ∀ x z : ℚ, x • w1 + z • w2 ∈ S.Fsp (S.blk y) := fun x z =>
    (S.Fsp _).add_mem ((S.Fsp _).smul_mem x hw1) ((S.Fsp _).smul_mem z hw2)
  have hpsd := psd_form (p := w1 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w1) (g := w1 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w2)
    (r := w2 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w2) (fun x z => by
      rw [← (qform hs hw12 x z).1]; exact S.Xi_psd _ _ _)
  have hle3 := psd_form (p := 3 * (w1 ⬝ᵥ w1) - w1 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w1) (g := -(w1 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w2))
    (r := 3 * (w2 ⬝ᵥ w2) - w2 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w2) (fun x z => by
      have h := S.Xi_le3 hY (S.blk_mem_blocks y) _ (hmem x z)
      rw [(qform hs hw12 x z).1, (qform hs hw12 x z).2] at h
      nlinarith)
  -- the trace
  have htr := S.trace_obd hY h4 hE (S.Xi_lies' _ _) b hbW hb0 horth
  rw [Fin.sum_univ_four] at htr
  simp only [hbdef, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at htr
  rw [hfix v1 hv1V, hfix v2 hv2V, div_self (dot_self_ne_zero hv1),
    div_self (dot_self_ne_zero hv2), S.Xi_trace] at htr
  have hk32 : 32 ∣ S.kap (S.blk y) (S.blk y) := S.om_Y h32
  have ha3 : (w1 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w1) / (w1 ⬝ᵥ w1) ≤ 3 := by
    rw [div_le_iff₀ hm1]; linarith [hle3.1]
  have hb3 : (w2 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w2) / (w2 ⬝ᵥ w2) ≤ 3 := by
    rw [div_le_iff₀ hm2]; linarith [hle3.2.1]
  have ha0 : 0 ≤ (w1 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w1) / (w1 ⬝ᵥ w1) := div_nonneg hpsd.1 hm1.le
  have hb0' : 0 ≤ (w2 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w2) / (w2 ⬝ᵥ w2) := div_nonneg hpsd.2.1 hm2.le
  obtain ⟨kk, hkk⟩ := hk32
  have htr' : (32 * kk : ℚ) / 8 = 1 + 1 + (w1 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w1) / (w1 ⬝ᵥ w1) +
      (w2 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w2) / (w2 ⬝ᵥ w2) := by
    rw [← htr, hkk]; push_cast; ring
  have hkcases : kk = 1 ∨ kk = 2 := by
    have h1 : (kk : ℚ) ≤ 2 := by linarith
    have h2 : (0 : ℚ) < kk := by linarith
    have h1' : kk ≤ 2 := by exact_mod_cast h1
    have h2' : 0 < kk := by exact_mod_cast h2
    omega
  rcases hkcases with rfl | rfl
  swap
  · -- `κ = 64`: `μ₁ = μ₂ = 3`
    exfalso
    push_cast at htr'
    have hA : (w1 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w1) / (w1 ⬝ᵥ w1) = 3 := by linarith
    have hB : (w2 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w2) / (w2 ⬝ᵥ w2) = 3 := by linarith
    have hpa : w1 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w1 = 3 * (w1 ⬝ᵥ w1) := by
      rw [div_eq_iff hm1.ne'] at hA; linarith
    have hpr : w2 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w2 = 3 * (w2 ⬝ᵥ w2) := by
      rw [div_eq_iff hm2.ne'] at hB; linarith
    have hg : w1 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w2 = 0 := by
      have := hle3.2.2
      rw [hpa, hpr] at this
      nlinarith
    refine S.mixed64 h32 b hbW hb0 horth (fun i hi => ?_) (fun i hi => ?_) (by rw [hkk])
    · fin_cases i
      · exact hfix v1 hv1V
      · exact hfix v2 hv2V
      · simp at hi
      · simp at hi
    · fin_cases i
      · simp at hi
      · simp at hi
      · show S.Xi (S.blk y) (S.blk y) *ᵥ w1 = (3 : ℚ) • w1
        rw [hΦw1, hg, hA, zero_div, zero_smul, add_zero]
      · show S.Xi (S.blk y) (S.blk y) *ᵥ w2 = (3 : ℚ) • w2
        rw [hΦw2, hg, hB, zero_div, zero_smul, zero_add]
  · -- `κ = 32`
    refine ⟨?_, by rw [hkk]⟩
    push_cast at htr'
    have hsum2 : (w1 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w1) / (w1 ⬝ᵥ w1) + (w2 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w2) / (w2 ⬝ᵥ w2) = 2 := by
      linarith
    -- `p = AB - cc'`
    set A := (w1 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w1) / (w1 ⬝ᵥ w1) with hA
    set B := (w2 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w2) / (w2 ⬝ᵥ w2) with hB
    set g := w1 ⬝ᵥ S.Xi (S.blk y) (S.blk y) *ᵥ w2 with hg
    have hcc : 0 ≤ g ^ 2 / ((w1 ⬝ᵥ w1) * (w2 ⬝ᵥ w2)) := by positivity
    have hgle : g ^ 2 / ((w1 ⬝ᵥ w1) * (w2 ⬝ᵥ w2)) ≤ A * B := by
      rw [hA, hB, div_mul_div_comm]
      exact div_le_div_of_nonneg_right hpsd.2.2 (by positivity)
    set p := A * B - g ^ 2 / ((w1 ⬝ᵥ w1) * (w2 ⬝ᵥ w2)) with hp
    have hp0 : 0 ≤ p := by linarith
    have hp1 : p ≤ 1 := by nlinarith [sq_nonneg (A - B), hsum2, hcc]
    have hiY : ind (S.blk y) * S.Xi (S.blk y) (S.blk y) = S.Xi (S.blk y) (S.blk y) := ind_mul_of_lies hL
    have hXi : S.Xi (S.blk y) (S.blk y) * ind (S.blk y) = S.Xi (S.blk y) (S.blk y) := mul_ind_of_lies hL
    -- `Φ₁ = Φ (2 I_Y - Φ)`
    have hEΦ1 : S.IsEquiv (S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) :=
      S.equiv_mul hE (S.equiv_sub (S.equiv_smul _ (S.ind_equiv hY)) hE)
    have hLΦ1 : LiesIn (S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) (S.blk y) (S.blk y) := by
      intro l m h
      rw [Matrix.mul_sub, Matrix.mul_smul, hXi, Matrix.sub_apply, Matrix.smul_apply] at h
      by_contra hc
      apply h
      have h1 : S.Xi (S.blk y) (S.blk y) l m = 0 := by
        by_contra h0; exact hc (hL l m h0)
      have h2 : (S.Xi (S.blk y) (S.blk y) * S.Xi (S.blk y) (S.blk y)) l m = 0 := by
        by_contra h0
        rw [mul_apply] at h0
        obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
        exact hc ⟨(hL l k (left_ne_zero_of_mul hk)).1, (hL k m (right_ne_zero_of_mul hk)).2⟩
      rw [h1, h2]; simp
    have hv : ∀ v ∈ V, (S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) *ᵥ v = v := by
      intro v hvV
      rw [← mulVec_mulVec, sub_mulVec, smul_mulVec, ind_mulVec_of_supp (hV hvV).2, hfix v hvV]
      rw [mulVec_sub, mulVec_smul, hfix v hvV]; module
    have hw1p : (S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) *ᵥ w1 = p • w1 := by
      rw [← mulVec_mulVec, sub_mulVec, smul_mulVec, ind_mulVec_of_supp hw1.2, hΦw1]
      simp only [mulVec_sub, mulVec_smul, mulVec_add, hΦw1, hΦw2]
      have hB' : B = 2 - A := by linarith
      rw [hp, hB']
      have m1 := hm1.ne'
      have m2 := hm2.ne'
      ext k
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    have hw2p : (S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) *ᵥ w2 = p • w2 := by
      rw [← mulVec_mulVec, sub_mulVec, smul_mulVec, ind_mulVec_of_supp hw2.2, hΦw2]
      simp only [mulVec_sub, mulVec_smul, mulVec_add, hΦw1, hΦw2]
      have hA' : A = 2 - B := by linarith
      rw [hp, hA']
      have m1 := hm1.ne'
      have m2 := hm2.ne'
      ext k
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    -- `Φ₁² - (1 + p) Φ₁ + p I_Y = 0`
    have hR : (S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) * (S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) = (1 + p) • (S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) - p • ind (S.blk y) := by
      refine S.eq_of_basis hY h4 b hbW hb0 horth (S.equiv_mul hEΦ1 hEΦ1)
        (S.equiv_sub (S.equiv_smul _ hEΦ1) (S.equiv_smul _ (S.ind_equiv hY)))
        (by rw [Matrix.mul_assoc, mul_ind_of_lies hLΦ1])
        (by rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, mul_ind_of_lies hLΦ1,
          ind_mul_ind]) (fun i => ?_)
      rw [← mulVec_mulVec, sub_mulVec, smul_mulVec, smul_mulVec]
      fin_cases i
      · show (S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) *ᵥ ((S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) *ᵥ v1) = (1 + p) • ((S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) *ᵥ v1) - p • (ind (S.blk y) *ᵥ v1)
        rw [hv v1 hv1V, hv v1 hv1V, ind_mulVec_of_supp (hV hv1V).2]; module
      · show (S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) *ᵥ ((S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) *ᵥ v2) = (1 + p) • ((S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) *ᵥ v2) - p • (ind (S.blk y) *ᵥ v2)
        rw [hv v2 hv2V, hv v2 hv2V, ind_mulVec_of_supp (hV hv2V).2]; module
      · show (S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) *ᵥ ((S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) *ᵥ w1) = (1 + p) • ((S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) *ᵥ w1) - p • (ind (S.blk y) *ᵥ w1)
        rw [hw1p, mulVec_smul, hw1p, ind_mulVec_of_supp hw1.2]; module
      · show (S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) *ᵥ ((S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) *ᵥ w2) = (1 + p) • ((S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) *ᵥ w2) - p • (ind (S.blk y) *ᵥ w2)
        rw [hw2p, mulVec_smul, hw2p, ind_mulVec_of_supp hw2.2]; module
    -- integrality and symmetry of `Φ₁`
    obtain ⟨M0, hM0⟩ : ∃ M0 : Matrix ι ι ℤ, S.Xi (S.blk y) (S.blk y) = qz M0 := ⟨_, S.Xi_int _ _⟩
    have hF1eq : (S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) = qz ((2 : ℤ) • M0 - M0 * M0) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, hXi, qz_sub, qz_mul, qz_smul, ← hM0]; norm_num
    have hF1s : (S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y)))ᵀ = (S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, hXi, transpose_sub, transpose_smul, transpose_mul, hs]
    -- the diagonal entries
    have hdiag0 := diag_zero_of_rel (S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) hF1s (fun l m => by rw [hF1eq]; exact ⟨_, rfl⟩) p hp0 hp1
      (S.blk y) hR hLΦ1
    have hconst := S.diag_equiv_const hEΦ1 hLΦ1 hdiag0
    have hc1 : (S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) y y = 1 := by
      have h := hv v1 hv1V
      rw [hconst, smul_mulVec, ind_mulVec_of_supp (hV hv1V).2] at h
      have : ((S.Xi (S.blk y) (S.blk y) * ((2 : ℚ) • ind (S.blk y) - S.Xi (S.blk y) (S.blk y))) y y - 1) • v1 = 0 := by rw [sub_smul, h, one_smul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv1)
    have hp1' : p = 1 := by
      have h := hw1p
      rw [hconst, smul_mulVec, ind_mulVec_of_supp hw1.2, hc1, one_smul] at h
      have : (p - 1) • w1 = 0 := by rw [sub_smul, ← h, one_smul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hw10)
    -- so `A = B = 1` and `g = 0`
    have hB2 : B = 2 - A := by linarith
    have hABe : A * B = 1 - (A - 1) ^ 2 := by rw [hB2]; ring
    have hsq0 : (A - 1) ^ 2 + g ^ 2 / ((w1 ⬝ᵥ w1) * (w2 ⬝ᵥ w2)) = 0 := by
      rw [hp] at hp1'; linarith
    have hsqA := sq_nonneg (A - 1)
    have hgg : g ^ 2 / ((w1 ⬝ᵥ w1) * (w2 ⬝ᵥ w2)) = 0 := by linarith
    have hg0 : g = 0 := by
      rcases div_eq_zero_iff.mp hgg with h | h
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      · exact absurd h (by positivity)
    have hA1 : A = 1 := by
      have h0 : (A - 1) ^ 2 = 0 := by linarith
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
      linarith
    have hB1 : B = 1 := by linarith
    refine S.eq_of_basis hY h4 b hbW hb0 horth hE (S.ind_equiv hY) (S.Xi_lies' _ _) (ind_mul_ind _)
      (fun i => ?_)
    fin_cases i
    · show S.Xi (S.blk y) (S.blk y) *ᵥ v1 = ind (S.blk y) *ᵥ v1
      rw [hfix v1 hv1V, ind_mulVec_of_supp (hV hv1V).2]
    · show S.Xi (S.blk y) (S.blk y) *ᵥ v2 = ind (S.blk y) *ᵥ v2
      rw [hfix v2 hv2V, ind_mulVec_of_supp (hV hv2V).2]
    · show S.Xi (S.blk y) (S.blk y) *ᵥ w1 = ind (S.blk y) *ᵥ w1
      rw [hΦw1, hA1, hg0, zero_div, zero_smul, add_zero, one_smul,
        ind_mulVec_of_supp hw1.2]
    · show S.Xi (S.blk y) (S.blk y) *ᵥ w2 = ind (S.blk y) *ᵥ w2
      rw [hΦw2, hB1, hg0, zero_div, zero_smul, zero_add, one_smul,
        ind_mulVec_of_supp hw2.2]

end

end Set53
end ODs
