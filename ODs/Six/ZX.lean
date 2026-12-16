import ODs.Six.Basics7

/-!
# The lemma on the maps `ζ_PQ` and `ξ_PQ`
-/

open Matrix Finset

namespace ODs
namespace Set53

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

/-! ### Sums over blocks -/

lemma blk_eq_or_disjoint (a b : ι) : S.blk a = S.blk b ∨ Disjoint (S.blk a) (S.blk b) := by
  by_cases h : ∃ m, m ∈ S.blk a ∧ m ∈ S.blk b
  · obtain ⟨m, ha, hb⟩ := h
    left; rw [← S.blk_eq_of_mem ha, S.blk_eq_of_mem hb]
  · right
    rw [Finset.disjoint_left]
    intro m ha hb
    exact h ⟨m, ha, hb⟩

lemma sum_over_blocks {M : Type*} [AddCommMonoid M] (f : ι → M) :
    ∑ P ∈ S.blocks, ∑ k ∈ P, f k = ∑ k, f k := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := S.blk) (t := S.blocks)
    (fun k _ => S.blk_mem_blocks k)]
  apply Finset.sum_congr rfl
  intro P hP
  obtain ⟨j, rfl⟩ := S.mem_blocks.mp hP
  rw [S.filter_blk_eq j]

lemma isUnion_of_mem_blocks {P : Finset ι} (hP : P ∈ S.blocks) : S.IsUnion P := by
  obtain ⟨j, rfl⟩ := S.mem_blocks.mp hP; exact S.isUnion_blk j

/-! ### `ξ_PQ` and `ζ_PQ` as matrices -/

lemma Xi_apply (P Q : Finset ι) (j k : ι) :
    S.Xi P Q j k = ∑ m, restr (qz S.C) P Q j m * restr (qz S.C) P Q k m := by
  unfold Xi
  rw [qz_mul, qz_transpose, qz_restr, mul_apply]
  rfl

theorem Xi_lies (P Q : Finset ι) : LiesIn (S.Xi P Q) P P := by
  intro j k h
  rw [Xi_apply] at h
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := left_ne_zero_of_mul hm
  have h2 := right_ne_zero_of_mul hm
  rw [restr_apply] at h1 h2
  split_ifs at h1 h2 with c1 c2
  · exact ⟨c1.1, c2.1⟩
  all_goals simp_all

theorem Zm_lies (P Q : Finset ι) : LiesIn (S.Zm P Q) P Q := by
  intro j k h
  unfold Zm at h
  rw [qz_restr, restr_apply] at h
  split_ifs at h with c
  · exact c
  · exact absurd rfl h

theorem Xi_symm (P Q : Finset ι) : (S.Xi P Q)ᵀ = S.Xi P Q := by
  unfold Xi
  rw [← qz_transpose, transpose_mul, transpose_transpose]

theorem Xi_psd (P Q : Finset ι) (v : ι → ℚ) : 0 ≤ v ⬝ᵥ (S.Xi P Q *ᵥ v) := by
  unfold Xi
  rw [qz_mul, qz_transpose, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)

/-- part (a) of the lemma on the maps `ζ_PQ` and `ξ_PQ` -/
theorem Zm_symm (P Q : Finset ι) : S.Zm Q P = (S.Zm P Q)ᵀ := by
  ext j k
  unfold Zm
  rw [transpose_apply, qz_apply, qz_apply, restr_apply, restr_apply]
  have hZ := congrFun (congrFun S.Z_symm j) k
  rw [transpose_apply] at hZ
  by_cases h : j ∈ Q ∧ k ∈ P
  · rw [if_pos h, if_pos ⟨h.2, h.1⟩, hZ]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]

lemma Zm_int_entries (P Q : Finset ι) (j k : ι) : ∃ m : ℤ, S.Zm P Q j k = m :=
  ⟨restr S.Z P Q j k, rfl⟩

/-- part (a) of the lemma on the maps `ζ_PQ` and `ξ_PQ`: `ζ_PQ` maps `Λ_Q` into `Λ_P` -/
theorem Zm_lam {P Q : Finset ι} (hP : S.IsUnion P) (hQ : S.IsUnion Q) {v : ι → ℚ}
    (hv : v ∈ S.Lam Q) : S.Zm P Q *ᵥ v ∈ S.Lam P := by
  refine ⟨S.mulVec_Fsp (S.Zm_equiv hP hQ) (S.Zm_lies P Q) hv.1, fun j => ?_⟩
  simp only [mulVec, dotProduct]
  refine isDy_sum _ _ (fun k _ => ?_)
  obtain ⟨m, hm⟩ := S.Zm_int_entries P Q j k
  rw [hm]
  exact isDy_mul (isDy_int m) (hv.2 k)

lemma Zm_eq_H_mul {P Q : Finset ι} (hP : S.IsUnion P) :
    S.Zm P Q = qz S.H * restr (qz S.C) P Q := by
  unfold Zm
  rw [S.bd_mul_restr S.bd_H hP, qz_restr, ← qz_mul]
  rfl

lemma H_Zm {P Q : Finset ι} (hP : S.IsUnion P) :
    qz S.H * S.Zm P Q = (-2 : ℚ) • restr (qz S.C) P Q := by
  rw [S.Zm_eq_H_mul hP, ← mul_assoc, ← qz_mul, S.H_sq, qz_smul, qz_one, smul_mul_assoc,
    one_mul]
  norm_num

lemma kap_pos_iff (P Q : Finset ι) : 0 < S.kap P Q ↔ restr (qz S.C) P Q ≠ 0 := by
  unfold kap
  constructor
  · intro h h0
    obtain ⟨j, hj, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp h)
    have hpos' : 0 < (Q.filter (fun k => S.C j k ≠ 0)).card := Nat.pos_of_ne_zero hpos
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos'
    rw [Finset.mem_filter] at hk
    have := congrFun (congrFun h0 j) k
    rw [restr_apply, if_pos ⟨hj, hk.1⟩, Matrix.zero_apply, qz_apply, Int.cast_eq_zero] at this
    exact hk.2 this
  · intro h
    by_contra h0
    apply h
    ext j k
    rw [restr_apply, Matrix.zero_apply]
    split_ifs with c
    · have h1 : S.wt j Q = 0 := by
        have := Nat.eq_zero_of_not_pos h0
        exact (Finset.sum_eq_zero_iff.mp this) j c.1
      rw [qz_apply, (S.wt_eq_zero_iff j Q).mp h1 k c.2, Int.cast_zero]
    · rfl

/-- part (a) of the lemma on the maps `ζ_PQ` and `ξ_PQ`: `ζ_PQ ≠ 0` exactly when `C_PQ ≠ 0` -/
theorem Zm_ne_zero_iff (p q : ι) :
    S.Zm (S.blk p) (S.blk q) ≠ 0 ↔ 0 < S.kap (S.blk p) (S.blk q) := by
  rw [S.kap_pos_iff]
  constructor
  · intro h h0
    apply h
    rw [S.Zm_eq_H_mul (S.isUnion_blk p), h0, Matrix.mul_zero]
  · intro h h0
    apply h
    have := S.H_Zm (Q := S.blk q) (S.isUnion_blk p)
    rw [h0, Matrix.mul_zero] at this
    have h2 : (2 : ℚ) • restr (qz S.C) (S.blk p) (S.blk q) = 0 := by
      rw [← neg_eq_zero, ← neg_smul]; exact this.symm
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- part (b) of the lemma on the maps `ζ_PQ` and `ξ_PQ`: `ζ_PQ ζ_QP = 2 ξ_PQ` -/
theorem ZZ_eq {P Q : Finset ι} (hP : S.IsUnion P) (hQ : S.IsUnion Q) :
    S.Zm P Q * S.Zm Q P = (2 : ℚ) • S.Xi P Q := by
  have hX : S.Xi P Q = restr (qz S.C) P Q * (restr (qz S.C) P Q)ᵀ := by
    unfold Xi; rw [qz_mul, qz_transpose, qz_restr]
  have hH : (qz S.H)ᵀ = -qz S.H := by rw [← qz_transpose, S.H_skew, qz_neg]
  have hc := (ec_H (S.Xi_equiv hP hQ)).eq
  rw [S.Zm_symm P Q, S.Zm_eq_H_mul hP, transpose_mul, hH]
  calc qz S.H * restr (qz S.C) P Q * ((restr (qz S.C) P Q)ᵀ * -qz S.H)
      = -(qz S.H * S.Xi P Q * qz S.H) := by
        rw [hX]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
    _ = -(qz S.H * (qz S.H * S.Xi P Q)) := by rw [Matrix.mul_assoc, hc]
    _ = (2 : ℚ) • S.Xi P Q := by
        rw [← Matrix.mul_assoc, ← qz_mul, S.H_sq, qz_smul, qz_one, smul_mul_assoc, one_mul,
          ← neg_smul]
        norm_num

lemma wt_eq_sum_q (j : ι) (Q : Finset ι) :
    (S.wt j Q : ℚ) = ∑ k ∈ Q, qz S.C j k * qz S.C j k := by
  have := congrArg (Int.cast : ℤ → ℚ) (S.wt_eq_sum j Q)
  push_cast at this
  rw [this]
  rfl

/-- part (b) of the lemma on the maps `ζ_PQ` and `ξ_PQ`: the trace of `C_PQ C_PQᵀ` is `κ_PQ` -/
theorem Xi_trace (P Q : Finset ι) : (S.Xi P Q).trace = S.kap P Q := by
  unfold trace kap
  push_cast
  rw [← Finset.sum_subset (Finset.subset_univ P) (fun j _ hj => ?_)]
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [diag_apply, Xi_apply, S.wt_eq_sum_q]
    rw [← Finset.sum_subset (Finset.subset_univ Q) (fun k _ hk => ?_)]
    · refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [restr_apply, if_pos ⟨hj, hk⟩]
    · rw [restr_apply, if_neg (fun h => hk h.2), zero_mul]
  · rw [diag_apply, Xi_apply]
    exact Finset.sum_eq_zero (fun m _ => by rw [restr_apply, if_neg (fun h => hj h.1), zero_mul])

/-- the parts of a product: `Σ_R M_PR N_RQ = (MN)_PQ` -/
lemma block_sum (M N : Matrix ι ι ℚ) (P Q : Finset ι) :
    ∑ R ∈ S.blocks, restr M P R * restr N R Q = restr (M * N) P Q := by
  ext j k
  rw [Matrix.sum_apply, restr_apply]
  simp only [mul_apply, restr_apply]
  by_cases h : j ∈ P ∧ k ∈ Q
  · rw [if_pos h, ← S.sum_over_blocks (fun m => M j m * N m k)]
    refine Finset.sum_congr rfl (fun R _ => ?_)
    rw [← Finset.sum_subset (Finset.subset_univ R) (fun m _ hm => ?_)]
    · refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [if_pos ⟨h.1, hm⟩, if_pos ⟨hm, h.2⟩]
    · rw [if_neg (fun h' => hm h'.2), zero_mul]
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun R _ => Finset.sum_eq_zero (fun m _ => ?_))
    by_cases hj : j ∈ P
    · have hk : k ∉ Q := fun hk => h ⟨hj, hk⟩
      have h0 : (if m ∈ R ∧ k ∈ Q then N m k else 0) = 0 := if_neg (fun h' => hk h'.2)
      rw [h0, mul_zero]
    · have h0 : (if j ∈ P ∧ m ∈ R then M j m else 0) = 0 := if_neg (fun h' => hj h'.1)
      rw [h0, zero_mul]

lemma restr_transpose {R : Type*} [Zero R] (X : Matrix ι ι R) (P Q : Finset ι) :
    (restr X P Q)ᵀ = restr Xᵀ Q P := by
  ext j k; rw [transpose_apply, restr_apply, restr_apply, transpose_apply]
  by_cases h : k ∈ P ∧ j ∈ Q
  · rw [if_pos h, if_pos ⟨h.2, h.1⟩]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]

lemma restr_smul_one (c : ℚ) (P : Finset ι) :
    restr (c • (1 : Matrix ι ι ℚ)) P P = c • ind P := by
  ext j k
  rw [restr_apply, Matrix.smul_apply, Matrix.smul_apply, ind_apply, one_apply]
  by_cases hjk : j = k
  · subst hjk; by_cases hj : j ∈ P <;> simp [hj]
  · simp [hjk]

lemma restr_smul_one_disj (c : ℚ) {P Q : Finset ι} (h : Disjoint P Q) :
    restr (c • (1 : Matrix ι ι ℚ)) P Q = 0 := by
  ext j k
  rw [restr_apply, Matrix.zero_apply]
  split_ifs with hc
  · have : j ≠ k := fun he => Finset.disjoint_left.mp h hc.1 (he ▸ hc.2)
    rw [Matrix.smul_apply, one_apply_ne this, smul_zero]
  · rfl

lemma CCt : qz S.C * (qz S.C)ᵀ = (3 : ℚ) • (1 : Matrix ι ι ℚ) := by
  rw [← qz_transpose, ← qz_mul, S.skC, Matrix.mul_neg, S.sqC, qz_neg, qz_smul, qz_one]
  norm_num

lemma ZZ6 : qz S.Z * qz S.Z = (6 : ℚ) • (1 : Matrix ι ι ℚ) := by
  rw [← qz_mul, S.Z_sq, qz_smul, qz_one]
  norm_num

/-- part (c) of the lemma on the maps `ζ_PQ` and `ξ_PQ`: `Σ_Q C_PQ C_PQᵀ = 3 I_P` -/
theorem Xi_sum {P : Finset ι} (_hP : S.IsUnion P) :
    ∑ Q ∈ S.blocks, S.Xi P Q = (3 : ℚ) • ind P := by
  have : ∀ Q, S.Xi P Q = restr (qz S.C) P Q * restr (qz S.C)ᵀ Q P := by
    intro Q; unfold Xi; rw [qz_mul, qz_transpose, qz_restr, restr_transpose]
  simp only [this]
  rw [S.block_sum, S.CCt, restr_smul_one]

lemma Zm_eq_restr (P Q : Finset ι) : S.Zm P Q = restr (qz S.Z) P Q := by
  unfold Zm; rw [qz_restr]

/-- part (d) of the lemma on the maps `ζ_PQ` and `ξ_PQ` -/
theorem Zm_sum {p q : ι} (hpq : S.blk p ≠ S.blk q) :
    ∑ R ∈ S.blocks, S.Zm (S.blk p) R * S.Zm R (S.blk q) = 0 := by
  simp only [Zm_eq_restr]
  rw [S.block_sum, S.ZZ6, restr_smul_one_disj _ (S.blk_eq_or_disjoint p q |>.resolve_left hpq)]

/-- the part of `Z^2 = 6` in `P × P` -/
theorem Zm_sum_self (p : ι) :
    ∑ R ∈ S.blocks, S.Zm (S.blk p) R * S.Zm R (S.blk p) = (6 : ℚ) • ind (S.blk p) := by
  simp only [Zm_eq_restr]
  rw [S.block_sum, S.ZZ6, restr_smul_one]


end

end Set53
end ODs
