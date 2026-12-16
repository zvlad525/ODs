import ODs.Six.PlaneSym

/-!
# The pair lemma for blocks of dimension `16`; closed sets; the trace fact for blocks of dimension `16`
-/

open Matrix Finset

namespace ODs
namespace Set53

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

/-! ### Closed sets -/

/-- a row of `P` with `κ_PQ = 3|P|` has all its nonzero entries of `C` in `Q` -/
lemma full_row {P Q : Finset ι} (h : S.kap P Q = 3 * P.card) :
    ∀ j ∈ P, ∀ k ∉ Q, S.C j k = 0 := by
  have hall : ∀ j ∈ P, S.wt j Q = 3 := by
    by_contra hneg
    push_neg at hneg
    obtain ⟨j, hj, hw⟩ := hneg
    have hlt : S.wt j Q < 3 := lt_of_le_of_ne (S.wt_le_three j Q) hw
    have : S.kap P Q < 3 * P.card := by
      unfold kap
      calc ∑ x ∈ P, S.wt x Q < ∑ x ∈ P, 3 :=
            Finset.sum_lt_sum (fun x _ => S.wt_le_three x Q) ⟨j, hj, hlt⟩
        _ = 3 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  intro j hj k hk
  have h3 := hall j hj
  have hc := S.wt_compl j Q
  have h0 : S.wt j Qᶜ = 0 := by omega
  exact (S.wt_eq_zero_iff j Qᶜ).mp h0 k (Finset.mem_compl.mpr hk)

lemma kap_union_right (P : Finset ι) {Q Q' : Finset ι} (h : Disjoint Q Q') :
    S.kap P (Q ∪ Q') = S.kap P Q + S.kap P Q' := by
  unfold kap
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => S.wt_union j h)

/-- a union `P` of blocks such that every block `R` of `P` has `κ_RP = 3|R|` is closed -/
lemma closed_of_kap {P : Finset ι} (hP : S.IsUnion P)
    (h : ∀ j ∈ P, S.kap (S.blk j) P = 3 * (S.blk j).card) : S.Closed P :=
  ⟨hP, fun j hj k hk => S.full_row (h j hj) j (S.self_mem_blk j) k hk⟩

lemma blk_disj {a b : ι} (h : S.blk a ≠ S.blk b) : Disjoint (S.blk a) (S.blk b) :=
  (S.blk_eq_or_disjoint a b).resolve_left h

lemma mem_blk_eq {a j : ι} (hj : j ∈ S.blk a) : S.blk j = S.blk a := S.blk_eq_of_mem hj

/-! ### Two vectors in different planes -/

lemma dot_Zm {P Q : Finset ι} (hP : S.IsUnion P) (hQ : S.IsUnion Q) (v w : ι → ℚ) :
    (S.Zm Q P *ᵥ v) ⬝ᵥ (S.Zm Q P *ᵥ w) = 2 * (v ⬝ᵥ S.Xi P Q *ᵥ w) := by
  have hT : (S.Zm Q P)ᵀ = S.Zm P Q := by rw [S.Zm_symm P Q, transpose_transpose]
  calc (S.Zm Q P *ᵥ v) ⬝ᵥ (S.Zm Q P *ᵥ w) = (v ᵥ* (S.Zm Q P)ᵀ) ⬝ᵥ (S.Zm Q P *ᵥ w) := by
        rw [vecMul_transpose]
    _ = v ⬝ᵥ ((S.Zm Q P)ᵀ *ᵥ (S.Zm Q P *ᵥ w)) := (dotProduct_mulVec _ _ _).symm
    _ = v ⬝ᵥ ((S.Zm P Q * S.Zm Q P) *ᵥ w) := by rw [hT, mulVec_mulVec]
    _ = 2 * (v ⬝ᵥ S.Xi P Q *ᵥ w) := by
        rw [S.ZZ_eq hP hQ, smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma gram_two (w1 w2 : ι → ℚ) :
    (gram ![w1, w2]).det = (w1 ⬝ᵥ w1) * (w2 ⬝ᵥ w2) - (w1 ⬝ᵥ w2) ^ 2 := by
  rw [det_fin_two]
  simp only [gram, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  rw [dotProduct_comm w2 w1]; ring

lemma two_pow_cancel {a : ℚ} (j j' : ℤ) {c0 c' : ℚ} (hc0 : c0 ≠ 0)
    (h : a * (2 ^ j * c0 ^ 2) = 2 ^ j' * c' ^ 2) : a = 2 ^ (j' - j) * (c' / c0) ^ 2 := by
  rw [zpow_sub₀ (by norm_num), div_pow]
  have h2 : (2 : ℚ) ^ j ≠ 0 := zpow_ne_zero _ (by norm_num)
  field_simp
  linear_combination h

lemma twelve_ne_two_pow_sq (k : ℤ) (r : ℚ) : (12 : ℚ) ≠ 2 ^ k * r ^ 2 := by
  intro h
  apply three_ne_two_pow_sq (k - 2) r
  rw [zpow_sub₀ (by norm_num), show (2 : ℚ) ^ (2 : ℤ) = 4 by norm_num, div_mul_eq_mul_div, ← h]
  norm_num

lemma odd_two_mul_add (a b : ℤ) : Odd (2 * a + b) ↔ Odd b := by
  rw [Int.odd_add']
  simp [even_two_mul]

/-- the parity of `F_P` from an orthogonal basis -/
lemma odd_iff_ob {U : Finset ι} (hU : S.IsUnion U) (h16 : U.card = 16) {u1 u2 : ι → ℚ}
    (hob : S.IsOB U u1 u2) :
    S.IsOdd U ↔ Odd (padicValRat 2 ((u1 ⬝ᵥ u1) * (u2 ⬝ᵥ u2))) := by
  unfold IsOdd
  rw [qodd_iff (hob.qbasis hU h16), hob.gram_det]

/-- `C_PQ C_PQᵀ = I_P` if every row of `C_PQ` and every column of `C_PQ` has weight `1` -/
lemma Xi_eq_ind {P Q : Finset ι} (hrow : ∀ j ∈ P, S.wt j Q = 1)
    (hcol : ∀ m ∈ Q, S.wt m P = 1) : S.Xi P Q = ind P := by
  have skew : ∀ a b, S.C a b = -S.C b a := fun a b => by
    have := congrFun (congrFun S.skC b) a
    rw [transpose_apply, Matrix.neg_apply] at this
    exact this
  ext j k
  rw [S.Xi_apply, ind_apply]
  by_cases hj : j ∈ P
  · obtain ⟨m0, hm0⟩ := Finset.card_eq_one.mp (hrow j hj)
    have hm0' : m0 ∈ Q.filter (fun m => S.C j m ≠ 0) := by rw [hm0]; exact Finset.mem_singleton_self _
    rw [Finset.mem_filter] at hm0'
    have hz : ∀ m ∈ Q, m ≠ m0 → S.C j m = 0 := by
      intro m hm hne
      by_contra h
      have : m ∈ Q.filter (fun m => S.C j m ≠ 0) := Finset.mem_filter.mpr ⟨hm, h⟩
      rw [hm0, Finset.mem_singleton] at this
      exact hne this
    rw [Finset.sum_eq_single m0 (fun m _ hne => by
      rw [restr_apply]
      split_ifs with h
      · rw [qz_apply, hz m h.2 hne]; simp
      · rw [zero_mul]) (fun h => absurd (Finset.mem_univ m0) h)]
    rw [restr_apply, if_pos ⟨hj, hm0'.1⟩, qz_apply]
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos ⟨rfl, hj⟩, restr_apply, if_pos ⟨hj, hm0'.1⟩, qz_apply]
      exact_mod_cast ent_sq_of_ne S.entC hm0'.2
    · rw [if_neg (fun h => hjk h.1), restr_apply]
      split_ifs with hk
      · obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp (hcol m0 hm0'.1)
        have hjx : j = x0 := by
          have : j ∈ P.filter (fun x => S.C m0 x ≠ 0) := Finset.mem_filter.mpr ⟨hj, by
            rw [skew]; exact neg_ne_zero.mpr hm0'.2⟩
          rw [hx0, Finset.mem_singleton] at this; exact this
        have hkm : S.C k m0 = 0 := by
          by_contra h
          have : k ∈ P.filter (fun x => S.C m0 x ≠ 0) := Finset.mem_filter.mpr ⟨hk.1, by
            rw [skew]; exact neg_ne_zero.mpr h⟩
          rw [hx0, Finset.mem_singleton] at this
          exact hjk (hjx.trans this.symm)
        rw [qz_apply, hkm]; simp
      · rw [mul_zero]
  · rw [if_neg (fun h => hj h.2)]
    exact Finset.sum_eq_zero (fun m _ => by rw [restr_apply, if_neg (fun h => hj h.1), zero_mul])

/-- the trace fact for blocks of dimension `16` -/
theorem first_fact {u q : ι} (h16 : (S.blk u).card = 16)
    (hk : S.kap (S.blk u) (S.blk q) = 32) :
    S.Xi (S.blk u) (S.blk q) = (2 : ℚ) • ind (S.blk u) ∨
      S.Xi (S.blk u) (S.blk q) * S.Xi (S.blk u) (S.blk q) - (4 : ℚ) • S.Xi (S.blk u) (S.blk q) +
        (3 : ℚ) • ind (S.blk u) = 0 := by
  rcases S.first_fact' h16 hk with h | h
  · exact Or.inl h
  · right
    have hch := S.ch2 (S.isUnion_blk u) h16 (S.Xi_equiv (S.isUnion_blk u) (S.isUnion_blk q))
      (S.Xi_lies _ _)
    rwa [S.tq_Xi, hk, h, show ((32 : ℕ) : ℚ) / 8 = 4 by norm_num] at hch

/-- the pair lemma for blocks of dimension `16` -/
theorem a6_pair {u u' : ι} (h16 : (S.blk u).card = 16) (h16' : (S.blk u').card = 16)
    (hl : S.Linked (S.blk u) (S.blk u')) :
    ∃ c : ℕ, (c = 1 ∨ c = 2) ∧ S.kap (S.blk u) (S.blk u') = 16 * c ∧
      S.Xi (S.blk u) (S.blk u') = (c : ℚ) • ind (S.blk u) ∧
      S.Xi (S.blk u') (S.blk u) = (c : ℚ) • ind (S.blk u') ∧
      (S.IsOdd (S.blk u) ↔ S.IsOdd (S.blk u')) := by
  set U := S.blk u with hUdef
  set U' := S.blk u' with hU'def
  have hU := S.isUnion_blk u
  have hU' := S.isUnion_blk u'
  have hne : U ≠ U' := hl.1
  have hdvd : 16 ∣ S.kap U U' := by have := S.card_dvd_kap u u'; rwa [h16'] at this
  have hle : S.kap U U' ≤ 48 := by have := S.kap_le U U'; rw [h16] at this; omega
  have hsym : S.kap U' U = S.kap U U' := S.kap_symm U' U
  obtain ⟨c, hc⟩ := hdvd
  have hpos := hl.2
  have hc123 : c = 1 ∨ c = 2 ∨ c = 3 := by omega
  -- the case `c = 3` gives a closed set with `32` coordinates
  have hc3 : c ≠ 3 := by
    rintro rfl
    have hd : Disjoint U U' := S.blk_disj hne
    have hcl : S.Closed (U ∪ U') := by
      refine S.closed_of_kap (S.isUnion_union hU hU') (fun j hj => ?_)
      rcases Finset.mem_union.mp hj with hj | hj
      · rw [S.mem_blk_eq hj, ← hUdef]
        have h1 := S.kap_le U (U ∪ U')
        have h2 : S.kap U (U ∪ U') = S.kap U U + S.kap U U' := S.kap_union_right _ hd
        rw [h16] at h1 ⊢
        omega
      · rw [S.mem_blk_eq hj, ← hU'def]
        have h1 := S.kap_le U' (U ∪ U')
        have h2 : S.kap U' (U ∪ U') = S.kap U' U + S.kap U' U' := S.kap_union_right _ hd
        rw [h16'] at h1 ⊢
        omega
    exact S.closed_32 hcl ⟨u, Finset.mem_union_left _ (S.self_mem_blk u)⟩
      (by rw [Finset.card_union_of_disjoint hd, h16, h16'])
  have hcc : c = 1 ∨ c = 2 := by omega
  have hc0 : (c : ℚ) ≠ 0 := by rcases hcc with rfl | rfl <;> norm_num
  have hksym : S.kap U' U = 16 * c := by rw [hsym, hc]
  obtain ⟨u1, u2, hob⟩ := S.exists_ob hU h16
  have n1 := dot_self_pos hob.2.2.1
  have n2 := dot_self_pos hob.2.2.2.1
  have hwmem : ∀ v ∈ S.Fsp U, S.Zm U' U *ᵥ v ∈ S.Fsp U' := fun v hv =>
    S.mulVec_Fsp (S.Zm_equiv hU' hU) (S.Zm_lies U' U) hv
  -- `ξ_UU' = c`
  have hXi : S.Xi U U' = (c : ℚ) • ind U := by
    rcases hcc with rfl | rfl
    · rw [S.Xi_eq_ind (S.a6_col (p := u') (q := u) h16 (by rw [hksym]))
        (S.a6_col (p := u) (q := u') h16' (by rw [hc])), Nat.cast_one, one_smul]
    · rcases S.first_fact' h16 (by rw [hc]) with h | h
      · rw [h]; norm_num; try rfl
      · exfalso
        obtain ⟨-, -, -, hd⟩ := S.sym_coords hU h16 (S.Xi_equiv hU hU') (S.Xi_lies U U')
          (S.Xi_symm U U') hob
        rw [h] at hd
        have hpr : (u1 ⬝ᵥ S.Xi U U' *ᵥ u1) * (u2 ⬝ᵥ S.Xi U U' *ᵥ u2) -
            (u1 ⬝ᵥ S.Xi U U' *ᵥ u2) ^ 2 = 3 * ((u1 ⬝ᵥ u1) * (u2 ⬝ᵥ u2)) := by
          field_simp at hd; linarith
        have hG : (gram ![S.Zm U' U *ᵥ u1, S.Zm U' U *ᵥ u2]).det =
            12 * ((u1 ⬝ᵥ u1) * (u2 ⬝ᵥ u2)) := by
          rw [gram_two, S.dot_Zm hU hU', S.dot_Zm hU hU', S.dot_Zm hU hU']
          linear_combination 4 * hpr
        have hdet0 : (gram ![S.Zm U' U *ᵥ u1, S.Zm U' U *ᵥ u2]).det ≠ 0 := by
          rw [hG]; positivity
        have hqb := qbasis_of_two (S.finrank16 hU' h16') (fun i => by
          fin_cases i
          · exact hwmem _ hob.1
          · exact hwmem _ hob.2.1) (linInd_of_gram hdet0)
        obtain ⟨j', c', -, hj'⟩ := S.gram_form hU' hqb
        obtain ⟨j, c0, hc0', hj⟩ := S.gram_form hU (hob.qbasis hU h16)
        rw [hob.gram_det] at hj
        rw [hG, hj] at hj'
        exact twelve_ne_two_pow_sq _ _ (two_pow_cancel j j' hc0' hj')
  -- `ξ_U'U = c`
  have hXi' : S.Xi U' U = (c : ℚ) • ind U' := by
    have hE' : S.IsEquiv (S.Xi U' U) := S.Xi_equiv hU' hU
    have hL' := S.Xi_lies U' U
    have hW : S.Xi U' U * S.Xi U' U = (c : ℚ) • S.Xi U' U := by
      have h1 : S.Zm U' U * S.Zm U U' = (2 : ℚ) • S.Xi U' U := S.ZZ_eq hU' hU
      have h2 : S.Zm U U' * S.Zm U' U = (2 : ℚ) • S.Xi U U' := S.ZZ_eq hU hU'
      have hZi : ind U * S.Zm U U' = S.Zm U U' := ind_mul_of_lies (S.Zm_lies U U')
      have h4 : ((2 : ℚ) • S.Xi U' U) * ((2 : ℚ) • S.Xi U' U) =
          (2 * c : ℚ) • ((2 : ℚ) • S.Xi U' U) := by
        rw [← h1]
        calc S.Zm U' U * S.Zm U U' * (S.Zm U' U * S.Zm U U')
            = S.Zm U' U * (S.Zm U U' * S.Zm U' U) * S.Zm U U' := by
              simp only [Matrix.mul_assoc]
          _ = S.Zm U' U * ((2 : ℚ) • ((c : ℚ) • ind U)) * S.Zm U U' := by rw [h2, hXi]
          _ = (2 * c : ℚ) • (S.Zm U' U * S.Zm U U') := by
              rw [smul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hZi]
      ext l m
      have := congrFun (congrFun h4 l) m
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul] at this ⊢
      linear_combination (1 / 4 : ℚ) * this
    have hch := S.ch2 hU' h16' hE' hL'
    rw [hW, show tq (S.Xi U' U) = 2 * c by rw [S.tq_Xi, hksym]; push_cast; ring] at hch
    have hX'eq : S.Xi U' U = (dq (S.Xi U' U) / c) • ind U' := by
      ext l m
      have := congrFun (congrFun hch l) m
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply] at this ⊢
      rw [div_mul_eq_mul_div, eq_div_iff hc0]
      linear_combination (-1 : ℚ) * this
    have htr := S.Xi_trace U' U
    rw [hX'eq, trace_smul, trace_ind, h16', hksym, smul_eq_mul] at htr
    have hq : dq (S.Xi U' U) / c = c := by
      push_cast at htr; linarith
    rw [hX'eq, hq]
  refine ⟨c, hcc, hc, hXi, hXi', ?_⟩
  -- parity
  have hw : ∀ v w : ι → ℚ, v ∈ S.Fsp U → w ∈ S.Fsp U →
      (S.Zm U' U *ᵥ v) ⬝ᵥ (S.Zm U' U *ᵥ w) = 2 * c * (v ⬝ᵥ w) := by
    intro v w _ hw
    rw [S.dot_Zm hU hU', hXi, smul_mulVec, ind_mulVec_of_supp hw.2, dotProduct_smul,
      smul_eq_mul]
    ring
  have hc2 : (0 : ℚ) < 2 * c := by rcases hcc with rfl | rfl <;> norm_num
  have hob' : S.IsOB U' (S.Zm U' U *ᵥ u1) (S.Zm U' U *ᵥ u2) := by
    refine ⟨hwmem _ hob.1, hwmem _ hob.2.1, fun h0 => ?_, fun h0 => ?_, ?_⟩
    · have := hw u1 u1 hob.1 hob.1
      rw [h0, zero_dotProduct] at this
      nlinarith
    · have := hw u2 u2 hob.2.1 hob.2.1
      rw [h0, zero_dotProduct] at this
      nlinarith
    · rw [hw u1 u2 hob.1 hob.2.1, hob.2.2.2.2, mul_zero]
  rw [S.odd_iff_ob hU h16 hob, S.odd_iff_ob hU' h16' hob', hw u1 u1 hob.1 hob.1,
    hw u2 u2 hob.2.1 hob.2.1]
  have e : 2 * c * (u1 ⬝ᵥ u1) * (2 * c * (u2 ⬝ᵥ u2)) =
      (2 * c : ℚ) ^ 2 * ((u1 ⬝ᵥ u1) * (u2 ⬝ᵥ u2)) := by ring
  rw [e, padicValRat.mul (pow_ne_zero 2 hc2.ne') (mul_pos n1 n2).ne', padicValRat.pow,
    show ((2 : ℕ) : ℤ) = 2 by norm_num, odd_two_mul_add]

end

end Set53
end ODs
