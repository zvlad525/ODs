import ODs.Six.Plane

/-!
# Symmetric maps of the planes `F_U`; Gram determinants

For a symmetric equivariant `X` in `U × U` (`|U| = 16`) and an orthogonal basis `u₁, u₂` of
`F_U` put `p = ⟨u₁, X u₁⟩`, `r = ⟨u₂, X u₂⟩`, `g = ⟨u₁, X u₂⟩`; then
`t = p/n₁ + r/n₂` and `δ = (p r - g²)/(n₁ n₂)` (`n_i = ⟨u_i, u_i⟩`).  The numbers
`t` and `δ` are the trace and the determinant of `X` on `F_U`, and they are used instead of the
eigenvalues.
-/

open Matrix Finset

namespace ODs

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `3` is not a power of `2` times a rational square -/
lemma three_ne_two_pow_sq (k : ℤ) (r : ℚ) : (3 : ℚ) ≠ 2 ^ k * r ^ 2 := by
  intro h
  have hr : r ≠ 0 := by rintro rfl; simp at h
  have hv := congrArg (padicValRat 2) h
  rw [padicValRat.mul (zpow_ne_zero _ (by norm_num)) (pow_ne_zero 2 hr), padicValRat_two_zpow,
    padicValRat.pow] at hv
  have h3 : padicValRat 2 (3 : ℚ) = 0 := by
    rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    simp [padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
  rw [h3] at hv
  set v := padicValRat 2 r
  have hk : k = -v + -v := by push_cast at hv; linarith
  have e : (2 : ℚ) ^ k = 2 ^ (-v) * 2 ^ (-v) := by rw [hk, zpow_add₀ (by norm_num)]
  have : (2 ^ (-v) * r) * (2 ^ (-v) * r) = ((3 : ℕ) : ℚ) := by
    push_cast; rw [h, e]; ring
  exact Set53.rat_sq_ne (n := 3) (by decide) _ this

/-- a family with nonzero Gram determinant is linearly independent -/
lemma linInd_of_gram {d : ℕ} {w : Fin d → ι → ℚ} (h : (gram w).det ≠ 0) :
    LinearIndependent ℚ w := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : gram w *ᵥ c = 0 := by
    funext i
    have : (gram w *ᵥ c) i = w i ⬝ᵥ ∑ j, c j • w j := by
      show ∑ j, gram w i j * c j = _
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [dotProduct_smul, smul_eq_mul, gram, Matrix.of_apply, mul_comm]
    rw [this, hc, dotProduct_zero, Pi.zero_apply]
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero h h0)

/-- two linearly independent vectors of a plane are a basis of it -/
lemma qbasis_of_two {W : Submodule ℚ (ι → ℚ)} (hW : Module.finrank ℚ W = 2)
    {w : Fin 2 → ι → ℚ} (hw : ∀ i, w i ∈ W) (hli : LinearIndependent ℚ w) : IsQBasis W w := by
  refine ⟨hli, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hw i
  · rw [finrank_span_eq_card hli, Fintype.card_fin, hW]

/-- the Gram determinants of two bases of a subspace differ by a nonzero square -/
lemma gram_det_change {d : ℕ} {V : Submodule ℚ (ι → ℚ)} {b b' : Fin d → ι → ℚ}
    (hb : IsQBasis V b) (hb' : IsQBasis V b') :
    ∃ c : ℚ, c ≠ 0 ∧ (gram b').det = c ^ 2 * (gram b).det := by
  have hT : ∀ j, ∃ c : Fin d → ℚ, ∑ i, c i • b i = b' j := by
    intro j
    have : b' j ∈ V := by rw [← hb'.2]; exact Submodule.subset_span ⟨j, rfl⟩
    rw [← hb.2] at this
    exact (Submodule.mem_span_range_iff_exists_fun ℚ).mp this
  choose c hc using hT
  set T : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => c j i
  have hg := gram_change b b' T (fun j => (hc j).symm)
  have hdet : (gram b').det = T.det ^ 2 * (gram b).det := by
    rw [hg, det_mul, det_mul, det_transpose]; ring
  have h2 := gram_det_ne_zero hb'.1
  refine ⟨T.det, fun h0 => ?_, hdet⟩
  rw [hdet, h0] at h2; simp at h2

end General

namespace Set53

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

/-- the Gram determinant of every basis of `F_P` is `2^j` times a nonzero square
(the lattice basis lemma) -/
theorem gram_form {P : Finset ι} (hP : S.IsUnion P) {d : ℕ} {w : Fin d → ι → ℚ}
    (hw : IsQBasis (S.Fsp P) w) : ∃ (j : ℤ) (c : ℚ), c ≠ 0 ∧ (gram w).det = 2 ^ j * c ^ 2 := by
  obtain ⟨d', b, hb, j, hj⟩ := S.lat_basis hP
  have hq := S.dbasis_qbasis hb
  have hcard : d' = d := by
    have h1 := qbasis_card' hq
    have h2 := qbasis_card' hw
    simp only [Fintype.card_fin] at h1 h2
    omega
  subst hcard
  obtain ⟨c, hc, he⟩ := gram_det_change hq hw
  exact ⟨j, c, hc, by rw [he, hj]; ring⟩

/-- `F_P` has positive semidefinite `X` -/
def Psd (X : Matrix ι ι ℚ) (P : Finset ι) : Prop := ∀ v ∈ S.Fsp P, 0 ≤ v ⬝ᵥ X *ᵥ v

/-- `X ≤ c` on `F_P` -/
def LeC (X : Matrix ι ι ℚ) (P : Finset ι) (c : ℚ) : Prop :=
  ∀ v ∈ S.Fsp P, v ⬝ᵥ X *ᵥ v ≤ c * (v ⬝ᵥ v)

theorem sym_coords {U : Finset ι} (hU : S.IsUnion U) (h16 : U.card = 16) {X : Matrix ι ι ℚ}
    (hE : S.IsEquiv X) (hL : LiesIn X U U) (hs : Xᵀ = X) {u1 u2 : ι → ℚ}
    (hob : S.IsOB U u1 u2) :
    X *ᵥ u1 = ((u1 ⬝ᵥ X *ᵥ u1) / (u1 ⬝ᵥ u1)) • u1 + ((u1 ⬝ᵥ X *ᵥ u2) / (u2 ⬝ᵥ u2)) • u2 ∧
    X *ᵥ u2 = ((u1 ⬝ᵥ X *ᵥ u2) / (u1 ⬝ᵥ u1)) • u1 + ((u2 ⬝ᵥ X *ᵥ u2) / (u2 ⬝ᵥ u2)) • u2 ∧
    tq X = (u1 ⬝ᵥ X *ᵥ u1) / (u1 ⬝ᵥ u1) + (u2 ⬝ᵥ X *ᵥ u2) / (u2 ⬝ᵥ u2) ∧
    dq X = ((u1 ⬝ᵥ X *ᵥ u1) * (u2 ⬝ᵥ X *ᵥ u2) - (u1 ⬝ᵥ X *ᵥ u2) ^ 2) /
      ((u1 ⬝ᵥ u1) * (u2 ⬝ᵥ u2)) := by
  obtain ⟨h1, h2, ht, hsq⟩ := S.coords hU h16 hE hL hob
  have n1 := dot_self_ne_zero hob.2.2.1
  have n2 := dot_self_ne_zero hob.2.2.2.1
  have e1 : (X *ᵥ u1) ⬝ᵥ u1 = u1 ⬝ᵥ X *ᵥ u1 := dotProduct_comm _ _
  have e2 : (X *ᵥ u1) ⬝ᵥ u2 = u1 ⬝ᵥ X *ᵥ u2 := by rw [dotProduct_comm, dot_symm hs]
  have e3 : (X *ᵥ u2) ⬝ᵥ u1 = u1 ⬝ᵥ X *ᵥ u2 := dotProduct_comm _ _
  have e4 : (X *ᵥ u2) ⬝ᵥ u2 = u2 ⬝ᵥ X *ᵥ u2 := dotProduct_comm _ _
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  rw [e1, e4] at ht
  rw [e1, e2, e3, e4] at hsq
  refine ⟨h1, h2, ht, ?_⟩
  unfold dq
  rw [ht, hsq]
  field_simp
  ring

/-- the quadratic form of a symmetric `X` in an orthogonal basis -/
lemma qform {X : Matrix ι ι ℚ} (hs : Xᵀ = X) {u1 u2 : ι → ℚ} (h12 : u1 ⬝ᵥ u2 = 0) (x y : ℚ) :
    (x • u1 + y • u2) ⬝ᵥ X *ᵥ (x • u1 + y • u2) =
      (u1 ⬝ᵥ X *ᵥ u1) * x ^ 2 + 2 * (u1 ⬝ᵥ X *ᵥ u2) * x * y + (u2 ⬝ᵥ X *ᵥ u2) * y ^ 2 ∧
    (x • u1 + y • u2) ⬝ᵥ (x • u1 + y • u2) = (u1 ⬝ᵥ u1) * x ^ 2 + (u2 ⬝ᵥ u2) * y ^ 2 := by
  have h21 : u2 ⬝ᵥ X *ᵥ u1 = u1 ⬝ᵥ X *ᵥ u2 := dot_symm hs u2 u1
  have o21 : u2 ⬝ᵥ u1 = 0 := by rw [dotProduct_comm]; exact h12
  constructor
  · simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, h21]
    ring
  · simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      h12, o21]
    ring

theorem psd_inv {U : Finset ι} (hU : S.IsUnion U) (h16 : U.card = 16) {X : Matrix ι ι ℚ}
    (hE : S.IsEquiv X) (hL : LiesIn X U U) (hs : Xᵀ = X) (hp : S.Psd X U) :
    0 ≤ tq X ∧ 0 ≤ dq X := by
  obtain ⟨u1, u2, hob⟩ := S.exists_ob hU h16
  obtain ⟨-, -, ht, hd⟩ := S.sym_coords hU h16 hE hL hs hob
  have n1 := dot_self_pos hob.2.2.1
  have n2 := dot_self_pos hob.2.2.2.1
  have hf := psd_form (p := u1 ⬝ᵥ X *ᵥ u1) (g := u1 ⬝ᵥ X *ᵥ u2) (r := u2 ⬝ᵥ X *ᵥ u2)
    (fun x y => by
      rw [← (qform hs hob.2.2.2.2 x y).1]
      exact hp _ ((S.Fsp U).add_mem ((S.Fsp U).smul_mem x hob.1) ((S.Fsp U).smul_mem y hob.2.1)))
  rw [ht, hd]
  refine ⟨add_nonneg (div_nonneg hf.1 n1.le) (div_nonneg hf.2.1 n2.le),
    div_nonneg (by nlinarith [hf.2.2]) (by positivity)⟩

theorem psd_two {U : Finset ι} (hU : S.IsUnion U) (h16 : U.card = 16) {X : Matrix ι ι ℚ}
    (hE : S.IsEquiv X) (hL : LiesIn X U U) (hs : Xᵀ = X) (hp : S.Psd X U) {c : ℚ}
    (hc : S.LeC X U c) : c * tq X - c ^ 2 ≤ dq X := by
  obtain ⟨u1, u2, hob⟩ := S.exists_ob hU h16
  obtain ⟨-, -, ht, hd⟩ := S.sym_coords hU h16 hE hL hs hob
  have n1 := dot_self_pos hob.2.2.1
  have n2 := dot_self_pos hob.2.2.2.1
  set p := u1 ⬝ᵥ X *ᵥ u1
  set g := u1 ⬝ᵥ X *ᵥ u2
  set r := u2 ⬝ᵥ X *ᵥ u2
  set m1 := u1 ⬝ᵥ u1
  set m2 := u2 ⬝ᵥ u2
  have hmem : ∀ x y : ℚ, x • u1 + y • u2 ∈ S.Fsp U := fun x y =>
    (S.Fsp U).add_mem ((S.Fsp U).smul_mem x hob.1) ((S.Fsp U).smul_mem y hob.2.1)
  have hf := psd_form (p := c * m1 - p) (g := -g) (r := c * m2 - r) (fun x y => by
    have h1 := hc _ (hmem x y)
    rw [(qform hs hob.2.2.2.2 x y).1, (qform hs hob.2.2.2.2 x y).2] at h1
    nlinarith)
  rw [ht, hd]
  rw [div_add_div _ _ n1.ne' n2.ne', le_div_iff₀ (by positivity)]
  have : c * ((p * m2 + m1 * r) / (m1 * m2)) * (m1 * m2) = c * (p * m2 + m1 * r) := by
    field_simp
  nlinarith [hf.2.2]

theorem dq_le {U : Finset ι} (hU : S.IsUnion U) (h16 : U.card = 16) {X : Matrix ι ι ℚ}
    (hE : S.IsEquiv X) (hL : LiesIn X U U) (hs : Xᵀ = X) : dq X ≤ tq X ^ 2 / 4 := by
  obtain ⟨u1, u2, hob⟩ := S.exists_ob hU h16
  obtain ⟨-, -, ht, hd⟩ := S.sym_coords hU h16 hE hL hs hob
  have n1 := dot_self_pos hob.2.2.1
  have n2 := dot_self_pos hob.2.2.2.1
  rw [ht, hd]
  have : tq X ^ 2 / 4 - dq X = ((u1 ⬝ᵥ X *ᵥ u1) / (u1 ⬝ᵥ u1) - (u2 ⬝ᵥ X *ᵥ u2) / (u2 ⬝ᵥ u2)) ^ 2 / 4 +
      (u1 ⬝ᵥ X *ᵥ u2) ^ 2 / ((u1 ⬝ᵥ u1) * (u2 ⬝ᵥ u2)) := by
    rw [ht, hd]; field_simp; ring
  rw [ht, hd] at this
  have h2 : 0 ≤ ((u1 ⬝ᵥ X *ᵥ u1) / (u1 ⬝ᵥ u1) - (u2 ⬝ᵥ X *ᵥ u2) / (u2 ⬝ᵥ u2)) ^ 2 / 4 +
      (u1 ⬝ᵥ X *ᵥ u2) ^ 2 / ((u1 ⬝ᵥ u1) * (u2 ⬝ᵥ u2)) := by positivity
  linarith

theorem scalar_of_dq {U : Finset ι} (hU : S.IsUnion U) (h16 : U.card = 16) {X : Matrix ι ι ℚ}
    (hE : S.IsEquiv X) (hL : LiesIn X U U) (hs : Xᵀ = X) (h : dq X = tq X ^ 2 / 4) :
    X = (tq X / 2) • ind U := by
  obtain ⟨u1, u2, hob⟩ := S.exists_ob hU h16
  obtain ⟨h1, h2, ht, hd⟩ := S.sym_coords hU h16 hE hL hs hob
  have n1 := dot_self_pos hob.2.2.1
  have n2 := dot_self_pos hob.2.2.2.1
  set p := u1 ⬝ᵥ X *ᵥ u1
  set g := u1 ⬝ᵥ X *ᵥ u2
  set r := u2 ⬝ᵥ X *ᵥ u2
  set m1 := u1 ⬝ᵥ u1
  set m2 := u2 ⬝ᵥ u2
  have key : (p / m1 - r / m2) ^ 2 / 4 + g ^ 2 / (m1 * m2) = 0 := by
    rw [ht, hd] at h; field_simp at h ⊢; linarith
  have ha : 0 ≤ (p / m1 - r / m2) ^ 2 / 4 := by positivity
  have hb : 0 ≤ g ^ 2 / (m1 * m2) := by positivity
  have hg : g = 0 := by
    have : g ^ 2 / (m1 * m2) = 0 := by linarith
    rw [div_eq_zero_iff] at this
    rcases this with h0 | h0
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
    · exact absurd h0 (by positivity)
  have hpr : p / m1 = r / m2 := by
    have : (p / m1 - r / m2) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
  have htv : tq X / 2 = p / m1 := by rw [ht, ← hpr]; ring
  refine S.lift_eq hU hE (S.equiv_smul _ (S.ind_equiv hU)) (mul_ind_of_lies hL)
    (by rw [Matrix.smul_mul, ind_mul_ind]) (fun v hv => ?_)
  rw [hob.expand hU h16 hv]
  have i1 : ind U *ᵥ u1 = u1 := ind_mulVec_of_supp hob.1.2
  have i2 : ind U *ᵥ u2 = u2 := ind_mulVec_of_supp hob.2.1.2
  simp only [mulVec_add, mulVec_smul, smul_mulVec, h1, h2, i1, i2, hg, htv, hpr, zero_div,
    zero_smul, add_zero, zero_add]

/-- a positive semidefinite symmetric `X` with `⟨v, X v⟩ = 0` kills `v` -/
theorem psd_ker {P : Finset ι} {X : Matrix ι ι ℚ} (hE : S.IsEquiv X) (hL : LiesIn X P P)
    (hs : Xᵀ = X) (hp : S.Psd X P) {v : ι → ℚ} (hv : v ∈ S.Fsp P) (h0 : v ⬝ᵥ X *ᵥ v = 0) :
    X *ᵥ v = 0 := by
  have hw : X *ᵥ v ∈ S.Fsp P := S.mulVec_Fsp hE hL hv
  have hA : (X *ᵥ v) ⬝ᵥ X *ᵥ v = 0 := by
    apply lin_zero (hp _ hw)
    intro s
    have := hp _ ((S.Fsp P).add_mem hv ((S.Fsp P).smul_mem s hw))
    have e : (v + s • X *ᵥ v) ⬝ᵥ X *ᵥ (v + s • X *ᵥ v) =
        2 * s * ((X *ᵥ v) ⬝ᵥ X *ᵥ v) + s ^ 2 * ((X *ᵥ v) ⬝ᵥ X *ᵥ (X *ᵥ v)) := by
      have h21 : (X *ᵥ v) ⬝ᵥ X *ᵥ v = v ⬝ᵥ X *ᵥ (X *ᵥ v) := dot_symm hs _ _
      simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, h0, ← h21]
      ring
    rw [e] at this
    exact this
  exact dotProduct_self_eq_zero.mp hA

/-- a map of the plane with a nonzero kernel vector has `δ = 0` -/
theorem dq_of_ker {U : Finset ι} (hU : S.IsUnion U) (h16 : U.card = 16) {X : Matrix ι ι ℚ}
    (hE : S.IsEquiv X) (hL : LiesIn X U U) {v : ι → ℚ} (hv : v ∈ S.Fsp U) (hv0 : v ≠ 0)
    (hk : X *ᵥ v = 0) : dq X = 0 := by
  have h := congrArg (fun M => M *ᵥ v) (S.ch2 hU h16 hE hL)
  simp only [add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec, hk, mulVec_zero, smul_zero,
    sub_zero, zero_add, zero_mulVec, ind_mulVec_of_supp hv.2] at h
  by_contra hd
  exact hv0 (by simpa [hd] using h)

/-- `δ` is an integer for an integer matrix with integer `t` -/
theorem dq_int {U : Finset ι} (hU : S.IsUnion U) (h16 : U.card = 16) {M : Matrix ι ι ℤ}
    (hE : S.IsEquiv (qz M)) (hL : LiesIn (qz M) U U) {k : ℤ} (hk : tq (qz M) = k) :
    ∃ m : ℤ, dq (qz M) = m := by
  have hne : U.Nonempty := by rw [← Finset.card_pos, h16]; norm_num
  obtain ⟨l, hl⟩ := hne
  have h := congrFun (congrFun (S.ch2 hU h16 hE hL) l) l
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, ← qz_mul,
    qz_apply, qz_apply, ind_apply, if_pos ⟨rfl, hl⟩, hk, Matrix.zero_apply, smul_eq_mul,
    smul_eq_mul, mul_one] at h
  exact ⟨k * M l l - (M * M) l l, by push_cast; linarith⟩

lemma Xi_int (P Q : Finset ι) : S.Xi P Q = qz (restr S.C P Q * (restr S.C P Q)ᵀ) := rfl

lemma Xi_symm' (P Q : Finset ι) : (S.Xi P Q)ᵀ = S.Xi P Q := S.Xi_symm P Q

theorem Xi_psd' (P Q : Finset ι) : S.Psd (S.Xi P Q) P := fun v _ => S.Xi_psd P Q v

theorem Xi_le3 {P Q : Finset ι} (hP : S.IsUnion P) (hQ : Q ∈ S.blocks) :
    S.LeC (S.Xi P Q) P 3 := by
  intro v hv
  have hs := congrArg (fun M => v ⬝ᵥ M *ᵥ v) (S.Xi_sum hP)
  simp only [Matrix.sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul,
    ind_mulVec_of_supp hv.2] at hs
  rw [← Finset.add_sum_erase _ _ hQ] at hs
  have : 0 ≤ ∑ x ∈ S.blocks.erase Q, v ⬝ᵥ S.Xi P x *ᵥ v :=
    Finset.sum_nonneg (fun x _ => S.Xi_psd P x v)
  linarith

lemma tq_Xi (P Q : Finset ι) : tq (S.Xi P Q) = (S.kap P Q : ℚ) / 8 := by
  unfold tq; rw [S.Xi_trace]

/-- the trace fact for blocks of dimension `16`: if `ξ_UQ` has
the trace `4` (that is, `κ_UQ = 32`), then `ξ_UQ = 2` or `ξ_UQ` has the eigenvalues `1, 3` -/
theorem first_fact' {u q : ι} (h16 : (S.blk u).card = 16)
    (hk : S.kap (S.blk u) (S.blk q) = 32) :
    S.Xi (S.blk u) (S.blk q) = (2 : ℚ) • ind (S.blk u) ∨ dq (S.Xi (S.blk u) (S.blk q)) = 3 := by
  set U := S.blk u
  set X := S.Xi U (S.blk q)
  have hU := S.isUnion_blk u
  have hE : S.IsEquiv X := S.Xi_equiv hU (S.isUnion_blk q)
  have hL := S.Xi_lies U (S.blk q)
  have hs := S.Xi_symm U (S.blk q)
  have ht : tq X = 4 := by rw [S.tq_Xi, hk]; norm_num
  obtain ⟨m, hm⟩ := S.dq_int hU h16 (M := restr S.C U (S.blk q) * (restr S.C U (S.blk q))ᵀ)
    hE hL (k := 4) (by rw [← S.Xi_int]; exact_mod_cast ht)
  rw [← S.Xi_int] at hm
  have h1 := S.dq_le hU h16 hE hL hs
  have h2 := S.psd_two hU h16 hE hL hs (S.Xi_psd' _ _) (S.Xi_le3 hU (S.blk_mem_blocks q))
  rw [ht, hm] at h1 h2
  have hm' : m = 3 ∨ m = 4 := by
    have a1 : (m : ℚ) ≤ 4 := by linarith
    have a2 : (3 : ℚ) ≤ m := by linarith
    have b1 : m ≤ 4 := by exact_mod_cast a1
    have b2 : 3 ≤ m := by exact_mod_cast a2
    omega
  rcases hm' with rfl | rfl
  · right; rw [hm]; norm_num
  · left
    have := S.scalar_of_dq hU h16 hE hL hs (by rw [hm, ht]; norm_num)
    rw [this, ht]; norm_num; try rfl

end

end Set53
end ODs
