import ODs.Six.Even

/-!
# Maps of the planes `F_U` (blocks of dimension `16`)

Tools for the lemmas on blocks of dimension `16`.  A map of `F_U` given by an equivariant
matrix `X` in `U × U` is handled through an orthogonal basis `u₁, u₂` of `F_U`:
`X u₁ = a u₁ + c u₂`, `X u₂ = c' u₁ + b u₂`.

* `lift_on`: an equivariant `Y` with `Y = Y I_Q` that is `0` on `F_Q` is `0` (part (a) of the lemma
  on the maps `X̄`).
* `trace_ob`: the trace of `X` is `8 (a + b)` (the trace of `X̄` on `F_U`).
* `ch2`: `X² - t X + δ I_U = 0` with `t = tr X / 8`, `δ = (t² - tr(X²)/8)/2` (Cayley-Hamilton
  on the plane, lifted to a matrix identity).  `δ` is an integer when `X` and `t` are integral.
* `psd_*`: for symmetric `X`, `δ ≤ t²/4` (with equality only for `X = t/2`), and
  `X ≥ 0`, `c - X ≥ 0` give `δ ≥ c t - c²`; `X ≥ 0` and `⟨Xv, v⟩ = 0` give `Xv = 0`.
-/

open Matrix Finset

namespace ODs

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma dot_self_ne_zero {v : ι → ℚ} (h : v ≠ 0) : v ⬝ᵥ v ≠ 0 :=
  fun h0 => h (dotProduct_self_eq_zero.mp h0)

lemma dot_self_pos {v : ι → ℚ} (h : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (dot_self_nonneg v) (dot_self_ne_zero h).symm

/-- an orthogonal family of nonzero vectors is linearly independent -/
lemma orth_linInd {d : ℕ} (w : Fin d → ι → ℚ) (hne : ∀ i, w i ≠ 0)
    (horth : ∀ i j, i ≠ j → w i ⬝ᵥ w j = 0) : LinearIndependent ℚ w := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h1 := congrArg (fun v => v ⬝ᵥ w i) hc
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at h1
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [horth j i hj, mul_zero])
    (fun h => absurd (Finset.mem_univ i) h)] at h1
  exact (mul_eq_zero.mp h1).resolve_right (dot_self_ne_zero (hne i))

/-- the expansion of a vector of a plane in an orthogonal basis -/
lemma expand2 {W : Submodule ℚ (ι → ℚ)} (hW : Module.finrank ℚ W = 2) {u1 u2 : ι → ℚ}
    (h1 : u1 ∈ W) (h2 : u2 ∈ W) (hn1 : u1 ≠ 0) (hn2 : u2 ≠ 0) (h12 : u1 ⬝ᵥ u2 = 0)
    {v : ι → ℚ} (hv : v ∈ W) :
    v = (v ⬝ᵥ u1 / (u1 ⬝ᵥ u1)) • u1 + (v ⬝ᵥ u2 / (u2 ⬝ᵥ u2)) • u2 := by
  have n1 := dot_self_ne_zero hn1
  have n2 := dot_self_ne_zero hn2
  set w := v - ((v ⬝ᵥ u1 / (u1 ⬝ᵥ u1)) • u1 + (v ⬝ᵥ u2 / (u2 ⬝ᵥ u2)) • u2) with hw
  have hw1 : w ⬝ᵥ u1 = 0 := by
    rw [hw, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, dotProduct_comm u2 u1, h12]
    field_simp; ring
  have hw2 : w ⬝ᵥ u2 = 0 := by
    rw [hw, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, h12]
    field_simp; ring
  by_contra hne
  have hw0 : w ≠ 0 := by
    intro h; apply hne; rw [hw] at h; exact sub_eq_zero.mp h
  have hwW : w ∈ W := W.sub_mem hv (W.add_mem (W.smul_mem _ h1) (W.smul_mem _ h2))
  have hli : LinearIndependent ℚ ![u1, u2, w] := by
    refine orth_linInd _ (fun i => ?_) (fun i j hij => ?_)
    · fin_cases i
      · exact hn1
      · exact hn2
      · exact hw0
    · fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
        first
        | exact h12 | exact hw1 | exact hw2
        | (rw [dotProduct_comm]; first | exact h12 | exact hw1 | exact hw2)
  have hspan : Submodule.span ℚ (Set.range ![u1, u2, w]) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact h1
    · exact h2
    · exact hwW
  have := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hli, Fintype.card_fin, hW] at this
  omega

/-- a plane has an orthogonal basis -/
lemma exists_ob2 {W : Submodule ℚ (ι → ℚ)} (hW : Module.finrank ℚ W = 2) :
    ∃ u1 u2 : ι → ℚ, u1 ∈ W ∧ u2 ∈ W ∧ u1 ≠ 0 ∧ u2 ≠ 0 ∧ u1 ⬝ᵥ u2 = 0 := by
  obtain ⟨d, b, hb⟩ := exists_qbasis W
  have hd : d = 2 := by rw [← hW, ← qbasis_card' hb, Fintype.card_fin]
  subst hd
  have hmem : ∀ i, b i ∈ W := fun i => by rw [← hb.2]; exact Submodule.subset_span ⟨i, rfl⟩
  have hb0 : b 0 ≠ 0 := hb.1.ne_zero 0
  set r := (b 1 ⬝ᵥ b 0) / (b 0 ⬝ᵥ b 0) with hr
  refine ⟨b 0, b 1 - r • b 0, hmem 0, W.sub_mem (hmem 1) (W.smul_mem _ (hmem 0)), hb0, ?_, ?_⟩
  · intro h
    have := Fintype.linearIndependent_iff.mp hb.1 ![-r, 1] (by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, neg_smul,
        one_smul]
      rw [← h]; abel) 1
    simp at this
  · have n0 := dot_self_ne_zero hb0
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hr, dotProduct_comm (b 0) (b 1)]
    field_simp; ring

/-- `v ⬝ X w = w ⬝ X v` for symmetric `X` -/
lemma dot_symm {X : Matrix ι ι ℚ} (hX : Xᵀ = X) (v w : ι → ℚ) :
    v ⬝ᵥ X *ᵥ w = w ⬝ᵥ X *ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hX, dotProduct_comm]

/-- a positive semidefinite binary quadratic form -/
lemma psd_form {p g r : ℚ} (h : ∀ x y : ℚ, 0 ≤ p * x ^ 2 + 2 * g * x * y + r * y ^ 2) :
    0 ≤ p ∧ 0 ≤ r ∧ g ^ 2 ≤ p * r := by
  have hp := h 1 0
  have hr := h 0 1
  simp at hp hr
  refine ⟨hp, hr, ?_⟩
  rcases hp.lt_or_eq with hp' | hp'
  · have := h g (-p)
    nlinarith
  · rw [← hp'] at h ⊢
    by_contra hg
    have hg0 : g ≠ 0 := by intro h0; rw [h0] at hg; simp at hg
    have := h (-(r + 1) / (2 * g)) 1
    have e : 2 * g * (-(r + 1) / (2 * g)) = -(r + 1) := by field_simp
    simp only [zero_mul, mul_one, one_pow, zero_add] at this
    rw [e] at this
    linarith

/-- the vanishing of `2 s A + s² B ≥ 0` for all `s` forces `A = 0` -/
lemma lin_zero {A B : ℚ} (hB : 0 ≤ B) (h : ∀ s : ℚ, 0 ≤ 2 * s * A + s ^ 2 * B) : A = 0 := by
  by_contra hA
  have := h (-A / (1 + B))
  have h1 : (0 : ℚ) < 1 + B := by linarith
  have e : 2 * (-A / (1 + B)) * A + (-A / (1 + B)) ^ 2 * B =
      -(A ^ 2 * (2 + B)) / (1 + B) ^ 2 := by field_simp; ring
  rw [e] at this
  have h2 : 0 < A ^ 2 * (2 + B) := by positivity
  have h3 : 0 < (1 + B) ^ 2 := by positivity
  have : -(A ^ 2 * (2 + B)) / (1 + B) ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) h3
  linarith

end General

namespace Set53

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

/-! ### Equivariant matrices -/

lemma equiv_mul {X Y : Matrix ι ι ℚ} (hX : S.IsEquiv X) (hY : S.IsEquiv Y) :
    S.IsEquiv (X * Y) :=
  ⟨fun i => by rw [← Matrix.mul_assoc, hX.1 i, Matrix.mul_assoc, hY.1 i, Matrix.mul_assoc],
    by rw [← Matrix.mul_assoc, hX.2, Matrix.mul_assoc, hY.2, Matrix.mul_assoc]⟩

lemma equiv_add {X Y : Matrix ι ι ℚ} (hX : S.IsEquiv X) (hY : S.IsEquiv Y) :
    S.IsEquiv (X + Y) :=
  ⟨fun i => by rw [Matrix.mul_add, Matrix.add_mul, hX.1 i, hY.1 i],
    by rw [Matrix.mul_add, Matrix.add_mul, hX.2, hY.2]⟩

lemma equiv_smul (c : ℚ) {X : Matrix ι ι ℚ} (hX : S.IsEquiv X) : S.IsEquiv (c • X) :=
  ⟨fun i => by rw [Matrix.mul_smul, Matrix.smul_mul, hX.1 i],
    by rw [Matrix.mul_smul, Matrix.smul_mul, hX.2]⟩

lemma equiv_neg {X : Matrix ι ι ℚ} (hX : S.IsEquiv X) : S.IsEquiv (-X) :=
  ⟨fun i => by rw [Matrix.mul_neg, Matrix.neg_mul, hX.1 i],
    by rw [Matrix.mul_neg, Matrix.neg_mul, hX.2]⟩

lemma equiv_sub {X Y : Matrix ι ι ℚ} (hX : S.IsEquiv X) (hY : S.IsEquiv Y) :
    S.IsEquiv (X - Y) := by
  rw [sub_eq_add_neg]; exact S.equiv_add hX (S.equiv_neg hY)

lemma mul_ind_of_lies {X : Matrix ι ι ℚ} {P Q : Finset ι} (h : LiesIn X P Q) :
    X * ind Q = X := by
  ext l m
  rw [ind, mul_diagonal]
  split_ifs with hm
  · rw [mul_one]
  · rw [mul_zero]
    by_contra hne
    exact hm (h l m (Ne.symm hne)).2

lemma ind_mul_of_lies {X : Matrix ι ι ℚ} {P Q : Finset ι} (h : LiesIn X P Q) :
    ind P * X = X := by
  ext l m
  rw [ind, diagonal_mul]
  split_ifs with hl
  · rw [one_mul]
  · rw [zero_mul]
    by_contra hne
    exact hl (h l m (Ne.symm hne)).1

lemma ind_mul_ind (P : Finset ι) : ind P * ind P = ind P := by
  unfold ind; rw [diagonal_mul_diagonal]; congr 1; funext j; split_ifs <;> norm_num

lemma Xi_lies' (P Q : Finset ι) : S.Xi P Q * ind P = S.Xi P Q :=
  mul_ind_of_lies (S.Xi_lies P Q)

/-- `e I_P v` lies in `F_P` -/
lemma eind_mem {P : Finset ι} (hP : S.IsUnion P) (v : ι → ℚ) :
    (S.e * ind P) *ᵥ v ∈ S.Fsp P := by
  rw [S.Fsp_eq_range hP]; exact ⟨v, by rw [Matrix.toLin'_apply]⟩

/-- `e I_P` is the identity on `F_P` -/
lemma eind_fix {P : Finset ι} {v : ι → ℚ} (hv : v ∈ S.Fsp P) : (S.e * ind P) *ᵥ v = v := by
  rw [← mulVec_mulVec, ind_mulVec_of_supp hv.2, hv.1]

lemma mat_eq_of_mulVec {M N : Matrix ι ι ℚ} (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N := by
  apply Matrix.toLin'.injective
  exact LinearMap.ext (fun v => by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h v])

/-- part (a) of the lemma on the maps `X̄` on a union of blocks: an equivariant matrix that is `0`
on `F_Q` and satisfies `Y = Y I_Q` is `0` -/
theorem lift_on {Q : Finset ι} (hQ : S.IsUnion Q) {Y : Matrix ι ι ℚ} (hE : S.IsEquiv Y)
    (hY : Y * ind Q = Y) (h : ∀ v ∈ S.Fsp Q, Y *ᵥ v = 0) : Y = 0 := by
  apply S.lift hE
  apply mat_eq_of_mulVec
  intro v
  rw [zero_mulVec]
  have e1 : Y * S.e = Y * (S.e * ind Q) := by
    calc Y * S.e = Y * ind Q * S.e := by rw [hY]
      _ = Y * (ind Q * S.e) := Matrix.mul_assoc _ _ _
      _ = Y * (S.e * ind Q) := by rw [S.e_ind_comm hQ]
  rw [e1, ← mulVec_mulVec]
  exact h _ (S.eind_mem hQ v)

/-- equality of two equivariant matrices from equality on `F_Q` -/
theorem lift_eq {Q : Finset ι} (hQ : S.IsUnion Q) {X Y : Matrix ι ι ℚ} (hX : S.IsEquiv X)
    (hY : S.IsEquiv Y) (hXQ : X * ind Q = X) (hYQ : Y * ind Q = Y)
    (h : ∀ v ∈ S.Fsp Q, X *ᵥ v = Y *ᵥ v) : X = Y := by
  have := S.lift_on hQ (S.equiv_sub hX hY) (by rw [Matrix.sub_mul, hXQ, hYQ])
    (fun v hv => by rw [sub_mulVec, h v hv, sub_self])
  exact sub_eq_zero.mp this

/-! ### Orthogonal bases of planes -/

/-- an orthogonal pair of nonzero vectors of `F_P` -/
def IsOB (P : Finset ι) (u1 u2 : ι → ℚ) : Prop :=
  u1 ∈ S.Fsp P ∧ u2 ∈ S.Fsp P ∧ u1 ≠ 0 ∧ u2 ≠ 0 ∧ u1 ⬝ᵥ u2 = 0

lemma finrank16 {U : Finset ι} (hU : S.IsUnion U) (h16 : U.card = 16) :
    Module.finrank ℚ (S.Fsp U) = 2 := by
  have := S.finrank_Fsp hU
  rw [h16] at this
  exact_mod_cast (show (Module.finrank ℚ (S.Fsp U) : ℚ) = 2 by rw [this]; norm_num)

lemma exists_ob {U : Finset ι} (hU : S.IsUnion U) (h16 : U.card = 16) :
    ∃ u1 u2, S.IsOB U u1 u2 := by
  obtain ⟨u1, u2, h⟩ := exists_ob2 (S.finrank16 hU h16)
  exact ⟨u1, u2, h⟩

variable {S}

lemma IsOB.expand {U : Finset ι} (hU : S.IsUnion U) (h16 : U.card = 16) {u1 u2 : ι → ℚ}
    (h : S.IsOB U u1 u2) {v : ι → ℚ} (hv : v ∈ S.Fsp U) :
    v = (v ⬝ᵥ u1 / (u1 ⬝ᵥ u1)) • u1 + (v ⬝ᵥ u2 / (u2 ⬝ᵥ u2)) • u2 :=
  expand2 (S.finrank16 hU h16) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hv

lemma IsOB.qbasis {U : Finset ι} (hU : S.IsUnion U) (h16 : U.card = 16) {u1 u2 : ι → ℚ}
    (h : S.IsOB U u1 u2) : IsQBasis (S.Fsp U) ![u1, u2] := by
  refine ⟨orth_linInd _ (fun i => ?_) (fun i j hij => ?_), ?_⟩
  · fin_cases i
    · exact h.2.2.1
    · exact h.2.2.2.1
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h.2.2.2.2
    · simp only [Fin.mk_one, Fin.zero_eta, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_zero]
      rw [dotProduct_comm]; exact h.2.2.2.2
    · exact absurd rfl hij
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact h.1
      · exact h.2.1
    · intro v hv
      rw [h.expand hU h16 hv]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

lemma IsOB.gram_det {U : Finset ι} {u1 u2 : ι → ℚ} (h : S.IsOB U u1 u2) :
    (gram ![u1, u2]).det = (u1 ⬝ᵥ u1) * (u2 ⬝ᵥ u2) := by
  rw [det_fin_two]
  simp only [gram, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  rw [h.2.2.2.2]
  ring

variable (S)

/-- the trace of an equivariant matrix in `U × U` in an orthogonal basis of `F_U` -/
theorem trace_ob {U : Finset ι} (hU : S.IsUnion U) (h16 : U.card = 16) {X : Matrix ι ι ℚ}
    (hE : S.IsEquiv X) (hX : X * ind U = X) {u1 u2 : ι → ℚ} (hob : S.IsOB U u1 u2) :
    X.trace / 8 = (u1 ⬝ᵥ X *ᵥ u1) / (u1 ⬝ᵥ u1) + (u2 ⬝ᵥ X *ᵥ u2) / (u2 ⬝ᵥ u2) := by
  rw [← S.trace_mul_e hE]
  set E := S.e * ind U with hEdef
  have hXE : X * S.e = X * E := by
    calc X * S.e = X * ind U * S.e := by rw [hX]
      _ = X * (ind U * S.e) := Matrix.mul_assoc _ _ _
      _ = X * E := by rw [hEdef, S.e_ind_comm hU]
  have hEs : Eᵀ = E := S.e_ind_symm hU
  set n1 := u1 ⬝ᵥ u1
  set n2 := u2 ⬝ᵥ u2
  have hcol : ∀ m, (fun k => E k m) = (u1 m / n1) • u1 + (u2 m / n2) • u2 := by
    intro m
    have hmem : (fun k => E k m) ∈ S.Fsp U := by
      have := S.eind_mem hU (Pi.single m 1)
      rwa [mulVec_single_one] at this
    have hd : ∀ w ∈ S.Fsp U, (fun k => E k m) ⬝ᵥ w = w m := by
      intro w hw
      have h1 : (fun k => E k m) ⬝ᵥ w = (Eᵀ *ᵥ w) m := by
        simp only [dotProduct, mulVec, transpose_apply]
      rw [h1, hEs, S.eind_fix hw]
    rw [hob.expand hU h16 hmem, hd u1 hob.1, hd u2 hob.2.1]
  rw [hXE, Matrix.trace]
  simp only [Matrix.diag, mul_apply]
  have hm : ∀ m, ∑ k, X m k * E k m = u1 m / n1 * (X *ᵥ u1) m + u2 m / n2 * (X *ᵥ u2) m := by
    intro m
    have := congrFun (congrArg (fun w => X *ᵥ w) (hcol m)) m
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    rfl
  rw [Finset.sum_congr rfl (fun m _ => hm m), Finset.sum_add_distrib]
  simp only [dotProduct, Finset.sum_div]
  congr 1 <;> refine Finset.sum_congr rfl (fun m _ => by ring)

/-- the coordinates of an equivariant map of `F_U` -/
theorem coords {U : Finset ι} (hU : S.IsUnion U) (h16 : U.card = 16) {X : Matrix ι ι ℚ}
    (hE : S.IsEquiv X) (hL : LiesIn X U U) {u1 u2 : ι → ℚ} (hob : S.IsOB U u1 u2) :
    let a := (X *ᵥ u1) ⬝ᵥ u1 / (u1 ⬝ᵥ u1)
    let c := (X *ᵥ u1) ⬝ᵥ u2 / (u2 ⬝ᵥ u2)
    let c' := (X *ᵥ u2) ⬝ᵥ u1 / (u1 ⬝ᵥ u1)
    let b := (X *ᵥ u2) ⬝ᵥ u2 / (u2 ⬝ᵥ u2)
    X *ᵥ u1 = a • u1 + c • u2 ∧ X *ᵥ u2 = c' • u1 + b • u2 ∧
      X.trace / 8 = a + b ∧ (X * X).trace / 8 = a ^ 2 + b ^ 2 + 2 * c * c' := by
  intro a c c' b
  have hX := mul_ind_of_lies hL
  have h1 : X *ᵥ u1 = a • u1 + c • u2 := hob.expand hU h16 (S.mulVec_Fsp hE hL hob.1)
  have h2 : X *ᵥ u2 = c' • u1 + b • u2 := hob.expand hU h16 (S.mulVec_Fsp hE hL hob.2.1)
  have n1 := dot_self_ne_zero hob.2.2.1
  have n2 := dot_self_ne_zero hob.2.2.2.1
  have o12 := hob.2.2.2.2
  have o21 : u2 ⬝ᵥ u1 = 0 := by rw [dotProduct_comm]; exact o12
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [S.trace_ob hU h16 hE hX hob, dotProduct_comm u1, dotProduct_comm u2]
  · rw [S.trace_ob hU h16 (S.equiv_mul hE hE) (by rw [Matrix.mul_assoc, hX]) hob,
      ← mulVec_mulVec, ← mulVec_mulVec, h1, h2]
    simp only [mulVec_add, mulVec_smul, h1, h2, dotProduct_add, dotProduct_smul, smul_eq_mul,
      o12, o21]
    field_simp
    ring

/-- the invariants `t` and `δ` of an equivariant map of a plane -/
def tq (X : Matrix ι ι ℚ) : ℚ := X.trace / 8

def dq (X : Matrix ι ι ℚ) : ℚ := ((X.trace / 8) ^ 2 - (X * X).trace / 8) / 2

/-- Cayley-Hamilton on the plane `F_U`, as a matrix identity -/
theorem ch2 {U : Finset ι} (hU : S.IsUnion U) (h16 : U.card = 16) {X : Matrix ι ι ℚ}
    (hE : S.IsEquiv X) (hL : LiesIn X U U) :
    X * X - (tq X) • X + (dq X) • ind U = 0 := by
  obtain ⟨u1, u2, hob⟩ := S.exists_ob hU h16
  obtain ⟨h1, h2, ht, hs⟩ := S.coords hU h16 hE hL hob
  set a := (X *ᵥ u1) ⬝ᵥ u1 / (u1 ⬝ᵥ u1)
  set c := (X *ᵥ u1) ⬝ᵥ u2 / (u2 ⬝ᵥ u2)
  set c' := (X *ᵥ u2) ⬝ᵥ u1 / (u1 ⬝ᵥ u1)
  set b := (X *ᵥ u2) ⬝ᵥ u2 / (u2 ⬝ᵥ u2)
  have hX := mul_ind_of_lies hL
  have htq : tq X = a + b := ht
  have hdq : dq X = a * b - c * c' := by unfold dq; rw [ht, hs]; ring
  have hEq : S.IsEquiv (X * X - (tq X) • X + (dq X) • ind U) :=
    S.equiv_add (S.equiv_sub (S.equiv_mul hE hE) (S.equiv_smul _ hE))
      (S.equiv_smul _ (S.ind_equiv hU))
  refine S.lift_on hU hEq ?_ (fun v hv => ?_)
  · rw [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, hX,
      ind_mul_ind]
  · rw [hob.expand hU h16 hv]
    set x := v ⬝ᵥ u1 / (u1 ⬝ᵥ u1)
    set y := v ⬝ᵥ u2 / (u2 ⬝ᵥ u2)
    have i1 : ind U *ᵥ u1 = u1 := ind_mulVec_of_supp hob.1.2
    have i2 : ind U *ᵥ u2 = u2 := ind_mulVec_of_supp hob.2.1.2
    simp only [add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_smul,
      h1, h2, i1, i2, htq, hdq]
    module

end

end Set53
end ODs
