import OD2.Family

/-!
# The normal form (the normalization lemma, from a design to a family)

From the coefficient matrices `M 0, ..., M 6` of an `OD(n;1,1,1,1,1,2,t)` we get a
(4,t)-family `Pᵀ M 1, ..., Pᵀ M 4, Pᵀ M 5, Pᵀ M 6`, where `P = M 0`.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace OD2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section NormalForm

variable {t : ℕ} (M : Fin 7 → Matrix ι ι ℤ)
  (hent : ∀ i j k, M i j k = 0 ∨ M i j k = 1 ∨ M i j k = -1)
  (hdisj : ∀ i i', i ≠ i' → ∀ j k, M i j k = 0 ∨ M i' j k = 0)
  (horth : ∀ i, M i * (M i)ᵀ = (((![1, 1, 1, 1, 1, 2, t] : Fin 7 → ℕ) i : ℕ) : ℤ) • (1 : Matrix ι ι ℤ))
  (hanti : ∀ i i', i ≠ i' → M i * (M i')ᵀ + M i' * (M i)ᵀ = 0)

include horth in
lemma nf_P : M 0 * (M 0)ᵀ = 1 := by
  rw [horth 0]; simp

include horth in
lemma nf_P' : (M 0)ᵀ * M 0 = 1 := mul_eq_one_comm.mp (nf_P M horth)

lemma nf_NNt (i i' : Fin 7) :
    ((M 0)ᵀ * M i) * ((M 0)ᵀ * M i')ᵀ = (M 0)ᵀ * (M i * (M i')ᵀ) * M 0 := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

include horth hanti in
lemma nf_skew (i : Fin 7) (hi : i ≠ 0) : ((M 0)ᵀ * M i)ᵀ = -((M 0)ᵀ * M i) := by
  have h := hanti i 0 hi
  have h2 : (M 0)ᵀ * (M i * (M 0)ᵀ + M 0 * (M i)ᵀ) * M 0 = 0 := by rw [h]; simp
  have hP' := nf_P' M horth
  rw [Matrix.mul_add, Matrix.add_mul] at h2
  have e1 : (M 0)ᵀ * (M i * (M 0)ᵀ) * M 0 = (M 0)ᵀ * M i := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hP', Matrix.mul_one]
  have e2 : (M 0)ᵀ * (M 0 * (M i)ᵀ) * M 0 = ((M 0)ᵀ * M i)ᵀ := by
    rw [← Matrix.mul_assoc, hP', Matrix.one_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [e1, e2] at h2
  rw [eq_neg_iff_add_eq_zero, add_comm, h2]

include horth hanti in
lemma nf_sq (i : Fin 7) (hi : i ≠ 0) :
    ((M 0)ᵀ * M i) * ((M 0)ᵀ * M i) =
      -((((![1, 1, 1, 1, 1, 2, t] : Fin 7 → ℕ) i : ℕ) : ℤ) • (1 : Matrix ι ι ℤ)) := by
  have hs := nf_skew M horth hanti i hi
  have h := nf_NNt M i i
  rw [hs, horth i, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, nf_P' M horth,
    Matrix.mul_neg] at h
  rw [← h, neg_neg]

include horth hanti in
lemma nf_anti (i i' : Fin 7) (hi : i ≠ 0) (hi' : i' ≠ 0) (hii : i ≠ i') :
    ((M 0)ᵀ * M i) * ((M 0)ᵀ * M i') = -(((M 0)ᵀ * M i') * ((M 0)ᵀ * M i)) := by
  have h1 := nf_NNt M i i'
  have h2 := nf_NNt M i' i
  rw [nf_skew M horth hanti i' hi', Matrix.mul_neg] at h1
  rw [nf_skew M horth hanti i hi, Matrix.mul_neg] at h2
  have h3 : (M 0)ᵀ * (M i * (M i')ᵀ) * M 0 + (M 0)ᵀ * (M i' * (M i)ᵀ) * M 0 = 0 := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, hanti i i' hii]; simp
  rw [← h1, ← h2] at h3
  rw [eq_neg_iff_add_eq_zero]
  have h4 := congrArg Neg.neg h3
  rw [neg_add, neg_neg, neg_neg, neg_zero] at h4
  exact h4

include hent horth in
/-- the row of `P = M 0` that has its nonzero entry in the column `k` -/
lemma nf_col (k : ι) : ∃ r, ∀ j, M 0 j k ≠ 0 ↔ j = r := by
  have h := diag_mul_transpose (M 0)ᵀ (fun a b => hent 0 b a) k
  rw [Matrix.transpose_transpose, nf_P' M horth, one_apply_eq] at h
  have h1 : (univ.filter fun j => (M 0)ᵀ k j ≠ 0).card = 1 := by exact_mod_cast h.symm
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h1
  refine ⟨r, fun j => ?_⟩
  have := Finset.ext_iff.mp hr j
  rw [Finset.mem_filter, Finset.mem_singleton] at this
  simpa [transpose_apply] using this

lemma nf_entry (i : Fin 7) (k l r : ι) (hr : ∀ j, M 0 j k ≠ 0 ↔ j = r) :
    ((M 0)ᵀ * M i) k l = M 0 r k * M i r l := by
  rw [mul_apply, Finset.sum_eq_single r]
  · simp [transpose_apply]
  · intro j _ hj
    have : M 0 j k = 0 := by
      by_contra h; exact hj ((hr j).1 h)
    simp [transpose_apply, this]
  · simp

include hent hdisj horth hanti in
/-- The normalization lemma, the direction from a design to a family. -/
theorem normal_form : Nonempty (Fam ι t) := by
  classical
  choose r hr using nf_col M hent horth
  have hN : ∀ i k l, ((M 0)ᵀ * M i) k l = M 0 (r k) k * M i (r k) l :=
    fun i k l => nf_entry M i k l (r k) (hr k)
  have hP : ∀ k, M 0 (r k) k = 1 ∨ M 0 (r k) k = -1 := fun k =>
    ent_pm (hent 0 (r k) k) ((hr k (r k)).2 rfl)
  have hentN : ∀ i k l, ((M 0)ᵀ * M i) k l = 0 ∨ ((M 0)ᵀ * M i) k l = 1 ∨
      ((M 0)ᵀ * M i) k l = -1 := by
    intro i k l
    rw [hN]
    rcases hP k with h | h <;> rw [h] <;> rcases hent i (r k) l with h' | h' | h' <;> rw [h'] <;>
      norm_num
  have hdisjN : ∀ i i', i ≠ i' → ∀ k l, ((M 0)ᵀ * M i) k l = 0 ∨ ((M 0)ᵀ * M i') k l = 0 := by
    intro i i' hii k l
    rw [hN, hN]
    rcases hdisj i i' hii (r k) l with h | h <;> simp [h]
  let e : Fin 4 → Fin 7 := fun j => ⟨j.val + 1, by omega⟩
  have he0 : ∀ j, e j ≠ 0 := by
    intro j h; have := congrArg Fin.val h; simp [e] at this
  have he5 : ∀ j, e j ≠ 5 := by
    intro j h; have := congrArg Fin.val h; simp [e] at this; omega
  have he6 : ∀ j, e j ≠ 6 := by
    intro j h; have := congrArg Fin.val h; simp [e] at this; omega
  have heinj : ∀ j j', j ≠ j' → e j ≠ e j' := by
    intro j j' hjj h; apply hjj; have := congrArg Fin.val h; simp [e] at this; exact Fin.ext this
  have hw : ∀ j, ((![1, 1, 1, 1, 1, 2, t] : Fin 7 → ℕ) (e j)) = 1 := by
    intro j; fin_cases j <;> rfl
  have h50 : (5 : Fin 7) ≠ 0 := by decide
  have h60 : (6 : Fin 7) ≠ 0 := by decide
  have h56 : (5 : Fin 7) ≠ 6 := by decide
  exact ⟨{
    A := fun j => (M 0)ᵀ * M (e j)
    B := (M 0)ᵀ * M 5
    C := (M 0)ᵀ * M 6
    entA := fun j => hentN (e j)
    entB := hentN 5
    entC := hentN 6
    skewA := fun j => nf_skew M horth hanti (e j) (he0 j)
    skewB := nf_skew M horth hanti 5 h50
    skewC := nf_skew M horth hanti 6 h60
    sqA := fun j => by
      rw [nf_sq M horth hanti (e j) (he0 j), hw j]; simp
    sqB := by
      rw [nf_sq M horth hanti 5 h50]
      have : ((![1, 1, 1, 1, 1, 2, t] : Fin 7 → ℕ) 5) = 2 := rfl
      rw [this, ← neg_smul]; norm_num
    sqC := by
      rw [nf_sq M horth hanti 6 h60]
      have : ((![1, 1, 1, 1, 1, 2, t] : Fin 7 → ℕ) 6) = t := rfl
      rw [this, ← neg_smul]
    antiAA := fun j j' hjj =>
      nf_anti M horth hanti (e j) (e j') (he0 j) (he0 j') (heinj j j' hjj)
    antiAB := fun j => nf_anti M horth hanti (e j) 5 (he0 j) h50 (he5 j)
    antiAC := fun j => nf_anti M horth hanti (e j) 6 (he0 j) h60 (he6 j)
    antiBC := nf_anti M horth hanti 5 6 h50 h60 h56
    disjAA := fun j j' hjj => hdisjN (e j) (e j') (heinj j j' hjj)
    disjAB := fun j => hdisjN (e j) 5 (he5 j)
    disjAC := fun j => hdisjN (e j) 6 (he6 j)
    disjBC := hdisjN 5 6 h56 }⟩

end NormalForm

end OD2
