import OD3.Lattice.Eidem

/-!
# Rational families and the normal form (the normalization lemma, from a design to matrices)

`RatFam N s u`: the rational matrices `N 1, …, N u` are skew, any two of them anticommute, and
`N i * N i = -(s i) I`.
-/

open Matrix

namespace OD3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `N 1, …, N u` are skew rational matrices, any two of which anticommute, with
`N i * N i = -(s i) I`. -/
structure RatFam (N : ℕ → Matrix ι ι ℚ) (s : ℕ → ℕ) (u : ℕ) : Prop where
  skew : ∀ i, 1 ≤ i → i ≤ u → (N i)ᵀ = -N i
  sq : ∀ i, 1 ≤ i → i ≤ u → N i * N i = -((s i : ℕ) : ℚ) • (1 : Matrix ι ι ℚ)
  anti : ∀ i j, 1 ≤ i → i ≤ u → 1 ≤ j → j ≤ u → i ≠ j → N i * N j = -(N j * N i)

lemma RatFam.congr_weights {N : ℕ → Matrix ι ι ℚ} {s s' : ℕ → ℕ} {u : ℕ} (h : RatFam N s u)
    (hs : ∀ i, 1 ≤ i → i ≤ u → s i = s' i) : RatFam N s' u :=
  ⟨h.skew, fun i h1 h2 => by rw [← hs i h1 h2]; exact h.sq i h1 h2, h.anti⟩

lemma RatFam.mono {N : ℕ → Matrix ι ι ℚ} {s : ℕ → ℕ} {u : ℕ} (h : RatFam N s u) {u' : ℕ}
    (hu : u' ≤ u) : RatFam N s u' :=
  ⟨fun i h1 h2 => h.skew i h1 (le_trans h2 hu), fun i h1 h2 => h.sq i h1 (le_trans h2 hu),
    fun i j h1 h2 h3 h4 h5 => h.anti i j h1 (le_trans h2 hu) h3 (le_trans h4 hu) h5⟩

section NormalForm

variable {n u : ℕ} (s : Fin (u + 1) → ℕ) (M : Fin (u + 1) → Matrix (Fin n) (Fin n) ℤ)
  (horth : ∀ i, M i * (M i)ᵀ = ((s i : ℕ) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))
  (hanti : ∀ i i', i ≠ i' → M i * (M i')ᵀ + M i' * (M i)ᵀ = 0)
  (hs0 : s 0 = 1)

include horth hs0 in
lemma nfg_P' : (M 0)ᵀ * M 0 = 1 := by
  have h := horth 0
  rw [hs0] at h
  simp only [Nat.cast_one, one_smul] at h
  exact mul_eq_one_comm.mp h

lemma nfg_NNt (i i' : Fin (u + 1)) :
    ((M 0)ᵀ * M i) * ((M 0)ᵀ * M i')ᵀ = (M 0)ᵀ * (M i * (M i')ᵀ) * M 0 := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

include horth hanti hs0 in
lemma nfg_skew (i : Fin (u + 1)) (hi : i ≠ 0) : ((M 0)ᵀ * M i)ᵀ = -((M 0)ᵀ * M i) := by
  have h := hanti i 0 hi
  have h2 : (M 0)ᵀ * (M i * (M 0)ᵀ + M 0 * (M i)ᵀ) * M 0 = 0 := by rw [h]; simp
  have hP' := nfg_P' s M horth hs0
  rw [Matrix.mul_add, Matrix.add_mul] at h2
  have e1 : (M 0)ᵀ * (M i * (M 0)ᵀ) * M 0 = (M 0)ᵀ * M i := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hP', Matrix.mul_one]
  have e2 : (M 0)ᵀ * (M 0 * (M i)ᵀ) * M 0 = ((M 0)ᵀ * M i)ᵀ := by
    rw [← Matrix.mul_assoc, hP', Matrix.one_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [e1, e2] at h2
  rw [eq_neg_iff_add_eq_zero, add_comm, h2]

include horth hanti hs0 in
lemma nfg_sq (i : Fin (u + 1)) (hi : i ≠ 0) :
    ((M 0)ᵀ * M i) * ((M 0)ᵀ * M i) = -(((s i : ℕ) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
  have hs := nfg_skew s M horth hanti hs0 i hi
  have h := nfg_NNt M i i
  rw [hs, horth i, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, nfg_P' s M horth hs0,
    Matrix.mul_neg] at h
  rw [← h, neg_neg]

include horth hanti hs0 in
lemma nfg_anti (i i' : Fin (u + 1)) (hi : i ≠ 0) (hi' : i' ≠ 0) (hii : i ≠ i') :
    ((M 0)ᵀ * M i) * ((M 0)ᵀ * M i') = -(((M 0)ᵀ * M i') * ((M 0)ᵀ * M i)) := by
  have h1 := nfg_NNt M i i'
  have h2 := nfg_NNt M i' i
  rw [nfg_skew s M horth hanti hs0 i' hi', Matrix.mul_neg] at h1
  rw [nfg_skew s M horth hanti hs0 i hi, Matrix.mul_neg] at h2
  have h3 : (M 0)ᵀ * (M i * (M i')ᵀ) * M 0 + (M 0)ᵀ * (M i' * (M i)ᵀ) * M 0 = 0 := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, hanti i i' hii]; simp
  rw [← h1, ← h2] at h3
  rw [eq_neg_iff_add_eq_zero]
  have h4 := congrArg Neg.neg h3
  rw [neg_add, neg_neg, neg_neg, neg_zero] at h4
  exact h4

end NormalForm

/-- The normalization lemma, the direction from a design to rational matrices: for the coefficient
matrices `M 0, …, M u` of an `OD(n; 1, s_1, …, s_u)` the matrices `N i = (M 0)ᵀ M i` are a
rational family with integer entries. -/
theorem normal_form_gen {n u : ℕ} (s : Fin (u + 1) → ℕ)
    (M : Fin (u + 1) → Matrix (Fin n) (Fin n) ℤ)
    (_hent : ∀ i j k, M i j k = 0 ∨ M i j k = 1 ∨ M i j k = -1)
    (_hdisj : ∀ i i', i ≠ i' → ∀ j k, M i j k = 0 ∨ M i' j k = 0)
    (horth : ∀ i, M i * (M i)ᵀ = ((s i : ℕ) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hanti : ∀ i i', i ≠ i' → M i * (M i')ᵀ + M i' * (M i)ᵀ = 0)
    (hs0 : s 0 = 1) :
    ∃ N : ℕ → Matrix (Fin n) (Fin n) ℚ,
      RatFam N (fun i => if h : i < u + 1 then s ⟨i, h⟩ else 0) u ∧
      ∀ i a b, ∃ z : ℤ, N i a b = z := by
  let f := (Int.castRingHom ℚ).mapMatrix (m := Fin n)
  let NZ : ℕ → Matrix (Fin n) (Fin n) ℤ := fun i =>
    if h : i < u + 1 then (M 0)ᵀ * M ⟨i, h⟩ else 0
  have hne : ∀ i (h : i < u + 1), 1 ≤ i → (⟨i, h⟩ : Fin (u + 1)) ≠ 0 := by
    intro i h hi e
    have := congrArg Fin.val e
    simp at this; omega
  refine ⟨fun i => f (NZ i), ⟨?_, ?_, ?_⟩, fun i a b => ⟨NZ i a b, rfl⟩⟩
  · intro i hi1 hi2
    have hlt : i < u + 1 := by omega
    simp only [NZ, dif_pos hlt]
    rw [← map_neg, ← nfg_skew s M horth hanti hs0 ⟨i, hlt⟩ (hne i hlt hi1)]
    ext a b; rfl
  · intro i hi1 hi2
    have hlt : i < u + 1 := by omega
    simp only [NZ, dif_pos hlt]
    rw [← map_mul, nfg_sq s M horth hanti hs0 ⟨i, hlt⟩ (hne i hlt hi1)]
    ext a b
    simp only [f, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  · intro i j hi1 hi2 hj1 hj2 hij
    have hlt : i < u + 1 := by omega
    have hlt' : j < u + 1 := by omega
    simp only [NZ, dif_pos hlt, dif_pos hlt']
    rw [← map_mul, ← map_mul, ← map_neg,
      nfg_anti s M horth hanti hs0 ⟨i, hlt⟩ ⟨j, hlt'⟩ (hne i hlt hi1) (hne j hlt' hj1)
        (fun e => hij (congrArg Fin.val e))]

end OD3
