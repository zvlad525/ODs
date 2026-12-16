import ODs.Basic

/-!
# The normal form lemma

Coefficient matrices `M p` (`p ∈ K`) of an orthogonal design with a variable `k0` of weight `1`
give the matrices `N p = (M k0)ᵀ * M p`: `N k0 = 1`, the `N p` have entries in `{0, 1, -1}` and
pairwise disjoint supports, the `N p` with `p ≠ k0` are skew, pairwise anticommute and have the
squares `-(w p) • 1`.  Conversely matrices with these properties are coefficient matrices.
-/

open Matrix Finset

namespace ODs

section Normal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*}

/-- a column of a signed permutation matrix has exactly one nonzero entry -/
lemma signed_perm_col {P : Matrix ι ι ℤ} (hP : Ent P) (h : Pᵀ * P = 1) (i : ι) :
    ∃ m, P m i ≠ 0 ∧ ∀ m', P m' i ≠ 0 → m' = m := by
  have h1 := mul_transpose_diag (X := Pᵀ) (fun j k => hP k j) i
  rw [transpose_transpose, h, one_apply_eq] at h1
  have h2 : (rowS Pᵀ i).card = 1 := by exact_mod_cast h1.symm
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp h2
  refine ⟨m, ?_, ?_⟩
  · have : m ∈ rowS Pᵀ i := by rw [hm]; exact mem_singleton_self m
    simpa using this
  · intro m' hm'
    have : m' ∈ rowS Pᵀ i := by simpa using hm'
    rw [hm] at this; simpa using this

omit [DecidableEq ι] in
lemma transpose_mul_apply_single {P X : Matrix ι ι ℤ} {i m : ι}
    (hm : ∀ m', P m' i ≠ 0 → m' = m) (j : ι) : (Pᵀ * X) i j = P m i * X m j := by
  rw [mul_apply, Finset.sum_eq_single m]
  · rfl
  · intro b _ hb
    have : P b i = 0 := by by_contra h; exact hb (hm b h)
    simp [transpose_apply, this]
  · intro h; exact absurd (mem_univ m) h

lemma ent_mul {x y : ℤ} (hx : x = 0 ∨ x = 1 ∨ x = -1) (hy : y = 0 ∨ y = 1 ∨ y = -1) :
    x * y = 0 ∨ x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp

/-- the normal form lemma, from the coefficient matrices to the normal form -/
theorem normal_form (M : K → Matrix ι ι ℤ) (w : K → ℤ) (k0 : K) (hw0 : w k0 = 1)
    (hent : ∀ p, Ent (M p)) (hdisj : ∀ p q, p ≠ q → ∀ i j, M p i j = 0 ∨ M q i j = 0)
    (hsq : ∀ p, M p * (M p)ᵀ = w p • (1 : Matrix ι ι ℤ))
    (hanti : ∀ p q, p ≠ q → M p * (M q)ᵀ + M q * (M p)ᵀ = 0) :
    (∀ p, Ent ((M k0)ᵀ * M p)) ∧
    (∀ p q, p ≠ q → ∀ i j, ((M k0)ᵀ * M p) i j = 0 ∨ ((M k0)ᵀ * M q) i j = 0) ∧
    (M k0)ᵀ * M k0 = 1 ∧
    (∀ p, p ≠ k0 → ((M k0)ᵀ * M p)ᵀ = -((M k0)ᵀ * M p)) ∧
    (∀ p q, p ≠ k0 → q ≠ k0 → p ≠ q →
      ((M k0)ᵀ * M p) * ((M k0)ᵀ * M q) = -(((M k0)ᵀ * M q) * ((M k0)ᵀ * M p))) ∧
    (∀ p, p ≠ k0 → ((M k0)ᵀ * M p) * ((M k0)ᵀ * M p) = -(w p • (1 : Matrix ι ι ℤ))) := by
  set P := M k0 with hPdef
  have hPP : P * Pᵀ = 1 := by rw [hPdef, hsq k0, hw0, one_smul]
  have hPtP : Pᵀ * P = 1 := mul_eq_one_comm.mp hPP
  -- the conjugation identity
  have hconj : ∀ X Y : Matrix ι ι ℤ, (Pᵀ * X) * (Pᵀ * Y)ᵀ = Pᵀ * (X * Yᵀ) * P := by
    intro X Y
    rw [transpose_mul, transpose_transpose]
    simp only [Matrix.mul_assoc]
  set N : K → Matrix ι ι ℤ := fun p => Pᵀ * M p with hN
  have hN0 : N k0 = 1 := hPtP
  have hNN : ∀ p, N p * (N p)ᵀ = w p • (1 : Matrix ι ι ℤ) := by
    intro p
    simp only [hN]
    rw [hconj, hsq p, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPtP]
  have hNa : ∀ p q, p ≠ q → N p * (N q)ᵀ + N q * (N p)ᵀ = 0 := by
    intro p q hpq
    simp only [hN]
    rw [hconj, hconj, ← Matrix.add_mul, ← Matrix.mul_add, hanti p q hpq, Matrix.mul_zero,
      Matrix.zero_mul]
  have hsk : ∀ p, p ≠ k0 → (N p)ᵀ = -N p := by
    intro p hp
    have h := hNa p k0 hp
    rw [hN0, transpose_one, Matrix.mul_one, Matrix.one_mul] at h
    exact eq_neg_of_add_eq_zero_right h
  refine ⟨?_, ?_, hPtP, hsk, ?_, ?_⟩
  · intro p i j
    obtain ⟨m, -, hm⟩ := signed_perm_col (hent k0) hPtP i
    rw [transpose_mul_apply_single hm]
    exact ent_mul (hent k0 m i) (hent p m j)
  · intro p q hpq i j
    obtain ⟨m, -, hm⟩ := signed_perm_col (hent k0) hPtP i
    rw [transpose_mul_apply_single hm, transpose_mul_apply_single hm]
    rcases hdisj p q hpq m j with h | h
    · left; rw [h, mul_zero]
    · right; rw [h, mul_zero]
  · intro p q hp hq hpq
    have h := hNa p q hpq
    rw [hsk p hp, hsk q hq, Matrix.mul_neg, Matrix.mul_neg] at h
    change N p * N q = -(N q * N p)
    rw [← neg_add, neg_eq_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  · intro p hp
    have h := hNN p
    rw [hsk p hp, Matrix.mul_neg] at h
    change N p * N p = -(w p • (1 : Matrix ι ι ℤ))
    rw [← h, neg_neg]

/-- the normal form lemma, from the normal form back to the coefficient matrices -/
theorem coeff_of_normal [DecidableEq K] (N : K → Matrix ι ι ℤ) (w : K → ℤ) (k0 : K)
    (hw0 : w k0 = 1) (h1 : N k0 = 1) (hsk : ∀ p, p ≠ k0 → (N p)ᵀ = -N p)
    (hac : ∀ p q, p ≠ k0 → q ≠ k0 → p ≠ q → N p * N q = -(N q * N p))
    (hsq : ∀ p, p ≠ k0 → N p * N p = -(w p • (1 : Matrix ι ι ℤ))) :
    (∀ p, N p * (N p)ᵀ = w p • (1 : Matrix ι ι ℤ)) ∧
    (∀ p q, p ≠ q → N p * (N q)ᵀ + N q * (N p)ᵀ = 0) := by
  constructor
  · intro p
    by_cases hp : p = k0
    · subst hp; rw [h1, hw0, transpose_one, Matrix.mul_one, one_smul]
    · rw [hsk p hp, Matrix.mul_neg, hsq p hp, neg_neg]
  · intro p q hpq
    by_cases hp : p = k0
    · subst hp
      have hq : q ≠ p := Ne.symm hpq
      rw [h1, transpose_one, Matrix.one_mul, Matrix.mul_one, hsk q hq, neg_add_cancel]
    · by_cases hq : q = k0
      · subst hq
        rw [h1, transpose_one, Matrix.one_mul, Matrix.mul_one, hsk p hp, add_neg_cancel]
      · rw [hsk p hp, hsk q hq, Matrix.mul_neg, Matrix.mul_neg, hac p q hp hq hpq, neg_neg,
          add_neg_cancel]

end Normal

end ODs
