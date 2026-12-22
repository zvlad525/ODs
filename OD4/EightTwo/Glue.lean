import OD4.EightTwo.Matrices

/-!
# Products of block matrices whose blocks are multiples of the cells

`H r s` is the cell between the planes `r` and `s`. If `H r s * (H t s)ᵀ = c r s t • H r t`, then the product of two
block matrices `blk H p`, `blk H q` is again such a matrix, `blk H (comp c p q)`.
-/

open Matrix Finset
open scoped Kronecker

namespace OD4.EightTwo

/-- the pattern of the product -/
def comp (c : Fin 6 → Fin 6 → Fin 6 → ℤ) (p q : Matrix (Fin 6) (Fin 6) ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun r t => ∑ s, p r s * q t s * c r s t

section

variable {H : Fin 6 → Fin 6 → Matrix (Fin 8) (Fin 8) ℤ} {c : Fin 6 → Fin 6 → Fin 6 → ℤ}

lemma blk_mul_transpose (hH : ∀ r s t, H r s * (H t s)ᵀ = c r s t • H r t)
    (p q : Matrix (Fin 6) (Fin 6) ℤ) : blk H p * (blk H q)ᵀ = blk H (comp c p q) := by
  ext ⟨r, a⟩ ⟨t, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  show ∑ s, ∑ x, (p r s * H r s a x) * (q t s * H t s b x) = (∑ s, p r s * q t s * c r s t) * H r t a b
  rw [Finset.sum_mul]
  refine sum_congr rfl fun s _ => ?_
  have h := congrFun (congrFun (hH r s t) a) b
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [transpose_apply] at h
  rw [mul_assoc (p r s * q t s), ← h, mul_sum]
  exact sum_congr rfl fun x _ => by ring

lemma blk_add (p q : Matrix (Fin 6) (Fin 6) ℤ) : blk H (p + q) = blk H p + blk H q := by
  ext i j
  show (p i.1 j.1 + q i.1 j.1) * _ = p i.1 j.1 * _ + q i.1 j.1 * _
  ring

lemma blk_zero : blk H 0 = 0 := by
  ext i j
  show (0 : ℤ) * _ = 0
  ring

lemma blk_scalar (hH : ∀ r, H r r = 1) (n : ℤ) : blk H (n • 1) = n • 1 := by
  ext ⟨r, a⟩ ⟨t, b⟩
  show (n * (1 : Matrix (Fin 6) (Fin 6) ℤ) r t) * H r t a b = n * (1 : Matrix Ix Ix ℤ) (r, a) (t, b)
  by_cases h : r = t
  · subst h
    rw [hH, one_apply_eq, mul_one]
    simp [one_apply, Prod.ext_iff]
  · rw [one_apply_ne h, one_apply_ne (fun hc => h (congrArg Prod.fst hc))]
    ring

lemma diagF_mul_blk {F : Fin 6 → Fin 7 → Matrix (Fin 8) (Fin 8) ℤ}
    (hF : ∀ i r s, F r i * H r s = H r s * F s i) (i : Fin 7) (p : Matrix (Fin 6) (Fin 6) ℤ) :
    diagF F i * blk H p = blk H p * diagF F i := by
  ext ⟨r, a⟩ ⟨t, b⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  show ∑ s, ∑ x, (if r = s then F r i a x else 0) * (p s t * H s t x b) =
    ∑ s, ∑ x, (p r s * H r s a x) * (if s = t then F s i x b else 0)
  rw [sum_eq_single r, sum_eq_single t]
  · simp only [if_pos]
    have h := congrFun (congrFun (hF i r t) a) b
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    calc ∑ x, F r i a x * (p r t * H r t x b) = p r t * ∑ x, F r i a x * H r t x b := by
          rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      _ = p r t * ∑ x, H r t a x * F t i x b := by rw [h]
      _ = _ := by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  · intro s _ hs
    simp [hs]
  · simp
  · intro s _ hs
    simp [Ne.symm hs]
  · simp

end

/-! ## The matrices `A ⊗ a + B ⊗ b` -/

section

variable {H : Fin 6 → Fin 6 → Matrix (Fin 8) (Fin 8) ℤ} {c : Fin 6 → Fin 6 → Fin 6 → ℤ} {v : ℕ}
  (a b : Matrix (Fin v) (Fin v) ℤ)

def Gm (H : Fin 6 → Fin 6 → Matrix (Fin 8) (Fin 8) ℤ) (p q : Matrix (Fin 6) (Fin 6) ℤ) :
    Matrix (Ix × Fin v) (Ix × Fin v) ℤ :=
  blk H p ⊗ₖ a + blk H q ⊗ₖ b

lemma Gm_mul (hH : ∀ r s t, H r s * (H t s)ᵀ = c r s t • H r t) (ha : aᵀ = a) (hb : bᵀ = b)
    (p q p' q' : Matrix (Fin 6) (Fin 6) ℤ) :
    Gm a b H p q * (Gm a b H p' q')ᵀ = blk H (comp c p p') ⊗ₖ (a * a) + blk H (comp c p q') ⊗ₖ (a * b) +
      (blk H (comp c q p') ⊗ₖ (b * a) + blk H (comp c q q') ⊗ₖ (b * b)) := by
  simp only [Gm, transpose_add, ← kroneckerMap_transpose, ha, hb, Matrix.add_mul, Matrix.mul_add,
    ← mul_kronecker_mul, blk_mul_transpose hH]
  abel

/-- the sum `G G'ᵀ + G' Gᵀ` -/
lemma Gm_sym (hH : ∀ r s t, H r s * (H t s)ᵀ = c r s t • H r t) (ha : aᵀ = a) (hb : bᵀ = b)
    (hab : a * b = b * a) (p q p' q' : Matrix (Fin 6) (Fin 6) ℤ) :
    Gm a b H p q * (Gm a b H p' q')ᵀ + Gm a b H p' q' * (Gm a b H p q)ᵀ =
      blk H (comp c p p' + comp c p' p) ⊗ₖ (a * a) + blk H (comp c q q' + comp c q' q) ⊗ₖ (b * b) +
      blk H (comp c p q' + comp c q' p + (comp c q p' + comp c p' q)) ⊗ₖ (a * b) := by
  rw [Gm_mul a b hH ha hb, Gm_mul a b hH ha hb, ← hab]
  simp only [blk_add, add_kronecker]
  abel

end

end OD4.EightTwo
