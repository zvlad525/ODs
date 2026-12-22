import Mathlib

/-!
# Sign rules for anticommuting matrices with square `-1`
-/

open Matrix

namespace OD4.TenVar

/-- `x` and `y` anticommute. -/
def AC {α : Type*} [Ring α] (x y : α) : Prop := x * y = -(y * x)

section Alg

variable {α : Type*} [Ring α] {x y z a b c d : α}

lemma AC.symm (h : AC x y) : AC y x := by
  unfold AC at *; rw [h, neg_neg]

lemma AC.mul_AC (h1 : AC x z) (h2 : AC y z) : Commute (x * y) z := by
  unfold AC at *
  show x * y * z = z * (x * y)
  rw [mul_assoc, h2, mul_neg, ← mul_assoc, h1, neg_mul, neg_neg, mul_assoc]

lemma AC.mul_comm' (h1 : AC x z) (h2 : Commute y z) : AC (x * y) z := by
  unfold AC at *
  rw [mul_assoc, h2.eq, ← mul_assoc, h1, neg_mul, mul_assoc]

lemma AC.comm_mul (h1 : Commute x z) (h2 : AC y z) : AC (x * y) z := by
  unfold AC at *
  rw [mul_assoc, h2, mul_neg, ← mul_assoc, h1.eq, mul_assoc]

/-- Three anticommuting elements with square `-1`. -/
structure Triple (a b c : α) : Prop where
  sa : a * a = -1
  sb : b * b = -1
  sc : c * c = -1
  ab : AC a b
  ac : AC a c
  bc : AC b c

namespace Triple

variable (h : Triple a b c)
include h

lemma sq : (a * b * c) * (a * b * c) = 1 := by
  have h1 : Commute (a * b) c := h.ac.mul_AC h.bc
  have h2 : (a * b) * (a * b) = -1 := by
    rw [mul_assoc, ← mul_assoc b, h.ab.symm, neg_mul, mul_neg, mul_assoc a, h.sb, mul_neg,
      mul_one, mul_neg, neg_neg, h.sa]
  calc (a * b * c) * (a * b * c) = (a * b) * (c * (a * b)) * c := by simp only [mul_assoc]
    _ = ((a * b) * (a * b)) * (c * c) := by rw [← h1.eq]; simp only [mul_assoc]
    _ = 1 := by rw [h2, h.sc, neg_mul_neg, one_mul]

lemma comm₁ : Commute (a * b * c) a := by
  have h1 : Commute (b * c) a := h.ab.symm.mul_AC h.ac.symm
  rw [mul_assoc]
  exact (Commute.refl a).mul_left h1

lemma comm₂ : Commute (a * b * c) b :=
  (h.ab.mul_comm' (Commute.refl b)).mul_AC h.bc.symm

lemma comm₃ : Commute (a * b * c) c :=
  (h.ac.mul_AC h.bc).mul_left (Commute.refl c)

lemma anti (h1 : AC a d) (h2 : AC b d) (h3 : AC c d) : AC (a * b * c) d :=
  AC.comm_mul (h1.mul_AC h2) h3

end Triple

end Alg

section Mat

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix that anticommutes with an invertible `h` with `h² = -1` has trace zero. -/
lemma trace_eq_zero_of_AC (h2 : IsUnit (2 : R)) {h U : Matrix ι ι R} (hh : h * h = -1)
    (hU : AC h U) : U.trace = 0 := by
  have e1 : h * U * h = U := by
    rw [hU, neg_mul, mul_assoc, hh, mul_neg, mul_one, neg_neg]
  have e2 : (h * U * h).trace = -U.trace := by
    rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc, hh, mul_neg, mul_one, Matrix.trace_neg]
  rw [e1] at e2
  have e3 : (2 : R) * U.trace = 0 := by linear_combination e2
  exact h2.mul_right_eq_zero.1 e3

lemma Triple.symm_mat {a b c : Matrix ι ι R} (h : Triple a b c) (ha : aᵀ = -a) (hb : bᵀ = -b)
    (hc : cᵀ = -c) : (a * b * c)ᵀ = a * b * c := by
  have h1 : Commute (b * c) a := h.ab.symm.mul_AC h.ac.symm
  rw [transpose_mul, transpose_mul, ha, hb, hc, neg_mul_neg, neg_mul, ← mul_assoc, h.bc.symm,
    neg_mul, neg_neg, h1.eq, ← mul_assoc]

end Mat

end OD4.TenVar
