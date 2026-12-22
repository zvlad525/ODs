import Mathlib

/-!
# Products of anticommuting elements: the relations for `w`, `u`, `Y`, `X`

In a ring let `a, b, c, d, B, C` anticommute pairwise, `a² = b² = c² = d² = -1`, `B² = -2`. Put
`w = a b c d`, `u = a (b + c)`, `Y = u B`, `X = b c C`. Then `w² = 1`, `u² = -2`, `Y² = 4`, `X² = -C²`; the
elements `w, Y` commute with each other and with `u` and `X`; `b c` anticommutes with `Y` and commutes
with `w`; `a` anticommutes with `w`. Every relation is proved by sorting the factors of all products.
-/

namespace OD4.FiveQ

/-- six pairwise anticommuting elements with the squares of a normal form -/
structure Anti6 {R : Type*} [Ring R] (a b c d B C : R) : Prop where
  aa : a * a = -1
  bb : b * b = -1
  cc : c * c = -1
  dd : d * d = -1
  BB : B * B = -(1 + 1)
  ba : b * a = -(a * b)
  ca : c * a = -(a * c)
  da : d * a = -(a * d)
  cb : c * b = -(b * c)
  db : d * b = -(b * d)
  dc : d * c = -(c * d)
  Ba : B * a = -(a * B)
  Bb : B * b = -(b * B)
  Bc : B * c = -(c * B)
  Bd : B * d = -(d * B)
  Ca : C * a = -(a * C)
  Cb : C * b = -(b * C)
  Cc : C * c = -(c * C)
  Cd : C * d = -(d * C)
  CB : C * B = -(B * C)

lemma swap_left {R : Type*} [Ring R] {x y : R} (h : y * x = -(x * y)) (z : R) :
    y * (x * z) = -(x * (y * z)) := by rw [← mul_assoc, h, neg_mul, mul_assoc]

lemma sq_left {R : Type*} [Ring R] {x v : R} (h : x * x = v) (z : R) : x * (x * z) = v * z := by
  rw [← mul_assoc, h]

variable {R : Type*} [Ring R] {a b c d B C : R}

/-- sort the factors of all products -/
macro "sort6" h:ident : tactic => `(tactic| (
  simp only [mul_assoc, mul_add, add_mul, mul_neg, neg_mul, neg_neg, mul_one, one_mul, neg_add,
    ($h).aa, ($h).bb, ($h).cc, ($h).dd, ($h).BB, ($h).ba, ($h).ca, ($h).da, ($h).cb, ($h).db,
    ($h).dc, ($h).Ba, ($h).Bb, ($h).Bc, ($h).Bd, ($h).Ca, ($h).Cb, ($h).Cc, ($h).Cd, ($h).CB,
    sq_left ($h).aa, sq_left ($h).bb, sq_left ($h).cc, sq_left ($h).dd, sq_left ($h).BB,
    swap_left ($h).ba, swap_left ($h).ca, swap_left ($h).da, swap_left ($h).cb,
    swap_left ($h).db, swap_left ($h).dc, swap_left ($h).Ba, swap_left ($h).Bb,
    swap_left ($h).Bc, swap_left ($h).Bd, swap_left ($h).Ca, swap_left ($h).Cb,
    swap_left ($h).Cc, swap_left ($h).Cd, swap_left ($h).CB]
  try abel))

theorem Anti6.w_sq (h : Anti6 a b c d B C) : (a * b * c * d) * (a * b * c * d) = 1 := by sort6 h

theorem Anti6.u_sq (h : Anti6 a b c d B C) :
    (a * (b + c)) * (a * (b + c)) = -(1 + 1) := by sort6 h

theorem Anti6.Y_sq (h : Anti6 a b c d B C) :
    (a * (b + c) * B) * (a * (b + c) * B) = 1 + 1 + (1 + 1) := by sort6 h

theorem Anti6.X_sq (h : Anti6 a b c d B C) : (b * c * C) * (b * c * C) = -(C * C) := by sort6 h

theorem Anti6.w_Y (h : Anti6 a b c d B C) :
    (a * (b + c) * B) * (a * b * c * d) = (a * b * c * d) * (a * (b + c) * B) := by sort6 h

theorem Anti6.u_w (h : Anti6 a b c d B C) :
    (a * (b + c)) * (a * b * c * d) = (a * b * c * d) * (a * (b + c)) := by sort6 h

theorem Anti6.u_Y (h : Anti6 a b c d B C) :
    (a * (b + c)) * (a * (b + c) * B) = (a * (b + c) * B) * (a * (b + c)) := by sort6 h

theorem Anti6.X_w (h : Anti6 a b c d B C) :
    (b * c * C) * (a * b * c * d) = (a * b * c * d) * (b * c * C) := by sort6 h

theorem Anti6.X_Y (h : Anti6 a b c d B C) :
    (b * c * C) * (a * (b + c) * B) = (a * (b + c) * B) * (b * c * C) := by sort6 h

theorem Anti6.bc_Y (h : Anti6 a b c d B C) :
    (b * c) * (a * (b + c) * B) = -((a * (b + c) * B) * (b * c)) := by sort6 h

theorem Anti6.bc_w (h : Anti6 a b c d B C) :
    (b * c) * (a * b * c * d) = (a * b * c * d) * (b * c) := by sort6 h

theorem Anti6.bc_sq (h : Anti6 a b c d B C) : (b * c) * (b * c) = -1 := by sort6 h

theorem Anti6.a_w (h : Anti6 a b c d B C) :
    a * (a * b * c * d) = -((a * b * c * d) * a) := by sort6 h

/-- the values of the reversed products (these are the transposes, up to sign, for skew matrices) -/
theorem Anti6.w_rev (h : Anti6 a b c d B C) : d * (c * (b * a)) = a * b * c * d := by sort6 h

theorem Anti6.u_rev (h : Anti6 a b c d B C) : (b + c) * a = -(a * (b + c)) := by sort6 h

theorem Anti6.Y_rev (h : Anti6 a b c d B C) : B * ((b + c) * a) = -(a * (b + c) * B) := by sort6 h

theorem Anti6.X_rev (h : Anti6 a b c d B C) : C * (c * b) = -(b * c * C) := by sort6 h

end OD4.FiveQ
