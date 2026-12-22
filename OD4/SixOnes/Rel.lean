import OD4.FiveQ.FormRel

/-!
# Products of anticommuting elements

In a ring let `a, b, c, d, f` anticommute pairwise with the squares `-1`. Put `w = a b c d`, `J = a b`, `P = a b f`. For an element
`C` that anticommutes with all five put `X = b c C`. Every relation is proved by sorting the factors of all products.
-/

namespace OD4.SixOnes

open OD4.FiveQ (swap_left sq_left)

/-- five anticommuting elements with the square `-1` -/
structure A5 {R : Type*} [Ring R] (a b c d f : R) : Prop where
  aa : a * a = -1
  bb : b * b = -1
  cc : c * c = -1
  dd : d * d = -1
  ff : f * f = -1
  ba : b * a = -(a * b)
  ca : c * a = -(a * c)
  da : d * a = -(a * d)
  fa : f * a = -(a * f)
  cb : c * b = -(b * c)
  db : d * b = -(b * d)
  fb : f * b = -(b * f)
  dc : d * c = -(c * d)
  fc : f * c = -(c * f)
  fd : f * d = -(d * f)

/-- `C` anticommutes with the five elements -/
structure An {R : Type*} [Ring R] (a b c d f C : R) : Prop where
  Ca : C * a = -(a * C)
  Cb : C * b = -(b * C)
  Cc : C * c = -(c * C)
  Cd : C * d = -(d * C)
  Cf : C * f = -(f * C)

variable {R : Type*} [Ring R] {a b c d f C D : R}

/-- sort the factors of all products of `a, b, c, d, f` -/
macro "sort5" h:ident : tactic => `(tactic| (
  simp only [mul_assoc, mul_neg, neg_mul, neg_neg, mul_one, one_mul,
    ($h).aa, ($h).bb, ($h).cc, ($h).dd, ($h).ff, ($h).ba, ($h).ca, ($h).da, ($h).fa, ($h).cb, ($h).db, ($h).fb,
    ($h).dc, ($h).fc, ($h).fd, sq_left ($h).aa, sq_left ($h).bb, sq_left ($h).cc, sq_left ($h).dd, sq_left ($h).ff,
    swap_left ($h).ba, swap_left ($h).ca, swap_left ($h).da, swap_left ($h).fa, swap_left ($h).cb,
    swap_left ($h).db, swap_left ($h).fb, swap_left ($h).dc, swap_left ($h).fc, swap_left ($h).fd]))

/-- the same with one more element -/
macro "sort5" h:ident "with" k:ident : tactic => `(tactic| (
  simp only [mul_assoc, mul_neg, neg_mul, neg_neg, mul_one, one_mul,
    ($h).aa, ($h).bb, ($h).cc, ($h).dd, ($h).ff, ($h).ba, ($h).ca, ($h).da, ($h).fa, ($h).cb, ($h).db, ($h).fb,
    ($h).dc, ($h).fc, ($h).fd, sq_left ($h).aa, sq_left ($h).bb, sq_left ($h).cc, sq_left ($h).dd, sq_left ($h).ff,
    swap_left ($h).ba, swap_left ($h).ca, swap_left ($h).da, swap_left ($h).fa, swap_left ($h).cb,
    swap_left ($h).db, swap_left ($h).fb, swap_left ($h).dc, swap_left ($h).fc, swap_left ($h).fd,
    ($k).Ca, ($k).Cb, ($k).Cc, ($k).Cd, ($k).Cf, swap_left ($k).Ca, swap_left ($k).Cb, swap_left ($k).Cc,
    swap_left ($k).Cd, swap_left ($k).Cf]))

theorem A5.w_sq (h : A5 a b c d f) : (a * b * c * d) * (a * b * c * d) = 1 := by sort5 h
theorem A5.P_sq (h : A5 a b c d f) : (a * b * f) * (a * b * f) = 1 := by sort5 h
theorem A5.J_sq (h : A5 a b c d f) : (a * b) * (a * b) = -1 := by sort5 h
theorem A5.bc_sq (h : A5 a b c d f) : (b * c) * (b * c) = -1 := by sort5 h
theorem A5.w_P (h : A5 a b c d f) : (a * b * c * d) * (a * b * f) = (a * b * f) * (a * b * c * d) := by sort5 h
theorem A5.J_P (h : A5 a b c d f) : (a * b) * (a * b * f) = (a * b * f) * (a * b) := by sort5 h
theorem A5.J_w (h : A5 a b c d f) : (a * b) * (a * b * c * d) = (a * b * c * d) * (a * b) := by sort5 h
theorem A5.bc_P (h : A5 a b c d f) : (b * c) * (a * b * f) = -((a * b * f) * (b * c)) := by sort5 h
theorem A5.bc_w (h : A5 a b c d f) : (b * c) * (a * b * c * d) = (a * b * c * d) * (b * c) := by sort5 h
theorem A5.a_w (h : A5 a b c d f) : a * (a * b * c * d) = -((a * b * c * d) * a) := by sort5 h

/-- the values of the reversed products -/
theorem A5.w_rev (h : A5 a b c d f) : d * (c * (b * a)) = a * b * c * d := by sort5 h
theorem A5.P_rev (h : A5 a b c d f) : f * (b * a) = -(a * b * f) := by sort5 h

theorem An.X_P (k : An a b c d f C) (h : A5 a b c d f) : (b * c * C) * (a * b * f) = (a * b * f) * (b * c * C) := by
  sort5 h with k
theorem An.X_w (k : An a b c d f C) (h : A5 a b c d f) :
    (b * c * C) * (a * b * c * d) = (a * b * c * d) * (b * c * C) := by sort5 h with k
theorem An.X_J (k : An a b c d f C) (h : A5 a b c d f) : (b * c * C) * (a * b) = -((a * b) * (b * c * C)) := by
  sort5 h with k
theorem An.X_rev (k : An a b c d f C) (h : A5 a b c d f) : C * (c * b) = -(b * c * C) := by sort5 h with k
/-- the product of two such elements -/
theorem An.X_X (k : An a b c d f C) (h : A5 a b c d f) : (b * c * C) * (b * c * D) = -(C * D) := by sort5 h with k

end OD4.SixOnes
