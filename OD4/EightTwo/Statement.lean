import OD4.EightTwo.Final

/-!
# Existence of designs with eight (or `8q+8`) ones and two more weights

`IsOD n u s M` (from `OD3/Statement.lean`): `M 0, ..., M (u-1)` are the coefficient matrices of an orthogonal
design `OD(n; s 0, ..., s (u-1))`. Here `HasEight q s t` says that for some odd `k` there is an orthogonal design of
order `2 * 16^(q+1) * k` and type `(1_{8q+8}, s, t)`. For `q = 0` the order is `32 k`.

The hypotheses allow `x = y = 0` or `d = 0`; then a weight is `0` and its coefficient matrix is zero.
-/

open Matrix OD3.Statement

namespace OD4.EightTwo

/-- (a), (c): `N = x² + 2y²`, type `(1_{8q+8}, d²N, 2e²N)` -/
theorem exists_two (q : ℕ) (x y : ℤ) (d e s t : ℕ) (hs : (s : ℤ) = d ^ 2 * (x ^ 2 + 2 * y ^ 2))
    (ht : (t : ℤ) = 2 * e ^ 2 * (x ^ 2 + 2 * y ^ 2)) : HasEight q s t := by
  exact exists_two_all q x y d e s t hs ht

/-- (b), (c): `N = x² + y²`, type `(1_{8q+8}, d²N, e²N)` -/
theorem exists_one (q : ℕ) (x y : ℤ) (d e s t : ℕ) (hs : (s : ℤ) = d ^ 2 * (x ^ 2 + y ^ 2))
    (ht : (t : ℤ) = e ^ 2 * (x ^ 2 + y ^ 2)) : HasEight q s t := by
  exact exists_one_all q x y d e s t hs ht

/-- (d): the two cases as one condition on the weights -/
theorem exists_of_weights (q s t : ℕ) (hs : 0 < s) (ht : 0 < t)
    (h : ((∃ z : ℕ, s * t = z ^ 2) ∧ ∃ x y : ℕ, s = x ^ 2 + y ^ 2) ∨
      ((∃ z : ℕ, s * t = 2 * z ^ 2) ∧ ∃ x y : ℕ, s = x ^ 2 + 2 * y ^ 2)) : HasEight q s t := by
  exact exists_weights q s t hs ht h

/-- (e): there is an `OD(96; 1_8, 3, 6)` -/
theorem od96 : ∃ M : Fin 10 → Matrix (Fin 96) (Fin 96) ℤ, IsOD 96 10 (ty 0 3 6) M := by
  exact od96_all

end OD4.EightTwo
