import ODs.Six.Blocks5
import ODs.Sub

/-!
# Restriction to a closed set of coordinates

If `S` is a union of blocks and `C` has no nonzero entry in a row of `S` and a column outside `S`,
then the submatrices on `S` form a (3,3)-family of order `|S|`.
-/

open Matrix Finset

namespace ODs
namespace FamR

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Fam5 ι)

omit [DecidableEq ι] in
lemma restr_mul {S : Finset ι} {X : Matrix ι ι ℤ} (hX : ∀ j ∈ S, ∀ m ∉ S, X j m = 0)
    (Y : Matrix ι ι ℤ) : sub (X * Y) S S = sub X S S * sub Y S S :=
  sub_mul_eq X Y S S S (fun j hj _ _ m hm => by rw [hX j hj m hm, zero_mul])

/-- the restriction of a (3,3)-family to a closed union of blocks -/
def restrict (S : Finset ι) (hS : F.IsUnion S) (hC : ∀ j ∈ S, ∀ k ∉ S, F.C j k = 0) :
    FamR 5 S where
  A i := sub (F.A i) S S
  B := sub F.B S S
  C := sub F.C S S
  entA i j k := F.entA i j k
  entB j k := F.entB j k
  entC j k := F.entC j k
  skA i := sub_transpose_of_skew (F.skA i) S S
  skB := sub_transpose_of_skew F.skB S S
  skC := sub_transpose_of_skew F.skC S S
  acAA i l h := by
    rw [← restr_mul (fun j hj m hm => F.A_zero_cross hS i hj hm),
      ← restr_mul (fun j hj m hm => F.A_zero_cross hS l hj hm), F.acAA i l h, sub_neg]
  acAB i := by
    rw [← restr_mul (fun j hj m hm => F.A_zero_cross hS i hj hm),
      ← restr_mul (fun j hj m hm => F.B_zero_cross hS hj hm), F.acAB i, sub_neg]
  acAC i := by
    rw [← restr_mul (fun j hj m hm => F.A_zero_cross hS i hj hm),
      ← restr_mul (fun j hj m hm => hC j hj m hm), F.acAC i, sub_neg]
  acBC := by
    rw [← restr_mul (fun j hj m hm => F.B_zero_cross hS hj hm),
      ← restr_mul (fun j hj m hm => hC j hj m hm), F.acBC, sub_neg]
  sqA i := by
    rw [← restr_mul (fun j hj m hm => F.A_zero_cross hS i hj hm), F.sqA i, sub_neg, sub_one]
  sqB := by
    rw [← restr_mul (fun j hj m hm => F.B_zero_cross hS hj hm), F.sqB, sub_smul_one]
  sqC := by
    rw [← restr_mul (fun j hj m hm => hC j hj m hm), F.sqC, sub_smul_one]
  dAA i l h j k := F.dAA i l h j k
  dAB i j k := F.dAB i j k
  dAC i j k := F.dAC i j k
  dBC j k := F.dBC j k

omit [Fintype ι] [DecidableEq ι] in
lemma card_restrict (S : Finset ι) : Fintype.card S = S.card := Fintype.card_coe S

end FamR
end ODs
