import OD4.Ratio.Quat

/-!
# Group ring elements given by the list of their support

`ofList L` is the function with the value `v` at `g` for every pair `(g, v)` of the list `L` (values
at the same place are added). A sum over the group against such a function is a sum over the list.
This keeps the checks for the larger groups small.
-/

open Finset

namespace OD4.Ratio

def ofList {n : ℕ} (L : List (ZMod n × ℤ)) (h : ZMod n) : ℤ :=
  (L.map fun p => if p.1 = h then p.2 else 0).sum

lemma sum_ofList {n : ℕ} [NeZero n] (L : List (ZMod n × ℤ)) (f : ZMod n → ℤ) :
    ∑ h, ofList L h * f h = (L.map fun p => p.2 * f p.1).sum := by
  induction L with
  | nil => simp [ofList]
  | cons p L ih =>
    have e : ∀ h, ofList (p :: L) h = (if p.1 = h then p.2 else 0) + ofList L h := fun h => by
      simp [ofList]
    simp only [e, add_mul, sum_add_distrib, ih, List.map_cons, List.sum_cons, ite_mul, zero_mul,
      sum_ite_eq, mem_univ, if_true]

end OD4.Ratio
