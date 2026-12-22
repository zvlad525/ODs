import OD4.Full.Defs
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The group ring `Z[i][G]` with the star `(c g)* = conj(c) g⁻¹`

`G` is a commutative group, written additively. `sig` is the star as a ring homomorphism, `ct` is the real part of the
coefficient of the unit of `G`.
-/

open AddMonoidAlgebra

namespace OD4.Full

variable {G : Type} [AddCommGroup G]

/-- the group ring -/
abbrev GR (G : Type) [AddCommGroup G] := AddMonoidAlgebra GaussianInt G

/-- the star as a ring homomorphism -/
noncomputable def sig : GR G →+* GR G :=
  AddMonoidAlgebra.liftNCRingHom (singleZeroRingHom.comp (starRingEnd GaussianInt))
    { toFun := fun g => single (-g.toAdd) 1
      map_one' := by rw [AddMonoidAlgebra.one_def]; simp
      map_mul' := fun a b => by
        rw [single_mul_single, mul_one]
        congr 1
        rw [toAdd_mul, neg_add] }
    (fun _ _ => Commute.all _ _)

lemma sig_single (g : G) (c : GaussianInt) : sig (single g c) = single (-g) (star c) := by
  simp [sig, singleZeroRingHom, single_mul_single]
  rfl

lemma sig_sig (w : GR G) : sig (sig w) = w := by
  have h : (sig.comp sig : GR G →+* GR G) = RingHom.id _ := by
    refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) (fun g => ?_)
    · simp [sig_single]
    · simp [sig_single]
  exact congrArg (fun f : GR G →+* GR G => f w) h

/-- an element is determined by its coefficients -/
lemma gr_ext {x y : GR G} (h : ∀ g, x.coeff g = y.coeff g) : x = y :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

lemma coeff_mul_single (w : GR G) (g h : G) (c : GaussianInt) :
    (w * single g c).coeff h = w.coeff (h - g) * c := by
  classical
  induction w using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [add_mul]; simp [ha, hb, add_mul]
  | single a r =>
    rw [single_mul_single]
    simp only [coeff_single, Finsupp.single_apply]
    by_cases hh : a + g = h
    · rw [if_pos hh, if_pos (by rw [← hh]; abel)]
    · rw [if_neg hh, if_neg (fun e => hh (by rw [e]; abel)), zero_mul]

lemma coeff_sig (w : GR G) (h : G) : (sig w).coeff h = star (w.coeff (-h)) := by
  classical
  induction w using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; simp [ha, hb]
  | single a r =>
    rw [sig_single]
    simp only [coeff_single, Finsupp.single_apply]
    by_cases hh : a = -h
    · rw [if_pos hh, if_pos (by rw [hh, neg_neg])]
    · rw [if_neg hh, if_neg (fun e => hh (by rw [← e, neg_neg])), star_zero]

variable [Fintype G]

/-- the element with given coefficients -/
noncomputable def ofFun (c : G → GaussianInt) : GR G := ∑ g, single g (c g)

lemma coeff_ofFun (c : G → GaussianInt) (h : G) : (ofFun c).coeff h = c h := by
  classical
  unfold ofFun
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

lemma eq_ofFun (w : GR G) : w = ofFun (fun g => w.coeff g) :=
  gr_ext fun h => (coeff_ofFun _ h).symm

/-- the coefficients of `w v*` -/
lemma coeff_mul_sig (w v : GR G) (h : G) :
    (w * sig v).coeff h = ∑ g, w.coeff (g + h) * star (v.coeff g) := by
  classical
  conv_lhs => rw [eq_ofFun v]
  unfold ofFun
  rw [map_sum, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [sig_single, coeff_mul_single, sub_neg_eq_add, add_comm h g]

end OD4.Full
