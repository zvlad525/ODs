import OD4.Full.Rows

/-!
# Hermitian and skew halves

* `HHalf`: hermitian halves with the exponents `0, ±e`; `half5` has the type `(5,5,5,5)`, `half28` the type `(2,2,8,8)`.
  A hermitian half times `i` is a skew half.
* `nine_norm`, `s9`, `t9`: the skew half of the type `(9,9,9,9)` with the exponents `0, ±1, ±2`.
* `pair5`, `pair7`: a hermitian and a skew half in one design.
-/

open Finset AddMonoidAlgebra OD3.Statement

namespace OD4.Full

variable {k : ℕ}

/-! ## Sums and hermitian halves -/

/-- If the `H_a` are hermitian and the `T_a` are skew, the norms add up. -/
lemma herm_skew {R : Type*} [CommRing R] (σ : R →+* R) (H T : Fin 4 → R) (hH : ∀ a, σ (H a) = H a)
    (hT : ∀ a, σ (T a) = -T a) :
    ∑ a, (H a + T a) * σ (H a + T a) = ∑ a, H a * σ (H a) + ∑ a, T a * σ (T a) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [map_add, hH, hT]
  ring

/-- the hermitian element `h + v y + conj(v) y⁻¹` with `y = x^e` -/
noncomputable def hel (e : ℤ) (h : ℤ) (v : GaussianInt) : GR (ZMod k) :=
  CC (h : GaussianInt) + CC v * X e + CC (star v) * X (-e)

lemma star_I4 : star I4 = -I4 := rfl

lemma star_int (h : ℤ) : star (h : GaussianInt) = h := by simp

lemma sig_hel (e h : ℤ) (v : GaussianInt) : sig (hel e h v : GR (ZMod k)) = hel e h v := by
  unfold hel
  simp only [map_add, map_mul, sig_CC, sig_X, star_int, star_star, neg_neg]
  ring

/-- a hermitian half design with the integers `h` and the coefficients `v` -/
structure HHalf (s : Fin 4 → ℕ) (h : Fin 4 → (Fin 4 → ℤ) → ℤ) (v : Fin 4 → (Fin 4 → ℤ) → GaussianInt) : Prop where
  ch : ∀ a, IsCoord (h a)
  cv : ∀ a, IsC (v a)
  e1 : ∀ y, ∑ a, (h a y : GaussianInt) * v a y = 0
  e2 : ∀ y, ∑ a, v a y * v a y = 0
  e3 : ∀ y, ∑ a, ((h a y : GaussianInt) * (h a y : GaussianInt) + 2 * (v a y * star (v a y))) =
    ((∑ j, (s j : ℤ) * y j ^ 2 : ℤ) : GaussianInt)

lemma HHalf.norm {s : Fin 4 → ℕ} {h : Fin 4 → (Fin 4 → ℤ) → ℤ} {v : Fin 4 → (Fin 4 → ℤ) → GaussianInt}
    (H : HHalf s h v) (e : ℤ) (y : Fin 4 → ℤ) :
    ∑ a, hel e (h a y) (v a y) * sig (hel e (h a y) (v a y)) =
      (CC ((∑ j, (s j : ℤ) * y j ^ 2 : ℤ) : GaussianInt) : GR (ZMod k)) := by
  have e1 := congrArg (CC (k := k)) (H.e1 y)
  have e2 := congrArg (CC (k := k)) (H.e2 y)
  have f1 := congrArg sig e1
  have f2 := congrArg sig e2
  have e3 := congrArg (CC (k := k)) (H.e3 y)
  have hx := X_mul_neg (k := k) e
  rw [← e3]
  clear e3
  have key : ∀ a, (hel e (h a y) (v a y) * sig (hel e (h a y) (v a y)) : GR (ZMod k)) =
      CC (h a y : GaussianInt) * CC (h a y : GaussianInt) + 2 * (CC (v a y) * CC (star (v a y))) +
      2 * X e * (CC (h a y : GaussianInt) * CC (v a y)) +
      2 * X (-e) * (CC (h a y : GaussianInt) * CC (star (v a y))) + X e * X e * (CC (v a y) * CC (v a y)) +
      X (-e) * X (-e) * (CC (star (v a y)) * CC (star (v a y))) := by
    intro a
    rw [sig_hel]
    unfold hel
    linear_combination 2 * (CC (v a y) * CC (star (v a y))) * hx
  rw [sum_congr rfl fun a _ => key a]
  simp only [Fin.sum_univ_four, map_add, map_mul, map_zero, map_ofNat, sig_CC, star_int] at e1 e2 f1 f2 ⊢
  linear_combination 2 * X e * e1 + 2 * X (-e) * f1 + X e * X e * e2 + X (-e) * X (-e) * f2

/-- the half design of the type `(5,5,5,5)` -/
theorem half5 : HHalf (fun _ => 5) (fun a y => ![y 0, -y 1, y 3, -y 2] a)
    (fun a y => ![⟨y 1, y 3⟩, ⟨y 0, y 2⟩, ⟨y 2, -y 0⟩, ⟨y 3, -y 1⟩] a) := by
  refine ⟨fun a => ?_, fun a => ?_, ?_, ?_, ?_⟩
  · fin_cases a
    exacts [isCoord_var 0, (isCoord_var 1).neg, isCoord_var 3, (isCoord_var 2).neg]
  · fin_cases a
    exacts [isC_mk (isCoord_var 1) (isCoord_var 3), isC_mk (isCoord_var 0) (isCoord_var 2),
      isC_mk (isCoord_var 2) (isCoord_var 0).neg, isC_mk (isCoord_var 3) (isCoord_var 1).neg]
  · gauss
  · gauss
  · gauss

/-- the half design of the type `(2,2,8,8)` -/
theorem half28 : HHalf ![2, 2, 8, 8] (fun a y => ![y 0, y 0, y 1, -y 1] a)
    (fun a y => ![⟨y 3, y 2⟩, ⟨-y 3, -y 2⟩, ⟨y 2, -y 3⟩, ⟨y 2, -y 3⟩] a) := by
  refine ⟨fun a => ?_, fun a => ?_, ?_, ?_, ?_⟩
  · fin_cases a
    exacts [isCoord_var 0, isCoord_var 0, isCoord_var 1, (isCoord_var 1).neg]
  · fin_cases a
    exacts [isC_mk (isCoord_var 3) (isCoord_var 2), isC_mk (isCoord_var 3).neg (isCoord_var 2).neg,
      isC_mk (isCoord_var 2) (isCoord_var 3).neg, isC_mk (isCoord_var 2) (isCoord_var 3).neg]
  · gauss
  · gauss
  · gauss

/-! ## The skew half of the type `(9,9,9,9)` -/

/-- the integers and the coefficients at the exponents 1 and 2 -/
def h9 (y : Fin 4 → ℤ) : Fin 4 → ℤ := ![y 0, y 3, y 2, -y 1]
@[inherit_doc h9]
def s9 (y : Fin 4 → ℤ) : Fin 4 → GaussianInt := ![⟨y 3, y 3⟩, ⟨-y 0, -y 0⟩, ⟨y 1, y 1⟩, ⟨y 2, y 2⟩]
@[inherit_doc h9]
def t9 (y : Fin 4 → ℤ) : Fin 4 → GaussianInt := ![⟨-y 0, -y 2⟩, ⟨-y 3, y 1⟩, ⟨-y 2, y 0⟩, ⟨y 1, y 3⟩]

/-- the skew element `i h + w - w*`, `w = s x + t x²` -/
noncomputable def nel (h : ℤ) (s t : GaussianInt) : GR (ZMod k) :=
  CC I4 * CC (h : GaussianInt) + (CC s * X 1 + CC t * X 2) - (CC (star s) * X (-1) + CC (star t) * X (-2))

lemma sig_nel (h : ℤ) (s t : GaussianInt) : sig (nel h s t : GR (ZMod k)) = -nel h s t := by
  unfold nel
  simp only [map_add, map_sub, map_mul, map_neg, star_I4, sig_CC, sig_X, star_int, star_star, neg_neg]
  ring

lemma nine_norm (y : Fin 4 → ℤ) :
    ∑ a, nel (h9 y a) (s9 y a) (t9 y a) * sig (nel (h9 y a) (s9 y a) (t9 y a)) =
      (CC ((∑ j, ((9 : ℕ) : ℤ) * y j ^ 2 : ℤ) : GaussianInt) : GR (ZMod k)) := by
  have g1 : ∀ y, ∑ a, (h9 y a : GaussianInt) * s9 y a = 0 := by unfold h9 s9; gauss
  have g2 : ∀ y, ∑ a, t9 y a * star (s9 y a) = 0 := by unfold s9 t9; gauss
  have g3 : ∀ y, ∑ a, (2 * (I4 * ((h9 y a : GaussianInt) * t9 y a)) + s9 y a * s9 y a) = 0 := by
    unfold h9 s9 t9 I4; gauss
  have g4 : ∀ y, ∑ a, s9 y a * t9 y a = 0 := by unfold s9 t9; gauss
  have g5 : ∀ y, ∑ a, t9 y a * t9 y a = 0 := by unfold t9; gauss
  have g6 : ∀ y, ∑ a, ((h9 y a : GaussianInt) * (h9 y a : GaussianInt) + 2 * (s9 y a * star (s9 y a)) +
      2 * (t9 y a * star (t9 y a))) = ((∑ j, ((9 : ℕ) : ℤ) * y j ^ 2 : ℤ) : GaussianInt) := by
    unfold h9 s9 t9; gauss
  have g1 := congrArg (CC (k := k)) (g1 y)
  have g2 := congrArg (CC (k := k)) (g2 y)
  have g3 := congrArg (CC (k := k)) (g3 y)
  have g4 := congrArg (CC (k := k)) (g4 y)
  have g5 := congrArg (CC (k := k)) (g5 y)
  have g6 := congrArg (CC (k := k)) (g6 y)
  have f1 := congrArg sig g1
  have f2 := congrArg sig g2
  have f3 := congrArg sig g3
  have f4 := congrArg sig g4
  have f5 := congrArg sig g5
  have hx := X_mul_neg (k := k) 1
  have hi := CC_I4 (k := k)
  have x2 : (X 2 : GR (ZMod k)) = X 1 * X 1 := by rw [← X_add]; rfl
  have x2' : (X (-2) : GR (ZMod k)) = X (-1) * X (-1) := by rw [← X_add]; rfl
  rw [← g6]
  clear g6
  have key : ∀ (h : ℤ) (s t : GaussianInt), (nel h s t * sig (nel h s t) : GR (ZMod k)) =
      CC (h : GaussianInt) * CC (h : GaussianInt) + 2 * (CC s * CC (star s)) + 2 * (CC t * CC (star t)) -
      2 * CC I4 * X 1 * (CC (h : GaussianInt) * CC s) + 2 * CC I4 * X (-1) * (CC (h : GaussianInt) * CC (star s)) +
      2 * X 1 * (CC t * CC (star s)) + 2 * X (-1) * (CC (star t) * CC s) -
      X 1 * X 1 * (2 * (CC I4 * (CC (h : GaussianInt) * CC t)) + CC s * CC s) -
      X (-1) * X (-1) * (2 * (-CC I4 * (CC (h : GaussianInt) * CC (star t))) + CC (star s) * CC (star s)) -
      2 * (X 1 * X 1 * X 1) * (CC s * CC t) - 2 * (X (-1) * X (-1) * X (-1)) * (CC (star s) * CC (star t)) -
      X 1 * X 1 * X 1 * X 1 * (CC t * CC t) -
      X (-1) * X (-1) * X (-1) * X (-1) * (CC (star t) * CC (star t)) := by
    intro h s t
    rw [sig_nel]
    unfold nel
    rw [x2, x2']
    linear_combination (-(CC (h : GaussianInt) * CC (h : GaussianInt))) * hi +
      2 * (CC s * CC (star s) + CC t * CC (star t) * (X 1 * X (-1) + 1) + CC t * CC (star s) * X 1 +
        CC s * CC (star t) * X (-1)) * hx
  rw [sum_congr rfl fun a _ => key _ _ _]
  simp only [Fin.sum_univ_four, map_add, map_mul, map_neg, map_zero, map_ofNat, sig_CC, star_I4, star_int,
    star_star] at g1 g2 g3 g4 g5 f1 f2 f3 f4 f5 ⊢
  linear_combination (-2) * CC I4 * X 1 * g1 + 2 * CC I4 * X (-1) * f1 + 2 * X 1 * g2 + 2 * X (-1) * f2 -
    X 1 * X 1 * g3 - X (-1) * X (-1) * f3 - 2 * (X 1 * X 1 * X 1) * g4 - 2 * (X (-1) * X (-1) * X (-1)) * f4 -
    X 1 * X 1 * X 1 * X 1 * g5 - X (-1) * X (-1) * X (-1) * X (-1) * f5

/-! ## A hermitian and a skew half in one design -/

lemma CC_mk (p q : ℤ) : (CC (⟨p, q⟩ : GaussianInt) : GR (ZMod k)) =
    CC (p : GaussianInt) + CC I4 * CC (q : GaussianInt) := by
  rw [← map_mul, ← map_add]
  congr 1
  ext <;> simp [I4]

lemma sum_append_sq (s s' : Fin 4 → ℕ) (x : Fin (4 + 4) → ℤ) :
    ((∑ j, ((Fin.append s s' j : ℕ) : ℤ) * x j ^ 2 : ℤ) : GaussianInt) =
      ((∑ j, (s j : ℤ) * x (Fin.castAdd 4 j) ^ 2 : ℤ) : GaussianInt) +
        ((∑ j, (s' j : ℤ) * x (Fin.natAdd 4 j) ^ 2 : ℤ) : GaussianInt) := by
  rw [← Int.cast_add, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- a hermitian half and `i` times a hermitian half -/
lemma herm_pair_norm {s s' : Fin 4 → ℕ} {h h' : Fin 4 → (Fin 4 → ℤ) → ℤ}
    {v v' : Fin 4 → (Fin 4 → ℤ) → GaussianInt} (H : HHalf s h v) (H' : HHalf s' h' v') (e e' : ℤ)
    (y y' : Fin 4 → ℤ) :
    ∑ a, (hel e (h a y) (v a y) + CC I4 * hel e' (h' a y') (v' a y')) *
      sig (hel e (h a y) (v a y) + CC I4 * hel e' (h' a y') (v' a y')) =
      (CC ((∑ j, (s j : ℤ) * y j ^ 2 : ℤ) : GaussianInt) +
        CC ((∑ j, (s' j : ℤ) * y' j ^ 2 : ℤ) : GaussianInt) : GR (ZMod k)) := by
  have h1 := herm_skew (sig : GR (ZMod k) →+* GR (ZMod k)) (fun a => hel e (h a y) (v a y))
    (fun a => CC I4 * hel e' (h' a y') (v' a y')) (fun a => sig_hel _ _ _)
    (fun a => by rw [map_mul, sig_I4, sig_hel, neg_mul])
  have h2 : ∀ w : GR (ZMod k), CC I4 * w * sig (CC I4 * w) = w * sig w := by
    intro w
    rw [map_mul, sig_I4]
    linear_combination (-(w * sig w)) * CC_I4 (k := k)
  exact h1.trans (congrArg₂ (· + ·) (H.norm e y)
    ((sum_congr rfl fun a _ => h2 (hel e' (h' a y') (v' a y'))).trans (H'.norm e' y')))

/-- a hermitian half and the skew half of the type `(9,9,9,9)` -/
lemma herm_nine_norm {s : Fin 4 → ℕ} {h : Fin 4 → (Fin 4 → ℤ) → ℤ} {v : Fin 4 → (Fin 4 → ℤ) → GaussianInt}
    (H : HHalf s h v) (e : ℤ) (y y' : Fin 4 → ℤ) :
    ∑ a, (hel e (h a y) (v a y) + nel (h9 y' a) (s9 y' a) (t9 y' a)) *
      sig (hel e (h a y) (v a y) + nel (h9 y' a) (s9 y' a) (t9 y' a)) =
      (CC ((∑ j, (s j : ℤ) * y j ^ 2 : ℤ) : GaussianInt) +
        CC ((∑ j, ((9 : ℕ) : ℤ) * y' j ^ 2 : ℤ) : GaussianInt) : GR (ZMod k)) := by
  have h1 := herm_skew (sig : GR (ZMod k) →+* GR (ZMod k)) (fun a => hel e (h a y) (v a y))
    (fun a => nel (h9 y' a) (s9 y' a) (t9 y' a)) (fun a => sig_hel _ _ _) (fun a => sig_nel _ _ _)
  rw [h1, H.norm, nine_norm]

/-- Two hermitian halves, one with the exponents `0, ±1` and one, multiplied by `i`, with the exponents `0, ±2`. -/
theorem pair5 {s s' : Fin 4 → ℕ} {h h' : Fin 4 → (Fin 4 → ℤ) → ℤ} {v v' : Fin 4 → (Fin 4 → ℤ) → GaussianInt}
    (H : HHalf s h v) (H' : HHalf s' h' v') (hk : 5 ≤ k) : HasOD (8 * k) (Fin.append s s') := by
  haveI : NeZero k := ⟨by omega⟩
  have hI : IsQuarter I4 := Or.inr (Or.inr (Or.inl rfl))
  let l : (Fin 8 → ℤ) → Fin 4 → ℤ := fun x i => x (Fin.castAdd 4 i)
  let r : (Fin 8 → ℤ) → Fin 4 → ℤ := fun x i => x (Fin.natAdd 4 i)
  have cv : ∀ a, IsC fun x => v a (l x) := fun a e => ((H.cv a) e).comp _
  have cv' : ∀ a, IsC fun x => v' a (r x) := fun a e => ((H'.cv a) e).comp _
  refine design_of_sum (Fin.append s s') ![0, 1, -1, 2, -2] ?_
    (fun a i x => ![⟨h a (l x), h' a (r x)⟩, v a (l x), star (v a (l x)), I4 * v' a (r x), I4 * star (v' a (r x))] i)
    ?_ (fun a x => hel 1 (h a (l x)) (v a (l x)) + CC I4 * hel 2 (h' a (r x)) (v' a (r x))) ?_ ?_
  · refine inj_mod _ (by decide) fun i j => ?_
    have h1 : ∀ i j : Fin 5, |(![0, 1, -1, 2, -2] : Fin 5 → ℤ) j - (![0, 1, -1, 2, -2] : Fin 5 → ℤ) i| ≤ 4 := by
      decide
    have := h1 i j
    omega
  · intro a i
    fin_cases i
    exacts [isC_mk ((H.ch a).comp _) ((H'.ch a).comp _), cv a, (cv a).star, (cv' a).quarter hI,
      (cv' a).star.quarter hI]
  · intro a x
    simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, CC_mk, X_zero, hel,
      map_mul]
    ring
  · intro x
    refine (herm_pair_norm H H' 1 2 (l x) (r x)).trans ?_
    rw [sum_append_sq, map_add]

/-- The skew half of the type `(9,9,9,9)` with the exponents `0, ±1, ±2` and a hermitian half with the exponents
`0, ±3`. -/
theorem pair7 {s : Fin 4 → ℕ} {h : Fin 4 → (Fin 4 → ℤ) → ℤ} {v : Fin 4 → (Fin 4 → ℤ) → GaussianInt}
    (H : HHalf s h v) (hk : 7 ≤ k) : HasOD (8 * k) (Fin.append s fun _ : Fin 4 => 9) := by
  haveI : NeZero k := ⟨by omega⟩
  let l : (Fin 8 → ℤ) → Fin 4 → ℤ := fun x i => x (Fin.castAdd 4 i)
  let r : (Fin 8 → ℤ) → Fin 4 → ℤ := fun x i => x (Fin.natAdd 4 i)
  have cv : ∀ a, IsC fun x => v a (l x) := fun a e => ((H.cv a) e).comp _
  have ch' : ∀ a, IsCoord fun y => h9 y a := by
    intro a
    fin_cases a
    exacts [isCoord_var 0, isCoord_var 3, isCoord_var 2, (isCoord_var 1).neg]
  have cs' : ∀ a, IsC fun y => s9 y a := by
    intro a
    fin_cases a
    exacts [isC_mk (isCoord_var 3) (isCoord_var 3), isC_mk (isCoord_var 0).neg (isCoord_var 0).neg,
      isC_mk (isCoord_var 1) (isCoord_var 1), isC_mk (isCoord_var 2) (isCoord_var 2)]
  have ct' : ∀ a, IsC fun y => t9 y a := by
    intro a
    fin_cases a
    exacts [isC_mk (isCoord_var 0).neg (isCoord_var 2).neg, isC_mk (isCoord_var 3).neg (isCoord_var 1),
      isC_mk (isCoord_var 2).neg (isCoord_var 0), isC_mk (isCoord_var 1) (isCoord_var 3)]
  have cs : ∀ a, IsC fun x => s9 (r x) a := fun a e => ((cs' a) e).comp _
  have ct : ∀ a, IsC fun x => t9 (r x) a := fun a e => ((ct' a) e).comp _
  refine design_of_sum _ ![0, 1, -1, 2, -2, 3, -3] ?_
    (fun a i x => ![⟨h a (l x), h9 (r x) a⟩, s9 (r x) a, -star (s9 (r x) a), t9 (r x) a, -star (t9 (r x) a),
      v a (l x), star (v a (l x))] i)
    ?_ (fun a x => hel 3 (h a (l x)) (v a (l x)) + nel (h9 (r x) a) (s9 (r x) a) (t9 (r x) a)) ?_ ?_
  · refine inj_mod _ (by decide) fun i j => ?_
    have h1 : ∀ i j : Fin 7, |(![0, 1, -1, 2, -2, 3, -3] : Fin 7 → ℤ) j -
        (![0, 1, -1, 2, -2, 3, -3] : Fin 7 → ℤ) i| ≤ 6 := by decide
    have := h1 i j
    omega
  · intro a i
    fin_cases i
    exacts [isC_mk ((H.ch a).comp _) ((ch' a).comp _), cs a, (cs a).star.neg, ct a, (ct a).star.neg, cv a, (cv a).star]
  · intro a x
    simp only [Fin.sum_univ_seven, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, CC_mk, X_zero, hel,
      nel, map_neg]
    ring
  · intro x
    refine (herm_nine_norm H 3 (l x) (r x)).trans ?_
    rw [sum_append_sq, map_add]

end OD4.Full
