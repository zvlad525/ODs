import OD4.Full.Half

/-!
# The outer half designs

* `outer1`: `m = 1`, type `(4,4,4,4)`.
* `outer2`: `m = 3`, type `(8,8,16,16)`.
* `outerG`: `m = 2g`, type `(8g,8g,8g,8g)`, from a quaternary Golay pair of length `g`.
-/

open Finset AddMonoidAlgebra OD3.Statement

namespace OD4.Full

/-! ## `m = 1` -/

theorem outer1 : Outer 1 (fun _ => 4)
    (fun a _ y => ![⟨y 0, y 1⟩, ⟨y 2, y 3⟩, ⟨-y 1, y 0⟩, ⟨-y 3, y 2⟩] a) := by
  have hp : ∀ (k : ℕ) (c : GaussianInt), (seqEl 1 (fun _ => c) : GR (ZMod k)) = CC c := by
    intro k c
    simp [seqEl, X_zero]
  have e3 : ∀ y : Fin 4 → ℤ, ∑ a : Fin 4,
      (![⟨y 0, y 1⟩, ⟨y 2, y 3⟩, ⟨-y 1, y 0⟩, ⟨-y 3, y 2⟩] : Fin 4 → GaussianInt) a *
        (![⟨y 0, y 1⟩, ⟨y 2, y 3⟩, ⟨-y 1, y 0⟩, ⟨-y 3, y 2⟩] : Fin 4 → GaussianInt) a = 0 := by gauss
  have e4 : ∀ y : Fin 4 → ℤ, 2 * ∑ a : Fin 4,
      (![⟨y 0, y 1⟩, ⟨y 2, y 3⟩, ⟨-y 1, y 0⟩, ⟨-y 3, y 2⟩] : Fin 4 → GaussianInt) a *
        star ((![⟨y 0, y 1⟩, ⟨y 2, y 3⟩, ⟨-y 1, y 0⟩, ⟨-y 3, y 2⟩] : Fin 4 → GaussianInt) a) =
      ((∑ j, ((4 : ℕ) : ℤ) * y j ^ 2 : ℤ) : GaussianInt) := by gauss
  refine ⟨fun a _ _ => ?_, fun k y => ?_, fun k y => ?_⟩
  · fin_cases a
    exacts [isC_mk (isCoord_var 0) (isCoord_var 1), isC_mk (isCoord_var 2) (isCoord_var 3),
      isC_mk (isCoord_var 1).neg (isCoord_var 0), isC_mk (isCoord_var 3).neg (isCoord_var 2)]
  · simp only [hp, ← map_mul, ← map_sum]
    rw [e3 y, map_zero]
  · simp only [hp, sig_CC, ← map_mul, ← map_sum]
    rw [← map_ofNat CC 2, ← map_mul, e4 y]

/-! ## `m = 3` -/

/-- the coefficients of the half design of the type `(8,8,16,16)` at the three exponents -/
def c0 (y : Fin 4 → ℤ) : Fin 4 → GaussianInt := ![⟨y 3, y 2⟩, ⟨y 2, -y 3⟩, ⟨-y 2, y 3⟩, ⟨y 3, y 2⟩]
@[inherit_doc c0]
def c1 (y : Fin 4 → ℤ) : Fin 4 → GaussianInt := ![⟨y 0, y 0⟩, ⟨y 0, -y 0⟩, ⟨y 1, y 1⟩, ⟨y 1, -y 1⟩]
@[inherit_doc c0]
def c2 (y : Fin 4 → ℤ) : Fin 4 → GaussianInt := ![⟨-y 2, -y 3⟩, ⟨-y 3, y 2⟩, ⟨-y 3, y 2⟩, ⟨y 2, y 3⟩]

theorem outer2 : Outer 3 ![8, 8, 16, 16]
    (fun a j y => if j = 0 then c0 y a else if j = 1 then c1 y a else c2 y a) := by
  have hp : ∀ (k : ℕ) (a b c : GaussianInt),
      (seqEl 3 (fun j => if j = 0 then a else if j = 1 then b else c) : GR (ZMod k)) =
        CC a + CC b * X 1 + CC c * (X 1 * X 1) := by
    intro k a b c
    have h2 : (X 2 : GR (ZMod k)) = X 1 * X 1 := by rw [← X_add]; rfl
    simp [seqEl, sum_range_succ, X_zero, h2]
  have f0 : ∀ y, ∑ a, c0 y a * c0 y a = 0 := by unfold c0; gauss
  have f1 : ∀ y, ∑ a, c0 y a * c1 y a = 0 := by unfold c0 c1; gauss
  have f2 : ∀ y, ∑ a, (2 * (c0 y a * c2 y a) + c1 y a * c1 y a) = 0 := by unfold c0 c1 c2; gauss
  have f3 : ∀ y, ∑ a, c1 y a * c2 y a = 0 := by unfold c1 c2; gauss
  have f4 : ∀ y, ∑ a, c2 y a * c2 y a = 0 := by unfold c2; gauss
  have g0 : ∀ y, 2 * ∑ a, (c0 y a * star (c0 y a) + c1 y a * star (c1 y a) + c2 y a * star (c2 y a)) =
      ((∑ j, ((![8, 8, 16, 16] j : ℕ) : ℤ) * y j ^ 2 : ℤ) : GaussianInt) := by unfold c0 c1 c2; gauss
  have g1 : ∀ y, ∑ a, (c1 y a * star (c0 y a) + c2 y a * star (c1 y a)) = 0 := by unfold c0 c1 c2; gauss
  have g1' : ∀ y, ∑ a, (c0 y a * star (c1 y a) + c1 y a * star (c2 y a)) = 0 := by unfold c0 c1 c2; gauss
  have g2 : ∀ y, ∑ a, c2 y a * star (c0 y a) = 0 := by unfold c0 c2; gauss
  have g2' : ∀ y, ∑ a, c0 y a * star (c2 y a) = 0 := by unfold c0 c2; gauss
  refine ⟨fun a j _ => ?_, fun k y => ?_, fun k y => ?_⟩
  · have h0 : IsC fun y => c0 y a := by
      fin_cases a
      exacts [isC_mk (isCoord_var 3) (isCoord_var 2), isC_mk (isCoord_var 2) (isCoord_var 3).neg,
        isC_mk (isCoord_var 2).neg (isCoord_var 3), isC_mk (isCoord_var 3) (isCoord_var 2)]
    have h1 : IsC fun y => c1 y a := by
      fin_cases a
      exacts [isC_mk (isCoord_var 0) (isCoord_var 0), isC_mk (isCoord_var 0) (isCoord_var 0).neg,
        isC_mk (isCoord_var 1) (isCoord_var 1), isC_mk (isCoord_var 1) (isCoord_var 1).neg]
    have h2 : IsC fun y => c2 y a := by
      fin_cases a
      exacts [isC_mk (isCoord_var 2).neg (isCoord_var 3).neg, isC_mk (isCoord_var 3).neg (isCoord_var 2),
        isC_mk (isCoord_var 3).neg (isCoord_var 2), isC_mk (isCoord_var 2) (isCoord_var 3)]
    split_ifs
    exacts [h0, h1, h2]
  · simp only [hp]
    have f0 := congrArg (CC (k := k)) (f0 y)
    have f1 := congrArg (CC (k := k)) (f1 y)
    have f2 := congrArg (CC (k := k)) (f2 y)
    have f3 := congrArg (CC (k := k)) (f3 y)
    have f4 := congrArg (CC (k := k)) (f4 y)
    simp only [Fin.sum_univ_four, map_add, map_mul, map_zero, map_ofNat] at f0 f1 f2 f3 f4 ⊢
    linear_combination f0 + 2 * X 1 * f1 + X 1 * X 1 * f2 + 2 * (X 1 * X 1 * X 1) * f3 +
      X 1 * X 1 * X 1 * X 1 * f4
  · simp only [hp]
    have g0 := congrArg (CC (k := k)) (g0 y)
    have g1 := congrArg (CC (k := k)) (g1 y)
    have g1' := congrArg (CC (k := k)) (g1' y)
    have g2 := congrArg (CC (k := k)) (g2 y)
    have g2' := congrArg (CC (k := k)) (g2' y)
    have hx := X_mul_neg (k := k) 1
    rw [← g0]
    clear g0
    simp only [Fin.sum_univ_four, map_add, map_mul, map_zero, map_ofNat, sig_CC, sig_X] at g1 g1' g2 g2' ⊢
    generalize (X 1 : GR (ZMod k)) = t at *
    generalize (X (-1) : GR (ZMod k)) = t' at *
    linear_combination 2 * t * g1 + 2 * t' * g1' + 2 * t * t * g2 + 2 * t' * t' * g2' +
      2 * (CC (c1 y 0) * CC (star (c1 y 0)) + CC (c1 y 1) * CC (star (c1 y 1)) +
        CC (c1 y 2) * CC (star (c1 y 2)) + CC (c1 y 3) * CC (star (c1 y 3)) +
        (t * t' + 1) * (CC (c2 y 0) * CC (star (c2 y 0)) + CC (c2 y 1) * CC (star (c2 y 1)) +
          CC (c2 y 2) * CC (star (c2 y 2)) + CC (c2 y 3) * CC (star (c2 y 3))) +
        t * (CC (c2 y 0) * CC (star (c1 y 0)) + CC (c2 y 1) * CC (star (c1 y 1)) +
          CC (c2 y 2) * CC (star (c1 y 2)) + CC (c2 y 3) * CC (star (c1 y 3))) +
        t' * (CC (c1 y 0) * CC (star (c2 y 0)) + CC (c1 y 1) * CC (star (c2 y 1)) +
          CC (c1 y 2) * CC (star (c2 y 2)) + CC (c1 y 3) * CC (star (c2 y 3)))) * hx

/-! ## `m = 2g` -/

/-- the two basic sequences of coefficients for a Golay pair `A, B` of length `g` -/
def u0 (g : ℕ) (A B : ℕ → GaussianInt) (j : ℕ) (c d : GaussianInt) : GaussianInt :=
  if j < g then A j * c else B (j - g) * d
@[inherit_doc u0]
def u1 (g : ℕ) (A B : ℕ → GaussianInt) (j : ℕ) (c d : GaussianInt) : GaussianInt :=
  if j < g then -(star (B (g - 1 - j)) * c) else star (A (g - 1 - (j - g))) * d

lemma seqEl_u0 {k : ℕ} (g : ℕ) (A B : ℕ → GaussianInt) (c d : GaussianInt) :
    (seqEl (g + g) (fun j => u0 g A B j c d) : GR (ZMod k)) =
      seqEl g A * CC c + X (g : ℤ) * seqEl g B * CC d := by
  unfold seqEl
  rw [sum_range_add, sum_mul, mul_sum, sum_mul]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    beta_reduce
    rw [show u0 g A B j c d = A j * c from if_pos (mem_range.1 hj), map_mul]
    ring
  · refine sum_congr rfl fun j _ => ?_
    beta_reduce
    rw [show u0 g A B (g + j) c d = B (g + j - g) * d from if_neg (by omega), Nat.add_sub_cancel_left,
      map_mul, Nat.cast_add, X_add]
    ring

lemma seqEl_reflect {k : ℕ} (g : ℕ) (B : ℕ → GaussianInt) :
    (∑ j ∈ range g, CC (star (B (g - 1 - j))) * X (j : ℤ) : GR (ZMod k)) =
      X ((g : ℤ) - 1) * sig (seqEl g B) := by
  rw [sig_seqEl, ← sum_range_reflect, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  have e1 : g - 1 - (g - 1 - j) = j := by omega
  have e2 : ((g - 1 - j : ℕ) : ℤ) = ((g : ℤ) - 1) + (-(j : ℤ)) := by omega
  rw [e1, e2, X_add]
  ring

lemma seqEl_u1 {k : ℕ} (g : ℕ) (A B : ℕ → GaussianInt) (c d : GaussianInt) :
    (seqEl (g + g) (fun j => u1 g A B j c d) : GR (ZMod k)) =
      X ((g : ℤ) - 1) * (-(sig (seqEl g B) * CC c) + X (g : ℤ) * sig (seqEl g A) * CC d) := by
  have h1 := seqEl_reflect (k := k) g A
  have h2 := seqEl_reflect (k := k) g B
  have h3 : (seqEl (g + g) (fun j => u1 g A B j c d) : GR (ZMod k)) =
      -((∑ j ∈ range g, CC (star (B (g - 1 - j))) * X (j : ℤ)) * CC c) +
        X (g : ℤ) * (∑ j ∈ range g, CC (star (A (g - 1 - j))) * X (j : ℤ)) * CC d := by
    unfold seqEl
    rw [sum_range_add, sum_mul, mul_sum, sum_mul, ← sum_neg_distrib]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      beta_reduce
      rw [show u1 g A B j c d = -(star (B (g - 1 - j)) * c) from if_pos (mem_range.1 hj), map_neg,
        map_mul]
      ring
    · refine sum_congr rfl fun j _ => ?_
      beta_reduce
      rw [show u1 g A B (g + j) c d = star (A (g - 1 - (g + j - g))) * d from if_neg (by omega),
        Nat.add_sub_cancel_left, map_mul, Nat.cast_add, X_add]
      ring
  rw [h3, h1, h2]
  ring

lemma seqEl_smul {k : ℕ} (m : ℕ) (ε : GaussianInt) (c : ℕ → GaussianInt) :
    (seqEl m (fun j => ε * c j) : GR (ZMod k)) = CC ε * seqEl m c := by
  unfold seqEl
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [map_mul]; ring

/-- the coefficients for a Golay pair -/
def wG (g : ℕ) (A B : ℕ → GaussianInt) (a : Fin 4) (j : ℕ) (y : Fin 4 → ℤ) : GaussianInt :=
  ![u0 g A B j ⟨y 0, y 1⟩ ⟨y 2, y 3⟩, u1 g A B j ⟨y 0, y 1⟩ ⟨y 2, y 3⟩,
    I4 * u0 g A B j ⟨y 0, y 1⟩ ⟨y 2, y 3⟩, I4 * u1 g A B j ⟨y 0, y 1⟩ ⟨y 2, y 3⟩] a

theorem outerG {g : ℕ} {A B : ℕ → GaussianInt} (h : IsGolay g A B) :
    Outer (g + g) (fun _ => 8 * g) (wG g A B) := by
  have hI : IsQuarter I4 := Or.inr (Or.inr (Or.inl rfl))
  have hc : IsC fun y : Fin 4 → ℤ => (⟨y 0, y 1⟩ : GaussianInt) := isC_mk (isCoord_var 0) (isCoord_var 1)
  have hd : IsC fun y : Fin 4 → ℤ => (⟨y 2, y 3⟩ : GaussianInt) := isC_mk (isCoord_var 2) (isCoord_var 3)
  refine ⟨fun a j hj => ?_, fun k y => ?_, fun k y => ?_⟩
  · have h0 : IsC fun y : Fin 4 → ℤ => u0 g A B j ⟨y 0, y 1⟩ ⟨y 2, y 3⟩ := by
      unfold u0
      split_ifs with hjg
      · exact hc.quarter (h.entryA j hjg)
      · exact hd.quarter (h.entryB _ (by omega))
    have h1 : IsC fun y : Fin 4 → ℤ => u1 g A B j ⟨y 0, y 1⟩ ⟨y 2, y 3⟩ := by
      unfold u1
      split_ifs with hjg
      · exact (hc.quarter (h.entryB _ (by omega)).star).neg
      · exact hd.quarter (h.entryA _ (by omega)).star
    fin_cases a
    exacts [h0, h1, h0.quarter hI, h1.quarter hI]
  · have h2 := CC_I4 (k := k)
    simp only [Fin.sum_univ_four, wG, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, seqEl_smul]
    linear_combination ((seqEl (g + g) fun j => u0 g A B j ⟨y 0, y 1⟩ ⟨y 2, y 3⟩) *
      (seqEl (g + g) fun j => u0 g A B j ⟨y 0, y 1⟩ ⟨y 2, y 3⟩) +
      (seqEl (g + g) fun j => u1 g A B j ⟨y 0, y 1⟩ ⟨y 2, y 3⟩) *
      (seqEl (g + g) fun j => u1 g A B j ⟨y 0, y 1⟩ ⟨y 2, y 3⟩)) * h2
  · have h2 := CC_I4 (k := k)
    have hs : star I4 = -I4 := rfl
    have hG := golay_ring (k := k) h
    have hx := X_mul_neg (k := k) (g : ℤ)
    have hz := X_mul_neg (k := k) ((g : ℤ) - 1)
    have hN : (4 * ((2 * g : ℕ) : GaussianInt) * ((⟨y 0, y 1⟩ : GaussianInt) * star (⟨y 0, y 1⟩ : GaussianInt) +
        (⟨y 2, y 3⟩ : GaussianInt) * star (⟨y 2, y 3⟩ : GaussianInt))) =
        ((∑ j, ((8 * g : ℕ) : ℤ) * y j ^ 2 : ℤ) : GaussianInt) := by
      simp only [Fin.sum_univ_four]
      ext <;> simp [pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> first | ring1 | exact Or.inr (by ring)
    have hN := congrArg (CC (k := k)) hN
    rw [← hN]
    clear hN
    simp only [Fin.sum_univ_four, wG, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, seqEl_smul,
      seqEl_u0, seqEl_u1, map_add, map_mul, map_neg, sig_X, sig_CC, sig_sig, hs, map_ofNat]
    rw [← hG]
    generalize (X (g : ℤ) : GR (ZMod k)) = x at *
    generalize (X (-(g : ℤ)) : GR (ZMod k)) = x' at *
    generalize (X ((g : ℤ) - 1) : GR (ZMod k)) = z at *
    generalize (X (-((g : ℤ) - 1)) : GR (ZMod k)) = z' at *
    generalize (sig (seqEl g A) : GR (ZMod k)) = α' at *
    generalize (sig (seqEl g B) : GR (ZMod k)) = β' at *
    generalize (seqEl g A : GR (ZMod k)) = α at *
    generalize (seqEl g B : GR (ZMod k)) = β at *
    generalize (CC (star (⟨y 0, y 1⟩ : GaussianInt)) : GR (ZMod k)) = c' at *
    generalize (CC (star (⟨y 2, y 3⟩ : GaussianInt)) : GR (ZMod k)) = d' at *
    generalize (CC (⟨y 0, y 1⟩ : GaussianInt) : GR (ZMod k)) = c at *
    generalize (CC (⟨y 2, y 3⟩ : GaussianInt) : GR (ZMod k)) = d at *
    generalize (CC I4 : GR (ZMod k)) = ι at *
    linear_combination
      (-2) * ((α * c + x * β * d) * (α' * c' + x' * β' * d') +
        z * z' * (-(β' * c) + x * α' * d) * (-(β * c') + x' * α * d')) * h2 +
      4 * (-(β' * c) + x * α' * d) * (-(β * c') + x' * α * d') * hz +
      4 * (β * β' * d * d' + α * α' * d * d') * hx

end OD4.Full
