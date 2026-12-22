import OD4.Full.Golay

/-!
# The half designs

An inner half design (`Inner`) has four variables, its exponents are `0, ±1, ..., ±r`. An outer half design (`Outer`) has four
variables and `m` exponents, which can be shifted to `r+1, ..., r+m` for every `r`. `combine` puts them together.

* `inner1`: `r = 0`, type `(2,2,2,2)`.   * `inner2`: `r = 1`, type `(4,4,8,8)`.   * `inner3`: `r = 1`, type `(6,6,6,6)`.
The outer half designs are in `OD4/Full/Outer.lean`.
-/

open Finset AddMonoidAlgebra OD3.Statement

namespace OD4.Full

/-- an inner half design with the integers `h` and the coefficients `b` -/
structure Inner (r : ℕ) (s : Fin 4 → ℕ) (h : Fin 4 → (Fin 4 → ℤ) → ℤ)
    (b : Fin 4 → ℕ → (Fin 4 → ℤ) → GaussianInt) : Prop where
  ch : ∀ a, IsCoord (h a)
  cb : ∀ a, ∀ j < r, IsC (b a j)
  e1 : ∀ (k : ℕ) (y : Fin 4 → ℤ),
    ∑ a, (poly 0 r fun j => b a j y) * (poly 0 r fun j => b a j y) = (0 : GR (ZMod k))
  e2 : ∀ (k : ℕ) (y : Fin 4 → ℤ),
    ∑ a, CC (h a y : GaussianInt) * (poly 0 r fun j => b a j y) = (0 : GR (ZMod k))
  e4 : ∀ (k : ℕ) (y : Fin 4 → ℤ), 2 * ∑ a, CC (h a y : GaussianInt) * CC (h a y : GaussianInt) +
    2 * ∑ a, (poly 0 r fun j => b a j y) * sig (poly 0 r fun j => b a j y) =
      (CC ((∑ j, (s j : ℤ) * y j ^ 2 : ℤ) : GaussianInt) : GR (ZMod k))

/-- an outer half design with the coefficients `w` -/
structure Outer (m : ℕ) (s : Fin 4 → ℕ) (w : Fin 4 → ℕ → (Fin 4 → ℤ) → GaussianInt) : Prop where
  cw : ∀ a, ∀ j < m, IsC (w a j)
  e3 : ∀ (k : ℕ) (y : Fin 4 → ℤ),
    ∑ a, (seqEl m fun j => w a j y) * (seqEl m fun j => w a j y) = (0 : GR (ZMod k))
  e4 : ∀ (k : ℕ) (y : Fin 4 → ℤ),
    2 * ∑ a, (seqEl m fun j => w a j y) * sig (seqEl m fun j => w a j y) =
      (CC ((∑ j, (s j : ℤ) * y j ^ 2 : ℤ) : GaussianInt) : GR (ZMod k))

lemma poly_eq {k : ℕ} (r m : ℕ) (c : ℕ → GaussianInt) :
    (poly r m c : GR (ZMod k)) = X ((r + 1 : ℕ) : ℤ) * seqEl m c := by
  unfold poly seqEl
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [single_eq, Nat.cast_add, X_add]
  ring

lemma IsCoord.comp {u v : ℕ} {y : (Fin u → ℤ) → ℤ} (h : IsCoord y) (f : Fin u → Fin v) :
    IsCoord fun x : Fin v → ℤ => y fun i => x (f i) := by
  rcases h with h | ⟨p, h | h⟩
  · exact Or.inl fun x => h _
  · exact Or.inr ⟨f p, Or.inl fun x => h _⟩
  · exact Or.inr ⟨f p, Or.inr fun x => h _⟩

/-- An inner and an outer half design give a design of order `8k` for every `k ≥ 2(r+m)+1`. -/
theorem combine {r m k : ℕ} {s s' : Fin 4 → ℕ} {h : Fin 4 → (Fin 4 → ℤ) → ℤ}
    {b w : Fin 4 → ℕ → (Fin 4 → ℤ) → GaussianInt} (hi : Inner r s h b) (ho : Outer m s' w)
    (hk : 2 * (r + m) + 1 ≤ k) : HasOD (8 * k) (Fin.append s s') := by
  refine layers r m hk (Fin.append s s') (fun a x => h a fun i => x (Fin.castAdd 4 i))
    (fun a j x => b a j fun i => x (Fin.castAdd 4 i)) (fun a j x => w a j fun i => x (Fin.natAdd 4 i))
    (fun a => (hi.ch a).comp _) (fun a j hj e => ((hi.cb a j hj) e).comp _)
    (fun a j hj e => ((ho.cw a j hj) e).comp _) (fun x => hi.e1 k _) (fun x => hi.e2 k _) (fun x => ?_)
    (fun x => ?_)
  · have h1 := ho.e3 k fun i => x (Fin.natAdd 4 i)
    simp only [poly_eq]
    rw [← mul_zero (X ((r + 1 : ℕ) : ℤ) * X ((r + 1 : ℕ) : ℤ)), ← h1, mul_sum]
    exact sum_congr rfl fun a _ => by ring
  · have h1 := ho.e4 k fun i => x (Fin.natAdd 4 i)
    have h2 : ∀ a, (poly r m fun j => w a j fun i => x (Fin.natAdd 4 i)) *
        sig (poly r m fun j => w a j fun i => x (Fin.natAdd 4 i)) =
        ((seqEl m fun j => w a j fun i => x (Fin.natAdd 4 i)) *
          sig (seqEl m fun j => w a j fun i => x (Fin.natAdd 4 i)) : GR (ZMod k)) := by
      intro a
      rw [poly_eq, map_mul, sig_X]
      linear_combination ((seqEl m fun j => w a j fun i => x (Fin.natAdd 4 i)) *
          sig (seqEl m fun j => w a j fun i => x (Fin.natAdd 4 i)) : GR (ZMod k)) *
        X_mul_neg (k := k) ((r + 1 : ℕ) : ℤ)
    rw [sum_congr rfl fun a _ => h2 a, h1, hi.e4 k fun i => x (Fin.castAdd 4 i), ← map_add, ← Int.cast_add,
      Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

/-! ## Inner half designs -/

theorem inner1 : Inner 0 (fun _ => 2) (fun a y => y a) (fun _ _ _ => 0) := by
  refine ⟨fun a => isCoord_var a, fun a j hj => absurd hj (Nat.not_lt_zero j), fun k y => ?_, fun k y => ?_,
    fun k y => ?_⟩
  · simp [poly]
  · simp [poly]
  · simp only [poly, range_zero, sum_empty, zero_mul, sum_const_zero, mul_zero, add_zero, ← map_mul,
      ← map_sum]
    rw [← map_ofNat CC 2, ← map_mul]
    congr 1
    simp only [Fin.sum_univ_four]
    push_cast
    ring

/-- inner half designs with `r = 1` from three equations between Gaussian integers -/
lemma inner_of (s : Fin 4 → ℕ) (h : Fin 4 → (Fin 4 → ℤ) → ℤ) (b : Fin 4 → (Fin 4 → ℤ) → GaussianInt)
    (ch : ∀ a, IsCoord (h a)) (cb : ∀ a, IsC (b a)) (e1 : ∀ y, ∑ a, b a y * b a y = 0)
    (e2 : ∀ y, ∑ a, (h a y : GaussianInt) * b a y = 0)
    (e4 : ∀ y, 2 * ∑ a, (h a y : GaussianInt) * (h a y : GaussianInt) + 2 * ∑ a, b a y * star (b a y) =
      ((∑ j, (s j : ℤ) * y j ^ 2 : ℤ) : GaussianInt)) : Inner 1 s h (fun a _ => b a) := by
  have hp : ∀ (k : ℕ) (c : GaussianInt), (poly 0 1 (fun _ => c) : GR (ZMod k)) = CC c * X 1 := by
    intro k c
    simp [poly, ← single_eq]
  refine ⟨ch, fun a _ _ => cb a, fun k y => ?_, fun k y => ?_, fun k y => ?_⟩
  · simp only [hp]
    have h1 := congrArg (CC (k := k)) (e1 y)
    rw [map_zero, map_sum] at h1
    rw [← zero_mul (X 1 * X 1), ← h1, sum_mul]
    exact sum_congr rfl fun a _ => by rw [map_mul]; ring
  · simp only [hp]
    have h1 := congrArg (CC (k := k)) (e2 y)
    rw [map_zero, map_sum] at h1
    rw [← zero_mul (X 1), ← h1, sum_mul]
    exact sum_congr rfl fun a _ => by rw [map_mul]; ring
  · simp only [hp]
    rw [← e4 y, map_add, map_mul, map_mul, map_sum, map_sum, map_ofNat]
    congr 2
    · exact sum_congr rfl fun a _ => by rw [map_mul]
    · refine sum_congr rfl fun a _ => ?_
      rw [map_mul, map_mul, sig_CC, sig_X]
      linear_combination (CC (b a y) * CC (star (b a y)) : GR (ZMod k)) * X_mul_neg (k := k) 1

/-- identities between Gaussian integers -/
macro "gauss" : tactic => `(tactic| (
  intro y
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ext <;> simp [pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star] <;> ring))

theorem inner2 : Inner 1 ![4, 4, 8, 8] (fun a y => ![y 0, y 0, y 1, y 1] a)
    (fun a _ y => ![⟨-y 2, y 3⟩, ⟨y 2, -y 3⟩, ⟨-y 3, -y 2⟩, ⟨y 3, y 2⟩] a) := by
  refine inner_of _ _ (fun a y => ![⟨-y 2, y 3⟩, ⟨y 2, -y 3⟩, ⟨-y 3, -y 2⟩, ⟨y 3, y 2⟩] a) ?_ ?_ ?_ ?_ ?_
  · intro a
    fin_cases a
    exacts [isCoord_var 0, isCoord_var 0, isCoord_var 1, isCoord_var 1]
  · intro a
    fin_cases a
    exacts [isC_mk (isCoord_var 2).neg (isCoord_var 3), isC_mk (isCoord_var 2) (isCoord_var 3).neg,
      isC_mk (isCoord_var 3).neg (isCoord_var 2).neg, isC_mk (isCoord_var 3) (isCoord_var 2)]
  · gauss
  · gauss
  · gauss

theorem inner3 : Inner 1 (fun _ => 6) (fun a y => ![y 0, y 2, y 3, y 1] a)
    (fun a _ y => ![⟨-y 2, y 3⟩, ⟨y 0, y 1⟩, ⟨y 1, -y 0⟩, ⟨-y 3, -y 2⟩] a) := by
  refine inner_of _ _ (fun a y => ![⟨-y 2, y 3⟩, ⟨y 0, y 1⟩, ⟨y 1, -y 0⟩, ⟨-y 3, -y 2⟩] a) ?_ ?_ ?_ ?_ ?_
  · intro a
    fin_cases a
    exacts [isCoord_var 0, isCoord_var 2, isCoord_var 3, isCoord_var 1]
  · intro a
    fin_cases a
    exacts [isC_mk (isCoord_var 2).neg (isCoord_var 3), isC_mk (isCoord_var 0) (isCoord_var 1),
      isC_mk (isCoord_var 1) (isCoord_var 0).neg, isC_mk (isCoord_var 3).neg (isCoord_var 2).neg]
  · gauss
  · gauss
  · gauss

end OD4.Full
