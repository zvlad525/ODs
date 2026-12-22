import Mathlib

/-!
# Symmetric weighing matrices of odd order

`hasW z`: for every natural number `z` there are an odd `v` and a symmetric `v × v` matrix `S` with entries
0, 1, -1 and `S² = z² I`.

By Kronecker products it is enough to treat primes `p`. For odd `p` the rows and columns are the points of the
projective plane over the field `F` with `p` elements, written as the vectors `(1,a,b), (0,1,a), (0,0,1)`, and
the entry at `(x, y)` is the quadratic character of the dot product `x · y`. For `p = 2` a matrix of order 7 is
written down.
-/

open Matrix Finset
open scoped Kronecker

set_option linter.unusedSectionVars false

namespace OD4.FiveQ

/-! ## Sums over `F³` and over the points of the plane -/

section Plane

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- the dot product on `F³` -/
def dt (x y : F × F × F) : F := x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2

/-- the points of the projective plane -/
abbrev Pt (F : Type*) := (F × F) ⊕ (F ⊕ Unit)

/-- the normalized vector of a point -/
def vec : Pt F → F × F × F
  | Sum.inl (a, b) => (1, a, b)
  | Sum.inr (Sum.inl a) => (0, 1, a)
  | Sum.inr (Sum.inr _) => (0, 0, 1)

lemma dt_comm (x y : F × F × F) : dt x y = dt y x := by unfold dt; ring

lemma sum_ne_zero (g : F → ℤ) (A : ℤ) (h : ∀ a, a ≠ 0 → g a = A) :
    ∑ a, g a = g 0 + ((Fintype.card F : ℤ) - 1) * A := by
  rw [← Finset.add_sum_erase univ g (mem_univ 0),
    sum_congr rfl fun a ha => h a (ne_of_mem_erase ha), sum_const, card_erase_of_mem (mem_univ _),
    card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

lemma sum_mul_left (l : F) (hl : l ≠ 0) (g : F → ℤ) : ∑ b, g (l * b) = ∑ b, g b :=
  Equiv.sum_comp (Equiv.mulLeft₀ l hl) g

/-- For a function `f` on `F³` with `f 0 = 0` that is constant on the lines through `0` (without `0`), the sum
over `F³` is `|F| - 1` times the sum over the points. -/
lemma sum_plane (f : F × F × F → ℤ) (h0 : f (0, 0, 0) = 0)
    (hf : ∀ l, l ≠ 0 → ∀ a b c, f (l * a, l * b, l * c) = f (a, b, c)) :
    ∑ y, f y = ((Fintype.card F : ℤ) - 1) * ∑ x : Pt F, f (vec x) := by
  have h3 : ∑ c, f (0, 0, c) = ((Fintype.card F : ℤ) - 1) * f (0, 0, 1) := by
    rw [sum_ne_zero (fun c => f (0, 0, c)) (f (0, 0, 1)), h0, zero_add]
    intro c hc
    have := hf c hc 0 0 1
    simpa using this
  have h2 : ∑ b, ∑ c, f (0, b, c) = ((Fintype.card F : ℤ) - 1) * f (0, 0, 1) +
      ((Fintype.card F : ℤ) - 1) * ∑ c, f (0, 1, c) := by
    rw [sum_ne_zero (fun b => ∑ c, f (0, b, c)) (∑ c, f (0, 1, c)), h3]
    intro b hb
    show ∑ c, f (0, b, c) = _
    rw [← sum_mul_left b hb (fun c => f (0, b, c))]
    refine sum_congr rfl fun c _ => ?_
    have := hf b hb 0 1 c
    simpa using this
  have h1 : ∑ a, ∑ b, ∑ c, f (a, b, c) = ∑ b, ∑ c, f (0, b, c) +
      ((Fintype.card F : ℤ) - 1) * ∑ b, ∑ c, f (1, b, c) := by
    rw [sum_ne_zero (fun a => ∑ b, ∑ c, f (a, b, c)) (∑ b, ∑ c, f (1, b, c))]
    intro a ha
    show ∑ b, ∑ c, f (a, b, c) = _
    rw [← sum_mul_left a ha (fun b => ∑ c, f (a, b, c))]
    refine sum_congr rfl fun b _ => ?_
    show ∑ c, f (a, a * b, c) = _
    rw [← sum_mul_left a ha (fun c => f (a, a * b, c))]
    refine sum_congr rfl fun c _ => ?_
    have := hf a ha 1 b c
    simpa using this
  have hL : ∑ y, f y = ∑ a, ∑ b, ∑ c, f (a, b, c) := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => Fintype.sum_prod_type _
  have hR : ∑ x : Pt F, f (vec x) =
      ∑ b, ∑ c, f (1, b, c) + (∑ c, f (0, 1, c) + f (0, 0, 1)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [vec]
  rw [hL, h1, h2, hR]
  ring

/-- For two different points there is a vector orthogonal to the first, with the product 1 with the second. -/
lemma exists_dual {x z : Pt F} (h : x ≠ z) : ∃ w, dt (vec x) w = 0 ∧ dt (vec z) w = 1 := by
  rcases x with ⟨a, b⟩ | a | u <;> rcases z with ⟨a', b'⟩ | a' | u'
  · by_cases ha : a = a'
    · have hb : b' - b ≠ 0 := by
        intro hb
        exact h (by rw [ha, sub_eq_zero.1 hb])
      refine ⟨(-b / (b' - b), 0, 1 / (b' - b)), ?_, ?_⟩ <;> simp only [dt, vec] <;> field_simp <;> ring
    · have ha' : a' - a ≠ 0 := fun h' => ha (sub_eq_zero.1 h').symm
      refine ⟨(-a / (a' - a), 1 / (a' - a), 0), ?_, ?_⟩ <;> simp only [dt, vec] <;> field_simp <;> ring
  · exact ⟨(-a, 1, 0), by simp [dt, vec], by simp [dt, vec]⟩
  · exact ⟨(-b, 0, 1), by simp [dt, vec], by simp [dt, vec]⟩
  · exact ⟨(1, 0, 0), by simp [dt, vec], by simp [dt, vec]⟩
  · have ha' : a' - a ≠ 0 := by
      intro h'
      exact h (by rw [sub_eq_zero.1 h'])
    refine ⟨(0, -a / (a' - a), 1 / (a' - a)), ?_, ?_⟩ <;> simp only [dt, vec] <;> field_simp <;> ring
  · exact ⟨(0, -a, 1), by simp [dt, vec], by simp [dt, vec]⟩
  · exact ⟨(1, 0, 0), by simp [dt, vec], by simp [dt, vec]⟩
  · exact ⟨(0, 1, 0), by simp [dt, vec], by simp [dt, vec]⟩
  · exact absurd rfl h

lemma exists_one (x : Pt F) : ∃ w, dt (vec x) w = 1 := by
  rcases x with ⟨a, b⟩ | a | u
  · exact ⟨(1, 0, 0), by simp [dt, vec]⟩
  · exact ⟨(0, 1, 0), by simp [dt, vec]⟩
  · exact ⟨(0, 0, 1), by simp [dt, vec]⟩

/-- the substitution `y ↦ y + s w` -/
lemma sum_shift (f : F × F × F → ℤ) (w : F × F × F) (s : F) :
    ∑ y : F × F × F, f (y.1 + s * w.1, y.2.1 + s * w.2.1, y.2.2 + s * w.2.2) = ∑ y, f y :=
  Equiv.sum_comp (Equiv.addRight ((s * w.1, s * w.2.1, s * w.2.2) : F × F × F)) f

lemma dt_shift (x y w : F × F × F) (s : F) :
    dt x (y.1 + s * w.1, y.2.1 + s * w.2.1, y.2.2 + s * w.2.2) = dt x y + s * dt x w := by
  unfold dt; ring

/-- Averaging over the substitutions: `|F|` times the sum of `f` is the sum over `y` and `s`. -/
lemma card_mul_sum (f : F × F × F → ℤ) (w : F × F × F) :
    (Fintype.card F : ℤ) * ∑ y, f y =
      ∑ y : F × F × F, ∑ s, f (y.1 + s * w.1, y.2.1 + s * w.2.1, y.2.2 + s * w.2.2) := by
  rw [sum_comm, sum_congr rfl fun s _ => sum_shift f w s, sum_const, card_univ, nsmul_eq_mul]

/-- the matrix of the plane -/
def planeS (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Matrix (Pt F) (Pt F) ℤ :=
  Matrix.of fun x y => quadraticChar F (dt (vec x) (vec y))

lemma qc_cases (a : F) : quadraticChar F a = 0 ∨ quadraticChar F a = 1 ∨ quadraticChar F a = -1 := by
  by_cases ha : a = 0
  · left; rw [ha]; exact MulChar.map_zero _
  · right; exact quadraticChar_dichotomy ha

lemma sum_qc_sq : ∑ a : F, quadraticChar F a * quadraticChar F a = (Fintype.card F : ℤ) - 1 := by
  rw [sum_ne_zero (fun a => quadraticChar F a * quadraticChar F a) 1]
  · rw [show quadraticChar F 0 = 0 from MulChar.map_zero _]; ring
  · intro a ha
    have := quadraticChar_sq_one ha
    rw [sq] at this
    exact this

lemma sum_add_left (c : F) (g : F → ℤ) : ∑ s, g (c + s) = ∑ s, g s :=
  Equiv.sum_comp (Equiv.addLeft c) g

theorem planeS_sq (hF : ringChar F ≠ 2) :
    planeS F * planeS F = ((Fintype.card F : ℤ) ^ 2) • (1 : Matrix (Pt F) (Pt F) ℤ) := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq : ((Fintype.card F : ℤ) - 1) ≠ 0 := by
    have : (2 : ℤ) ≤ Fintype.card F := by exact_mod_cast hq2
    omega
  have hq0 : (Fintype.card F : ℤ) ≠ 0 := by
    have : (2 : ℤ) ≤ Fintype.card F := by exact_mod_cast hq2
    omega
  ext x z
  let f : F × F × F → ℤ := fun y => quadraticChar F (dt (vec x) y) * quadraticChar F (dt (vec z) y)
  have hS : (planeS F * planeS F) x z = ∑ y : Pt F, f (vec y) := by
    rw [mul_apply]
    refine sum_congr rfl fun y _ => ?_
    show quadraticChar F (dt (vec x) (vec y)) * quadraticChar F (dt (vec y) (vec z)) = _
    rw [dt_comm (vec y) (vec z)]
  have hpl := sum_plane f
    (by show quadraticChar F _ * _ = 0
        rw [show dt (vec x) ((0, 0, 0) : F × F × F) = 0 by simp [dt], MulChar.map_zero, zero_mul])
    (fun l hl a b c => by
      show quadraticChar F _ * quadraticChar F _ = quadraticChar F _ * quadraticChar F _
      have e : ∀ v : F × F × F, dt v (l * a, l * b, l * c) = l * dt v (a, b, c) := fun v => by
        unfold dt; ring
      rw [e, e, map_mul, map_mul]
      have := quadraticChar_sq_one hl
      linear_combination (quadraticChar F (dt (vec x) (a, b, c)) *
        quadraticChar F (dt (vec z) (a, b, c))) * this)
  rw [hS, Matrix.smul_apply, one_apply, smul_eq_mul]
  by_cases hxz : x = z
  · subst hxz
    rw [if_pos rfl, mul_one]
    obtain ⟨w, hw⟩ := exists_one x
    have h1 := card_mul_sum f w
    have h2 : ∀ y : F × F × F, ∑ s, f (y.1 + s * w.1, y.2.1 + s * w.2.1, y.2.2 + s * w.2.2) =
        (Fintype.card F : ℤ) - 1 := by
      intro y
      rw [← sum_qc_sq (F := F), ← sum_add_left (dt (vec x) y)
        (fun a => quadraticChar F a * quadraticChar F a)]
      refine sum_congr rfl fun s _ => ?_
      show quadraticChar F _ * quadraticChar F _ = _
      rw [dt_shift, hw, mul_one]
    rw [sum_congr rfl fun y _ => h2 y, sum_const, card_univ, Fintype.card_prod, Fintype.card_prod,
      nsmul_eq_mul, hpl] at h1
    push_cast at h1
    have h3 : ((Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1)) * ∑ y : Pt F, f (vec y) =
        ((Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1)) * (Fintype.card F : ℤ) ^ 2 := by
      linear_combination h1
    exact mul_left_cancel₀ (mul_ne_zero hq0 hq) h3
  · rw [if_neg hxz, mul_zero]
    obtain ⟨w, hw0, hw1⟩ := exists_dual hxz
    have h1 := card_mul_sum f w
    have h2 : ∀ y : F × F × F, ∑ s, f (y.1 + s * w.1, y.2.1 + s * w.2.1, y.2.2 + s * w.2.2) = 0 := by
      intro y
      have e : ∑ s, f (y.1 + s * w.1, y.2.1 + s * w.2.1, y.2.2 + s * w.2.2) =
          quadraticChar F (dt (vec x) y) * ∑ s, quadraticChar F (dt (vec z) y + s) := by
        rw [mul_sum]
        refine sum_congr rfl fun s _ => ?_
        show quadraticChar F _ * quadraticChar F _ = _
        rw [dt_shift, dt_shift, hw0, hw1, mul_zero, add_zero, mul_one]
      rw [e, sum_add_left (dt (vec z) y) (fun a => quadraticChar F a), quadraticChar_sum_zero hF,
        mul_zero]
    rw [sum_congr rfl fun y _ => h2 y, sum_const_zero, hpl] at h1
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hq0)).resolve_left hq

end Plane

/-! ## All weights -/

/-- There is a symmetric matrix of odd order with entries 0, 1, -1 and the square `z² I`. -/
def HasW (z : ℕ) : Prop := ∃ (v : ℕ) (S : Matrix (Fin v) (Fin v) ℤ), Odd v ∧
  (∀ i j, S i j = 0 ∨ S i j = 1 ∨ S i j = -1) ∧ Sᵀ = S ∧ S * S = ((z : ℤ) ^ 2) • 1

lemma hasW_of {ι : Type} [Fintype ι] [DecidableEq ι] (z : ℕ) (S : Matrix ι ι ℤ)
    (hodd : Odd (Fintype.card ι)) (hent : ∀ i j, S i j = 0 ∨ S i j = 1 ∨ S i j = -1) (hS : Sᵀ = S)
    (h2 : S * S = ((z : ℤ) ^ 2) • 1) : HasW z := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, S.submatrix e e, hodd, fun i j => hent _ _, ?_, ?_⟩
  · rw [transpose_submatrix, hS]
  · rw [submatrix_mul_equiv, h2]
    ext i j
    show ((z : ℤ) ^ 2) * (1 : Matrix ι ι ℤ) (e i) (e j) = ((z : ℤ) ^ 2) * (1 : Matrix _ _ ℤ) i j
    rw [one_apply, one_apply]
    simp only [EmbeddingLike.apply_eq_iff_eq]

lemma hasW_mul {z z' : ℕ} (h : HasW z) (h' : HasW z') : HasW (z * z') := by
  obtain ⟨v, S, hv, he, hS, h2⟩ := h
  obtain ⟨v', S', hv', he', hS', h2'⟩ := h'
  refine hasW_of (z * z') (S ⊗ₖ S') ?_ ?_ ?_ ?_
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hv.mul hv'
  · intro i j
    rw [kroneckerMap_apply]
    rcases he i.1 j.1 with h | h | h <;> rcases he' i.2 j.2 with h' | h' | h' <;> rw [h, h'] <;>
      norm_num
  · rw [← kroneckerMap_transpose, hS, hS']
  · rw [← mul_kronecker_mul, h2, h2', smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul]
    congr 1
    push_cast; ring

/-- the matrix for `p = 2` -/
def S7 : Fin 7 → Fin 7 → ℤ := fun i j => (![-1, 1, 1, 0, 1, 0, 0] : Fin 7 → ℤ) (i + j)

lemma hasW_two : HasW 2 := by
  have h1 : ∀ i j, S7 i j = 0 ∨ S7 i j = 1 ∨ S7 i j = -1 := by decide
  have h2 : ∀ i j, S7 j i = S7 i j := by decide
  have h3 : ∀ i j, ∑ k, S7 i k * S7 k j = if i = j then 4 else 0 := by decide +kernel
  refine hasW_of 2 (Matrix.of S7) (by rw [Fintype.card_fin]; decide) h1 ?_ ?_
  · ext i j; exact h2 i j
  · ext i j
    rw [mul_apply, Matrix.smul_apply, one_apply]
    refine (h3 i j).trans ?_
    split_ifs <;> norm_num

lemma hasW_prime (p : ℕ) (hp : p.Prime) : HasW p := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · exact hasW_two
  haveI := Fact.mk hp
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    rintro rfl
    exact absurd hodd (by decide)
  refine hasW_of p (planeS (ZMod p)) ?_ (fun x y => qc_cases _) ?_ ?_
  · simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_unit]
    obtain ⟨m, hm⟩ := hodd
    exact ⟨2 * m * m + 3 * m + 1, by rw [hm]; ring⟩
  · ext x y
    show quadraticChar (ZMod p) (dt (vec y) (vec x)) = quadraticChar (ZMod p) (dt (vec x) (vec y))
    rw [dt_comm]
  · rw [planeS_sq hchar, ZMod.card]

/-- For every `z` there is a symmetric matrix of odd order with entries 0, 1, -1 and the square `z² I`. -/
theorem hasW (z : ℕ) : HasW z := by
  induction z using induction_on_primes with
  | zero => exact ⟨1, 0, odd_one, fun _ _ => Or.inl rfl, by simp, by simp⟩
  | one =>
    refine ⟨1, 1, odd_one, fun i j => ?_, by simp, by simp⟩
    rw [Subsingleton.elim i j, one_apply_eq]; simp
  | prime_mul p a hp ih => exact hasW_mul (hasW_prime p hp) ih

end OD4.FiveQ
