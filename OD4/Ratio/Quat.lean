import OD4.Weak.Statement

/-!
# The quaternion lemma for ratio 3

Let `H` be a finite abelian group of odd order and `r = (r₀, r₁, r₂, r₃)` elements of the group ring
with coefficients `0, 1, -1`, with pairwise disjoint supports that do not contain the identity,
`r₀* = -r₀`, `(r₁ + r₂ + r₃)* = -(r₁ + r₂ + r₃)` and `∑ j, r_j r_j* = s`. Then the rows
`(1, 0, 0, 0)`, `(0, 1, 1, 1)`, `(r₀, r₁, r₂, r₃)`,
`(-(r₁+r₂+r₃), r₀+r₃-r₂, r₀+r₁-r₃, r₀+r₂-r₁)` are a weak solution of type `(1, 3, s, 3s)`.
The theorems are in `Statement3.lean`; here are the construction `ofQuat` and its parts.
The last row is `(i + j + k)` times the third one as quaternions.
-/

open Matrix Finset

namespace OD4.Ratio

open OD4.Weak OD3.Statement

/-! ## The four rows -/

section Rows

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- the four rows for matrices `a, b, c, d` -/
def quatRows (a b c d : Matrix κ κ ℤ) : Fin 4 → Fin 4 → Matrix κ κ ℤ :=
  ![![1, 0, 0, 0],
    ![0, 1, 1, 1],
    ![a, b, c, d],
    ![-(b + c + d), a + d - c, a + b - d, a + c - b]]

/-- the norms of the rows; for the last row this is an identity in every ring -/
lemma quat_sq (a b c d : Matrix κ κ ℤ) (s : ℕ)
    (h : a * aᵀ + b * bᵀ + c * cᵀ + d * dᵀ = (s : ℤ) • 1) (i : Fin 4) :
    ∑ j, quatRows a b c d i j * (quatRows a b c d i j)ᵀ
      = (((![1, 3, s, 3 * s] : Fin 4 → ℕ) i : ℕ) : ℤ) • 1 := by
  rw [Fin.sum_univ_four]
  fin_cases i
  · show (1 : Matrix κ κ ℤ) * (1 : Matrix κ κ ℤ)ᵀ + 0 * (0 : Matrix κ κ ℤ)ᵀ
        + 0 * (0 : Matrix κ κ ℤ)ᵀ + 0 * (0 : Matrix κ κ ℤ)ᵀ = ((1 : ℕ) : ℤ) • 1
    simp
  · show 0 * (0 : Matrix κ κ ℤ)ᵀ + (1 : Matrix κ κ ℤ) * (1 : Matrix κ κ ℤ)ᵀ
        + (1 : Matrix κ κ ℤ) * (1 : Matrix κ κ ℤ)ᵀ
        + (1 : Matrix κ κ ℤ) * (1 : Matrix κ κ ℤ)ᵀ = ((3 : ℕ) : ℤ) • 1
    simp only [Matrix.zero_mul, transpose_one, Matrix.mul_one, zero_add]
    push_cast
    rw [show (3 : ℤ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  · exact h
  · show -(b + c + d) * (-(b + c + d))ᵀ + (a + d - c) * (a + d - c)ᵀ
        + (a + b - d) * (a + b - d)ᵀ + (a + c - b) * (a + c - b)ᵀ = ((3 * s : ℕ) : ℤ) • 1
    have key : -(b + c + d) * (-(b + c + d))ᵀ + (a + d - c) * (a + d - c)ᵀ
        + (a + b - d) * (a + b - d)ᵀ + (a + c - b) * (a + c - b)ᵀ
        = (a * aᵀ + b * bᵀ + c * cᵀ + d * dᵀ) + (a * aᵀ + b * bᵀ + c * cᵀ + d * dᵀ)
          + (a * aᵀ + b * bᵀ + c * cᵀ + d * dᵀ) := by
      simp only [transpose_add, transpose_sub, transpose_neg, Matrix.add_mul, Matrix.mul_add,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg]
      abel
    rw [key, h, ← add_smul, ← add_smul]
    congr 1
    push_cast
    ring

/-- different rows are anti-amicable -/
lemma quat_anti (a b c d : Matrix κ κ ℤ) (ha : aᵀ = -a) (ht : (b + c + d)ᵀ = -(b + c + d))
    (i l : Fin 4) (hil : i ≠ l) :
    ∑ j, quatRows a b c d i j * (quatRows a b c d l j)ᵀ
      + ∑ j, quatRows a b c d l j * (quatRows a b c d i j)ᵀ = 0 := by
  have h01 : (1 * (0 : Matrix κ κ ℤ)ᵀ + 0 * (1 : Matrix κ κ ℤ)ᵀ + 0 * (1 : Matrix κ κ ℤ)ᵀ
        + 0 * (1 : Matrix κ κ ℤ)ᵀ)
      + (0 * (1 : Matrix κ κ ℤ)ᵀ + 1 * (0 : Matrix κ κ ℤ)ᵀ + 1 * (0 : Matrix κ κ ℤ)ᵀ
        + 1 * (0 : Matrix κ κ ℤ)ᵀ) = 0 := by
    simp
  have h02 : (1 * aᵀ + 0 * bᵀ + 0 * cᵀ + 0 * dᵀ)
      + (a * (1 : Matrix κ κ ℤ)ᵀ + b * (0 : Matrix κ κ ℤ)ᵀ + c * (0 : Matrix κ κ ℤ)ᵀ
        + d * (0 : Matrix κ κ ℤ)ᵀ) = 0 := by
    simp [ha]
  have h03 : (1 * (-(b + c + d))ᵀ + 0 * (a + d - c)ᵀ + 0 * (a + b - d)ᵀ + 0 * (a + c - b)ᵀ)
      + (-(b + c + d) * (1 : Matrix κ κ ℤ)ᵀ + (a + d - c) * (0 : Matrix κ κ ℤ)ᵀ
        + (a + b - d) * (0 : Matrix κ κ ℤ)ᵀ + (a + c - b) * (0 : Matrix κ κ ℤ)ᵀ) = 0 := by
    rw [transpose_neg, ht]
    simp only [transpose_zero, transpose_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      Matrix.one_mul, add_zero]
    abel
  have h12 : (0 * aᵀ + 1 * bᵀ + 1 * cᵀ + 1 * dᵀ)
      + (a * (0 : Matrix κ κ ℤ)ᵀ + b * (1 : Matrix κ κ ℤ)ᵀ + c * (1 : Matrix κ κ ℤ)ᵀ
        + d * (1 : Matrix κ κ ℤ)ᵀ) = 0 := by
    simp only [transpose_zero, transpose_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      Matrix.one_mul, add_zero, zero_add]
    rw [← transpose_add, ← transpose_add, ht]
    abel
  have h13 : (0 * (-(b + c + d))ᵀ + 1 * (a + d - c)ᵀ + 1 * (a + b - d)ᵀ + 1 * (a + c - b)ᵀ)
      + (-(b + c + d) * (0 : Matrix κ κ ℤ)ᵀ + (a + d - c) * (1 : Matrix κ κ ℤ)ᵀ
        + (a + b - d) * (1 : Matrix κ κ ℤ)ᵀ + (a + c - b) * (1 : Matrix κ κ ℤ)ᵀ) = 0 := by
    simp only [transpose_zero, transpose_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      Matrix.one_mul, add_zero, zero_add, transpose_add, transpose_sub, ha]
    abel
  have h23 : (a * (-(b + c + d))ᵀ + b * (a + d - c)ᵀ + c * (a + b - d)ᵀ + d * (a + c - b)ᵀ)
      + (-(b + c + d) * aᵀ + (a + d - c) * bᵀ + (a + b - d) * cᵀ + (a + c - b) * dᵀ) = 0 := by
    simp only [transpose_add, transpose_sub, transpose_neg, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg]
    abel
  have key : ∀ i l : Fin 4, i < l →
      ∑ j, quatRows a b c d i j * (quatRows a b c d l j)ᵀ
        + ∑ j, quatRows a b c d l j * (quatRows a b c d i j)ᵀ = 0 := by
    intro i l h
    simp only [Fin.sum_univ_four]
    fin_cases i <;> fin_cases l
    · exact absurd h (by decide)
    · exact h01
    · exact h02
    · exact h03
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact h12
    · exact h13
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact h23
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  rcases lt_or_gt_of_ne hil with h | h
  · exact key i l h
  · rw [add_comm]
    exact key l i h

/-- the entries of the four rows -/
lemma quatRows_apply (a b c d : Matrix κ κ ℤ)
    (x z : κ) (i j : Fin 4) :
    quatRows a b c d i j x z
      = (![![(1 : Matrix κ κ ℤ) x z, 0, 0, 0],
          ![0, (1 : Matrix κ κ ℤ) x z, (1 : Matrix κ κ ℤ) x z, (1 : Matrix κ κ ℤ) x z],
          ![a x z, b x z, c x z, d x z],
          ![-(b x z + c x z + d x z), a x z + d x z - c x z, a x z + b x z - d x z,
            a x z + c x z - b x z]] : Fin 4 → Fin 4 → ℤ) i j := by
  fin_cases i <;> fin_cases j <;> rfl

end Rows

/-! ## The group ring elements -/

section Group

variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

/-- the same four rows for numbers: the coefficients at one group element -/
def quatVals (e a b c d : ℤ) : Fin 4 → Fin 4 → ℤ :=
  ![![e, 0, 0, 0],
    ![0, e, e, e],
    ![a, b, c, d],
    ![-(b + c + d), a + d - c, a + b - d, a + c - b]]

lemma quatVals_ok (e a b c d : ℤ) (he : e = 0 ∨ e = 1) (ha : a = 0 ∨ a = 1 ∨ a = -1)
    (hb : b = 0 ∨ b = 1 ∨ b = -1) (hc : c = 0 ∨ c = 1 ∨ c = -1) (hd : d = 0 ∨ d = 1 ∨ d = -1)
    (ea : e = 0 ∨ a = 0) (eb : e = 0 ∨ b = 0) (ec : e = 0 ∨ c = 0) (ed : e = 0 ∨ d = 0)
    (ab : a = 0 ∨ b = 0) (ac : a = 0 ∨ c = 0) (ad : a = 0 ∨ d = 0) (bc' : b = 0 ∨ c = 0)
    (bd : b = 0 ∨ d = 0) (cd : c = 0 ∨ d = 0) :
    (∀ i j, quatVals e a b c d i j = 0 ∨ quatVals e a b c d i j = 1
      ∨ quatVals e a b c d i j = -1) ∧
    (∀ i l j, i ≠ l → quatVals e a b c d i j = 0 ∨ quatVals e a b c d l j = 0) := by
  -- at most one of the five numbers is not zero
  by_cases h1 : e = 0
  · by_cases h2 : a = 0
    · by_cases h3 : b = 0
      · by_cases h4 : c = 0
        · subst h1 h2 h3 h4
          rcases hd with rfl | rfl | rfl <;> decide
        · have h5 : d = 0 := cd.resolve_left h4
          subst h1 h2 h3 h5
          rcases hc with rfl | rfl | rfl <;> decide
      · have h4 : c = 0 := bc'.resolve_left h3
        have h5 : d = 0 := bd.resolve_left h3
        subst h1 h2 h4 h5
        rcases hb with rfl | rfl | rfl <;> decide
    · have h3 : b = 0 := ab.resolve_left h2
      have h4 : c = 0 := ac.resolve_left h2
      have h5 : d = 0 := ad.resolve_left h2
      subst h1 h3 h4 h5
      rcases ha with rfl | rfl | rfl <;> decide
  · have h2 : a = 0 := ea.resolve_left h1
    have h3 : b = 0 := eb.resolve_left h1
    have h4 : c = 0 := ec.resolve_left h1
    have h5 : d = 0 := ed.resolve_left h1
    subst h2 h3 h4 h5
    rcases he with rfl | rfl <;> decide

lemma circulant_mul_tr (a b : H → ℤ) (x z : H) :
    (circulant a * (circulant b)ᵀ) x z = ∑ h, a h * b (h - (x - z)) := by
  rw [Matrix.mul_apply]
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun t => ?_
  have e : z - t = x - t - (x - z) := by abel
  simp only [transpose_apply, circulant_apply, Equiv.subLeft_apply, e]

/-- The weak solution of the quaternion lemma. -/
def ofQuat (r : Fin 4 → H → ℤ)
    (ent : ∀ j g, r j g = 0 ∨ r j g = 1 ∨ r j g = -1)
    (disj : ∀ j k, j ≠ k → ∀ g, r j g = 0 ∨ r k g = 0)
    (zero : ∀ j, r j 0 = 0)
    (skew0 : ∀ g, r 0 (-g) = -r 0 g)
    (skew : ∀ g, r 1 (-g) + r 2 (-g) + r 3 (-g) = -(r 1 g + r 2 g + r 3 g))
    (s : ℕ) (norm : ∀ g, ∑ j, ∑ h, r j h * r j (h - g) = if g = 0 then (s : ℤ) else 0) :
    WeakSol H ![1, 3, s, 3 * s] := by
  let dl : H → ℤ := fun g => if g = 0 then 1 else 0
  let y : Fin 4 → Fin 4 → H → ℤ :=
    fun i j g => quatVals (dl g) (r 0 g) (r 1 g) (r 2 g) (r 3 g) i j
  have dmem : ∀ g, dl g = 0 ∨ dl g = 1 := fun g => by
    by_cases h : g = 0 <;> simp [dl, h]
  have dz : ∀ j g, dl g = 0 ∨ r j g = 0 := fun j g => by
    by_cases h : g = 0
    · exact Or.inr (by rw [h]; exact zero j)
    · exact Or.inl (if_neg h)
  have ok := fun g => quatVals_ok (dl g) (r 0 g) (r 1 g) (r 2 g) (r 3 g) (dmem g) (ent 0 g)
    (ent 1 g) (ent 2 g) (ent 3 g) (dz 0 g) (dz 1 g) (dz 2 g) (dz 3 g)
    (disj 0 1 (by decide) g) (disj 0 2 (by decide) g) (disj 0 3 (by decide) g)
    (disj 1 2 (by decide) g) (disj 1 3 (by decide) g) (disj 2 3 (by decide) g)
  set R : Fin 4 → Matrix H H ℤ := fun j => circulant (r j) with hR
  have rows : ∀ i j, circulant (y i j) = quatRows (R 0) (R 1) (R 2) (R 3) i j := by
    intro i j
    ext x z
    have e1 : (1 : Matrix H H ℤ) x z = dl (x - z) := by
      simp only [dl, Matrix.one_apply, sub_eq_zero]
    rw [quatRows_apply, e1]
    rfl
  have h0 : (R 0)ᵀ = -R 0 := by
    ext x z
    have e : z - x = -(x - z) := by abel
    simp only [R, transpose_apply, circulant_apply, Matrix.neg_apply, e, skew0]
  have ht : (R 1 + R 2 + R 3)ᵀ = -(R 1 + R 2 + R 3) := by
    ext x z
    have e : z - x = -(x - z) := by abel
    simp only [R, transpose_apply, Matrix.add_apply, circulant_apply, Matrix.neg_apply, e, skew]
  have hn : R 0 * (R 0)ᵀ + R 1 * (R 1)ᵀ + R 2 * (R 2)ᵀ + R 3 * (R 3)ᵀ = (s : ℤ) • 1 := by
    ext x z
    have := norm (x - z)
    rw [Fin.sum_univ_four] at this
    simp only [R, Matrix.add_apply, circulant_mul_tr, this, Matrix.smul_apply, Matrix.one_apply,
      sub_eq_zero, smul_eq_mul, mul_ite, mul_one, mul_zero]
  refine
    { Y := fun i j => circulant (y i j)
      ρ := Equiv.neg H
      inv := fun x => neg_neg x
      ent := fun i j a b => (ok (a - b)).1 i j
      comm := fun i j k l => circulant_mul_comm _ _
      commT := fun i j k l => by rw [transpose_circulant, circulant_mul_comm]
      refl := fun i j a b => ?_
      disj := fun i l j h a b => (ok (a - b)).2 i l j h
      sq := fun i => ?_
      anti := fun i l h => ?_ }
  · show y i j (-a - -b) = y i j (b - a)
    rw [neg_sub_neg]
  · show ∑ j, circulant (y i j) * (circulant (y i j))ᵀ = _
    simp only [rows]
    exact quat_sq _ _ _ _ s hn i
  · show ∑ j, circulant (y i j) * (circulant (y l j))ᵀ
      + ∑ j, circulant (y l j) * (circulant (y i j))ᵀ = 0
    simp only [rows]
    exact quat_anti _ _ _ _ h0 ht i l h

end Group

/-- All types `(g m₁², 3g m₂², s g m₃², 3s g m₄²)` from a weak solution of type `(1, 3, s, 3s)`. -/
theorem quat_types (s : ℕ) (h : HasWeak ![1, 3, s, 3 * s]) (g m1 m2 m3 m4 : ℕ) :
    ∃ N, ∀ n, N ≤ n → OD4.HasOD (4 * n)
      ![g * m1 ^ 2, 3 * g * m2 ^ 2, s * g * m3 ^ 2, 3 * s * g * m4 ^ 2] := by
  have hW := times_squares (OD4.Weak.closure h g) ![m1, m2, m3, m4]
  have key : (fun i => g * (![1, 3, s, 3 * s] : Fin 4 → ℕ) i
        * (![m1, m2, m3, m4] : Fin 4 → ℕ) i ^ 2)
      = ![g * m1 ^ 2, 3 * g * m2 ^ 2, s * g * m3 ^ 2, 3 * s * g * m4 ^ 2] := by
    funext i
    fin_cases i
    · exact show g * 1 * m1 ^ 2 = g * m1 ^ 2 by ring
    · exact show g * 3 * m2 ^ 2 = 3 * g * m2 ^ 2 by ring
    · exact show g * s * m3 ^ 2 = s * g * m3 ^ 2 by ring
    · exact show g * (3 * s) * m4 ^ 2 = 3 * s * g * m4 ^ 2 by ring
  rw [key] at hW
  exact weak_large hW

end OD4.Ratio
