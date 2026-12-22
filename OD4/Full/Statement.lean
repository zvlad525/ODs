import OD4.Full.Families

/-!
# Orthogonal designs with eight variables and without zeros: the statements

1. `array_design`: an array for four elements of the group ring `Z[i][G]`, `G` a finite commutative group. This is the array
   of Kharaghani for eight circulant matrices, written with Gaussian integers.
2. `golay_a`, `golay_b`, `golay_c`: full designs with eight variables from a quaternary Golay pair, and the three designs
   `full_24`, `full_40a`, `full_40b` of the orders 24, 40, 40.
3. `full_56`, `full_72a`, `full_72b`: designs of the orders 56, 72, 72.
4. `golay_pow2`, `golay_three_pow2`: quaternary Golay pairs of the lengths `2^a` and `3 * 2^a`, and the designs for these
   lengths.
In the types, `2_4` stands for four weights equal to 2, and so on. `golay_a_all` to `golay_c_all` and `types_56_72_all` say that
the same types exist in all larger orders `8k` (then with zeros).
-/

open Matrix OD3.Statement

namespace OD4.Full

/-- A design of order `n > 0` is full if and only if the weights add up to `n`. -/
theorem isFull_iff {n u : ℕ} {s : Fin u → ℕ} {M : Fin u → Matrix (Fin n) (Fin n) ℤ} (h : IsOD n u s M)
    (hn : 0 < n) : IsFull M ↔ ∑ i, s i = n :=
  isFull_iff_sum h hn

/-! ## 1. The array -/

/-- **The array.** Let `G` be a finite commutative group of order `k` (for example the cyclic group). Let `z_0, z_1, z_2, z_3` be
four elements of the group ring `Z[i][G]` whose coordinates are `0`, `x_j` or `-x_j`: `z a g x` is the coefficient of `g` in
`z_a`, for the values `x` of the variables, and its coordinates are the real and the imaginary part. Let
`z_0 z_0* + z_1 z_1* + z_2 z_2* + z_3 z_3* = s_0 x_0² + ... + s_{u-1} x_{u-1}²`, where `(c g)* = conj(c) g⁻¹`; the hypothesis `hz` compares
the coefficients of `h` on both sides. Then there is an `OD(8k; s_0, ..., s_{u-1})`, and it is full if and only if no
coordinate of the `z_a` is zero. -/
theorem array_design {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {u : ℕ} (s : Fin u → ℕ)
    (z : Fin 4 → G → (Fin u → ℤ) → GaussianInt)
    (hre : ∀ a g, IsCoord fun x => (z a g x).re) (him : ∀ a g, IsCoord fun x => (z a g x).im)
    (hz : ∀ (x : Fin u → ℤ) (h : G), ∑ a, ∑ g, z a (g + h) x * star (z a g x) =
      if h = 0 then ((∑ j, (s j : ℤ) * x j ^ 2 : ℤ) : GaussianInt) else 0) :
    ∃ M : Fin u → Matrix (Fin (8 * Fintype.card G)) (Fin (8 * Fintype.card G)) ℤ,
      IsOD (8 * Fintype.card G) u s M ∧
      (IsFull M ↔ ∀ a g, (∃ x, (z a g x).re ≠ 0) ∧ ∃ x, (z a g x).im ≠ 0) :=
  array_exists s z hre him hz

/-! ## 2. Designs from quaternary Golay pairs -/

/-- From a quaternary Golay pair of length `g`: a full `OD(8(4g+1); 2_4, (8g)_4)`. -/
theorem golay_a {g : ℕ} {A B : ℕ → GaussianInt} (h : IsGolay g A B) :
    HasFullOD (8 * (4 * g + 1)) ![2, 2, 2, 2, 8 * g, 8 * g, 8 * g, 8 * g] :=
  (fam_a h _ le_rfl).full (by omega) (by
    simp only [Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega)

/-- From a quaternary Golay pair of length `g`: a full `OD(8(4g+3); 4, 4, 8, 8, (8g)_4)`. -/
theorem golay_b {g : ℕ} {A B : ℕ → GaussianInt} (h : IsGolay g A B) :
    HasFullOD (8 * (4 * g + 3)) ![4, 4, 8, 8, 8 * g, 8 * g, 8 * g, 8 * g] :=
  (fam_b h _ le_rfl).full (by omega) (by
    simp only [Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega)

/-- From a quaternary Golay pair of length `g`: a full `OD(8(4g+3); 6_4, (8g)_4)`. -/
theorem golay_c {g : ℕ} {A B : ℕ → GaussianInt} (h : IsGolay g A B) :
    HasFullOD (8 * (4 * g + 3)) ![6, 6, 6, 6, 8 * g, 8 * g, 8 * g, 8 * g] :=
  (fam_c h _ le_rfl).full (by omega) (by
    simp only [Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega)

/-- The type of `golay_a` in all orders `8k` with `k ≥ 4g + 1`. -/
theorem golay_a_all {g : ℕ} {A B : ℕ → GaussianInt} (h : IsGolay g A B) (k : ℕ) (hk : 4 * g + 1 ≤ k) :
    HasOD (8 * k) ![2, 2, 2, 2, 8 * g, 8 * g, 8 * g, 8 * g] :=
  fam_a h k hk

/-- The type of `golay_b` in all orders `8k` with `k ≥ 4g + 3`. -/
theorem golay_b_all {g : ℕ} {A B : ℕ → GaussianInt} (h : IsGolay g A B) (k : ℕ) (hk : 4 * g + 3 ≤ k) :
    HasOD (8 * k) ![4, 4, 8, 8, 8 * g, 8 * g, 8 * g, 8 * g] :=
  fam_b h k hk

/-- The type of `golay_c` in all orders `8k` with `k ≥ 4g + 3`. -/
theorem golay_c_all {g : ℕ} {A B : ℕ → GaussianInt} (h : IsGolay g A B) (k : ℕ) (hk : 4 * g + 3 ≤ k) :
    HasOD (8 * k) ![6, 6, 6, 6, 8 * g, 8 * g, 8 * g, 8 * g] :=
  fam_c h k hk

/-- A full `OD(24; 2_4, 4_4)`. -/
theorem full_24 : HasFullOD 24 ![2, 2, 2, 2, 4, 4, 4, 4] :=
  type_24.full (by omega) (by decide)

/-- A full `OD(40; 4, 4, 8, 8, 4_4)`. -/
theorem full_40a : HasFullOD 40 ![4, 4, 8, 8, 4, 4, 4, 4] :=
  type_40a.full (by omega) (by decide)

/-- A full `OD(40; 6_4, 4_4)`. -/
theorem full_40b : HasFullOD 40 ![6, 6, 6, 6, 4, 4, 4, 4] :=
  type_40b.full (by omega) (by decide)

/-! ## 3. The orders 56 and 72 -/

/-- A full `OD(56; 2_4, 8, 8, 16, 16)`. -/
theorem full_56 : HasFullOD 56 ![2, 2, 2, 2, 8, 8, 16, 16] :=
  (type_56 7 le_rfl).full (by omega) (by decide)

/-- A full `OD(72; 4, 4, 8, 8, 8, 8, 16, 16)`. -/
theorem full_72a : HasFullOD 72 ![4, 4, 8, 8, 8, 8, 16, 16] :=
  (type_72a 9 le_rfl).full (by omega) (by decide)

/-- A full `OD(72; 6_4, 8, 8, 16, 16)`. -/
theorem full_72b : HasFullOD 72 ![6, 6, 6, 6, 8, 8, 16, 16] :=
  (type_72b 9 le_rfl).full (by omega) (by decide)

/-- The same three types in all larger orders `8k`. -/
theorem types_56_72_all (k : ℕ) :
    (7 ≤ k → HasOD (8 * k) ![2, 2, 2, 2, 8, 8, 16, 16]) ∧
    (9 ≤ k → HasOD (8 * k) ![4, 4, 8, 8, 8, 8, 16, 16]) ∧
    (9 ≤ k → HasOD (8 * k) ![6, 6, 6, 6, 8, 8, 16, 16]) :=
  ⟨type_56 k, type_72a k, type_72b k⟩

/-! ## 4. The lengths `2^a` and `3 * 2^a` -/

/-- There is a quaternary Golay pair of the length `2^a`, for every `a`. -/
theorem golay_pow2 (a : ℕ) : ∃ A B, IsGolay (2 ^ a) A B := by
  have h := golay_double_exists ⟨_, _, golay_one⟩ a
  rwa [one_mul] at h

/-- There is a quaternary Golay pair of the length `3 * 2^a`, for every `a`. -/
theorem golay_three_pow2 (a : ℕ) : ∃ A B, IsGolay (3 * 2 ^ a) A B :=
  golay_double_exists ⟨_, _, golay_three⟩ a

/-- For every length `g = 2^a` and `g = 3 * 2^a` there are full designs `OD(8(4g+1); 2_4, (8g)_4)`,
`OD(8(4g+3); 4, 4, 8, 8, (8g)_4)` and `OD(8(4g+3); 6_4, (8g)_4)`. -/
theorem full_families (a g : ℕ) (hg : g = 2 ^ a ∨ g = 3 * 2 ^ a) :
    HasFullOD (8 * (4 * g + 1)) ![2, 2, 2, 2, 8 * g, 8 * g, 8 * g, 8 * g] ∧
    HasFullOD (8 * (4 * g + 3)) ![4, 4, 8, 8, 8 * g, 8 * g, 8 * g, 8 * g] ∧
    HasFullOD (8 * (4 * g + 3)) ![6, 6, 6, 6, 8 * g, 8 * g, 8 * g, 8 * g] := by
  have h : ∃ A B, IsGolay g A B := by
    rcases hg with rfl | rfl
    · exact golay_pow2 a
    · exact golay_three_pow2 a
  obtain ⟨A, B, h⟩ := h
  exact ⟨golay_a h, golay_b h, golay_c h⟩

end OD4.Full
