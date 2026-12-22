import OD4.Full.Five
import OD4.Full.Halves

/-!
# Orthogonal designs with eight variables and without zeros: more statements

`HasFullOD n s`: there is an orthogonal design of order `n` and type `s` in which every entry is nonzero. `HasOD n s`: there is an
orthogonal design of order `n` and type `s`. `IsGolay g A B`: the sequences `A, B` are a quaternary Golay pair of length `g`.
(All three from `OD4/Full/Defs.lean`.) In the types, `2_4` stands for four weights equal to 2, and so on.

1. `golay_d`: from a quaternary Golay pair of length `g` a full `OD(8(2g+1); 2_4, (4g)_4)`; `golay_d_all`: the same type in all
   orders `8k` with `k ≥ 2g+1`; `full_family_d`: the lengths `2^a`, `3 * 2^a`, `5 * 2^a`; `full_56b`, `full_88`: the lengths 3 and 5.
   With the lengths `1` and `2g` in place of `g` this gives the types of `full_24` and `golay_a` in `OD4/Full/Statement.lean`.
2. `full_40c`, `full_40d`, `full_56c`, `full_56d`: full designs from a hermitian and a skew half; `types_40_56_all`: the same types
   in all larger orders `8k`.
-/

open OD3.Statement

namespace OD4.Full

/-! ## 1. The types `(2_4, (4g)_4)` -/

/-- From a quaternary Golay pair of length `g`: a full `OD(8(2g+1); 2_4, (4g)_4)`. -/
theorem golay_d {g : ℕ} {A B : ℕ → GaussianInt} (h : IsGolay g A B) :
    HasFullOD (8 * (2 * g + 1)) ![2, 2, 2, 2, 4 * g, 4 * g, 4 * g, 4 * g] :=
  (rows_exists h le_rfl).full (by omega) (by
    simp only [Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega)

/-- The type of `golay_d` in all orders `8k` with `k ≥ 2g + 1`. -/
theorem golay_d_all {g : ℕ} {A B : ℕ → GaussianInt} (h : IsGolay g A B) (k : ℕ) (hk : 2 * g + 1 ≤ k) :
    HasOD (8 * k) ![2, 2, 2, 2, 4 * g, 4 * g, 4 * g, 4 * g] :=
  rows_exists h hk

/-- A full `OD(8(2g+1); 2_4, (4g)_4)` for every length `g = 2^a`, `g = 3 * 2^a` and `g = 5 * 2^a`. -/
theorem full_family_d (a g : ℕ) (hg : g = 2 ^ a ∨ g = 3 * 2 ^ a ∨ g = 5 * 2 ^ a) :
    HasFullOD (8 * (2 * g + 1)) ![2, 2, 2, 2, 4 * g, 4 * g, 4 * g, 4 * g] := by
  have h : ∃ A B, IsGolay g A B := by
    rcases hg with rfl | rfl | rfl
    · exact golay_pow2 a
    · exact golay_three_pow2 a
    · exact golay_five_pow2 a
  obtain ⟨A, B, h⟩ := h
  exact golay_d h

/-- A full `OD(56; 2_4, 12_4)`. -/
theorem full_56b : HasFullOD 56 ![2, 2, 2, 2, 12, 12, 12, 12] := golay_d golay_three

/-- A full `OD(88; 2_4, 20_4)`. -/
theorem full_88 : HasFullOD 88 ![2, 2, 2, 2, 20, 20, 20, 20] := golay_d golay_five

/-! ## 2. Hermitian and skew halves -/

/-- The four types in all orders `8k` with `k ≥ 5` and with `k ≥ 7`. -/
theorem types_40_56_all (k : ℕ) :
    (5 ≤ k → HasOD (8 * k) ![5, 5, 5, 5, 5, 5, 5, 5]) ∧
    (5 ≤ k → HasOD (8 * k) ![2, 2, 8, 8, 5, 5, 5, 5]) ∧
    (7 ≤ k → HasOD (8 * k) ![5, 5, 5, 5, 9, 9, 9, 9]) ∧
    (7 ≤ k → HasOD (8 * k) ![2, 2, 8, 8, 9, 9, 9, 9]) := by
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · have h1 := pair5 half5 half5 hk
    rwa [append_eq] at h1
  · have h1 := pair5 half28 half5 hk
    rwa [append_eq] at h1
  · have h1 := pair7 half5 hk
    rwa [append_eq] at h1
  · have h1 := pair7 half28 hk
    rwa [append_eq] at h1

/-- A full `OD(40; 5_8)`. -/
theorem full_40c : HasFullOD 40 ![5, 5, 5, 5, 5, 5, 5, 5] :=
  ((types_40_56_all 5).1 le_rfl).full (by omega) (by decide)

/-- A full `OD(40; 2, 2, 8, 8, 5_4)`. -/
theorem full_40d : HasFullOD 40 ![2, 2, 8, 8, 5, 5, 5, 5] :=
  ((types_40_56_all 5).2.1 le_rfl).full (by omega) (by decide)

/-- A full `OD(56; 5_4, 9_4)`. -/
theorem full_56c : HasFullOD 56 ![5, 5, 5, 5, 9, 9, 9, 9] :=
  ((types_40_56_all 7).2.2.1 le_rfl).full (by omega) (by decide)

/-- A full `OD(56; 2, 2, 8, 8, 9_4)`. -/
theorem full_56d : HasFullOD 56 ![2, 2, 8, 8, 9, 9, 9, 9] :=
  ((types_40_56_all 7).2.2.2 le_rfl).full (by omega) (by decide)

end OD4.Full
