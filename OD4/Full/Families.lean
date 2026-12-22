import OD4.Full.Outer

/-!
# The types with eight variables

The inner half designs of `OD4/Full/Half.lean` with the outer half designs of `OD4/Full/Outer.lean`.
-/

open OD3.Statement

namespace OD4.Full

/-- a design whose weights add up to the order is full -/
lemma HasOD.full {n u : ℕ} {s : Fin u → ℕ} (h : HasOD n s) (hn : 0 < n) (hs : ∑ i, s i = n) : HasFullOD n s := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, hM, (isFull_iff_sum hM hn).2 hs⟩

lemma append_eq {s s' : Fin 4 → ℕ} : Fin.append s s' = ![s 0, s 1, s 2, s 3, s' 0, s' 1, s' 2, s' 3] := by
  funext i
  fin_cases i <;> rfl

section Golay

variable {g : ℕ} {A B : ℕ → GaussianInt}

theorem fam_a (h : IsGolay g A B) (k : ℕ) (hk : 4 * g + 1 ≤ k) :
    HasOD (8 * k) ![2, 2, 2, 2, 8 * g, 8 * g, 8 * g, 8 * g] := by
  have h1 := combine inner1 (outerG h) (k := k) (by omega)
  rwa [append_eq] at h1

theorem fam_b (h : IsGolay g A B) (k : ℕ) (hk : 4 * g + 3 ≤ k) :
    HasOD (8 * k) ![4, 4, 8, 8, 8 * g, 8 * g, 8 * g, 8 * g] := by
  have h1 := combine inner2 (outerG h) (k := k) (by omega)
  rwa [append_eq] at h1

theorem fam_c (h : IsGolay g A B) (k : ℕ) (hk : 4 * g + 3 ≤ k) :
    HasOD (8 * k) ![6, 6, 6, 6, 8 * g, 8 * g, 8 * g, 8 * g] := by
  have h1 := combine inner3 (outerG h) (k := k) (by omega)
  rwa [append_eq] at h1

end Golay

theorem type_24 : HasOD 24 ![2, 2, 2, 2, 4, 4, 4, 4] := by
  have h1 := combine inner1 outer1 (k := 3) (by omega)
  rwa [append_eq] at h1

theorem type_40a : HasOD 40 ![4, 4, 8, 8, 4, 4, 4, 4] := by
  have h1 := combine inner2 outer1 (k := 5) (by omega)
  rwa [append_eq] at h1

theorem type_40b : HasOD 40 ![6, 6, 6, 6, 4, 4, 4, 4] := by
  have h1 := combine inner3 outer1 (k := 5) (by omega)
  rwa [append_eq] at h1

theorem type_56 (k : ℕ) (hk : 7 ≤ k) : HasOD (8 * k) ![2, 2, 2, 2, 8, 8, 16, 16] := by
  have h1 := combine inner1 outer2 (k := k) (by omega)
  rwa [append_eq] at h1

theorem type_72a (k : ℕ) (hk : 9 ≤ k) : HasOD (8 * k) ![4, 4, 8, 8, 8, 8, 16, 16] := by
  have h1 := combine inner2 outer2 (k := k) (by omega)
  rwa [append_eq] at h1

theorem type_72b (k : ℕ) (hk : 9 ≤ k) : HasOD (8 * k) ![6, 6, 6, 6, 8, 8, 16, 16] := by
  have h1 := combine inner3 outer2 (k := k) (by omega)
  rwa [append_eq] at h1

end OD4.Full
