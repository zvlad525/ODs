import OD4.Ratio.Statement3
import OD4.Ratio.Quat26

/-! The types of the vector with `s = 26`. -/

namespace OD4.Ratio

open OD4.Weak

theorem weak_1_3_26_78 : HasWeak ![1, 3, 26, 78] :=
  ⟨ZMod 39, inferInstance, inferInstance, by decide, ⟨sol_1_3_26_78⟩⟩

/-- An `OD(156; 1, 3, 26, 78)`. -/
theorem od156_1_3_26_78 : OD4.HasOD 156 ![1, 3, 26, 78] := by
  have h := weak_design sol_1_3_26_78
  rwa [ZMod.card] at h

/-- All types `(g m₁², 3g m₂², 26g m₃², 78g m₄²)`. -/
theorem theorem_1_3_26_78 (g m1 m2 m3 m4 : ℕ) : ∃ N, ∀ n, N ≤ n →
    OD4.HasOD (4 * n) ![g * m1 ^ 2, 3 * g * m2 ^ 2, 26 * g * m3 ^ 2, 78 * g * m4 ^ 2] :=
  quat_types 26 weak_1_3_26_78 g m1 m2 m3 m4

end OD4.Ratio
