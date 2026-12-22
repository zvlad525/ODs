import OD4.Ratio.Statement3
import OD4.Ratio.Quat38

/-! The types of the vector with `s = 38`. -/

namespace OD4.Ratio

open OD4.Weak

theorem weak_1_3_38_114 : HasWeak ![1, 3, 38, 114] :=
  ⟨ZMod 39, inferInstance, inferInstance, by decide, ⟨sol_1_3_38_114⟩⟩

/-- An `OD(156; 1, 3, 38, 114)`. -/
theorem od156_1_3_38_114 : OD4.HasOD 156 ![1, 3, 38, 114] := by
  have h := weak_design sol_1_3_38_114
  rwa [ZMod.card] at h

/-- All types `(g m₁², 3g m₂², 38g m₃², 114g m₄²)`. -/
theorem theorem_1_3_38_114 (g m1 m2 m3 m4 : ℕ) : ∃ N, ∀ n, N ≤ n →
    OD4.HasOD (4 * n) ![g * m1 ^ 2, 3 * g * m2 ^ 2, 38 * g * m3 ^ 2, 114 * g * m4 ^ 2] :=
  quat_types 38 weak_1_3_38_114 g m1 m2 m3 m4

end OD4.Ratio
