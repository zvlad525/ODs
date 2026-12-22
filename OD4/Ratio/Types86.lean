import OD4.Ratio.Statement3
import OD4.Ratio.Quat86

/-! The types of the vector with `s = 86`. -/

namespace OD4.Ratio

open OD4.Weak

theorem weak_1_3_86_258 : HasWeak ![1, 3, 86, 258] :=
  ⟨ZMod 87, inferInstance, inferInstance, by decide, ⟨sol_1_3_86_258⟩⟩

/-- An `OD(348; 1, 3, 86, 258)`. -/
theorem od348_1_3_86_258 : OD4.HasOD 348 ![1, 3, 86, 258] := by
  have h := weak_design sol_1_3_86_258
  rwa [ZMod.card] at h

/-- All types `(g m₁², 3g m₂², 86g m₃², 258g m₄²)`. -/
theorem theorem_1_3_86_258 (g m1 m2 m3 m4 : ℕ) : ∃ N, ∀ n, N ≤ n →
    OD4.HasOD (4 * n) ![g * m1 ^ 2, 3 * g * m2 ^ 2, 86 * g * m3 ^ 2, 258 * g * m4 ^ 2] :=
  quat_types 86 weak_1_3_86_258 g m1 m2 m3 m4

end OD4.Ratio
