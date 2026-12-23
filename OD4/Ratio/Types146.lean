import OD4.Ratio.Statement3
import OD4.Ratio.Quat146

/-! The types of the vector with `s = 146`. -/

namespace OD4.Ratio

open OD4.Weak

theorem weak_1_3_146_438 : HasWeak ![1, 3, 146, 438] :=
  ⟨ZMod 219, inferInstance, inferInstance, by rw [ZMod.card]; decide, ⟨sol_1_3_146_438⟩⟩

/-- An `OD(876; 1, 3, 146, 438)`. -/
theorem od876_1_3_146_438 : OD4.HasOD 876 ![1, 3, 146, 438] := by
  have h := weak_design sol_1_3_146_438
  rwa [ZMod.card] at h

/-- All types `(g m₁², 3g m₂², 146g m₃², 438g m₄²)`. -/
theorem theorem_1_3_146_438 (g m1 m2 m3 m4 : ℕ) : ∃ N, ∀ n, N ≤ n →
    OD4.HasOD (4 * n) ![g * m1 ^ 2, 3 * g * m2 ^ 2, 146 * g * m3 ^ 2, 438 * g * m4 ^ 2] :=
  quat_types 146 weak_1_3_146_438 g m1 m2 m3 m4

end OD4.Ratio
