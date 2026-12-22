import OD4.Ratio.Statement3
import OD4.Ratio.Quat62

/-! The types of the vector with `s = 62`. -/

namespace OD4.Ratio

open OD4.Weak

theorem weak_1_3_62_186 : HasWeak ![1, 3, 62, 186] :=
  ⟨ZMod 93, inferInstance, inferInstance, by decide, ⟨sol_1_3_62_186⟩⟩

/-- An `OD(372; 1, 3, 62, 186)`. -/
theorem od372_1_3_62_186 : OD4.HasOD 372 ![1, 3, 62, 186] := by
  have h := weak_design sol_1_3_62_186
  rwa [ZMod.card] at h

/-- All types `(g m₁², 3g m₂², 62g m₃², 186g m₄²)`. -/
theorem theorem_1_3_62_186 (g m1 m2 m3 m4 : ℕ) : ∃ N, ∀ n, N ≤ n →
    OD4.HasOD (4 * n) ![g * m1 ^ 2, 3 * g * m2 ^ 2, 62 * g * m3 ^ 2, 186 * g * m4 ^ 2] :=
  quat_types 62 weak_1_3_62_186 g m1 m2 m3 m4

end OD4.Ratio
