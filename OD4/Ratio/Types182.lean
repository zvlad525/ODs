import OD4.Ratio.Statement3
import OD4.Ratio.Quat182

/-! The types of the vector with `s = 182`. -/

namespace OD4.Ratio

open OD4.Weak

theorem weak_1_3_182_546 : HasWeak ![1, 3, 182, 546] :=
  ⟨ZMod 219, inferInstance, inferInstance, by rw [ZMod.card]; decide, ⟨sol_1_3_182_546⟩⟩

/-- An `OD(876; 1, 3, 182, 546)`. -/
theorem od876_1_3_182_546 : OD4.HasOD 876 ![1, 3, 182, 546] := by
  have h := weak_design sol_1_3_182_546
  rwa [ZMod.card] at h

/-- All types `(g m₁², 3g m₂², 182g m₃², 546g m₄²)`. -/
theorem theorem_1_3_182_546 (g m1 m2 m3 m4 : ℕ) : ∃ N, ∀ n, N ≤ n →
    OD4.HasOD (4 * n) ![g * m1 ^ 2, 3 * g * m2 ^ 2, 182 * g * m3 ^ 2, 546 * g * m4 ^ 2] :=
  quat_types 182 weak_1_3_182_546 g m1 m2 m3 m4

end OD4.Ratio
