import OD4.Ratio.Statement3
import OD4.Ratio.Quat222

/-! The types of the vector with `s = 222`. -/

namespace OD4.Ratio

open OD4.Weak

theorem weak_1_3_222_666 : HasWeak ![1, 3, 222, 666] :=
  ⟨ZMod 267, inferInstance, inferInstance, by rw [ZMod.card]; decide, ⟨sol_1_3_222_666⟩⟩

/-- An `OD(1068; 1, 3, 222, 666)`. -/
theorem od1068_1_3_222_666 : OD4.HasOD 1068 ![1, 3, 222, 666] := by
  have h := weak_design sol_1_3_222_666
  rwa [ZMod.card] at h

/-- All types `(g m₁², 3g m₂², 222g m₃², 666g m₄²)`. -/
theorem theorem_1_3_222_666 (g m1 m2 m3 m4 : ℕ) : ∃ N, ∀ n, N ≤ n →
    OD4.HasOD (4 * n) ![g * m1 ^ 2, 3 * g * m2 ^ 2, 222 * g * m3 ^ 2, 666 * g * m4 ^ 2] :=
  quat_types 222 weak_1_3_222_666 g m1 m2 m3 m4

end OD4.Ratio
