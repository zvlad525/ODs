import OD4.Weak.Statement
import OD4.Ratio.TableFam16

/-!
# The family `(N, 6N, 1, 6)` with `N = 2x² + 3y²`

`weak_family_1_6`: a weak solution of this type over `Z_15`.
`theorem_family_1_6`: designs of the types `(g N m₁², 6g N m₂², g m₃², 6g m₄²)` in all large orders
`4 n`. `od_1_6_11_66`: the type `(1, 6, 11, 66)`.
-/

open OD4.Weak

namespace OD4.Ratio

/-- A weak solution of type `(N, 6N, 1, 6)` with `N = 2x² + 3y²`. No positivity is needed. -/
theorem weak_family_1_6 (x y : ℕ) :
    HasWeak ![2 * x ^ 2 + 3 * y ^ 2, 6 * (2 * x ^ 2 + 3 * y ^ 2), 1, 6] := by
  refine weakFam16 ![1, x, y] _ (fun i => ?_)
  fin_cases i <;> simp [eFam16, Fin.sum_univ_three] <;> ring

/-- All types `(g N m₁², 6g N m₂², g m₃², 6g m₄²)` with `N = 2x² + 3y²`. -/
theorem theorem_family_1_6 (g x y m1 m2 m3 m4 : ℕ) : ∃ K, ∀ n, K ≤ n →
    OD4.HasOD (4 * n) ![g * (2 * x ^ 2 + 3 * y ^ 2) * m1 ^ 2,
      6 * g * (2 * x ^ 2 + 3 * y ^ 2) * m2 ^ 2, g * m3 ^ 2, 6 * g * m4 ^ 2] := by
  have hW := times_squares (OD4.Weak.closure (weak_family_1_6 x y) g) ![m1, m2, m3, m4]
  have key : (fun i => g * (![2 * x ^ 2 + 3 * y ^ 2, 6 * (2 * x ^ 2 + 3 * y ^ 2), 1, 6] : Fin 4 → ℕ) i
        * (![m1, m2, m3, m4] : Fin 4 → ℕ) i ^ 2)
      = ![g * (2 * x ^ 2 + 3 * y ^ 2) * m1 ^ 2, 6 * g * (2 * x ^ 2 + 3 * y ^ 2) * m2 ^ 2,
        g * m3 ^ 2, 6 * g * m4 ^ 2] := by
    funext i
    fin_cases i
    · exact show g * (2 * x ^ 2 + 3 * y ^ 2) * m1 ^ 2 = g * (2 * x ^ 2 + 3 * y ^ 2) * m1 ^ 2 by ring
    · exact show g * (6 * (2 * x ^ 2 + 3 * y ^ 2)) * m2 ^ 2
        = 6 * g * (2 * x ^ 2 + 3 * y ^ 2) * m2 ^ 2 by ring
    · exact show g * 1 * m3 ^ 2 = g * m3 ^ 2 by ring
    · exact show g * 6 * m4 ^ 2 = 6 * g * m4 ^ 2 by ring
  rw [key] at hW
  exact weak_large hW

/-- The type `(1, 6, 11, 66)` (`x = 2`, `y = 1`). -/
theorem od_1_6_11_66 : ∃ K, ∀ n, K ≤ n → OD4.HasOD (4 * n) ![1, 6, 11, 66] := by
  obtain ⟨K, hK⟩ := theorem_family_1_6 1 2 1 1 1 1 1
  refine ⟨K, fun n hn => ?_⟩
  -- the design has the type (11, 66, 1, 6); the variables are renamed
  let π : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  have h := (hK n hn).comp π π.injective
  have e : (![1 * (2 * 2 ^ 2 + 3 * 1 ^ 2) * 1 ^ 2, 6 * 1 * (2 * 2 ^ 2 + 3 * 1 ^ 2) * 1 ^ 2,
      1 * 1 ^ 2, 6 * 1 * 1 ^ 2] : Fin 4 → ℕ) ∘ π = ![1, 6, 11, 66] := by
    funext i
    fin_cases i <;> rfl
  rwa [e] at h

end OD4.Ratio
