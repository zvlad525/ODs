import OD4.Weak.Statement
import OD4.Ratio.TableFam15

/-!
# The family `(N, 5N, 1, 5)` with `N = x² + 5y²`

`weak_family_1_5`: a weak solution of this type over `Z_5 × Z_5`.
`theorem_family_1_5`: designs of the types `(g N m₁², 5g N m₂², g m₃², 5g m₄²)` in all large orders
`4 n`. `od_1_5_14_70`: the type `(1, 5, 14, 70)`.
-/

open OD4.Weak

namespace OD4.Ratio

/-- A weak solution of type `(N, 5N, 1, 5)` with `N = x² + 5y²`. No positivity is needed. -/
theorem weak_family_1_5 (x y : ℕ) :
    HasWeak ![x ^ 2 + 5 * y ^ 2, 5 * (x ^ 2 + 5 * y ^ 2), 1, 5] := by
  refine weakFam15 ![1, x, y] _ (fun i => ?_)
  fin_cases i <;> simp [eFam15, Fin.sum_univ_three] <;> ring

/-- All types `(g N m₁², 5g N m₂², g m₃², 5g m₄²)` with `N = x² + 5y²`. -/
theorem theorem_family_1_5 (g x y m1 m2 m3 m4 : ℕ) : ∃ K, ∀ n, K ≤ n →
    OD4.HasOD (4 * n) ![g * (x ^ 2 + 5 * y ^ 2) * m1 ^ 2,
      5 * g * (x ^ 2 + 5 * y ^ 2) * m2 ^ 2, g * m3 ^ 2, 5 * g * m4 ^ 2] := by
  have hW := times_squares (OD4.Weak.closure (weak_family_1_5 x y) g) ![m1, m2, m3, m4]
  have key : (fun i => g * (![x ^ 2 + 5 * y ^ 2, 5 * (x ^ 2 + 5 * y ^ 2), 1, 5] : Fin 4 → ℕ) i
        * (![m1, m2, m3, m4] : Fin 4 → ℕ) i ^ 2)
      = ![g * (x ^ 2 + 5 * y ^ 2) * m1 ^ 2, 5 * g * (x ^ 2 + 5 * y ^ 2) * m2 ^ 2,
        g * m3 ^ 2, 5 * g * m4 ^ 2] := by
    funext i
    fin_cases i
    · exact show g * (x ^ 2 + 5 * y ^ 2) * m1 ^ 2 = g * (x ^ 2 + 5 * y ^ 2) * m1 ^ 2 by ring
    · exact show g * (5 * (x ^ 2 + 5 * y ^ 2)) * m2 ^ 2
        = 5 * g * (x ^ 2 + 5 * y ^ 2) * m2 ^ 2 by ring
    · exact show g * 1 * m3 ^ 2 = g * m3 ^ 2 by ring
    · exact show g * 5 * m4 ^ 2 = 5 * g * m4 ^ 2 by ring
  rw [key] at hW
  exact weak_large hW

/-- The type `(1, 5, 14, 70)` (`x = 3`, `y = 1`). -/
theorem od_1_5_14_70 : ∃ K, ∀ n, K ≤ n → OD4.HasOD (4 * n) ![1, 5, 14, 70] := by
  obtain ⟨K, hK⟩ := theorem_family_1_5 1 3 1 1 1 1 1
  refine ⟨K, fun n hn => ?_⟩
  -- the design has the type (14, 70, 1, 5); the variables are renamed
  let π : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  have h := (hK n hn).comp π π.injective
  have e : (![1 * (3 ^ 2 + 5 * 1 ^ 2) * 1 ^ 2, 5 * 1 * (3 ^ 2 + 5 * 1 ^ 2) * 1 ^ 2,
      1 * 1 ^ 2, 5 * 1 * 1 ^ 2] : Fin 4 → ℕ) ∘ π = ![1, 5, 14, 70] := by
    funext i
    fin_cases i <;> rfl
  rwa [e] at h

end OD4.Ratio
