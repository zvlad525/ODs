import OD4.Weak.Statement
import OD4.Ratio.TableFam1623

/-!
# The family `(2N, 3N, 1, 6)` with `N = x² + 6y²`

`weak_family_1_6_2_3`: a weak solution of this type over `Z_15`.
`theorem_family_1_6_2_3`: designs of the types `(2g N m₁², 3g N m₂², g m₃², 6g m₄²)` in all large
orders `4 n`. `od_1_6_14_21`: the type `(1, 6, 14, 21)`.
-/

open OD4.Weak

namespace OD4.Ratio

/-- A weak solution of type `(2N, 3N, 1, 6)` with `N = x² + 6y²`. No positivity is needed. -/
theorem weak_family_1_6_2_3 (x y : ℕ) :
    HasWeak ![2 * (x ^ 2 + 6 * y ^ 2), 3 * (x ^ 2 + 6 * y ^ 2), 1, 6] := by
  refine weakFam1623 ![1, x, y] _ (fun i => ?_)
  fin_cases i <;> simp [eFam1623, Fin.sum_univ_three] <;> ring

/-- All types `(2g N m₁², 3g N m₂², g m₃², 6g m₄²)` with `N = x² + 6y²`. -/
theorem theorem_family_1_6_2_3 (g x y m1 m2 m3 m4 : ℕ) : ∃ K, ∀ n, K ≤ n →
    OD4.HasOD (4 * n) ![2 * g * (x ^ 2 + 6 * y ^ 2) * m1 ^ 2,
      3 * g * (x ^ 2 + 6 * y ^ 2) * m2 ^ 2, g * m3 ^ 2, 6 * g * m4 ^ 2] := by
  have hW := times_squares (OD4.Weak.closure (weak_family_1_6_2_3 x y) g) ![m1, m2, m3, m4]
  have key : (fun i => g * (![2 * (x ^ 2 + 6 * y ^ 2), 3 * (x ^ 2 + 6 * y ^ 2), 1, 6] : Fin 4 → ℕ) i
        * (![m1, m2, m3, m4] : Fin 4 → ℕ) i ^ 2)
      = ![2 * g * (x ^ 2 + 6 * y ^ 2) * m1 ^ 2, 3 * g * (x ^ 2 + 6 * y ^ 2) * m2 ^ 2,
        g * m3 ^ 2, 6 * g * m4 ^ 2] := by
    funext i
    fin_cases i
    · exact show g * (2 * (x ^ 2 + 6 * y ^ 2)) * m1 ^ 2
        = 2 * g * (x ^ 2 + 6 * y ^ 2) * m1 ^ 2 by ring
    · exact show g * (3 * (x ^ 2 + 6 * y ^ 2)) * m2 ^ 2
        = 3 * g * (x ^ 2 + 6 * y ^ 2) * m2 ^ 2 by ring
    · exact show g * 1 * m3 ^ 2 = g * m3 ^ 2 by ring
    · exact show g * 6 * m4 ^ 2 = 6 * g * m4 ^ 2 by ring
  rw [key] at hW
  exact weak_large hW

/-- The type `(1, 6, 14, 21)` (`x = 1`, `y = 1`). -/
theorem od_1_6_14_21 : ∃ K, ∀ n, K ≤ n → OD4.HasOD (4 * n) ![1, 6, 14, 21] := by
  obtain ⟨K, hK⟩ := theorem_family_1_6_2_3 1 1 1 1 1 1 1
  refine ⟨K, fun n hn => ?_⟩
  -- the design has the type (14, 21, 1, 6); the variables are renamed
  let π : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  have h := (hK n hn).comp π π.injective
  have e : (![2 * 1 * (1 ^ 2 + 6 * 1 ^ 2) * 1 ^ 2, 3 * 1 * (1 ^ 2 + 6 * 1 ^ 2) * 1 ^ 2,
      1 * 1 ^ 2, 6 * 1 * 1 ^ 2] : Fin 4 → ℕ) ∘ π = ![1, 6, 14, 21] := by
    funext i
    fin_cases i <;> rfl
  rwa [e] at h

end OD4.Ratio
