import OD4.Ratio.Quat
import OD4.Ratio.Quat14

/-!
# The quaternion lemma for ratio 3, and the type `(1, 3, 14, 42)`

`hasWeak_quat`: the lemma. A vector `r = (r₀, r₁, r₂, r₃)` of elements of the group ring of a finite
abelian group of odd order, with the properties listed there, gives a weak solution of type
`(1, 3, s, 3s)`.
`quat_all_types`: then all types `(g m₁², 3g m₂², s g m₃², 3s g m₄²)` have designs in all large
orders `4 n`.
`weak_1_3_14_42`, `od60_1_3_14_42`, `theorem_1_3_14_42`: a vector over `Z_15` with `s = 14`.
-/

open OD4.Weak

namespace OD4.Ratio

/-! ## The lemma -/

/-- **The quaternion lemma.** `H` is a finite abelian group of odd order and `r j g` is the
coefficient of the element `g` in `r_j`. Suppose that the coefficients are `0, 1, -1` (`ent`), that
the supports of the four elements are pairwise disjoint (`disj`) and do not contain the identity
(`zero`), that `r₀* = -r₀` (`skew0`), that `(r₁ + r₂ + r₃)* = -(r₁ + r₂ + r₃)` (`skew`), and that
`∑ j, r_j r_j* = s` (`norm`). Then there is a weak solution of type `(1, 3, s, 3s)`. -/
theorem hasWeak_quat {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (hodd : Odd (Fintype.card H)) (r : Fin 4 → H → ℤ)
    (ent : ∀ j g, r j g = 0 ∨ r j g = 1 ∨ r j g = -1)
    (disj : ∀ j k, j ≠ k → ∀ g, r j g = 0 ∨ r k g = 0)
    (zero : ∀ j, r j 0 = 0)
    (skew0 : ∀ g, r 0 (-g) = -r 0 g)
    (skew : ∀ g, r 1 (-g) + r 2 (-g) + r 3 (-g) = -(r 1 g + r 2 g + r 3 g))
    (s : ℕ) (norm : ∀ g, ∑ j, ∑ h, r j h * r j (h - g) = if g = 0 then (s : ℤ) else 0) :
    HasWeak ![1, 3, s, 3 * s] :=
  ⟨H, inferInstance, inferInstance, hodd, ⟨ofQuat r ent disj zero skew0 skew s norm⟩⟩

/-- **All types from one vector.** Under the hypotheses of the lemma there are orthogonal designs
of the types `(g m₁², 3g m₂², s g m₃², 3s g m₄²)` in all large orders `4 n`. -/
theorem quat_all_types {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (hodd : Odd (Fintype.card H)) (r : Fin 4 → H → ℤ)
    (ent : ∀ j g, r j g = 0 ∨ r j g = 1 ∨ r j g = -1)
    (disj : ∀ j k, j ≠ k → ∀ g, r j g = 0 ∨ r k g = 0)
    (zero : ∀ j, r j 0 = 0)
    (skew0 : ∀ g, r 0 (-g) = -r 0 g)
    (skew : ∀ g, r 1 (-g) + r 2 (-g) + r 3 (-g) = -(r 1 g + r 2 g + r 3 g))
    (s : ℕ) (norm : ∀ g, ∑ j, ∑ h, r j h * r j (h - g) = if g = 0 then (s : ℤ) else 0)
    (g m1 m2 m3 m4 : ℕ) : ∃ N, ∀ n, N ≤ n → OD4.HasOD (4 * n)
      ![g * m1 ^ 2, 3 * g * m2 ^ 2, s * g * m3 ^ 2, 3 * s * g * m4 ^ 2] :=
  quat_types s (hasWeak_quat hodd r ent disj zero skew0 skew s norm) g m1 m2 m3 m4

/-! ## The type `(1, 3, 14, 42)` -/

/-- A weak solution of type `(1, 3, 14, 42)` over `Z_15`. -/
theorem weak_1_3_14_42 : HasWeak ![1, 3, 14, 42] :=
  ⟨ZMod 15, inferInstance, inferInstance, by decide, ⟨sol_1_3_14_42⟩⟩

/-- An `OD(60; 1, 3, 14, 42)`. -/
theorem od60_1_3_14_42 : OD4.HasOD 60 ![1, 3, 14, 42] := by
  have h := weak_design sol_1_3_14_42
  rwa [ZMod.card] at h

/-- All types `(g m₁², 3g m₂², 14g m₃², 42g m₄²)` in all large orders `4 n`. -/
theorem theorem_1_3_14_42 (g m1 m2 m3 m4 : ℕ) : ∃ N, ∀ n, N ≤ n →
    OD4.HasOD (4 * n) ![g * m1 ^ 2, 3 * g * m2 ^ 2, 14 * g * m3 ^ 2, 42 * g * m4 ^ 2] :=
  quat_types 14 weak_1_3_14_42 g m1 m2 m3 m4

end OD4.Ratio
