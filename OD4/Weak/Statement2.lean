import OD4.Weak.Coset
import OD4.Weak.Sol9

/-!
# The types `(2, 3, 10, 15)` and `(1, 2, 11, 22)` from weak solutions over `Z_9`

For `(2, 3, 10, 15)` the following is proved. For all `g` and `m i` there are designs
`OD(4n; 2g m₁², 3g m₂², 10g m₃², 15g m₄²)` for all large `n` (`theorem_2_3_10_15`). In the form of
the conjecture: every `s` whose squarefree parts are, in some order, those of `(2g, 3g, 10g, 15g)`
with `g = e g₁`, `g₁` prime to `30` and `e ∈ {1, 5, 6, 30}` (`eades_two_2_3_10_15`). These `e` are
the multipliers that permute `(2, 3, 10, 15)` up to squares.

Not proved here: the squarefree parts of `(g₁, 5 g₁, 6 g₁, 30 g₁)`, `g₁` prime to `30`, which are
those of `e g₁ (2, 3, 10, 15)` with `e ∈ {2, 3, 10, 15}`. There the closure gives only the types in
which two of the weights carry an extra factor `4`, for example `g₁ (4, 6, 20, 30)` times squares,
not all the types of these squarefree parts.
-/

open Matrix OD3.Statement

namespace OD4.Weak

theorem weak_2_3_10_15 : HasWeak ![2, 3, 10, 15] :=
  ⟨ZMod 9, inferInstance, inferInstance, by decide, ⟨sol23⟩⟩

/-- An `OD(36; 2, 3, 10, 15)`. -/
theorem od36_2_3_10_15 : HasOD 36 ![2, 3, 10, 15] := by
  have h := weak_design sol23
  rwa [ZMod.card] at h

/-- An `OD(36; 1, 2, 11, 22)`. -/
theorem od36_1_2_11_22 : HasOD 36 ![1, 2, 11, 22] := by
  have h := weak_design sol12b
  rwa [ZMod.card] at h

/-- The weights themselves, for every `g` and all squares. -/
theorem theorem_2_3_10_15 (g m1 m2 m3 m4 : ℕ) : ∃ N, ∀ n, N ≤ n →
    HasOD (4 * n) ![2 * g * m1 ^ 2, 3 * g * m2 ^ 2, 10 * g * m3 ^ 2, 15 * g * m4 ^ 2] := by
  have h := weak_large (times_squares (closure weak_2_3_10_15 g) ![m1, m2, m3, m4])
  have e : (fun i => g * (![2, 3, 10, 15] : Fin 4 → ℕ) i * (![m1, m2, m3, m4] : Fin 4 → ℕ) i ^ 2)
      = ![2 * g * m1 ^ 2, 3 * g * m2 ^ 2, 10 * g * m3 ^ 2, 15 * g * m4 ^ 2] := by
    funext i
    fin_cases i <;> simp [mul_comm]
  rwa [e] at h

lemma squarefree_c23 (i : Fin 4) : Squarefree ((![2, 3, 10, 15] : Fin 4 → ℕ) i) := by
  have h30 : Squarefree 30 := by
    rw [show (30 : ℕ) = 2 * 3 * 5 from rfl, Nat.squarefree_mul (by decide),
      Nat.squarefree_mul (by decide)]
    exact ⟨⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩, Nat.prime_five.squarefree⟩
  exact h30.squarefree_of_dvd (by fin_cases i <;> decide)

/-- The multipliers `1, 5, 6, 30` permute `(2, 3, 10, 15)` up to squares. -/
lemma perm_c23 (e : ℕ) (he : e = 1 ∨ e = 5 ∨ e = 6 ∨ e = 30) :
    ∃ τ : Equiv.Perm (Fin 4), ∀ i, ∃ k, 0 < k ∧
      e * (![2, 3, 10, 15] : Fin 4 → ℕ) i = (![2, 3, 10, 15] : Fin 4 → ℕ) (τ i) * k ^ 2 := by
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨Equiv.refl _, fun i => ⟨1, one_pos, by simp⟩⟩
  · refine ⟨(Equiv.swap 0 2).trans (Equiv.swap 1 3), fun i => ?_⟩
    fin_cases i
    · exact ⟨1, one_pos, by decide⟩
    · exact ⟨1, one_pos, by decide⟩
    · exact ⟨5, by norm_num, by decide⟩
    · exact ⟨5, by norm_num, by decide⟩
  · refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 2 3), fun i => ?_⟩
    fin_cases i
    · exact ⟨2, two_pos, by decide⟩
    · exact ⟨3, by norm_num, by decide⟩
    · exact ⟨2, two_pos, by decide⟩
    · exact ⟨3, by norm_num, by decide⟩
  · refine ⟨(Equiv.swap 0 3).trans (Equiv.swap 1 2), fun i => ?_⟩
    fin_cases i
    · exact ⟨2, two_pos, by decide⟩
    · exact ⟨3, by norm_num, by decide⟩
    · exact ⟨10, by norm_num, by decide⟩
    · exact ⟨15, by norm_num, by decide⟩

/-- **The form of the conjecture for the class of `(2, 3, 10, 15)`.** -/
theorem eades_two_2_3_10_15 (e : ℕ) (he : e = 1 ∨ e = 5 ∨ e = 6 ∨ e = 30) (g1 : ℕ) (hg1 : 0 < g1)
    (hcop : Nat.Coprime g1 30) (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) (σ : Equiv.Perm (Fin 4))
    (h : ∀ i, IsSquare (s (σ i) * (e * g1 * (![2, 3, 10, 15] : Fin 4 → ℕ) i))) :
    ∃ K, ∀ k, K ≤ k → ∃ M : Fin 4 → Matrix (Fin (2 ^ 2 * k)) (Fin (2 ^ 2 * k)) ℤ,
      IsOD (2 ^ 2 * k) 4 s M := by
  obtain ⟨τ, hτ⟩ := perm_c23 e he
  refine eades_two_coset _ squarefree_c23 weak_2_3_10_15 e τ hτ g1 hg1 (fun i => ?_) s hs σ h
  exact Nat.Coprime.coprime_dvd_right (by fin_cases i <;> decide) hcop

end OD4.Weak
