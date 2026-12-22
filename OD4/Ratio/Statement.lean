import OD4.Weak.Statement
import OD4.Weak.Statement2
import OD4.Ratio.Tables
import OD4.Ratio.Arith

/-!
# The conjecture of Eades for `a = 2`: two weights with ratio 2, the family with ratio 3, a table

`weak_ratio2`: weak solutions of the types `(q, 2q, p, 2p)` with `q = x'² + 2y'²`, `p = x² + 2y²`.
`eades_two_ratio`, `eades_two_ratio_any`: four weights with a rational matrix `P`,
`P Pᵀ = diag(s)`, such that the product of two of them is twice a square.
`weak_ratio3`, `theorem_ratio3`: the family `(N, 3N, 2, 6)`, `N = x² + 3y²`.
`eades_table`: the four types that are marked in Table 5.4.4 of the thesis of 1977.
-/

open Matrix OD3.Statement OD4.Weak

namespace OD4.Ratio

/-- The family `(q, 2q, p, 2p)`. No positivity is needed. -/
theorem weak_ratio2 (x' y' x y : ℕ) :
    HasWeak ![x' ^ 2 + 2 * y' ^ 2, 2 * (x' ^ 2 + 2 * y' ^ 2),
      x ^ 2 + 2 * y ^ 2, 2 * (x ^ 2 + 2 * y ^ 2)] := by
  exact weak_q_2q_p_2p x' y' x y

/-- The family `(1, 2, p, 2p)`. -/
theorem weak_ratio2_one (x y : ℕ) :
    HasWeak ![1, 2, x ^ 2 + 2 * y ^ 2, 2 * (x ^ 2 + 2 * y ^ 2)] := by
  have h := weak_q_2q_p_2p 1 0 x y
  simpa using h

/-- Main form. Four positive weights with a rational `4 × 4` matrix `P`, `P Pᵀ = diag(s)`, such that
`s 0 * s 1` is twice a square: an `OD(4n; s)` exists for all large `n`. -/
theorem ratio_case (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) (P : Matrix (Fin 4) (Fin 4) ℚ)
    (hP : P * Pᵀ = Matrix.diagonal (fun i => ((s i : ℕ) : ℚ)))
    (h01 : ∃ m : ℕ, s 0 * s 1 = 2 * m ^ 2) :
    ∃ N, ∀ n, N ≤ n → HasOD (4 * n) s := by
  obtain ⟨σ, g, c, e, x, y, z, w, ⟨a, b, hc⟩, ⟨a', b', he⟩, h0, h1, h2, h3⟩ :=
    ratio_form s hs P hP h01
  have hW := times_squares (OD4.Weak.closure (weak_q_2q_p_2p a b a' b') g) ![x, y, z, w]
  obtain ⟨N, hN⟩ := weak_large hW
  refine ⟨N, fun n hn => ?_⟩
  have h' := (hN n hn).comp σ.symm σ.symm.injective
  have key : (fun i => g * (![a ^ 2 + 2 * b ^ 2, 2 * (a ^ 2 + 2 * b ^ 2), a' ^ 2 + 2 * b' ^ 2,
      2 * (a' ^ 2 + 2 * b' ^ 2)] : Fin 4 → ℕ) i * (![x, y, z, w] : Fin 4 → ℕ) i ^ 2)
      = s ∘ σ := by
    funext i
    rw [← hc, ← he]
    fin_cases i
    · exact h0.symm
    · exact (show g * (2 * c) * y ^ 2 = 2 * (g * c) * y ^ 2 by ring).trans h1.symm
    · exact h2.symm
    · exact (show g * (2 * e) * w ^ 2 = 2 * (g * e) * w ^ 2 by ring).trans h3.symm
  have back : (s ∘ σ) ∘ σ.symm = s := by
    funext i
    simp
  rwa [key, back] at h'

/-- The same in the form of the conjecture: for `a = 2` it holds for these types. -/
theorem eades_two_ratio (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i)
    (halg : OD4.Eades.AlgConditions 2 4 s) (h01 : ∃ m : ℕ, s 0 * s 1 = 2 * m ^ 2) :
    ∃ K, ∀ k, K ≤ k → ∃ M : Fin 4 → Matrix (Fin (2 ^ 2 * k)) (Fin (2 ^ 2 * k)) ℤ,
      IsOD (2 ^ 2 * k) 4 s M := by
  obtain ⟨-, P, hP⟩ := halg
  exact ratio_case s hs P hP h01

/-- The form of the conjecture with any two different indices. -/
theorem eades_two_ratio_any (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i)
    (halg : OD4.Eades.AlgConditions 2 4 s) (i j : Fin 4) (hij : i ≠ j)
    (h : ∃ m : ℕ, s i * s j = 2 * m ^ 2) :
    ∃ K, ∀ k, K ≤ k → ∃ M : Fin 4 → Matrix (Fin (2 ^ 2 * k)) (Fin (2 ^ 2 * k)) ℤ,
      IsOD (2 ^ 2 * k) 4 s M := by
  obtain ⟨-, P, hP⟩ := halg
  obtain ⟨σ, h0, h1⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
    set σ1 : Equiv.Perm (Fin 4) := Equiv.swap 0 i with hσ1
    set b := σ1.symm j with hb
    have h0b : (0 : Fin 4) ≠ b := by
      intro e
      apply hij
      have := congrArg σ1 e
      rwa [hb, Equiv.apply_symm_apply, hσ1, Equiv.swap_apply_left] at this
    refine ⟨(Equiv.swap 1 b).trans σ1, ?_, ?_⟩
    · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) h0b, hσ1,
        Equiv.swap_apply_left]
    · rw [Equiv.trans_apply, Equiv.swap_apply_left, hb, Equiv.apply_symm_apply]
  have hP' : (P.submatrix σ (Equiv.refl _)) * (P.submatrix σ (Equiv.refl _))ᵀ
      = Matrix.diagonal (fun k => (((s ∘ σ) k : ℕ) : ℚ)) := by
    rw [transpose_submatrix, submatrix_mul_equiv, hP, submatrix_diagonal_equiv]
    rfl
  obtain ⟨N, hN⟩ := ratio_case (s ∘ σ) (fun k => hs _) _ hP' (by simpa [h0, h1] using h)
  refine ⟨N, fun n hn => ?_⟩
  have back : (s ∘ σ) ∘ σ.symm = s := by
    funext k
    simp
  have := (hN n hn).comp σ.symm σ.symm.injective
  rwa [back] at this

/-- The family `(N, 3N, 2, 6)`, `N = x² + 3y²`. No positivity is needed. -/
theorem weak_ratio3 (x y : ℕ) :
    HasWeak ![x ^ 2 + 3 * y ^ 2, 3 * (x ^ 2 + 3 * y ^ 2), 2, 6] := by
  exact weak_N_3N_2_6 x y

/-- All types `(g N m₁², 3 g N m₂², 2 g m₃², 6 g m₄²)` with `N = x² + 3y²`. -/
theorem theorem_ratio3 (g x y m1 m2 m3 m4 : ℕ) : ∃ K, ∀ n, K ≤ n →
    HasOD (4 * n) ![g * (x ^ 2 + 3 * y ^ 2) * m1 ^ 2, 3 * g * (x ^ 2 + 3 * y ^ 2) * m2 ^ 2,
      2 * g * m3 ^ 2, 6 * g * m4 ^ 2] := by
  have hW := times_squares (OD4.Weak.closure (weak_N_3N_2_6 x y) g) ![m1, m2, m3, m4]
  have key : (fun i => g * (![x ^ 2 + 3 * y ^ 2, 3 * (x ^ 2 + 3 * y ^ 2), 2, 6] : Fin 4 → ℕ) i
        * (![m1, m2, m3, m4] : Fin 4 → ℕ) i ^ 2)
      = ![g * (x ^ 2 + 3 * y ^ 2) * m1 ^ 2, 3 * g * (x ^ 2 + 3 * y ^ 2) * m2 ^ 2,
        2 * g * m3 ^ 2, 6 * g * m4 ^ 2] := by
    funext i
    fin_cases i
    · rfl
    · exact show g * (3 * (x ^ 2 + 3 * y ^ 2)) * m2 ^ 2
        = 3 * g * (x ^ 2 + 3 * y ^ 2) * m2 ^ 2 by ring
    · exact show g * 2 * m3 ^ 2 = 2 * g * m3 ^ 2 by ring
    · exact show g * 6 * m4 ^ 2 = 6 * g * m4 ^ 2 by ring
  rw [key] at hW
  exact weak_large hW

/-- The type `(2, 6, 7, 21)`. -/
theorem od_2_6_7_21 : ∃ K, ∀ n, K ≤ n → HasOD (4 * n) ![2, 6, 7, 21] := by
  obtain ⟨K, hK⟩ := theorem_ratio3 1 2 1 1 1 1 1
  refine ⟨K, fun n hn => ?_⟩
  -- the design has the type (7, 21, 2, 6); the variables are renamed
  let π : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  have h := (hK n hn).comp π π.injective
  have e : (![1 * (2 ^ 2 + 3 * 1 ^ 2) * 1 ^ 2, 3 * 1 * (2 ^ 2 + 3 * 1 ^ 2) * 1 ^ 2,
      2 * 1 * 1 ^ 2, 6 * 1 * 1 ^ 2] : Fin 4 → ℕ) ∘ π = ![2, 6, 7, 21] := by
    funext i
    fin_cases i <;> rfl
  rwa [e] at h

/-- The four types that are marked in Table 5.4.4 of the thesis of 1977: designs in all large
orders `4 n`. -/
theorem eades_table : ∃ K, ∀ n, K ≤ n →
    HasOD (4 * n) ![1, 2, 11, 22] ∧ HasOD (4 * n) ![2, 3, 10, 15] ∧
    HasOD (4 * n) ![3, 8, 10, 15] ∧ HasOD (4 * n) ![2, 6, 7, 21] := by
  obtain ⟨K1, h1⟩ := weak_large weak_1_2_11_22
  obtain ⟨K2, h2⟩ := weak_large weak_2_3_10_15
  obtain ⟨K4, h4⟩ := weak_large (times_squares weak_2_3_10_15 ![2, 1, 1, 1])
  obtain ⟨K5, h5⟩ := od_2_6_7_21
  refine ⟨K1 + K2 + K4 + K5, fun n hn => ⟨h1 n (by omega), h2 n (by omega), ?_, h5 n (by omega)⟩⟩
  -- (8, 3, 10, 15) with the first two variables exchanged
  have h := (h4 n (by omega)).comp (Equiv.swap (0 : Fin 4) 1) (Equiv.injective _)
  have e : (fun i => (![2, 3, 10, 15] : Fin 4 → ℕ) i * (![2, 1, 1, 1] : Fin 4 → ℕ) i ^ 2)
      ∘ (Equiv.swap (0 : Fin 4) 1) = ![3, 8, 10, 15] := by
    funext i
    fin_cases i <;> rfl
  rwa [e] at h

/-- The hypotheses of the main form can be met: the type `(1, 2, 3, 6)`. -/
example : (!![1, 0, 0, 0; 0, 1, 1, 0; 0, 1, -1, 1; 0, 1, -1, -2] : Matrix (Fin 4) (Fin 4) ℚ) *
    (!![1, 0, 0, 0; 0, 1, 1, 0; 0, 1, -1, 1; 0, 1, -1, -2] : Matrix (Fin 4) (Fin 4) ℚ)ᵀ
    = Matrix.diagonal (fun i => (((![1, 2, 3, 6] : Fin 4 → ℕ) i : ℕ) : ℚ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply] <;> norm_num

end OD4.Ratio
