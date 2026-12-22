import OD4.Pairs.Construct
import OD4.Pairs.Arith
import OD4.Eades.Defs

/-!
# The conjecture of Eades for `a = 2`: the pair case

`pair_case` and `eades_two`: four weights with a rational matrix `P`, `P Pᵀ = diag(s)`, and
`s 0 * s 1` a square. `pair_explicit`: the same types written out, a construction without `P`.
`pair_case_any` and `eades_two_any`: any two different indices in place of `0`, `1`.
Examples and the types with fewer variables follow. The array of blocks as a lemma of its own is
`blocks_design` and `blocks_large` in `Blocks.lean`.
-/

open Matrix OD3.Statement

namespace OD4.Pairs

/-- Main form. Four positive weights with a rational `4 × 4` matrix `P`, `P Pᵀ = diag(s)`, such that
`s 0 * s 1` is a square: an `OD(4n; s)` exists for all large `n`. -/
theorem pair_case (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) (P : Matrix (Fin 4) (Fin 4) ℚ)
    (hP : P * Pᵀ = Matrix.diagonal (fun i => ((s i : ℕ) : ℚ))) (h01 : IsSquare (s 0 * s 1)) :
    ∃ N, ∀ n, N ≤ n → HasOD (4 * n) s := by
  obtain ⟨g, r, r', x, y, z, w, hr, hr', e⟩ := pair_form s hs P hP h01
  rw [e]
  exact explicit g r r' x y z w hr hr'

/-- The same in the form of the conjecture: for `a = 2` it holds for these types. -/
theorem eades_two (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) (halg : OD4.Eades.AlgConditions 2 4 s)
    (h01 : IsSquare (s 0 * s 1)) :
    ∃ K, ∀ k, K ≤ k → ∃ M : Fin 4 → Matrix (Fin (2 ^ 2 * k)) (Fin (2 ^ 2 * k)) ℤ,
      IsOD (2 ^ 2 * k) 4 s M := by
  obtain ⟨-, P, hP⟩ := halg
  exact pair_case s hs P hP h01

/-- The same with any two different indices: `s i * s j` a square. -/
theorem pair_case_any (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) (P : Matrix (Fin 4) (Fin 4) ℚ)
    (hP : P * Pᵀ = Matrix.diagonal (fun i => ((s i : ℕ) : ℚ))) (i j : Fin 4) (hij : i ≠ j)
    (h : IsSquare (s i * s j)) : ∃ N, ∀ n, N ≤ n → HasOD (4 * n) s := by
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
  obtain ⟨N, hN⟩ := pair_case (s ∘ σ) (fun k => hs _) _ hP' (by simpa [h0, h1] using h)
  refine ⟨N, fun n hn => ?_⟩
  have e : (s ∘ σ) ∘ σ.symm = s := by
    funext k
    simp
  have := (hN n hn).comp σ.symm σ.symm.injective
  rwa [e] at this

/-- The form of the conjecture with any two different indices. -/
theorem eades_two_any (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) (halg : OD4.Eades.AlgConditions 2 4 s)
    (i j : Fin 4) (hij : i ≠ j) (h : IsSquare (s i * s j)) :
    ∃ K, ∀ k, K ≤ k → ∃ M : Fin 4 → Matrix (Fin (2 ^ 2 * k)) (Fin (2 ^ 2 * k)) ℤ,
      IsOD (2 ^ 2 * k) 4 s M := by
  obtain ⟨-, P, hP⟩ := halg
  exact pair_case_any s hs P hP i j hij h

/-- Explicit form, no matrix `P`: the types `(g r x², g r y², g r' z², g r' w²)` with `r`, `r'` sums
of two squares. (No positivity is needed; a weight `0` gives the zero matrix.) -/
theorem pair_explicit (g r r' x y z w : ℕ) (hr : ∃ a b : ℕ, r = a ^ 2 + b ^ 2)
    (hr' : ∃ c d : ℕ, r' = c ^ 2 + d ^ 2) :
    ∃ N, ∀ n, N ≤ n →
      HasOD (4 * n) ![g * r * x ^ 2, g * r * y ^ 2, g * r' * z ^ 2, g * r' * w ^ 2] :=
  explicit g r r' x y z w hr hr'

theorem all_equal (g : ℕ) : ∃ N, ∀ n, N ≤ n → HasOD (4 * n) ![g, g, g, g] := by
  simpa using pair_explicit g 1 1 1 1 1 1 ⟨1, 0, rfl⟩ ⟨1, 0, rfl⟩

theorem two_doubled (g : ℕ) : ∃ N, ∀ n, N ≤ n → HasOD (4 * n) ![g, g, 2 * g, 2 * g] := by
  simpa [mul_comm] using pair_explicit g 1 2 1 1 1 1 ⟨1, 0, rfl⟩ ⟨1, 1, rfl⟩

theorem type_7_7_14_14 : ∃ N, ∀ n, N ≤ n → HasOD (4 * n) ![7, 7, 14, 14] :=
  two_doubled 7

theorem type_23_23_46_46 : ∃ N, ∀ n, N ≤ n → HasOD (4 * n) ![23, 23, 46, 46] :=
  two_doubled 23

/-- Fewer variables: leave out variables of a type of the main form. -/
theorem pair_case_sub (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) (P : Matrix (Fin 4) (Fin 4) ℚ)
    (hP : P * Pᵀ = Matrix.diagonal (fun i => ((s i : ℕ) : ℚ))) (h01 : IsSquare (s 0 * s 1))
    {u : ℕ} (e : Fin u → Fin 4) (he : Function.Injective e) :
    ∃ N, ∀ n, N ≤ n → HasOD (4 * n) (s ∘ e) := by
  obtain ⟨N, hN⟩ := pair_case s hs P hP h01
  exact ⟨N, fun n hn => (hN n hn).comp e he⟩

/-- The hypotheses of the main form can be met. -/
example : (!![1, 1, 0, 0; -1, 1, 0, 0; 0, 0, 1, 1; 0, 0, -1, 1] : Matrix (Fin 4) (Fin 4) ℚ) *
    (!![1, 1, 0, 0; -1, 1, 0, 0; 0, 0, 1, 1; 0, 0, -1, 1] : Matrix (Fin 4) (Fin 4) ℚ)ᵀ
    = Matrix.diagonal (fun _ => 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply] <;> norm_num

end OD4.Pairs
