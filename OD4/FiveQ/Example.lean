import OD3.StatementRat

/-!
# The hypotheses can be met: examples for `q = 0`

* `IsOD.merge`: setting variables of a design equal to each other gives a design; the weights add up.
* `example_five`: an `OD(8;1_5,2,1)`, from the classical `OD(8;1_8)`.
* `example_ones`: an `OD(4;1,3)`.
They satisfy the hypotheses of `od_five_two_t_mod4` and `od_ones_t_not_4e8f7` with `q = 0`, `k = 1`.
-/

open Matrix Finset

namespace OD4.FiveQ

open OD3.Statement

/-- Merging variables: the variable number `i` of the design is replaced by the variable number `f i`. -/
theorem IsOD.merge {n u u' : ℕ} {s : Fin u → ℕ} {M : Fin u → Matrix (Fin n) (Fin n) ℤ}
    (h : IsOD n u s M) (f : Fin u → Fin u') (s' : Fin u' → ℕ)
    (hs : ∀ a, s' a = ∑ i ∈ univ.filter (fun i => f i = a), s i) :
    IsOD n u' s' (fun a => ∑ i ∈ univ.filter (fun i => f i = a), M i) := by
  have hne : ∀ a j k, (∑ i ∈ univ.filter (fun i => f i = a), M i) j k ≠ 0 →
      ∃ i, f i = a ∧ M i j k ≠ 0 := by
    intro a j k hjk
    rw [Matrix.sum_apply] at hjk
    obtain ⟨i, hi, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hjk
    exact ⟨i, (mem_filter.1 hi).2, hi'⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a j k
    by_cases h0 : (∑ i ∈ univ.filter (fun i => f i = a), M i) j k = 0
    · exact Or.inl h0
    · obtain ⟨i, hi, hi'⟩ := hne a j k h0
      have : (∑ i ∈ univ.filter (fun i => f i = a), M i) j k = M i j k := by
        rw [Matrix.sum_apply, Finset.sum_eq_single i]
        · intro l _ hl
          exact (h.disjoint l i hl j k).resolve_right hi'
        · intro hi2; exact absurd (mem_filter.2 ⟨mem_univ i, hi⟩) hi2
      show (∑ i ∈ univ.filter (fun i => f i = a), M i) j k = 0 ∨ _
      rw [this]
      exact h.entries i j k
  · intro a b hab j k
    by_contra hc
    push Not at hc
    obtain ⟨i, hi, hi'⟩ := hne a j k hc.1
    obtain ⟨l, hl, hl'⟩ := hne b j k hc.2
    have hil : i ≠ l := by rintro rfl; exact hab (hi.symm.trans hl)
    rcases h.disjoint i l hil j k with h1 | h1
    · exact hi' h1
    · exact hl' h1
  · intro a
    set A := univ.filter (fun i => f i = a)
    have e1 : (∑ i ∈ A, M i) * (∑ i ∈ A, M i)ᵀ = ∑ i ∈ A, ∑ l ∈ A, M i * (M l)ᵀ := by
      rw [transpose_sum, Matrix.sum_mul]
      exact sum_congr rfl fun i _ => Matrix.mul_sum _ _ _
    -- the sum is symmetric in i, l, and the terms (i,l) and (l,i) cancel for i ≠ l
    have e2 : ∑ i ∈ A, ∑ l ∈ A, (M i * (M l)ᵀ + M l * (M i)ᵀ) =
        ∑ i ∈ A, (M i * (M i)ᵀ + M i * (M i)ᵀ) := by
      refine sum_congr rfl fun i hi => ?_
      refine Finset.sum_eq_single_of_mem i hi fun l _ hl => ?_
      exact h.anti i l (Ne.symm hl)
    have e3 : ∑ i ∈ A, ∑ l ∈ A, M l * (M i)ᵀ = ∑ i ∈ A, ∑ l ∈ A, M i * (M l)ᵀ := sum_comm
    simp only [sum_add_distrib] at e2
    rw [e3] at e2
    have e4 : ∑ i ∈ A, ∑ l ∈ A, M i * (M l)ᵀ = ∑ i ∈ A, M i * (M i)ᵀ := by
      ext j k
      have h1 := congrFun (congrFun e2 j) k
      rw [Matrix.add_apply, Matrix.add_apply] at h1
      omega
    show (∑ i ∈ A, M i) * (∑ i ∈ A, M i)ᵀ = _
    rw [e1, e4, sum_congr rfl fun i _ => h.orth i, ← sum_smul, hs a]
    push_cast
    rfl
  · intro a b hab
    rw [transpose_sum, transpose_sum, Matrix.sum_mul, Matrix.sum_mul]
    simp only [Matrix.mul_sum]
    rw [sum_comm (s := univ.filter (fun i => f i = b)), ← sum_add_distrib]
    refine sum_eq_zero fun i hi => ?_
    rw [← sum_add_distrib]
    refine sum_eq_zero fun l hl => ?_
    refine h.anti i l ?_
    rintro rfl
    exact hab ((mem_filter.1 hi).2.symm.trans (mem_filter.1 hl).2)

/-- An `OD(8;1_5,2,1)`: the hypotheses of `od_five_two_t_mod4` for `q = 0`, `k = 1`, `t = 1`. -/
theorem example_five : 8 = 8 * 16 ^ 0 * 1 ∧ Odd 1 ∧
    ∃ M : Fin (8 * 0 + 7) → Matrix (Fin 8) (Fin 8) ℤ, IsOD 8 (8 * 0 + 7)
      (fun i => if (i : ℕ) < 8 * 0 + 5 then 1 else if (i : ℕ) = 8 * 0 + 5 then 2 else 1) M := by
  refine ⟨by norm_num, odd_one, ?_⟩
  obtain ⟨M, hM⟩ := OD3.StatementRat.classical_od8
  exact ⟨_, IsOD.merge hM (![0, 1, 2, 3, 4, 5, 5, 6] : Fin 8 → Fin 7) _ (by decide)⟩

/-- the coefficient matrices of an `OD(4;1,3)` -/
def ex4 : Fin 2 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![1, !![0, 1, 1, 1; -1, 0, 1, -1; -1, -1, 0, 1; -1, 1, -1, 0]]

/-- the entries of `ex4` as a function -/
def ex4f (i : Fin 2) (j k : Fin 4) : ℤ := ex4 i j k

lemma ex4_isOD : IsOD 4 2 (fun i => if (i : ℕ) < 1 then 1 else 3) ex4 := by
  have h01 : ∀ i j k, ex4f i j k = 0 ∨ ex4f i j k = 1 ∨ ex4f i j k = -1 := by decide
  have hd : ∀ i l, i ≠ l → ∀ j k, ex4f i j k = 0 ∨ ex4f l j k = 0 := by decide
  exact ⟨h01, hd, by decide, by decide⟩

/-- An `OD(4;1,3)`: the hypotheses of `od_ones_t_not_4e8f7` for `q = 0`, `k = 1`, `t = 3`. -/
theorem example_ones : 4 = 4 * 16 ^ 0 * 1 ∧ Odd 1 ∧
    ∃ M : Fin (8 * 0 + 2) → Matrix (Fin 4) (Fin 4) ℤ, IsOD 4 (8 * 0 + 2)
      (fun i => if (i : ℕ) < 8 * 0 + 1 then 1 else 3) M :=
  ⟨by norm_num, odd_one, ex4, ex4_isOD⟩

end OD4.FiveQ
