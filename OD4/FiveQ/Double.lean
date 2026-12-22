import OD3.Statement

/-!
# Doubling and direct sums of orthogonal designs

* `IsOD.transpose_orth`, `IsOD.transpose_anti`: the equations of the coefficient matrices also hold for the transposed
  matrices.
* `exists_double`: from an `OD(n;s_1,...,s_u)` we get an `OD(2n;1,s_1,...,s_u)`.
* `exists_add`: from an `OD(n;s)` and an `OD(n';s)` we get an `OD(n+n';s)`.
-/

open Matrix OD3.Statement

namespace OD4.FiveQ

/-- Coefficient matrices on any finite index set of `n` elements give an orthogonal design of order `n`. -/
theorem isOD_of_index {ι : Type*} [Fintype ι] [DecidableEq ι] {n u : ℕ} (e : ι ≃ Fin n) {s : Fin u → ℕ}
    (M : Fin u → Matrix ι ι ℤ) (h1 : ∀ i a b, M i a b = 0 ∨ M i a b = 1 ∨ M i a b = -1)
    (h2 : ∀ i i', i ≠ i' → ∀ a b, M i a b = 0 ∨ M i' a b = 0)
    (h3 : ∀ i, M i * (M i)ᵀ = ((s i : ℕ) : ℤ) • 1)
    (h4 : ∀ i i', i ≠ i' → M i * (M i')ᵀ + M i' * (M i)ᵀ = 0) :
    IsOD n u s (fun i => (M i).submatrix e.symm e.symm) := by
  refine ⟨fun i a b => h1 i _ _, fun i i' h a b => h2 i i' h _ _, fun i => ?_, fun i i' h => ?_⟩
  · rw [transpose_submatrix, submatrix_mul_equiv, h3 i]
    ext a b
    show ((s i : ℕ) : ℤ) * (1 : Matrix ι ι ℤ) (e.symm a) (e.symm b) =
      ((s i : ℕ) : ℤ) * (1 : Matrix (Fin n) (Fin n) ℤ) a b
    rw [Matrix.one_apply, Matrix.one_apply]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  · rw [transpose_submatrix, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
    ext a b
    exact congrFun (congrFun (h4 i i' h) (e.symm a)) (e.symm b)

/-! ## The transposed matrices -/

/-- `X Xᵀ = c I` implies `Xᵀ X = c I`. -/
lemma transpose_mul_of {n : ℕ} {X : Matrix (Fin n) (Fin n) ℤ} {c : ℤ} (h : X * Xᵀ = c • 1) :
    Xᵀ * X = c • 1 := by
  by_cases hc : c = 0
  · have hX : X = 0 := by
      ext a b
      have h1 := congrFun (congrFun h a) a
      rw [hc, zero_smul, Matrix.zero_apply, Matrix.mul_apply] at h1
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (X a k))).1 h1 b
        (Finset.mem_univ b)
      exact mul_self_eq_zero.1 h2
    rw [hX, hc, zero_smul, Matrix.mul_zero]
  · have hdet : X.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det h
      rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at h1
      exact pow_ne_zero _ hc h1.symm
    have h1 : X * (Xᵀ * X - c • 1) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
        Matrix.mul_one, sub_self]
    have h2 : X.det • (Xᵀ * X - c • 1) = 0 := by
      have h3 := congrArg (fun Y => X.adjugate * Y) h1
      simp only [Matrix.mul_zero] at h3
      rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at h3
      exact h3
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left hdet)

section

variable {n u : ℕ} {s : Fin u → ℕ} {M : Fin u → Matrix (Fin n) (Fin n) ℤ}

lemma IsOD.transpose_orth (h : IsOD n u s M) (i : Fin u) : (M i)ᵀ * M i = ((s i : ℕ) : ℤ) • 1 :=
  transpose_mul_of (h.orth i)

lemma IsOD.transpose_anti (h : IsOD n u s M) (i j : Fin u) (hij : i ≠ j) :
    (M i)ᵀ * M j + (M j)ᵀ * M i = 0 := by
  have h1 : (M i + M j) * (M i + M j)ᵀ = (((s i : ℕ) : ℤ) + ((s j : ℕ) : ℤ)) • 1 := by
    have h2 := h.anti i j hij
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h.orth i, h.orth j, add_smul]
    calc _ = ((s i : ℕ) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) + ((s j : ℕ) : ℤ) • 1 +
        (M i * (M j)ᵀ + M j * (M i)ᵀ) := by abel
      _ = _ := by rw [h2, add_zero]
  have h3 := transpose_mul_of h1
  rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, IsOD.transpose_orth h i,
    IsOD.transpose_orth h j, add_smul] at h3
  have h4 : (M i)ᵀ * M j + (M j)ᵀ * M i =
      ((s i : ℕ) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) + (M i)ᵀ * M j +
        ((M j)ᵀ * M i + ((s j : ℕ) : ℤ) • 1) - (((s i : ℕ) : ℤ) • 1 + ((s j : ℕ) : ℤ) • 1) := by abel
  rw [h4, h3, sub_self]

/-! ## Doubling -/

/-- the coefficient matrices of the doubled design -/
def dblM (M : Fin u → Matrix (Fin n) (Fin n) ℤ) :
    Fin (u + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ :=
  Fin.cons (fromBlocks 0 1 (-1) 0) (fun i => fromBlocks (M i) 0 0 (M i)ᵀ)

theorem double_isOD (h : IsOD n u s M) : IsOD (n + n) (u + 1) (Fin.cons 1 s : Fin (u + 1) → ℕ)
    (fun i => (dblM M i).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) := by
  have c0 : dblM M 0 = fromBlocks 0 1 (-1) 0 := rfl
  have cs : ∀ i, dblM M (Fin.succ i) = fromBlocks (M i) 0 0 (M i)ᵀ := fun _ => rfl
  have h0s : ∀ i, dblM M 0 * (dblM M (Fin.succ i))ᵀ + dblM M (Fin.succ i) * (dblM M 0)ᵀ = 0 := by
    intro i
    rw [c0, cs, fromBlocks_transpose, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
      fromBlocks_add, ← fromBlocks_zero]
    congr 1 <;> simp
  have h01 : ∀ a b : Fin n, (1 : Matrix (Fin n) (Fin n) ℤ) a b = 0 ∨
      (1 : Matrix (Fin n) (Fin n) ℤ) a b = 1 := by
    intro a b
    rw [Matrix.one_apply]
    split_ifs <;> simp
  refine isOD_of_index finSumFinEquiv (dblM M) ?_ ?_ ?_ ?_
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [c0]
      rintro (a | a) (b | b)
      · exact Or.inl rfl
      · rw [fromBlocks_apply₁₂]
        rcases h01 a b with e | e <;> rw [e] <;> simp
      · rw [fromBlocks_apply₂₁, Matrix.neg_apply]
        rcases h01 a b with e | e <;> rw [e] <;> simp
      · exact Or.inl rfl
    · rw [cs]
      rintro (a | a) (b | b)
      · exact h.entries i a b
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact h.entries i b a
  · intro i i'
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun i' => ?_) i'
    · intro hne; exact absurd rfl hne
    · intro _
      rw [c0, cs]
      rintro (a | a) (b | b)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    · intro _
      rw [c0, cs]
      rintro (a | a) (b | b)
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro hne
      have hii : i ≠ i' := fun e => hne (by rw [e])
      rw [cs, cs]
      rintro (a | a) (b | b)
      · exact h.disjoint i i' hii a b
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact h.disjoint i i' hii b a
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [c0, Fin.cons_zero, Nat.cast_one, one_smul, fromBlocks_transpose, fromBlocks_multiply,
        ← fromBlocks_one]
      congr 1 <;> simp
    · rw [cs, Fin.cons_succ, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one,
        fromBlocks_smul]
      congr 1
      · rw [h.orth i]; simp
      · simp
      · simp
      · rw [transpose_transpose, IsOD.transpose_orth h i]; simp
  · intro i i'
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun i' => ?_) i'
    · intro hne; exact absurd rfl hne
    · intro _; exact h0s i'
    · intro _; rw [add_comm]; exact h0s i
    · intro hne
      have hii : i ≠ i' := fun e => hne (by rw [e])
      rw [cs, cs, fromBlocks_transpose, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
        fromBlocks_add, ← fromBlocks_zero]
      congr 1
      · simpa using h.anti i i' hii
      · simp
      · simp
      · simpa using IsOD.transpose_anti h i i' hii

/-- From an `OD(n;s_1,...,s_u)` we get an `OD(2n;1,s_1,...,s_u)`. -/
theorem exists_double (h : ∃ M, IsOD n u s M) {n' : ℕ} (hn : n' = 2 * n) (s' : Fin (u + 1) → ℕ)
    (h0 : s' 0 = 1) (hs : ∀ i, s' (Fin.succ i) = s i) : ∃ M, IsOD n' (u + 1) s' M := by
  obtain ⟨M, hM⟩ := h
  have e : s' = (Fin.cons 1 s : Fin (u + 1) → ℕ) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [h0, Fin.cons_zero]
    · rw [hs, Fin.cons_succ]
  rw [e, hn, two_mul]
  exact ⟨_, double_isOD hM⟩

/-! ## Direct sums -/

/-- From an `OD(n;s)` and an `OD(n';s)` we get an `OD(n+n';s)`. -/
theorem exists_add {n' : ℕ} (h : ∃ M, IsOD n u s M) (h' : ∃ M, IsOD n' u s M) :
    ∃ M, IsOD (n + n') u s M := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨M', hM'⟩ := h'
  refine ⟨_, isOD_of_index finSumFinEquiv (fun i => fromBlocks (M i) 0 0 (M' i)) ?_ ?_ ?_ ?_⟩
  · rintro i (a | a) (b | b)
    · exact hM.entries i a b
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact hM'.entries i a b
  · rintro i i' hne (a | a) (b | b)
    · exact hM.disjoint i i' hne a b
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact hM'.disjoint i i' hne a b
  · intro i
    rw [fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul]
    congr 1
    · rw [hM.orth i]; simp
    · simp
    · simp
    · rw [hM'.orth i]; simp
  · intro i i' hne
    rw [fromBlocks_transpose, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
      fromBlocks_add, ← fromBlocks_zero]
    congr 1
    · simpa using hM.anti i i' hne
    · simp
    · simp
    · simpa using hM'.anti i i' hne

/-- From an `OD(n;s)` we get an `OD(hn;s)` for every `h` (also for `h = 0`, order `0`). -/
theorem exists_mult (h : ∃ M, IsOD n u s M) (m : ℕ) : ∃ M, IsOD (m * n) u s M := by
  induction m with
  | zero =>
    rw [zero_mul]
    exact ⟨fun _ => 0, fun _ a => a.elim0, fun _ _ _ a => a.elim0, fun _ => by ext a; exact a.elim0,
      fun _ _ _ => by ext a; exact a.elim0⟩
  | succ m ih => rw [add_mul, one_mul]; exact exists_add ih h

end

end OD4.FiveQ
