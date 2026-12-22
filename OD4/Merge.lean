import OD3.Statement

/-!
# Merging variables of an orthogonal design

A type is a list of weights, written as a function `t : Fin v → ℕ`. `HasOD n s` says that an orthogonal
design of order `n` and type `s` exists, `Contains t s` says that `s` arises from `t` by setting
variables equal to each other or to zero. The merging lemma `HasOD.of_contains`: if a design of the
type `t` exists and `t` contains `s`, then a design of the type `s` exists.
-/

open Matrix Finset OD3.Statement

namespace OD4

/-- There is an orthogonal design of order `n` and type `s`. -/
def HasOD (n : ℕ) {u : ℕ} (s : Fin u → ℕ) : Prop :=
  ∃ M : Fin u → Matrix (Fin n) (Fin n) ℤ, IsOD n u s M

/-- The type `t` contains the type `s`: `s` arises from `t` by setting variables equal to each other
or to zero. The variable number `j` of `t` becomes the variable number `i` of `s` if `f j = some i`,
and it is set to zero if `f j = none`; the weights of the variables that become equal are added. -/
def Contains {v u : ℕ} (t : Fin v → ℕ) (s : Fin u → ℕ) : Prop :=
  ∃ f : Fin v → Option (Fin u), ∀ i, s i = ∑ j, if f j = some i then t j else 0

section Merge

variable {n v u : ℕ}

/-- the coefficient matrices after the merging -/
def mergeMat (M : Fin v → Matrix (Fin n) (Fin n) ℤ) (f : Fin v → Option (Fin u)) (i : Fin u) :
    Matrix (Fin n) (Fin n) ℤ :=
  ∑ j, (if f j = some i then (1 : ℤ) else 0) • M j

lemma mergeMat_apply (M : Fin v → Matrix (Fin n) (Fin n) ℤ) (f : Fin v → Option (Fin u)) (i : Fin u)
    (a b : Fin n) : mergeMat M f i a b = ∑ j, if f j = some i then M j a b else 0 := by
  unfold mergeMat
  rw [Matrix.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- a nonzero entry of a merged matrix comes from exactly one of the old matrices -/
lemma mergeMat_entry {t : Fin v → ℕ} {M : Fin v → Matrix (Fin n) (Fin n) ℤ} (h : IsOD n v t M)
    (f : Fin v → Option (Fin u)) (i : Fin u) (a b : Fin n) (hne : mergeMat M f i a b ≠ 0) :
    ∃ j, f j = some i ∧ M j a b ≠ 0 ∧ mergeMat M f i a b = M j a b := by
  rw [mergeMat_apply] at hne ⊢
  obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hne
  have hf : f j = some i := by
    by_contra hc
    simp [hc] at hj
  have hMj : M j a b ≠ 0 := by simpa [hf] using hj
  refine ⟨j, hf, hMj, ?_⟩
  rw [sum_eq_single j]
  · simp [hf]
  · intro k _ hk
    have := (h.disjoint k j hk a b).resolve_right hMj
    simp [this]
  · simp

/-- the equations of the merged matrices -/
lemma mergeMat_eq {t : Fin v → ℕ} {M : Fin v → Matrix (Fin n) (Fin n) ℤ} (h : IsOD n v t M)
    (f : Fin v → Option (Fin u)) (i i' : Fin u) :
    mergeMat M f i * (mergeMat M f i')ᵀ + mergeMat M f i' * (mergeMat M f i)ᵀ =
      if i = i' then ((2 * ∑ j, if f j = some i then t j else 0 : ℕ) : ℤ) •
        (1 : Matrix (Fin n) (Fin n) ℤ) else 0 := by
  have hG : ∀ j j', M j * (M j')ᵀ + M j' * (M j)ᵀ =
      if j = j' then ((2 * t j : ℕ) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) else 0 := by
    intro j j'
    split_ifs with hjj
    · subst hjj
      rw [h.orth j, ← add_smul]
      congr 1
      push_cast
      ring
    · exact h.anti j j' hjj
  have hexp : mergeMat M f i * (mergeMat M f i')ᵀ + mergeMat M f i' * (mergeMat M f i)ᵀ =
      ∑ j, ∑ j', ((if f j = some i then (1 : ℤ) else 0) * (if f j' = some i' then (1 : ℤ) else 0)) •
        (M j * (M j')ᵀ + M j' * (M j)ᵀ) := by
    unfold mergeMat
    rw [transpose_sum, transpose_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, sum_comm (s := univ)
      (t := univ) (f := fun (j' : Fin v) (j : Fin v) =>
        ((if f j' = some i' then (1 : ℤ) else 0) • M j') *
          ((if f j = some i then (1 : ℤ) else 0) • M j)ᵀ), ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j' _ => ?_
    rw [transpose_smul, transpose_smul, smul_mul_smul_comm, smul_mul_smul_comm, smul_add,
      mul_comm (if f j' = some i' then (1 : ℤ) else 0)]
  rw [hexp]
  have h1 : ∀ j, ∑ j', ((if f j = some i then (1 : ℤ) else 0) *
      (if f j' = some i' then (1 : ℤ) else 0)) • (M j * (M j')ᵀ + M j' * (M j)ᵀ) =
      ((if f j = some i then (1 : ℤ) else 0) * (if f j = some i' then (1 : ℤ) else 0)) •
        (((2 * t j : ℕ) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
    intro j
    rw [sum_eq_single j]
    · rw [hG, if_pos rfl]
    · intro j' _ hj'
      rw [hG, if_neg (Ne.symm hj'), smul_zero]
    · simp
  rw [sum_congr rfl fun j _ => h1 j]
  split_ifs with hii
  · subst hii
    rw [mul_sum, Nat.cast_sum, sum_smul]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  · refine sum_eq_zero fun j _ => ?_
    by_cases h2 : f j = some i
    · have h3 : ¬ f j = some i' := fun h3 => hii (Option.some_injective _ (h2.symm.trans h3))
      rw [if_neg h3, mul_zero, zero_smul]
    · rw [if_neg h2, zero_mul, zero_smul]

/-- The merged matrices form an orthogonal design. -/
theorem isOD_merge {t : Fin v → ℕ} {M : Fin v → Matrix (Fin n) (Fin n) ℤ} (h : IsOD n v t M)
    (f : Fin v → Option (Fin u)) :
    IsOD n u (fun i => ∑ j, if f j = some i then t j else 0) (mergeMat M f) where
  entries := by
    intro i a b
    by_cases h0 : mergeMat M f i a b = 0
    · exact Or.inl h0
    · obtain ⟨j, -, -, hj⟩ := mergeMat_entry h f i a b h0
      rw [hj]
      exact h.entries j a b
  disjoint := by
    intro i i' hii a b
    by_contra hc
    push Not at hc
    obtain ⟨j, hj, hj0, -⟩ := mergeMat_entry h f i a b hc.1
    obtain ⟨j', hj', hj0', -⟩ := mergeMat_entry h f i' a b hc.2
    have hne : j ≠ j' := by
      rintro rfl
      exact hii (Option.some_injective _ (hj.symm.trans hj'))
    rcases h.disjoint j j' hne a b with h0 | h0
    · exact hj0 h0
    · exact hj0' h0
  orth := by
    intro i
    have h2 := mergeMat_eq h f i i
    rw [if_pos rfl] at h2
    ext a b
    have h3 := congrFun (congrFun h2 a) b
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h3
    rw [Matrix.smul_apply, smul_eq_mul]
    push_cast at h3 ⊢
    linarith
  anti := by
    intro i i' hii
    have h2 := mergeMat_eq h f i i'
    rwa [if_neg hii] at h2

end Merge

/-- **The merging lemma.** If a design of the type `t` exists and `t` contains `s`, then a design of the
type `s` exists. -/
theorem HasOD.of_contains {n v u : ℕ} {t : Fin v → ℕ} {s : Fin u → ℕ} (h : HasOD n t)
    (hc : Contains t s) : HasOD n s := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨f, hf⟩ := hc
  have hs : s = fun i => ∑ j, if f j = some i then t j else 0 := funext hf
  rw [hs]
  exact ⟨mergeMat M f, isOD_merge hM f⟩

/-- The order of the variables does not matter; more generally, one can leave out variables. -/
theorem HasOD.comp {n v u : ℕ} {t : Fin v → ℕ} (h : HasOD n t) (g : Fin u → Fin v)
    (hg : Function.Injective g) : HasOD n (t ∘ g) := by
  obtain ⟨M, hM⟩ := h
  exact ⟨fun i => M (g i),
    { entries := fun i => hM.entries (g i)
      disjoint := fun i i' hii => hM.disjoint _ _ (hg.ne hii)
      orth := fun i => hM.orth (g i)
      anti := fun i i' hii => hM.anti _ _ (hg.ne hii) }⟩

/-- `Contains` is transitive. -/
theorem Contains.trans {v u r : ℕ} {t : Fin v → ℕ} {s : Fin u → ℕ} {q : Fin r → ℕ}
    (h : Contains t s) (h' : Contains s q) : Contains t q := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  refine ⟨fun j => (f j).bind g, fun i => ?_⟩
  rw [hg i]
  have h1 : ∀ k, (if g k = some i then s k else 0) =
      ∑ j, if f j = some k ∧ g k = some i then t j else 0 := by
    intro k
    split_ifs with hk
    · rw [hf k]; simp [hk]
    · simp [hk]
  rw [sum_congr rfl fun k _ => h1 k, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  cases hfj : f j with
  | none => simp [hfj]
  | some k =>
    rw [sum_eq_single k]
    · simp [hfj]
    · intro k' _ hk'
      simp [Ne.symm hk']
    · simp

end OD4
