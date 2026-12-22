import OD3.Rational.OD
import OD4.FiveQ.Example

/-!
# The shift by eight variables

`shift_exists`: from an `OD(n; s_0, s_1, ..., s_u)` we get an `OD(16n; s_0, ..., s_0, s_1, ..., s_u)`, where `s_0`
occurs nine times. In particular eight more ones cost a factor 16 in the order.

Let `P_0 = 1, P_1, ..., P_8` be the coefficient matrices of the classical `OD(16;1_9)`, and let `W` be a symmetric
signed permutation matrix of order 16 with `W² = 1` that anticommutes with `P_1, ..., P_8`. The new matrices are
`P_j ⊗ M_0` (`j = 0, ..., 8`) and `W ⊗ M_i` (`i = 1, ..., u`).

So examples for `q = 0` give examples for every `q`: `od_five_shift`, `od_ones_shift`.
-/

open Matrix
open scoped Kronecker

namespace OD4.FiveQ

open OD3 OD3.Statement

/-- the nine matrices of the classical design and the matrix `W` -/
lemma exists_PW : ∃ (P : Fin 9 → Matrix (Fin 16) (Fin 16) ℤ) (W : Matrix (Fin 16) (Fin 16) ℤ),
    IsOD 16 9 (fun _ => 1) P ∧ Entries01 W ∧ Wᵀ = W ∧ W * W = 1 ∧
      ∀ i, W * (P i)ᵀ = P i * W := by
  refine ⟨_, Matrix.reindex e16 e16 (W4 ℤ 0 0 0 1), od16_int, ?_, ?_, ?_, ?_⟩
  · intro a b
    exact E01_W4 _ _ _ _ _ _
  · rw [transpose_reindex, W4_transpose, show tauZ 0 * tauZ 0 * tauZ 0 * tauZ 1 = 1 by decide]
    simp
  · rw [reindex_mul', W4_sq, show tauZ 0 * tauZ 0 * tauZ 0 * tauZ 1 = 1 by decide]
    simp
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero, transpose_one, Matrix.mul_one, Matrix.one_mul]
    · rw [Fin.cons_succ, transpose_reindex, OmegaW_skew ℤ _ (by omega) (by omega), reindex_mul',
        reindex_mul']
      congr 1
      have hs : ∀ m : ℕ, 1 ≤ m → m ≤ 8 →
          sgnZ 0 (wA m) * sgnZ 0 (wB m) * sgnZ 0 (wC m) * sgnZ 1 (wD m) = -1 := by
        intro m h1 h2
        interval_cases m <;> decide
      rw [Matrix.mul_neg, OmegaW, W4_comm, hs _ (by omega) (by omega)]
      simp

section

variable {n u : ℕ}

/-- the new coefficient matrices, indexed by pairs -/
def shM (P : Fin 9 → Matrix (Fin 16) (Fin 16) ℤ) (W : Matrix (Fin 16) (Fin 16) ℤ)
    (M : Fin (u + 1) → Matrix (Fin n) (Fin n) ℤ) (i : Fin (u + 9)) :
    Matrix (Fin 16 × Fin n) (Fin 16 × Fin n) ℤ :=
  if h : (i : ℕ) < 9 then P ⟨i, h⟩ ⊗ₖ M 0 else W ⊗ₖ M ⟨i - 8, by omega⟩

/-- the new weights -/
def shW (s : Fin (u + 1) → ℕ) (i : Fin (u + 9)) : ℕ :=
  if h : (i : ℕ) < 9 then s 0 else s ⟨i - 8, by omega⟩

theorem shift_isOD {s : Fin (u + 1) → ℕ} {M : Fin (u + 1) → Matrix (Fin n) (Fin n) ℤ}
    (h : IsOD n (u + 1) s M) {P : Fin 9 → Matrix (Fin 16) (Fin 16) ℤ}
    {W : Matrix (Fin 16) (Fin 16) ℤ} (hP : IsOD 16 9 (fun _ => 1) P) (hW : Entries01 W)
    (hWt : Wᵀ = W) (hWW : W * W = 1) (hWP : ∀ i, W * (P i)ᵀ = P i * W) :
    IsOD (16 * n) (u + 9) (shW s)
      (fun i => Matrix.reindex finProdFinEquiv finProdFinEquiv (shM P W M i)) := by
  -- the two kinds of indices
  have kind : ∀ i : Fin (u + 9),
      (∃ a : Fin 9, (a : ℕ) = i ∧ shM P W M i = P a ⊗ₖ M 0 ∧ shW s i = s 0) ∨
      (∃ b : Fin (u + 1), (b : ℕ) + 8 = i ∧ b ≠ 0 ∧ shM P W M i = W ⊗ₖ M b ∧ shW s i = s b) := by
    intro i
    by_cases hi : (i : ℕ) < 9
    · exact Or.inl ⟨⟨i, hi⟩, rfl, dif_pos hi, dif_pos hi⟩
    · refine Or.inr ⟨⟨i - 8, by omega⟩, by simp only; omega, ?_, dif_neg hi, dif_neg hi⟩
      intro h0
      have := congrArg Fin.val h0
      simp only [Fin.val_zero] at this
      omega
  have hP1 : ∀ a, P a * (P a)ᵀ = 1 := fun a => by have := hP.orth a; simpa using this
  have kz : ∀ (X : Matrix (Fin 16) (Fin 16) ℤ), X ⊗ₖ (0 : Matrix (Fin n) (Fin n) ℤ) = 0 :=
    fun X => kronecker_zero X
  -- the equation for two different indices, for the matrices indexed by pairs
  have hanti : ∀ i i', i ≠ i' →
      shM P W M i * (shM P W M i')ᵀ + shM P W M i' * (shM P W M i)ᵀ = 0 := by
    intro i i' hne
    rcases kind i with ⟨a, ha, e, -⟩ | ⟨b, hb, hb0, e, -⟩ <;>
      rcases kind i' with ⟨a', ha', e', -⟩ | ⟨b', hb', hb0', e', -⟩ <;> rw [e, e']
    · have haa : a ≠ a' := by rintro rfl; exact hne (Fin.ext (ha.symm.trans ha'))
      rw [← kroneckerMap_transpose, ← kroneckerMap_transpose, ← mul_kronecker_mul,
        ← mul_kronecker_mul, ← add_kronecker, hP.anti a a' haa, zero_kronecker]
    · rw [← kroneckerMap_transpose, ← kroneckerMap_transpose, ← mul_kronecker_mul,
        ← mul_kronecker_mul, hWP a, hWt, ← kronecker_add, h.anti 0 b' (Ne.symm hb0'), kz]
    · rw [← kroneckerMap_transpose, ← kroneckerMap_transpose, ← mul_kronecker_mul,
        ← mul_kronecker_mul, hWP a', hWt, ← kronecker_add, h.anti b 0 hb0, kz]
    · have hbb : b ≠ b' := by rintro rfl; exact hne (Fin.ext (hb.symm.trans hb'))
      rw [← kroneckerMap_transpose, ← kroneckerMap_transpose, ← mul_kronecker_mul,
        ← mul_kronecker_mul, hWt, hWW, ← kronecker_add, h.anti b b' hbb, kz]
  have horth : ∀ i, shM P W M i * (shM P W M i)ᵀ = ((shW s i : ℕ) : ℤ) • 1 := by
    intro i
    rcases kind i with ⟨a, -, e, es⟩ | ⟨b, -, -, e, es⟩ <;> rw [e, es]
    · rw [← kroneckerMap_transpose, ← mul_kronecker_mul, hP1 a, h.orth 0, kronecker_smul,
        one_kronecker_one]
    · rw [← kroneckerMap_transpose, ← mul_kronecker_mul, hWt, hWW, h.orth b, kronecker_smul,
        one_kronecker_one]
  have hent : ∀ i x y, shM P W M i x y = 0 ∨ shM P W M i x y = 1 ∨ shM P W M i x y = -1 := by
    intro i x y
    rcases kind i with ⟨a, -, e, -⟩ | ⟨b, -, -, e, -⟩ <;> rw [e, kroneckerMap_apply]
    · exact E01_mul (hP.entries a _ _) (h.entries 0 _ _)
    · exact E01_mul (hW _ _) (h.entries b _ _)
  have hdisj : ∀ i i', i ≠ i' → ∀ x y, shM P W M i x y = 0 ∨ shM P W M i' x y = 0 := by
    intro i i' hne x y
    rcases kind i with ⟨a, ha, e, -⟩ | ⟨b, hb, hb0, e, -⟩ <;>
      rcases kind i' with ⟨a', ha', e', -⟩ | ⟨b', hb', hb0', e', -⟩ <;>
      rw [e, e', kroneckerMap_apply, kroneckerMap_apply]
    · have haa : a ≠ a' := by rintro rfl; exact hne (Fin.ext (ha.symm.trans ha'))
      rcases hP.disjoint a a' haa x.1 y.1 with h0 | h0 <;> simp [h0]
    · rcases h.disjoint 0 b' (Ne.symm hb0') x.2 y.2 with h0 | h0 <;> simp [h0]
    · rcases h.disjoint b 0 hb0 x.2 y.2 with h0 | h0 <;> simp [h0]
    · have hbb : b ≠ b' := by rintro rfl; exact hne (Fin.ext (hb.symm.trans hb'))
      rcases h.disjoint b b' hbb x.2 y.2 with h0 | h0 <;> simp [h0]
  refine ⟨fun i x y => hent i _ _, fun i i' hne x y => hdisj i i' hne _ _, fun i => ?_,
    fun i i' hne => ?_⟩
  · rw [transpose_reindex, reindex_mul', horth i]
    ext x y
    show ((shW s i : ℕ) : ℤ) * (1 : Matrix (Fin 16 × Fin n) (Fin 16 × Fin n) ℤ)
      (finProdFinEquiv.symm x) (finProdFinEquiv.symm y) =
        ((shW s i : ℕ) : ℤ) * (1 : Matrix (Fin (16 * n)) (Fin (16 * n)) ℤ) x y
    rw [Matrix.one_apply, Matrix.one_apply]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  · rw [transpose_reindex, transpose_reindex, reindex_mul', reindex_mul']
    ext x y
    have h0 := congrFun (congrFun (hanti i i' hne) (finProdFinEquiv.symm x)) (finProdFinEquiv.symm y)
    exact h0

/-- From an `OD(n; s_0, s_1, ..., s_u)` we get an `OD(16n; s_0, ..., s_0, s_1, ..., s_u)` with nine times `s_0`. -/
theorem shift_exists (s : Fin (u + 1) → ℕ) (h : ∃ M, IsOD n (u + 1) s M) {n' u' : ℕ} (hn : n' = 16 * n)
    (hu : u' = u + 9) (s' : Fin u' → ℕ)
    (hs : ∀ i : Fin u', s' i = if hi : (i : ℕ) < 9 then s 0 else s ⟨i - 8, by omega⟩) :
    ∃ M', IsOD n' u' s' M' := by
  subst hn hu
  obtain ⟨M, hM⟩ := h
  obtain ⟨P, W, hP, hW, hWt, hWW, hWP⟩ := exists_PW
  have e : s' = shW s := funext hs
  rw [e]
  exact ⟨_, shift_isOD hM hP hW hWt hWW hWP⟩

end

/-- If an `OD(n;1_5,2,t)` exists, then an `OD(16^q n;1_{8q+5},2,t)` exists for every `q`. -/
theorem od_five_shift (n t : ℕ) (h : ∃ M, IsOD n (8 * 0 + 7)
      (fun i => if (i : ℕ) < 8 * 0 + 5 then 1 else if (i : ℕ) = 8 * 0 + 5 then 2 else t) M) (q : ℕ) :
    ∃ M, IsOD (16 ^ q * n) (8 * q + 7)
      (fun i => if (i : ℕ) < 8 * q + 5 then 1 else if (i : ℕ) = 8 * q + 5 then 2 else t) M := by
  induction q with
  | zero => rw [pow_zero, one_mul]; exact h
  | succ q ih =>
    refine shift_exists (u := 8 * q + 6) _ ih (by rw [pow_succ]; ring) (by omega) _ (fun i => ?_)
    have := i.isLt
    simp only [Fin.val_zero]
    split_ifs <;> first | rfl | omega

/-- If an `OD(n;1,t)` exists, then an `OD(16^q n;1_{8q+1},t)` exists for every `q`. -/
theorem od_ones_shift (n t : ℕ) (h : ∃ M, IsOD n (8 * 0 + 2)
      (fun i => if (i : ℕ) < 8 * 0 + 1 then 1 else t) M) (q : ℕ) :
    ∃ M, IsOD (16 ^ q * n) (8 * q + 2) (fun i => if (i : ℕ) < 8 * q + 1 then 1 else t) M := by
  induction q with
  | zero => rw [pow_zero, one_mul]; exact h
  | succ q ih =>
    refine shift_exists (u := 8 * q + 1) _ ih (by rw [pow_succ]; ring) (by omega) _ (fun i => ?_)
    have := i.isLt
    simp only [Fin.val_zero]
    split_ifs <;> first | rfl | omega

/-- For every `q` there is an `OD(8 * 16^q;1_{8q+5},2,1)`. So the hypotheses of `od_five_two_t_mod4` and
`od_five_two_t_form` can be met for every `q`, with `k = 1` and `t = 1`. -/
theorem example_five_all (q : ℕ) : ∃ M, IsOD (8 * 16 ^ q * 1) (8 * q + 7)
    (fun i => if (i : ℕ) < 8 * q + 5 then 1 else if (i : ℕ) = 8 * q + 5 then 2 else 1) M := by
  have h := od_five_shift 8 1 example_five.2.2 q
  rwa [show 16 ^ q * 8 = 8 * 16 ^ q * 1 by ring] at h

/-- For every `q` there is an `OD(4 * 16^q;1_{8q+1},3)`. So the hypotheses of `od_ones_t_not_4e8f7` can be met
for every `q`, with `k = 1` and `t = 3`. -/
theorem example_ones_all (q : ℕ) : ∃ M, IsOD (4 * 16 ^ q * 1) (8 * q + 2)
    (fun i => if (i : ℕ) < 8 * q + 1 then 1 else 3) M := by
  have h := od_ones_shift 4 3 example_ones.2.2 q
  rwa [show 16 ^ q * 4 = 4 * 16 ^ q * 1 by ring] at h

end OD4.FiveQ
