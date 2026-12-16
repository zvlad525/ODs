import OD3.Rational.Steps

/-!
# The corollary on the existence of rational families (internal forms)

The file also builds the three families used for the Asymptotic Sufficiency Conjecture.

`omegaF 1, …, omegaF 7` are `ω₁, …, ω₇` (order `8`) and `OmegaF 1, …, OmegaF 8` are the eight
matrices of order `16` of the lemma on the classical designs `OD(8;1_8)` and `OD(16;1_9)`, numbered
by `e8` and `e16`.
-/

open Matrix
open scoped Kronecker

set_option linter.unusedSectionVars false

namespace OD3

def omegaF (i : ℕ) : Matrix (Fin 8) (Fin 8) ℚ := Matrix.reindex e8 e8 (omegaW ℚ i)

def OmegaF (i : ℕ) : Matrix (Fin 16) (Fin 16) ℚ := Matrix.reindex e16 e16 (OmegaW ℚ i)

lemma omegaF_fam : RatFam omegaF (fun _ => 1) 7 :=
  RatFam.reindex e8 ⟨fun i h1 h2 => omegaW_skew ℚ i h1 h2,
    fun i h1 h2 => by rw [omegaW_sq ℚ i h1 h2]; simp,
    fun i j h1 h2 h3 h4 hij => omegaW_anti ℚ i j h1 h2 h3 h4 hij⟩

lemma OmegaF_fam : RatFam OmegaF (fun _ => 1) 8 :=
  RatFam.reindex e16 ⟨fun i h1 h2 => OmegaW_skew ℚ i h1 h2,
    fun i h1 h2 => by rw [OmegaW_sq ℚ i h1 h2]; simp,
    fun i j h1 h2 h3 h4 hij => OmegaW_anti ℚ i j h1 h2 h3 h4 hij⟩

/-- `ω₁, …, ω₅, ω₆ + ω₇` with the weights `1, 1, 1, 1, 1, 2` -/
lemma fam6 : RatFam (fun i => if i ≤ 5 then omegaF i else omegaF 6 + omegaF 7)
    (fun i => if i ≤ 5 then 1 else 2) 6 := by
  have h := omegaF_fam
  have s6 := h.skew 6 (by norm_num) (by norm_num)
  have s7 := h.skew 7 (by norm_num) (by norm_num)
  have q6 : omegaF 6 * omegaF 6 = -1 := by rw [h.sq 6 (by norm_num) (by norm_num)]; simp
  have q7 : omegaF 7 * omegaF 7 = -1 := by rw [h.sq 7 (by norm_num) (by norm_num)]; simp
  have a67 := h.anti 6 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i j h1 h2 h3 h4 hij => ?_⟩
  · by_cases hi : i ≤ 5
    · simp only [if_pos hi]; exact h.skew i h1 (by omega)
    · simp only [if_neg hi, transpose_add, s6, s7, neg_add]
  · by_cases hi : i ≤ 5
    · simp only [if_pos hi]; exact h.sq i h1 (by omega)
    · simp only [if_neg hi]
      rw [add_mul, mul_add, mul_add, q6, q7, a67]
      simp only [Nat.cast_ofNat]
      module
  · by_cases hi : i ≤ 5 <;> by_cases hj : j ≤ 5
    · simp only [if_pos hi, if_pos hj]; exact h.anti i j h1 (by omega) h3 (by omega) hij
    · simp only [if_pos hi, if_neg hj]
      rw [mul_add, add_mul, h.anti i 6 h1 (by omega) (by norm_num) (by norm_num) (by omega),
        h.anti i 7 h1 (by omega) (by norm_num) (by norm_num) (by omega), neg_add]
    · simp only [if_neg hi, if_pos hj]
      rw [add_mul, mul_add, h.anti 6 j (by norm_num) (by norm_num) h3 (by omega) (by omega),
        h.anti 7 j (by norm_num) (by norm_num) h3 (by omega) (by omega), neg_add]
    · omega

/-- the family of the order `n + n` from a family indexed by `Fin n ⊕ Fin n` -/
lemma finishB {n v : ℕ} {N : ℕ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℚ} {s : ℕ → ℕ}
    (hN : RatFam N s v) (n' : ℕ) (hn' : n + n = n') (σ : Fin (v + 1) → ℕ)
    (hσ : ∀ i : Fin (v + 1), σ i = if (i : ℕ) = 0 then 1 else s i) :
    ∃ M : Fin (v + 1) → Matrix (Fin n') (Fin n') ℚ, RatEqs n' (v + 1) σ M :=
  famEq_of_ratFam (hN.reindex (finSumFinEquiv.trans (finCongr hn'))) σ hσ

lemma omegaQ_skew (j : Fin 7) : (omegaF ((j : ℕ) + 1))ᵀ = -omegaF ((j : ℕ) + 1) :=
  omegaF_fam.skew _ (by omega) (by omega)

lemma omegaQ_sq (j : Fin 7) : omegaF ((j : ℕ) + 1) * omegaF ((j : ℕ) + 1) = -1 := by
  rw [omegaF_fam.sq _ (by omega) (by omega)]; simp

lemma omegaQ_anti (j l : Fin 7) (hjl : j ≠ l) :
    omegaF ((j : ℕ) + 1) * omegaF ((l : ℕ) + 1) = -(omegaF ((l : ℕ) + 1) * omegaF ((j : ℕ) + 1)) :=
  omegaF_fam.anti _ _ (by omega) (by omega) (by omega) (by omega)
    (fun h => hjl (Fin.ext (by omega)))

/-! ## The corollary on the existence of rational families, part (a) -/

theorem cor_a1 : ∃ M : Fin 6 → Matrix (Fin 8) (Fin 8) ℚ, RatEqs 8 6 ![1, 1, 1, 1, 2, 3] M := by
  obtain ⟨h1, h2⟩ := b_rat_a_gen (u := 6) (fun j : Fin 7 => omegaF ((j : ℕ) + 1)) omegaQ_skew
    omegaQ_sq omegaQ_anti
    !![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0;
      0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 1, 0, 0; 0, 0, 0, 0, 1, -1, 1, 0]
    (fun i => ((![1, 1, 1, 1, 2, 3] i : ℕ) : ℚ))
    (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply, Matrix.cons_val_succ,
          Matrix.cons_val_zero])
  exact ⟨_, h1, h2⟩

theorem cor_a2 (t : ℕ) (x y : ℤ) (h : (t : ℤ) = x ^ 2 + 2 * y ^ 2) :
    ∃ M : Fin 7 → Matrix (Fin 8) (Fin 8) ℚ, RatEqs 8 7 ![1, 1, 1, 1, 1, 2, t] M := by
  have htq : (t : ℚ) = (x : ℚ) ^ 2 + 2 * (y : ℚ) ^ 2 := by exact_mod_cast h
  obtain ⟨h1, h2⟩ := b_rat_a_gen (u := 7) (fun j : Fin 7 => omegaF ((j : ℕ) + 1)) omegaQ_skew
    omegaQ_sq omegaQ_anti
    !![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0;
      0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 1, 0;
      0, 0, 0, 0, 0, (y : ℚ), -(y : ℚ), (x : ℚ)]
    (fun i => ((![1, 1, 1, 1, 1, 2, t] i : ℕ) : ℚ))
    (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply, Matrix.cons_val_succ,
          Matrix.cons_val_zero]
      nlinarith [htq])
  exact ⟨_, h1, h2⟩

/-! ## The corollary on the existence of rational families, part (b) -/

theorem cor_b1 (t : ℕ) (ht : 0 < t) :
    ∃ M : Fin 8 → Matrix (Fin 16) (Fin 16) ℚ, RatEqs 16 8 ![1, 1, 1, 1, 1, 1, 2, t] M := by
  obtain ⟨N', hN'⟩ := stepB _ _ 6 fam6 (by norm_num) rfl rfl rfl t ht
  exact finishB hN' 16 (by norm_num) _ (fun i => by fin_cases i <;> rfl)

theorem cor_b2 (t : ℕ) (ht : 0 < t) :
    ∃ M : Fin 8 → Matrix (Fin 16) (Fin 16) ℚ, RatEqs 16 8 ![1, 1, 1, 1, 1, 1, 1, t] M := by
  obtain ⟨N', hN'⟩ := stepB _ _ 6 (omegaF_fam.mono (by norm_num)) (by norm_num) rfl rfl rfl t ht
  exact finishB hN' 16 (by norm_num) _ (fun i => by fin_cases i <;> rfl)

theorem cor_b3 (t : ℕ) (ht : 0 < t) :
    ∃ M : Fin 9 → Matrix (Fin 16) (Fin 16) ℚ, RatEqs 16 9 ![1, 1, 1, 1, 1, 1, 1, 1, t] M := by
  obtain ⟨N', hN'⟩ := stepB _ _ 7 omegaF_fam (by norm_num) rfl rfl rfl t ht
  exact finishB hN' 16 (by norm_num) _ (fun i => by fin_cases i <;> rfl)

theorem cor_b4 (t : ℕ) (ht : 0 < t) :
    ∃ M : Fin 9 → Matrix (Fin 32) (Fin 32) ℚ, RatEqs 32 9 ![1, 1, 1, 1, 1, 1, 1, 1, t] M := by
  obtain ⟨N', hN'⟩ := stepB _ _ 8 OmegaF_fam (by norm_num) rfl rfl rfl t ht
  exact finishB hN'.drop1 32 (by norm_num) _ (fun i => by fin_cases i <;> rfl)

theorem cor_b5 (t : ℕ) (ht : 0 < t) :
    ∃ M : Fin 10 → Matrix (Fin 32) (Fin 32) ℚ, RatEqs 32 10 ![1, 1, 1, 1, 1, 1, 1, 1, 1, t] M := by
  obtain ⟨N', hN'⟩ := stepB _ _ 8 OmegaF_fam (by norm_num) rfl rfl rfl t ht
  exact finishB hN' 32 (by norm_num) _ (fun i => by fin_cases i <;> rfl)

/-! ## The corollary on the existence of rational families, part (c) -/

theorem cor_c1 (q t : ℕ) (ht : 0 < t) :
    ∃ M : Fin (8 * q + 9) → Matrix (Fin (16 ^ (q + 1))) (Fin (16 ^ (q + 1))) ℚ,
      RatEqs (16 ^ (q + 1)) (8 * q + 9) (fun i => if (i : ℕ) < 8 * q + 8 then 1 else t) M := by
  obtain ⟨N, hN⟩ := iterC OmegaF OmegaF_fam 8 7 omegaF omegaF_fam q
  obtain ⟨N', hN'⟩ := stepB N (fun _ => 1) (8 * q + 7) hN (by omega) rfl rfl rfl t ht
  exact finishB hN' (16 ^ (q + 1)) (by ring) _
    (fun i => by have := i.isLt; split_ifs <;> omega)

theorem cor_c2 (q t : ℕ) (ht : 0 < t) :
    ∃ M : Fin (8 * q + 10) → Matrix (Fin (2 * 16 ^ (q + 1))) (Fin (2 * 16 ^ (q + 1))) ℚ,
      RatEqs (2 * 16 ^ (q + 1)) (8 * q + 10) (fun i => if (i : ℕ) < 8 * q + 9 then 1 else t) M := by
  obtain ⟨N, hN⟩ := iterC OmegaF OmegaF_fam 16 8 OmegaF OmegaF_fam q
  obtain ⟨N', hN'⟩ := stepB N (fun _ => 1) (8 * q + 8) hN (by omega) rfl rfl rfl t ht
  exact finishB hN' (2 * 16 ^ (q + 1)) (by ring) _
    (fun i => by have := i.isLt; split_ifs <;> omega)

/-! ## The three families used for the Asymptotic Sufficiency Conjecture -/

theorem fam_oct_7 (q : ℕ) :
    ∃ M : Fin (8 * q + 8) → Matrix (Fin (16 ^ (q + 1))) (Fin (16 ^ (q + 1))) ℚ,
      RatEqs (16 ^ (q + 1)) (8 * q + 8) (fun i => if (i : ℕ) < 8 * q + 7 then 1 else 7) M := by
  obtain ⟨N, hN⟩ := iterC OmegaF OmegaF_fam 8 7 omegaF omegaF_fam q
  obtain ⟨N', hN'⟩ := stepB N (fun _ => 1) (8 * q + 7) hN (by omega) rfl rfl rfl 7 (by norm_num)
  exact finishB hN'.drop1 (16 ^ (q + 1)) (by ring) _
    (fun i => by have := i.isLt; split_ifs <;> omega)

theorem fam_oct_3 (q : ℕ) :
    ∃ M : Fin (8 * q + 10) → Matrix (Fin (2 * 16 ^ (q + 1))) (Fin (2 * 16 ^ (q + 1))) ℚ,
      RatEqs (2 * 16 ^ (q + 1)) (8 * q + 10) (fun i => if (i : ℕ) < 8 * q + 9 then 1 else 3) M :=
  cor_c2 q 3 (by norm_num)

theorem fam_ladder_8q8 (q : ℕ) :
    ∃ M : Fin (8 * q + 10) → Matrix (Fin (2 ^ (4 * q + 5))) (Fin (2 ^ (4 * q + 5))) ℚ,
      RatEqs (2 ^ (4 * q + 5)) (8 * q + 10)
        (fun i => if (i : ℕ) < 8 * q + 8 then 1 else if (i : ℕ) = 8 * q + 8 then 2 else 3) M := by
  obtain ⟨N, hN⟩ := iterC OmegaF OmegaF_fam 8 7 omegaF omegaF_fam q
  obtain ⟨N1, hN1⟩ := stepB N (fun _ => 1) (8 * q + 7) hN (by omega) rfl rfl rfl 2 (by norm_num)
  have hN1' := hN1.reindex (finSumFinEquiv :
    Fin (16 ^ q * 8) ⊕ Fin (16 ^ q * 8) ≃ Fin (16 ^ q * 8 + 16 ^ q * 8))
  obtain ⟨N2, hN2⟩ := stepB _ _ (8 * q + 7 + 1) hN1' (by omega) (if_pos (by omega))
    (if_pos (by omega)) (if_pos (by omega)) 3 (by norm_num)
  exact finishB hN2 (2 ^ (4 * q + 5)) (by rw [pow_add, pow_mul]; ring) _
    (fun i => by have := i.isLt; split_ifs <;> omega)

end OD3
