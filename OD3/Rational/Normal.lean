import OD3.Rational.Steps
import OD3.Ladder
import OD3.Oct
import OD3.NT

/-!
# Rational families: the normal form and the nonexistence statements

* `rat_normal_core`: for a rational family `M 0, …, M u` with `s 0 = 1`, the matrices
  `(M 0)ᵀ * M i` (`i ≠ 0`) are skew, any two anticommute, with the squares `-(s i)` (the
  argument of the normalization lemma).
* `ladder_rat_core`: the proposition on rational `m`-lists, parts (a), (b), for rational
  families of type `(1_m, 2, 3)`.
* `int_oct7_core`: the proposition on the types `(1_{8q+7}, t)` to `(1_{8q+9}, t)`, part (a),
  for rational families of type `(1_{8q+7}, 7)` whose matrices have integer entries (its proof
  uses only the equations of the coefficient matrices and that the matrices of weight 1 have
  entries in `Zh`).
-/

open Matrix

set_option linter.unusedSectionVars false

namespace OD3

variable {n : ℕ}

lemma nf_skew {M0 Mi : Matrix (Fin n) (Fin n) ℚ} (h0 : M0ᵀ * M0 = 1)
    (hi : M0 * Miᵀ + Mi * M0ᵀ = 0) : (M0ᵀ * Mi)ᵀ = -(M0ᵀ * Mi) := by
  have e : M0 * Miᵀ = -(Mi * M0ᵀ) := eq_neg_of_add_eq_zero_left hi
  rw [transpose_mul, transpose_transpose]
  calc Miᵀ * M0 = M0ᵀ * (M0 * Miᵀ) * M0 := by rw [← Matrix.mul_assoc, h0, Matrix.one_mul]
    _ = -(M0ᵀ * Mi) := by
      rw [e, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, h0,
        Matrix.mul_one]

lemma nf_mul {M0 Mi Mj : Matrix (Fin n) (Fin n) ℚ} (h0 : M0ᵀ * M0 = 1)
    (hj : M0 * Mjᵀ + Mj * M0ᵀ = 0) :
    (M0ᵀ * Mi) * (M0ᵀ * Mj) = -(M0ᵀ * (Mi * Mjᵀ) * M0) := by
  have hs := nf_skew h0 hj
  have e : M0ᵀ * Mj = -((M0ᵀ * Mj)ᵀ) := by rw [hs, neg_neg]
  rw [e, transpose_mul, transpose_transpose, Matrix.mul_neg]
  simp only [Matrix.mul_assoc]

/-- The argument of the normalization lemma for a rational family with `s 0 = 1`. -/
theorem rat_normal_core {u : ℕ} {s : Fin (u + 1) → ℕ} {M : Fin (u + 1) → Matrix (Fin n) (Fin n) ℚ}
    (h : RatEqs n (u + 1) s M) (hs0 : s 0 = 1) :
    (∀ i, i ≠ 0 → ((M 0)ᵀ * M i)ᵀ = -((M 0)ᵀ * M i)) ∧
    (∀ i, i ≠ 0 → ((M 0)ᵀ * M i) * ((M 0)ᵀ * M i) =
      -((s i : ℕ) : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)) ∧
    (∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j →
      ((M 0)ᵀ * M i) * ((M 0)ᵀ * M j) = -(((M 0)ᵀ * M j) * ((M 0)ᵀ * M i))) := by
  have h0' : M 0 * (M 0)ᵀ = 1 := by
    have := h.1 0
    rw [hs0] at this
    simpa using this
  have h0 : (M 0)ᵀ * M 0 = 1 := mul_eq_one_comm.1 h0'
  have hi0 : ∀ i, i ≠ 0 → M 0 * (M i)ᵀ + M i * (M 0)ᵀ = 0 := fun i hi => h.2 0 i (Ne.symm hi)
  refine ⟨fun i hi => nf_skew h0 (hi0 i hi), fun i hi => ?_, fun i j hi hj hij => ?_⟩
  · rw [nf_mul h0 (hi0 i hi), h.1 i, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h0,
      neg_smul]
  · rw [nf_mul h0 (hi0 j hj), nf_mul h0 (hi0 i hi), eq_neg_of_add_eq_zero_left (h.2 i j hij),
      Matrix.mul_neg, Matrix.neg_mul, neg_neg]

/-- The proposition on rational `m`-lists, parts (a), (b) for rational families of type
`(1_m, 2, 3)`. -/
theorem ladder_rat_core (m : ℕ) (hm : 2 ≤ m) (hm8 : m % 8 = 2 ∨ m % 8 = 7)
    (M : Fin (m + 2) → Matrix (Fin n) (Fin n) ℚ)
    (h : RatEqs n (m + 2) (fun i => if (i : ℕ) < m then 1 else if (i : ℕ) = m then 2 else 3) M) :
    2 ^ (m / 2 + 2) ∣ n := by
  have hm0 : 0 < m := by omega
  obtain ⟨hsk, hsq, han⟩ := rat_normal_core (u := m + 1) h (by simp [hm0])
  let A : ℕ → Matrix (Fin n) (Fin n) ℚ :=
    fun k => if hk : k < m + 2 then (M 0)ᵀ * M ⟨k, hk⟩ else 0
  have hA : ∀ k (hk : k < m + 2), A k = (M 0)ᵀ * M ⟨k, hk⟩ := fun k hk => dif_pos hk
  have hne : ∀ k (hk : k < m + 2), 1 ≤ k → (⟨k, hk⟩ : Fin (m + 2)) ≠ 0 := by
    intro k hk h1 e
    have := congrArg Fin.val e
    simp at this
    omega
  have hne2 : ∀ k l (hk : k < m + 2) (hl : l < m + 2), k ≠ l →
      (⟨k, hk⟩ : Fin (m + 2)) ≠ ⟨l, hl⟩ := fun k l hk hl hkl e => hkl (congrArg Fin.val e)
  have hlist : RatMList A (A m) (A (m + 1)) m := by
    refine ⟨⟨fun i h1 h2 => ⟨?_, ?_⟩, fun i j h1 h2 h3 h4 hij => ?_⟩, ?_, ?_, ?_, ?_,
      fun i h1 h2 => ?_, fun i h1 h2 => ?_, ?_⟩
    · rw [hA i (by omega)]; exact hsk _ (hne i _ h1)
    · rw [hA i (by omega), hsq _ (hne i _ h1)]
      simp [show i < m by omega]
    · rw [hA i (by omega), hA j (by omega)]
      exact han _ _ (hne i _ h1) (hne j _ h3) (hne2 i j _ _ hij)
    · rw [hA m (by omega)]; exact hsk _ (hne m _ (by omega))
    · rw [hA (m + 1) (by omega)]; exact hsk _ (hne (m + 1) _ (by omega))
    · rw [hA m (by omega), hsq _ (hne m _ (by omega))]
      simp
    · rw [hA (m + 1) (by omega), hsq _ (hne (m + 1) _ (by omega))]
      simp
    · rw [hA i (by omega), hA m (by omega)]
      exact han _ _ (hne i _ h1) (hne m _ (by omega)) (hne2 i m _ _ (by omega))
    · rw [hA i (by omega), hA (m + 1) (by omega)]
      exact han _ _ (hne i _ h1) (hne (m + 1) _ (by omega)) (hne2 i (m + 1) _ _ (by omega))
    · rw [hA m (by omega), hA (m + 1) (by omega)]
      exact han _ _ (hne m _ (by omega)) (hne (m + 1) _ (by omega)) (hne2 m (m + 1) _ _ (by omega))
  rcases hm8 with h2 | h7
  · exact laddernec_a hm A (A m) (A (m + 1)) hlist h2
  · exact laddernec_b hm A (A m) (A (m + 1)) hlist h7

/-- The proposition on the types `(1_{8q+7}, t)` to `(1_{8q+9}, t)`, part (a) for rational families
of type `(1_{8q+7}, 7)` with integer entries: there is none when `n / 16^(q+1)` is odd. -/
theorem int_oct7_core (q : ℕ) (M : Fin (8 * q + 8) → Matrix (Fin n) (Fin n) ℚ)
    (h : RatEqs n (8 * q + 8) (fun i => if (i : ℕ) < 8 * q + 7 then 1 else 7) M)
    (hint : ∀ i a b, ∃ z : ℤ, M i a b = z) (hn : 16 ^ (q + 1) ∣ n)
    (hodd : Odd (n / 16 ^ (q + 1))) : False := by
  obtain ⟨hsk, hsq, han⟩ := rat_normal_core (u := 8 * q + 7) h (by simp)
  let A : ℕ → Matrix (Fin n) (Fin n) ℚ :=
    fun k => if hk : k < 8 * q + 8 then (M 0)ᵀ * M ⟨k, hk⟩ else 0
  have hA : ∀ k (hk : k < 8 * q + 8), A k = (M 0)ᵀ * M ⟨k, hk⟩ := fun k hk => dif_pos hk
  have hne : ∀ k (hk : k < 8 * q + 8), 1 ≤ k → (⟨k, hk⟩ : Fin (8 * q + 8)) ≠ 0 := by
    intro k hk h1 e
    have := congrArg Fin.val e
    simp at this
    omega
  have hfam : RatFam A (octW (8 * q + 6) 7) (8 * q + 7) := by
    refine ⟨fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i j h1 h2 h3 h4 hij => ?_⟩
    · rw [hA i (by omega)]; exact hsk _ (hne i _ h1)
    · rw [hA i (by omega), hsq _ (hne i _ h1)]
      simp only [octW]
      split_ifs <;> first | rfl | omega
    · rw [hA i (by omega), hA j (by omega)]
      exact han _ _ (hne i _ h1) (hne j _ h3) (fun e => hij (congrArg Fin.val e))
  have hZ : ∀ i, 1 ≤ i → i ≤ 8 * q + 7 → ∀ a b, A i a b ∈ Zh := by
    intro i h1 h2 a b
    rw [hA i (by omega)]
    have hM : ∀ j c d, M j c d ∈ Zh := fun j c d => by
      obtain ⟨z, hz⟩ := hint j c d; rw [hz]; exact intCast_mem_Zh z
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Zh.sum_mem fun c _ => Zh.mul_mem (hM _ _ _) (hM _ _ _)
  obtain ⟨x, y, h7 | h7⟩ := b_oct_a_mat q 7 (by norm_num) A hfam hZ hn hodd
  · exact not_sum_two_sq_7 ⟨x, y, by exact_mod_cast h7⟩
  · exact not_sum_sq_two_sq_7 ⟨x, y, by exact_mod_cast h7⟩

end OD3
