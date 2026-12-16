import OD3.Rational.Kron
import OD3.Family
import OD3.Lattice.Signs

/-!
# The rational construction lemma: the three constructions (internal forms)

* `b_rat_a_gen`: the rational construction lemma, part (a) for any index type.
* `stepB`: the rational construction lemma, part (b), for families `RatFam N s v` with
  `s 1 = s 2 = s 3 = 1`; the new matrices are indexed by `ι ⊕ ι`.
* `b_rat_c_gen` and `stepC`: the rational construction lemma, part (c), for any eight skew
  anticommuting matrices with the square `-1` in place of `Ω₁, …, Ω₈`; the new matrices are indexed
  by `κ × ι`.
* `iterC`: (c) applied `q` times, with the order written as `16^q * m`.
* `famEq_of_ratFam`: `I, N 1, …, N v` satisfy the equations of the coefficient matrices with
  the weights `1, s 1, …`.
-/

open Matrix
open scoped Kronecker

set_option linter.unusedSectionVars false

namespace OD3

/-- the equations of the coefficient matrices for `M 0, …, M (u-1)` of order `n` -/
abbrev RatEqs (n u : ℕ) (s : Fin u → ℕ) (M : Fin u → Matrix (Fin n) (Fin n) ℚ) : Prop :=
  (∀ i, M i * (M i)ᵀ = ((s i : ℕ) : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)) ∧
  (∀ i i', i ≠ i' → M i * (M i')ᵀ + M i' * (M i)ᵀ = 0)

lemma anti_swap {R : Type*} [Ring R] {X Y : R} (h : X * Y = -(Y * X)) : Y * X = -(X * Y) := by
  rw [h, neg_neg]

section Fam

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma RatFam.reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι')
    {N : ℕ → Matrix ι ι ℚ} {s : ℕ → ℕ} {v : ℕ} (h : RatFam N s v) :
    RatFam (fun i => Matrix.reindex e e (N i)) s v := by
  have hm : ∀ A B : Matrix ι ι ℚ, Matrix.reindex e e A * Matrix.reindex e e B =
      Matrix.reindex e e (A * B) := fun A B => by
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  refine ⟨fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i j h1 h2 h3 h4 hij => ?_⟩
  · rw [transpose_reindex, h.skew i h1 h2]
    ext a b; simp [Matrix.reindex_apply]
  · rw [hm, h.sq i h1 h2]
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq]
  · rw [hm, hm, h.anti i j h1 h2 h3 h4 hij]
    ext a b; simp [Matrix.reindex_apply]

/-- leave out the first matrix -/
lemma RatFam.drop1 {N : ℕ → Matrix ι ι ℚ} {s : ℕ → ℕ} {v : ℕ} (h : RatFam N s (v + 1)) :
    RatFam (fun i => N (i + 1)) (fun i => s (i + 1)) v where
  skew i h1 h2 := h.skew (i + 1) (by omega) (by omega)
  sq i h1 h2 := h.sq (i + 1) (by omega) (by omega)
  anti i j h1 h2 h3 h4 hij := h.anti (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega)
    (by omega)

/-- `I, N 1, …, N v` satisfy the equations of the coefficient matrices with the weights
`1, s 1, …, s v`. -/
theorem famEq_of_ratFam {n v : ℕ} {N : ℕ → Matrix (Fin n) (Fin n) ℚ} {s : ℕ → ℕ}
    (hN : RatFam N s v) (σ : Fin (v + 1) → ℕ)
    (hσ : ∀ i : Fin (v + 1), σ i = if (i : ℕ) = 0 then 1 else s i) :
    ∃ M : Fin (v + 1) → Matrix (Fin n) (Fin n) ℚ, RatEqs n (v + 1) σ M := by
  refine ⟨fun i => if (i : ℕ) = 0 then 1 else N i, fun i => ?_, fun i i' hii => ?_⟩
  · have hi := i.isLt
    rw [hσ i]
    by_cases h0 : (i : ℕ) = 0
    · simp [h0]
    · simp only [if_neg h0]
      rw [hN.skew i (by omega) (by omega), Matrix.mul_neg, hN.sq i (by omega) (by omega)]
      simp
  · have hi := i.isLt
    have hi' := i'.isLt
    have hne : (i : ℕ) ≠ i' := fun h => hii (Fin.ext h)
    by_cases h0 : (i : ℕ) = 0 <;> by_cases h0' : (i' : ℕ) = 0
    · omega
    · simp only [if_pos h0, if_neg h0', Matrix.one_mul, transpose_one, Matrix.mul_one,
        hN.skew i' (by omega) (by omega)]
      simp
    · simp only [if_neg h0, if_pos h0', Matrix.one_mul, transpose_one, Matrix.mul_one,
        hN.skew i (by omega) (by omega)]
      simp
    · simp only [if_neg h0, if_neg h0', hN.skew i (by omega) (by omega),
        hN.skew i' (by omega) (by omega), Matrix.mul_neg,
        hN.anti i i' (by omega) (by omega) (by omega) (by omega) hne]
      simp

end Fam

/-! ## The rational construction lemma, part (a) -/

section PartA

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma bilin_sum {m : ℕ} (Q' : Fin m → Matrix ι ι ℚ)
    (hQ' : ∀ j k, Q' j * (Q' k)ᵀ + Q' k * (Q' j)ᵀ = if j = k then (2 : ℚ) • 1 else 0)
    (x y : Fin m → ℚ) :
    (∑ j, x j • Q' j) * (∑ j, y j • Q' j)ᵀ + (∑ j, y j • Q' j) * (∑ j, x j • Q' j)ᵀ =
      (2 * ∑ j, x j * y j) • (1 : Matrix ι ι ℚ) := by
  have e1 : ∀ x y : Fin m → ℚ, (∑ j, x j • Q' j) * (∑ j, y j • Q' j)ᵀ =
      ∑ j, ∑ k, (x j * y k) • (Q' j * (Q' k)ᵀ) := by
    intro x y
    simp only [Matrix.transpose_sum, transpose_smul, Finset.sum_mul, Finset.mul_sum,
      smul_mul_smul_comm]
    exact Finset.sum_comm
  calc (∑ j, x j • Q' j) * (∑ j, y j • Q' j)ᵀ + (∑ j, y j • Q' j) * (∑ j, x j • Q' j)ᵀ
      = ∑ j, ∑ k, (x j * y k) • (Q' j * (Q' k)ᵀ + Q' k * (Q' j)ᵀ) := by
        rw [e1, e1, Finset.sum_comm (f := fun j k => (y j * x k) • (Q' j * (Q' k)ᵀ)),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm (y k) (x j), ← smul_add]
    _ = ∑ j, (x j * y j) • ((2 : ℚ) • (1 : Matrix ι ι ℚ)) := by
        simp only [hQ', smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    _ = (2 * ∑ j, x j * y j) • (1 : Matrix ι ι ℚ) := by
        simp only [smul_smul]
        rw [← Finset.sum_smul, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring

lemma cons_pair {r : ℕ} (Q : Fin r → Matrix ι ι ℚ) (hskew : ∀ j, (Q j)ᵀ = -Q j)
    (hsq : ∀ j, Q j * Q j = -1) (hanti : ∀ j l, j ≠ l → Q j * Q l = -(Q l * Q j))
    (j k : Fin (r + 1)) :
    (Fin.cons 1 Q : Fin (r + 1) → Matrix ι ι ℚ) j *
        ((Fin.cons 1 Q : Fin (r + 1) → Matrix ι ι ℚ) k)ᵀ +
      (Fin.cons 1 Q : Fin (r + 1) → Matrix ι ι ℚ) k *
        ((Fin.cons 1 Q : Fin (r + 1) → Matrix ι ι ℚ) j)ᵀ =
      if j = k then (2 : ℚ) • 1 else 0 := by
  refine Fin.cases ?_ (fun j' => ?_) j <;> refine Fin.cases ?_ (fun k' => ?_) k
  · simp [two_smul]
  · simp [hskew, (Fin.succ_ne_zero k').symm]
  · simp [hskew, Fin.succ_ne_zero j']
  · simp only [Fin.cons_succ, hskew, Matrix.mul_neg, Fin.succ_inj]
    by_cases h : j' = k'
    · subst h
      simp [hsq, two_smul]
    · rw [if_neg h, hanti j' k' h]
      simp

/-- The rational construction lemma, part (a) for any index type, with rational weights `σ`. -/
theorem b_rat_a_gen {r u : ℕ} (Q : Fin r → Matrix ι ι ℚ) (hskew : ∀ j, (Q j)ᵀ = -Q j)
    (hsq : ∀ j, Q j * Q j = -1) (hanti : ∀ j l, j ≠ l → Q j * Q l = -(Q l * Q j))
    (P : Matrix (Fin u) (Fin (r + 1)) ℚ) (σ : Fin u → ℚ) (hP : P * Pᵀ = diagonal σ) :
    (∀ i, (∑ j, P i j • (Fin.cons 1 Q : Fin (r + 1) → Matrix ι ι ℚ) j) *
        (∑ j, P i j • (Fin.cons 1 Q : Fin (r + 1) → Matrix ι ι ℚ) j)ᵀ = σ i • 1) ∧
    (∀ i l, i ≠ l → (∑ j, P i j • (Fin.cons 1 Q : Fin (r + 1) → Matrix ι ι ℚ) j) *
        (∑ j, P l j • (Fin.cons 1 Q : Fin (r + 1) → Matrix ι ι ℚ) j)ᵀ +
      (∑ j, P l j • (Fin.cons 1 Q : Fin (r + 1) → Matrix ι ι ℚ) j) *
        (∑ j, P i j • (Fin.cons 1 Q : Fin (r + 1) → Matrix ι ι ℚ) j)ᵀ = 0) := by
  have hpair := cons_pair Q hskew hsq hanti
  have hPil : ∀ i l, ∑ j, P i j * P l j = diagonal σ i l := by
    intro i l
    rw [← hP, Matrix.mul_apply]
    rfl
  refine ⟨fun i => ?_, fun i l hil => ?_⟩
  · have h := bilin_sum _ hpair (fun j => P i j) (fun j => P i j)
    rw [hPil, diagonal_apply_eq, ← two_smul ℚ, mul_smul] at h
    exact smul_right_injective (Matrix ι ι ℚ) two_ne_zero h
  · have h := bilin_sum _ hpair (fun j => P i j) (fun j => P l j)
    rw [hPil, diagonal_apply_ne _ hil, mul_zero, zero_smul] at h
    exact h

end PartA

/-! ## The rational construction lemma, part (c) -/

section PartC

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- The rational construction lemma, part (c) for any eight skew anticommuting matrices
`Ω 0, …, Ω 7` with the square `-1` (`Ω₁, …, Ω₈` with indices from 1). -/
theorem b_rat_c_gen {r : ℕ} (Ω : Fin 8 → Matrix κ κ ℚ) (hΩs : ∀ j, (Ω j)ᵀ = -Ω j)
    (hΩ2 : ∀ j, Ω j * Ω j = -1) (hΩa : ∀ j k, j ≠ k → Ω j * Ω k = -(Ω k * Ω j))
    (Q : Fin r → Matrix ι ι ℚ) (hQs : ∀ i, (Q i)ᵀ = -Q i) (hQ2 : ∀ i, Q i * Q i = -1)
    (hQa : ∀ i l, i ≠ l → Q i * Q l = -(Q l * Q i)) :
    (∀ a, (Sum.elim (fun j => Ω j ⊗ₖ (1 : Matrix ι ι ℚ))
        (fun i => (List.ofFn Ω).prod ⊗ₖ Q i) a)ᵀ =
      -Sum.elim (fun j => Ω j ⊗ₖ (1 : Matrix ι ι ℚ)) (fun i => (List.ofFn Ω).prod ⊗ₖ Q i) a) ∧
    (∀ a, Sum.elim (fun j => Ω j ⊗ₖ (1 : Matrix ι ι ℚ)) (fun i => (List.ofFn Ω).prod ⊗ₖ Q i) a *
      Sum.elim (fun j => Ω j ⊗ₖ (1 : Matrix ι ι ℚ)) (fun i => (List.ofFn Ω).prod ⊗ₖ Q i) a = -1) ∧
    (∀ a b, a ≠ b →
      Sum.elim (fun j => Ω j ⊗ₖ (1 : Matrix ι ι ℚ)) (fun i => (List.ofFn Ω).prod ⊗ₖ Q i) a *
        Sum.elim (fun j => Ω j ⊗ₖ (1 : Matrix ι ι ℚ)) (fun i => (List.ofFn Ω).prod ⊗ₖ Q i) b =
      -(Sum.elim (fun j => Ω j ⊗ₖ (1 : Matrix ι ι ℚ)) (fun i => (List.ofFn Ω).prod ⊗ₖ Q i) b *
        Sum.elim (fun j => Ω j ⊗ₖ (1 : Matrix ι ι ℚ)) (fun i => (List.ofFn Ω).prod ⊗ₖ Q i) a)) := by
  obtain ⟨hWT, hW2⟩ := signs_a Ω (fun _ => 1) hΩs (fun j => by rw [hΩ2 j]; simp) hΩa
  obtain ⟨hΩW, -⟩ := signs_b Ω hΩa
  have hWT' : ((List.ofFn Ω).prod)ᵀ = (List.ofFn Ω).prod := by rw [hWT]; norm_num
  have hW2' : (List.ofFn Ω).prod * (List.ofFn Ω).prod = 1 := by rw [hW2]; norm_num
  have hΩW' : ∀ j, Ω j * (List.ofFn Ω).prod = -((List.ofFn Ω).prod * Ω j) := by
    intro j; rw [hΩW j]; norm_num
  refine ⟨fun a => ?_, fun a => ?_, fun a b hab => ?_⟩
  · rcases a with j | i
    · exact kr_skew1 (hΩs j)
    · exact kr_skew2 hWT' (hQs i)
  · rcases a with j | i
    · exact kr_sq1 (hΩ2 j)
    · exact kr_sq2 hW2' (hQ2 i)
  · rcases a with j | i <;> rcases b with k | l
    · exact kr_anti11 (hΩa j k fun h => hab (by rw [h]))
    · exact kr_anti12 _ (hΩW' j)
    · exact anti_swap (kr_anti12 _ (hΩW' k))
    · exact kr_anti22 hW2' (hQa i l fun h => hab (by rw [h]))

/-- The rational construction lemma, part (c) in the form used for the iteration (indices from
`1`). -/
theorem stepC (Ω : ℕ → Matrix κ κ ℚ) (hΩ : RatFam Ω (fun _ => 1) 8) (Q : ℕ → Matrix ι ι ℚ)
    (r : ℕ) (hQ : RatFam Q (fun _ => 1) r) :
    RatFam (fun i => if i ≤ 8 then Ω i ⊗ₖ (1 : Matrix ι ι ℚ)
      else lprod Ω (List.range' 1 8) ⊗ₖ Q (i - 8)) (fun _ => 1) (8 + r) := by
  have hmem : ∀ k ∈ List.range' 1 8, 1 ≤ k ∧ k ≤ 8 := by
    intro k hk; rw [List.mem_range'_1] at hk; omega
  have hanti : AntiOn Ω (List.range' 1 8) := fun i hi j hj hij =>
    hΩ.anti i j (hmem i hi).1 (hmem i hi).2 (hmem j hj).1 (hmem j hj).2 hij
  obtain ⟨hWT, hW2⟩ := signs_a_list Ω (fun _ => 1) (List.range' 1 8) List.nodup_range'
    (fun k hk => hΩ.skew k (hmem k hk).1 (hmem k hk).2)
    (fun k hk => by rw [hΩ.sq k (hmem k hk).1 (hmem k hk).2]; simp) hanti
  have hWT' : (lprod Ω (List.range' 1 8))ᵀ = lprod Ω (List.range' 1 8) := by
    rw [hWT]; norm_num
  have hW2' : lprod Ω (List.range' 1 8) * lprod Ω (List.range' 1 8) = 1 := by
    rw [hW2]; norm_num [List.map_const']
  have hΩW : ∀ j, 1 ≤ j → j ≤ 8 →
      Ω j * lprod Ω (List.range' 1 8) = -(lprod Ω (List.range' 1 8) * Ω j) := by
    intro j h1 h2
    have := lprod_self Ω (List.range' 1 8) List.nodup_range' hanti j
      (by rw [List.mem_range'_1]; omega)
    rw [this]; norm_num
  have hΩ2 : ∀ j, 1 ≤ j → j ≤ 8 → Ω j * Ω j = -1 := fun j h1 h2 => by
    rw [hΩ.sq j h1 h2]; simp
  have hQ2 : ∀ j, 1 ≤ j → j ≤ r → Q j * Q j = -1 := fun j h1 h2 => by
    rw [hQ.sq j h1 h2]; simp
  refine ⟨fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i j h1 h2 h3 h4 hij => ?_⟩
  · by_cases hi : i ≤ 8
    · simp only [if_pos hi]; exact kr_skew1 (hΩ.skew i h1 hi)
    · simp only [if_neg hi]; exact kr_skew2 hWT' (hQ.skew (i - 8) (by omega) (by omega))
  · simp only [Nat.cast_one, neg_smul, one_smul]
    by_cases hi : i ≤ 8
    · simp only [if_pos hi]; exact kr_sq1 (hΩ2 i h1 hi)
    · simp only [if_neg hi]; exact kr_sq2 hW2' (hQ2 (i - 8) (by omega) (by omega))
  · by_cases hi : i ≤ 8 <;> by_cases hj : j ≤ 8
    · simp only [if_pos hi, if_pos hj]; exact kr_anti11 (hΩ.anti i j h1 hi h3 hj hij)
    · simp only [if_pos hi, if_neg hj]; exact kr_anti12 _ (hΩW i h1 hi)
    · simp only [if_neg hi, if_pos hj]; exact anti_swap (kr_anti12 _ (hΩW j h3 hj))
    · simp only [if_neg hi, if_neg hj]
      exact kr_anti22 hW2' (hQ.anti (i - 8) (j - 8) (by omega) (by omega) (by omega) (by omega)
        (by omega))

end PartC

/-- (c) applied `q` times: `8q + r` matrices of order `16^q * m`. -/
theorem iterC (Ω : ℕ → Matrix (Fin 16) (Fin 16) ℚ) (hΩ : RatFam Ω (fun _ => 1) 8) (m r : ℕ)
    (Q : ℕ → Matrix (Fin m) (Fin m) ℚ) (hQ : RatFam Q (fun _ => 1) r) (q : ℕ) :
    ∃ N : ℕ → Matrix (Fin (16 ^ q * m)) (Fin (16 ^ q * m)) ℚ, RatFam N (fun _ => 1) (8 * q + r) := by
  induction q with
  | zero =>
    rw [show 8 * 0 + r = r by ring]
    exact ⟨_, hQ.reindex (finCongr (by ring))⟩
  | succ q ih =>
    obtain ⟨N, hN⟩ := ih
    have h1 := (stepC Ω hΩ N (8 * q + r) hN).reindex
      (finProdFinEquiv.trans (finCongr (show 16 * (16 ^ q * m) = 16 ^ (q + 1) * m by ring)))
    rw [show 8 * (q + 1) + r = 8 + (8 * q + r) by ring]
    exact ⟨_, h1⟩

/-! ## The rational construction lemma, part (b) -/

section PartB

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma scal_blocks (c : ℚ) :
    c • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℚ) = fromBlocks (c • 1) 0 0 (c • 1) := by
  rw [← fromBlocks_one, fromBlocks_smul, smul_zero]

/-- The rational construction lemma, part (b): `N 1, …, N v` with `s 1 = s 2 = s 3 = 1` and `t > 0`
give `v + 1` matrices of order `2n` (indexed by `ι ⊕ ι`), with the weights `s 1, …, s v, t`. -/
theorem stepB (N : ℕ → Matrix ι ι ℚ) (s : ℕ → ℕ) (v : ℕ) (hN : RatFam N s v) (hv : 3 ≤ v)
    (hs1 : s 1 = 1) (hs2 : s 2 = 1) (hs3 : s 3 = 1) (t : ℕ) (ht : 0 < t) :
    ∃ N' : ℕ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℚ,
      RatFam N' (fun i => if i ≤ v then s i else t) (v + 1) := by
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares t
  have ht0 : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  have htq : (t : ℚ) = (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2 := by
    exact_mod_cast habcd.symm
  have hsq1 : ∀ i, 1 ≤ i → i ≤ 3 → N i * N i = -1 := by
    intro i h1 h2
    have hsi : s i = 1 := by interval_cases i <;> assumption
    rw [hN.sq i h1 (by omega), hsi]; simp
  have a21 := anti_swap (hN.anti 1 2 le_rfl (by omega) (by norm_num) (by omega) (by norm_num))
  have a31 := anti_swap (hN.anti 1 3 le_rfl (by omega) (by norm_num) (by omega) (by norm_num))
  have a32 := anti_swap (hN.anti 2 3 (by norm_num) (by omega) (by norm_num) (by omega)
    (by norm_num))
  -- X = b N₁ + c N₂ + d N₃ and Ψ = a + X
  set X := (b : ℚ) • N 1 + (c : ℚ) • N 2 + (d : ℚ) • N 3 with hX
  have hXs : Xᵀ = -X := by
    rw [hX, transpose_add, transpose_add, transpose_smul, transpose_smul, transpose_smul,
      hN.skew 1 le_rfl (by omega), hN.skew 2 (by norm_num) (by omega),
      hN.skew 3 (by norm_num) (by omega)]
    module
  have hXX : X * X = -((b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2) • (1 : Matrix ι ι ℚ) := by
    rw [hX]
    simp only [add_mul, mul_add, smul_mul_smul_comm, hsq1 1 le_rfl (by norm_num),
      hsq1 2 (by norm_num) (by norm_num), hsq1 3 (by norm_num) le_rfl, a21, a31, a32]
    module
  set Ψ := (a : ℚ) • (1 : Matrix ι ι ℚ) + X with hΨ
  set Ψt := (a : ℚ) • (1 : Matrix ι ι ℚ) - X with hΨt
  have hΨT : Ψᵀ = Ψt := by
    rw [hΨ, hΨt, transpose_add, transpose_smul, transpose_one, hXs, sub_eq_add_neg]
  have hΨtT : Ψtᵀ = Ψ := by rw [← hΨT, transpose_transpose]
  have hΨΨt : Ψ * Ψt = (t : ℚ) • 1 := by
    rw [hΨ, hΨt]
    simp only [add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul, hXX, htq]
    module
  have hΨtΨ : Ψt * Ψ = (t : ℚ) • 1 := by
    rw [hΨ, hΨt]
    simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul, hXX, htq]
    module
  -- N'ᵢ = Ψ⁻¹ Nᵢ Ψ = t⁻¹ Ψᵀ Nᵢ Ψ
  have hprod : ∀ A B : Matrix ι ι ℚ, ((t : ℚ)⁻¹ • (Ψt * A * Ψ)) * ((t : ℚ)⁻¹ • (Ψt * B * Ψ)) =
      (t : ℚ)⁻¹ • (Ψt * (A * B) * Ψ) := by
    intro A B
    have h : Ψt * A * Ψ * (Ψt * B * Ψ) = (t : ℚ) • (Ψt * (A * B) * Ψ) := by
      calc Ψt * A * Ψ * (Ψt * B * Ψ) = Ψt * A * (Ψ * Ψt) * B * Ψ := by
            simp only [Matrix.mul_assoc]
        _ = (t : ℚ) • (Ψt * (A * B) * Ψ) := by
            rw [hΨΨt]
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [smul_mul_smul_comm, h, smul_smul]
    congr 1
    field_simp
  let Np : ℕ → Matrix ι ι ℚ := fun i => (t : ℚ)⁻¹ • (Ψt * N i * Ψ)
  have hNpskew : ∀ i, 1 ≤ i → i ≤ v → (Np i)ᵀ = -Np i := by
    intro i h1 h2
    simp only [Np, transpose_smul, transpose_mul, hΨT, hΨtT, hN.skew i h1 h2, Matrix.mul_neg,
      Matrix.neg_mul, smul_neg, Matrix.mul_assoc]
  have hNpsq : ∀ i, 1 ≤ i → i ≤ v → Np i * Np i = -((s i : ℕ) : ℚ) • 1 := by
    intro i h1 h2
    simp only [Np]
    rw [hprod, hN.sq i h1 h2, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hΨtΨ, smul_smul,
      smul_smul]
    congr 1
    field_simp
  have hNpanti : ∀ i j, 1 ≤ i → i ≤ v → 1 ≤ j → j ≤ v → i ≠ j → Np i * Np j = -(Np j * Np i) := by
    intro i j h1 h2 h3 h4 hij
    simp only [Np]
    rw [hprod, hprod, hN.anti i j h1 h2 h3 h4 hij, Matrix.mul_neg, Matrix.neg_mul, smul_neg]
  have hΨNp : ∀ i, Ψ * Np i = N i * Ψ := by
    intro i
    simp only [Np]
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hΨΨt, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  have hNpΨt : ∀ i, Np i * Ψt = Ψt * N i := by
    intro i
    simp only [Np]
    rw [Matrix.smul_mul, Matrix.mul_assoc, hΨΨt, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      inv_mul_cancel₀ ht0, one_smul]
  refine ⟨fun i => if i ≤ v then fromBlocks (N i) 0 0 (-Np i) else fromBlocks 0 Ψ (-Ψt) 0,
    fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i j h1 h2 h3 h4 hij => ?_⟩
  · by_cases hi : i ≤ v
    · simp only [if_pos hi, fromBlocks_transpose, transpose_zero, transpose_neg,
        hN.skew i h1 hi, hNpskew i h1 hi, fromBlocks_neg, neg_neg, neg_zero]
    · simp only [if_neg hi, fromBlocks_transpose, transpose_zero, transpose_neg, hΨT, hΨtT,
        fromBlocks_neg, neg_neg, neg_zero]
  · by_cases hi : i ≤ v
    · simp only [if_pos hi, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hN.sq i h1 hi, hNpsq i h1 hi,
        scal_blocks, neg_zero]
    · simp only [if_neg hi, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, Matrix.neg_mul, Matrix.mul_neg, hΨΨt, hΨtΨ, scal_blocks, neg_smul,
        fromBlocks_neg, neg_zero]
  · by_cases hi : i ≤ v <;> by_cases hj : j ≤ v
    · simp only [if_pos hi, if_pos hj, fromBlocks_multiply, fromBlocks_neg, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero,
        hN.anti i j h1 hi h3 hj hij, hNpanti i j h1 hi h3 hj hij]
    · simp only [if_pos hi, if_neg hj, fromBlocks_multiply, fromBlocks_neg, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero,
        hΨNp i, hNpΨt i]
    · simp only [if_neg hi, if_pos hj, fromBlocks_multiply, fromBlocks_neg, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero,
        hΨNp j, hNpΨt j]
    · omega

end PartB

end OD3
