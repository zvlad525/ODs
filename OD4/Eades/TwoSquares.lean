import OD3.Statement
import OD4.Eades.CoreInt

/-!
# The type `(1_{8q+2}, s)` in the orders `4 * 16^q * k`, `k` odd

`two_squares`: if an orthogonal design of this type and order exists, then `s` is a sum of two
squares. The first `8q` matrices of the normal form give the symmetric idempotent matrix `e` of
the idempotent lemma (entries in `ℤ[1/2]`, trace `n / 16^q = 4k`); the last two matrices commute
with `e`, and `core_int` applies to `E = 2^m e`.
-/

open Matrix
open OD3 OD3.Statement

namespace OD4.Eades

/-- A rational matrix with entries in `ℤ[1/2]` has a multiple `2^m e` with integer entries. -/
lemma clear_den {ι : Type} [Fintype ι] (e : Matrix ι ι ℚ) (he : ∀ a b, e a b ∈ Zh) :
    ∃ (m : ℕ) (E : Matrix ι ι ℤ), ∀ a b, ((E a b : ℤ) : ℚ) = 2 ^ m * e a b := by
  choose k z h using fun a b => mem_Zh.1 (he a b)
  let m : ℕ := ∑ a, ∑ b, k a b
  have hle : ∀ a b, k a b ≤ m := fun a b =>
    le_trans (Finset.single_le_sum (f := fun b => k a b) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ b))
      (Finset.single_le_sum (f := fun a => ∑ b, k a b) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ a))
  refine ⟨m, fun a b => z a b * 2 ^ (m - k a b), fun a b => ?_⟩
  have hp : (2 : ℚ) ^ m = 2 ^ (m - k a b) * 2 ^ k a b := by
    rw [← pow_add, Nat.sub_add_cancel (hle a b)]
  rw [h a b, hp]
  push_cast
  field_simp

/-- the integer matrix `M`, read as a rational matrix -/
def toQ {ι : Type} [Fintype ι] [DecidableEq ι] : Matrix ι ι ℤ →+* Matrix ι ι ℚ :=
  (Int.castRingHom ℚ).mapMatrix

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma toQ_apply (M : Matrix ι ι ℤ) (a b : ι) : toQ M a b = ((M a b : ℤ) : ℚ) := rfl

lemma toQ_inj {M M' : Matrix ι ι ℤ} (h : toQ M = toQ M') : M = M' := by
  ext a b
  have := congrFun (congrFun h a) b
  rw [toQ_apply, toQ_apply] at this
  exact_mod_cast this

lemma toQ_transpose (M : Matrix ι ι ℤ) : (toQ M)ᵀ = toQ Mᵀ := rfl

lemma toQ_smul (c : ℤ) (M : Matrix ι ι ℤ) : toQ (c • M) = (c : ℚ) • toQ M := by
  ext a b
  rw [Matrix.smul_apply, toQ_apply, toQ_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    Int.cast_mul]

end

/-- the weights `1` (for `i ≤ 8q+1`) and `s` -/
def twoW (q s : ℕ) : ℕ → ℕ := fun i => if i ≤ 8 * q + 1 then 1 else s

/-- `two_squares` for the matrices of the normal form -/
theorem two_squares_mat (q n k s : ℕ) (hs : 0 < s) (hk : Odd k) (hn : n = 4 * 16 ^ q * k)
    (N : ℕ → Matrix (Fin n) (Fin n) ℚ) (hN : RatFam N (twoW q s) (8 * q + 2))
    (hint : ∀ i a b, ∃ z : ℤ, N i a b = z) : ∃ x y : ℤ, (s : ℤ) = x ^ 2 + y ^ 2 := by
  have hQ : CliffordFamily N (8 * q + 1) :=
    ⟨fun i h1 h2 => ⟨hN.skew i h1 (by omega), by
      rw [hN.sq i h1 (by omega)]; simp [twoW, h2]⟩,
      fun i j h1 h2 h3 h4 h5 => hN.anti i j h1 (by omega) h3 (by omega) h5⟩
  obtain ⟨he1, he2, he3, he4⟩ := eidem_c N (8 * q + 1) q hQ (by omega)
  have heZ := (eidem_Zh N (fun i a b => by
    obtain ⟨z, hz⟩ := hint i a b; rw [hz]; exact intCast_mem_Zh z)).2.2.1 q
  obtain ⟨m, E, hE⟩ := clear_den (eQ N q) heZ
  have hEQ : toQ E = (2 ^ m : ℚ) • eQ N q := by ext a b; exact hE a b
  choose Z hZ using hint
  have hZQ : ∀ i, toQ (Matrix.of (Z i)) = N i := fun i => by ext a b; exact (hZ i a b).symm
  have hcomm : ∀ i, 8 * q + 1 ≤ i → i ≤ 8 * q + 2 → N i * eQ N q = eQ N q * N i :=
    fun i h1 h2 => he4 (N i) fun l h3 h4 =>
      hN.anti i l (by omega) h2 h3 (by omega) (by omega)
  have hc2 : ((2 ^ m : ℤ) : ℚ) = 2 ^ m := by push_cast; rfl
  have hEc : ∀ i, 8 * q + 1 ≤ i → i ≤ 8 * q + 2 →
      E * Matrix.of (Z i) = Matrix.of (Z i) * E := fun i h1 h2 => by
    apply toQ_inj
    rw [map_mul, map_mul, hEQ, hZQ, Matrix.smul_mul, Matrix.mul_smul, hcomm i h1 h2]
  have hskew : ∀ i, 1 ≤ i → i ≤ 8 * q + 2 → (Matrix.of (Z i))ᵀ = -Matrix.of (Z i) :=
    fun i h1 h2 => by
      apply toQ_inj
      rw [← toQ_transpose, map_neg, hZQ, hN.skew i h1 h2]
  refine core_int E (Matrix.of (Z (8 * q + 1))) (Matrix.of (Z (8 * q + 2))) m k s hs hk ?_ ?_ ?_
    (hskew _ (by omega) (by omega)) ?_ (hskew _ (by omega) (by omega)) ?_ ?_
    (hEc _ (by omega) (by omega)) (hEc _ (by omega) (by omega))
  · apply toQ_inj
    rw [← toQ_transpose, hEQ, transpose_smul, he1]
  · apply toQ_inj
    rw [map_mul, toQ_smul, hEQ, hc2, Matrix.smul_mul, Matrix.mul_smul, he2]
  · have h1 : ((E.trace : ℤ) : ℚ) = (toQ E).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, toQ_apply, Int.cast_sum]
    have h2 : ((E.trace : ℤ) : ℚ) = ((2 ^ m * (4 * k) : ℤ) : ℚ) := by
      rw [h1, hEQ, Matrix.trace_smul, he3, Fintype.card_fin, hn, smul_eq_mul]
      push_cast
      field_simp
    exact_mod_cast h2
  · apply toQ_inj
    rw [map_mul, map_neg, map_one, hZQ, (hQ.1 (8 * q + 1) (by omega) le_rfl).2]
  · apply toQ_inj
    rw [map_mul, map_neg, toQ_smul, map_one, hZQ, hN.sq (8 * q + 2) (by omega) le_rfl]
    simp [twoW]
  · apply toQ_inj
    rw [map_mul, map_neg, map_mul, hZQ, hZQ,
      hN.anti (8 * q + 1) (8 * q + 2) (by omega) (by omega) (by omega) le_rfl (by omega)]

/-- If an `OD(n;1_{8q+2},s)` exists, `s > 0`, `4 * 16^q` divides `n` and `n / (4 * 16^q)` is odd,
then `s` is a sum of two squares. -/
theorem two_squares (q n s : ℕ) (M : Fin (8 * q + 3) → Matrix (Fin n) (Fin n) ℤ)
    (h : IsOD n (8 * q + 3) (fun i => if (i : ℕ) < 8 * q + 2 then 1 else s) M) (hs : 0 < s)
    (hn : 4 * 16 ^ q ∣ n) (hodd : Odd (n / (4 * 16 ^ q))) :
    ∃ x y : ℤ, (s : ℤ) = x ^ 2 + y ^ 2 := by
  obtain ⟨N, hN, hint⟩ := normal_form_gen (u := 8 * q + 2) _ M h.entries h.disjoint h.orth h.anti
    (by simp)
  refine two_squares_mat q n (n / (4 * 16 ^ q)) s hs hodd (Nat.mul_div_cancel' hn).symm N
    (hN.congr_weights fun i h1 h2 => ?_) hint
  simp only [twoW]
  rw [dif_pos (by omega)]
  split_ifs <;> first | rfl | omega

/-- An example for `q = 0`, `k = 1`, `s = 2`: an `OD(4;1,1,2)`. So the hypotheses of `two_squares`
can be met. -/
example : IsOD 4 (8 * 0 + 3) (fun i => if (i : ℕ) < 8 * 0 + 2 then 1 else 2)
    ![1, !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0],
      !![0, 0, 1, 1; 0, 0, -1, 1; -1, 1, 0, 0; -1, -1, 0, 0]] where
  entries := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  disjoint := by
    intro i i' h j k
    fin_cases i <;> fin_cases i' <;> first
      | exact absurd rfl h
      | (fin_cases j <;> fin_cases k <;> simp)
  orth := by decide
  anti := by decide

end OD4.Eades
