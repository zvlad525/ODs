import OD4.Eades.Core

/-!
# The determinant argument for integer matrices

`core_int`: `E` is a symmetric integer matrix with `E² = 2^m E` and trace `2^m · 4k`, `k` odd, and
`A`, `B` are skew integer matrices that commute with `E`, anticommute with each other and have the
squares `-1` and `-s`. Then `s` is a sum of two squares. (Apply `core_gauss` to
`F = E (1 - i A)`.)
-/

open Matrix

namespace OD4.Eades

/-- the Gaussian integer `i` -/
def gI : GaussianInt := ⟨0, 1⟩

lemma gI_sq : gI * gI = -1 := by
  apply Zsqrtd.ext <;> simp [gI]

lemma gI_star : star gI = -gI := by
  apply Zsqrtd.ext <;> simp [gI]

/-- the integer matrix `M`, read as a matrix over `ℤ[i]` -/
def toG {ι : Type} [Fintype ι] [DecidableEq ι] : Matrix ι ι ℤ →+* Matrix ι ι GaussianInt :=
  (Int.castRingHom GaussianInt).mapMatrix

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma toG_apply (M : Matrix ι ι ℤ) (a b : ι) : toG M a b = ((M a b : ℤ) : GaussianInt) := rfl

lemma toG_transpose (M : Matrix ι ι ℤ) : (toG M)ᵀ = toG Mᵀ := rfl

lemma toG_conjTranspose (M : Matrix ι ι ℤ) : (toG M)ᴴ = toG Mᵀ := by
  refine Matrix.ext fun a b => ?_
  rw [conjTranspose_apply, toG_apply, toG_apply, transpose_apply]
  apply Zsqrtd.ext <;> simp

lemma toG_smul (c : ℤ) (M : Matrix ι ι ℤ) : toG (c • M) = (c : GaussianInt) • toG M := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.smul_apply, toG_apply, toG_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    Int.cast_mul]

lemma toG_trace (M : Matrix ι ι ℤ) : (toG M).trace = ((M.trace : ℤ) : GaussianInt) := by
  simp only [Matrix.trace, Matrix.diag_apply, toG_apply, Int.cast_sum]

/-- If `s^k 2^j` is a sum of two squares and `k` is odd, then `s` is a sum of two squares. -/
lemma sum_two_sq_of_pow {s k j : ℕ} (hs : 0 < s) (hk : Odd k)
    (h : ∃ x y : ℤ, ((s ^ k * 2 ^ j : ℕ) : ℤ) = x ^ 2 + y ^ 2) :
    ∃ x y : ℤ, (s : ℤ) = x ^ 2 + y ^ 2 := by
  obtain ⟨x, y, hxy⟩ := h
  have h1 : ∃ x y : ℕ, s ^ k * 2 ^ j = x ^ 2 + y ^ 2 :=
    ⟨x.natAbs, y.natAbs, by zify; rw [sq_abs, sq_abs]; exact_mod_cast hxy⟩
  have h2 : ∃ x y : ℕ, s = x ^ 2 + y ^ 2 := by
    rw [Nat.eq_sq_add_sq_iff] at h1 ⊢
    intro q hq hq4
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    haveI := Fact.mk hqp
    have hqs : q ∣ s := Nat.dvd_of_mem_primeFactors hq
    have hk0 : k ≠ 0 := by rintro rfl; exact absurd hk (by decide)
    have hmem : q ∈ (s ^ k * 2 ^ j).primeFactors :=
      Nat.mem_primeFactors.2 ⟨hqp, (dvd_pow hqs hk0).mul_right _, by positivity⟩
    have h3 := h1 q hmem hq4
    have hq2 : ¬ q ∣ 2 := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1 h
      omega
    rw [padicValNat.mul (by positivity) (by positivity), padicValNat.pow,
      padicValNat.pow, padicValNat.eq_zero_of_not_dvd hq2, mul_zero,
      add_zero, Nat.even_mul] at h3
    exact h3.resolve_left (Nat.not_even_iff_odd.2 hk)
  obtain ⟨a, b, hab⟩ := h2
  exact ⟨a, b, by exact_mod_cast hab⟩

theorem core_int (E A B : Matrix ι ι ℤ) (m k s : ℕ) (hs : 0 < s) (hk : Odd k) (hE : Eᵀ = E)
    (hE2 : E * E = (2 ^ m : ℤ) • E) (htr : E.trace = 2 ^ m * (4 * k)) (hA : Aᵀ = -A)
    (hA2 : A * A = -1) (hB : Bᵀ = -B) (hB2 : B * B = -((s : ℤ) • (1 : Matrix ι ι ℤ)))
    (hAB : A * B = -(B * A)) (hEA : E * A = A * E) (hEB : E * B = B * E) :
    ∃ x y : ℤ, (s : ℤ) = x ^ 2 + y ^ 2 := by
  have hEAT : (E * A)ᵀ = -(E * A) := by
    rw [transpose_mul, hA, hE, Matrix.neg_mul, hEA]
  have hEA2 : (E * A) * (E * A) = -((2 ^ m : ℤ) • E) := by
    calc (E * A) * (E * A) = E * (A * E) * A := by simp only [Matrix.mul_assoc]
      _ = (E * E) * (A * A) := by rw [← hEA]; simp only [Matrix.mul_assoc]
      _ = -((2 ^ m : ℤ) • E) := by rw [hA2, hE2, Matrix.mul_neg, Matrix.mul_one]
  have hE_EA : E * (E * A) = (2 ^ m : ℤ) • (E * A) := by
    rw [← Matrix.mul_assoc, hE2, Matrix.smul_mul]
  have hEA_E : (E * A) * E = (2 ^ m : ℤ) • (E * A) := by
    rw [Matrix.mul_assoc, ← hEA, hE_EA]
  have htrEA : (E * A).trace = 0 := by
    have h := Matrix.trace_transpose (E * A)
    rw [hEAT, Matrix.trace_neg] at h
    omega
  have hBE : B * (E * A) = -((E * A) * B) := by
    rw [← Matrix.mul_assoc, ← hEB, Matrix.mul_assoc, Matrix.mul_assoc, hAB, Matrix.mul_neg, neg_neg]
  let F : Matrix ι ι GaussianInt := toG E - gI • toG (E * A)
  have hFT : Fᵀ = toG E + gI • toG (E * A) := by
    show (toG E - gI • toG (E * A))ᵀ = _
    rw [transpose_sub, transpose_smul, toG_transpose, toG_transpose, hE, hEAT, map_neg, smul_neg,
      sub_neg_eq_add]
  have hFH : Fᴴ = F := by
    show (toG E - gI • toG (E * A))ᴴ = toG E - gI • toG (E * A)
    rw [conjTranspose_sub, conjTranspose_smul, toG_conjTranspose, toG_conjTranspose, hE, hEAT,
      gI_star, map_neg, smul_neg, neg_smul, neg_neg]
  have hcast : (((2 ^ m : ℤ)) : GaussianInt) = 2 ^ m := by push_cast; rfl
  have hF2 : F * F = (2 ^ (m + 1) : GaussianInt) • F := by
    show (toG E - gI • toG (E * A)) * (toG E - gI • toG (E * A)) =
      (2 ^ (m + 1) : GaussianInt) • (toG E - gI • toG (E * A))
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul, hE2, hEA2, hE_EA, hEA_E,
      gI_sq, map_neg, toG_smul, hcast]
    module
  have key := core_gauss F (toG B) (m + 1) k s hFH hF2
    (by rw [toG_transpose, hB, map_neg]) (by rw [toG_conjTranspose, hB, map_neg])
    (by rw [← map_mul, hB2, map_neg, toG_smul, map_one]; simp)
    (by
      rw [hFT]
      show toG B * (toG E - gI • toG (E * A)) = _
      rw [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← map_mul, ← map_mul,
        ← map_mul, ← map_mul, hBE, hEB, map_neg, smul_neg, sub_neg_eq_add])
    (by
      show (toG E - gI • toG (E * A)).trace = _
      rw [Matrix.trace_sub, Matrix.trace_smul, toG_trace, toG_trace, htrEA, htr]
      push_cast; rw [smul_zero]; ring)
  obtain ⟨j, x, y, hxy⟩ := key
  exact sum_two_sq_of_pow hs hk ⟨x, y, hxy⟩

end

end OD4.Eades
