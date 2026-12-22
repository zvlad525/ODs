import OD4.Eades.SkewDet
import OD4.Eades.ColBasis

/-!
# The determinant argument over the Gaussian integers

`core_gauss`: let `F` be a hermitian matrix over `ℤ[i]` with `F² = c F`, `c` a power of 2, and with
the trace `c · 2k`, and let `N` be a real skew matrix with `N² = -s` and `N F = Fᵀ N`. Then
`s^k 2^j` is a sum of two integer squares for some `j`.

Proof. Write `F = V X`, where the columns of `V` are a basis of the column module of `F`. Then
`X V = c`, the matrix `V` has `2k` columns, `G = Vᴴ V` has an integer determinant `g` that divides a
power of 2, and `B = Vᵀ N V` is skew, with `|det B|² = s^(2k) g²`. The determinant of the skew matrix
`B` is a square `z²`, so `|z|² = s^k |g|`.
-/

open Matrix

namespace OD4.Eades

lemma gauss_star_mul (z : GaussianInt) : star z * z = ((z.re ^ 2 + z.im ^ 2 : ℤ) : GaussianInt) := by
  apply Zsqrtd.ext
  · rw [Zsqrtd.re_intCast, Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star]; ring
  · rw [Zsqrtd.im_intCast, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star]; ring

lemma gauss_real {z : GaussianInt} (h : star z = z) : z = ((z.re : ℤ) : GaussianInt) := by
  have h1 := congrArg Zsqrtd.im h
  rw [Zsqrtd.im_star] at h1
  apply Zsqrtd.ext
  · simp
  · simp; omega

lemma gauss_int_inj {a b : ℤ} (h : (a : GaussianInt) = (b : GaussianInt)) : a = b := by
  have := congrArg Zsqrtd.re h
  simpa using this

/-- an integer that divides a power of 2 in `ℤ[i]` is a power of 2 up to sign -/
lemma natAbs_two_pow {g : ℤ} {h : GaussianInt} {m : ℕ} (hg : (g : GaussianInt) * h = 2 ^ m) :
    ∃ j : ℕ, g.natAbs = 2 ^ j := by
  have h1 := congrArg Zsqrtd.re hg
  have e : (2 : GaussianInt) ^ m = ((2 ^ m : ℤ) : GaussianInt) := by push_cast; rfl
  rw [e, Zsqrtd.re_intCast, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] at h1
  have h2 : g * h.re = 2 ^ m := by linear_combination h1
  have h3 : g.natAbs ∣ 2 ^ m := by
    have : g ∣ ((2 ^ m : ℕ) : ℤ) := ⟨h.re, by push_cast; exact h2.symm⟩
    exact Int.natCast_dvd_natCast.1 (by simpa using this)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h3
  exact ⟨j, hj⟩

theorem core_gauss {ι : Type} [Fintype ι] [DecidableEq ι] (F N : Matrix ι ι GaussianInt)
    (m k s : ℕ) (hF : Fᴴ = F) (hF2 : F * F = (2 ^ m : GaussianInt) • F) (hNT : Nᵀ = -N)
    (hNH : Nᴴ = -N) (hN2 : N * N = -((s : GaussianInt) • 1)) (hNF : N * F = Fᵀ * N)
    (htr : F.trace = 2 ^ m * (2 * k : ℕ)) :
    ∃ (j : ℕ) (x y : ℤ), ((s ^ k * 2 ^ j : ℕ) : ℤ) = x ^ 2 + y ^ 2 := by
  obtain ⟨r, V, X, Y, h1, h2, h3⟩ := exists_col_basis F
  obtain ⟨hFV, hXV⟩ := col_basis_mul h1 h2 h3 (2 ^ m) hF2
  set c : GaussianInt := 2 ^ m with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ (by
    intro h; have := congrArg Zsqrtd.re h; norm_num at this)
  have hcs : star c = c := by rw [hc, star_pow]; congr 1
  -- the number of columns of `V`
  have hr : r = 2 * k := by
    have ht : F.trace = c * (r : GaussianInt) := by
      rw [h1, Matrix.trace_mul_comm, hXV, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul]
    have h := mul_left_cancel₀ hc0 (ht.symm.trans htr)
    have h' : ((r : ℤ) : GaussianInt) = (((2 * k : ℕ) : ℤ) : GaussianInt) := by
      simpa using h
    exact_mod_cast gauss_int_inj h'
  -- the Gram matrix `G` and its determinant `g`
  set G : Matrix (Fin r) (Fin r) GaussianInt := Vᴴ * V with hG
  have hGH : Gᴴ = G := by rw [hG, conjTranspose_mul, conjTranspose_conjTranspose]
  have hg := gauss_real (z := G.det) (by rw [← Matrix.det_conjTranspose, hGH])
  set g : ℤ := G.det.re with hgdef
  have hGX : G * (X * Xᴴ) = (c * c) • (1 : Matrix (Fin r) (Fin r) GaussianInt) := by
    calc G * (X * Xᴴ) = Vᴴ * (V * X) * Xᴴ := by simp only [hG, Matrix.mul_assoc]
      _ = (F * V)ᴴ * Xᴴ := by rw [← h1, conjTranspose_mul, hF]
      _ = c • (X * V)ᴴ := by
        rw [hFV, conjTranspose_smul, hcs, Matrix.smul_mul, conjTranspose_mul]
      _ = (c * c) • 1 := by
        rw [hXV, conjTranspose_smul, hcs, conjTranspose_one, smul_smul]
  have hdetGX : (g : GaussianInt) * (X * Xᴴ).det = (c * c) ^ r := by
    rw [← hg, ← Matrix.det_mul, hGX, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  obtain ⟨j, hj⟩ := natAbs_two_pow (g := g) (h := (X * Xᴴ).det) (m := 2 * m * r) (by
    rw [hdetGX, hc]; ring)
  -- the skew matrix `B`
  set B : Matrix (Fin r) (Fin r) GaussianInt := Vᵀ * N * V with hB
  have hBT : Bᵀ = -B := by
    rw [hB, transpose_mul, transpose_mul, transpose_transpose, hNT]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  obtain ⟨z, hz⟩ := skew_det_sq_gauss B hBT
  have hXB : Xᵀ * B = c • (N * V) := by
    calc Xᵀ * B = (V * X)ᵀ * N * V := by simp only [hB, transpose_mul, Matrix.mul_assoc]
      _ = N * (F * V) := by rw [← h1, ← hNF, Matrix.mul_assoc]
      _ = c • (N * V) := by rw [hFV, Matrix.mul_smul]
  have hBX : Bᴴ * Xᵀᴴ = -(c • (Vᴴ * N)) := by
    rw [← conjTranspose_mul, hXB, conjTranspose_smul, hcs, conjTranspose_mul, hNH, Matrix.mul_neg,
      smul_neg]
  have hBB : Bᴴ * (X * Xᴴ)ᵀ * B = (c * c * s) • G := by
    have e : (X * Xᴴ)ᵀ = Xᵀᴴ * Xᵀ := by rw [transpose_mul]; rfl
    calc Bᴴ * (X * Xᴴ)ᵀ * B = (Bᴴ * Xᵀᴴ) * (Xᵀ * B) := by rw [e]; simp only [Matrix.mul_assoc]
      _ = -((c * c) • (Vᴴ * (N * N) * V)) := by
        rw [hBX, hXB]
        simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_neg, smul_smul, Matrix.mul_assoc]
      _ = (c * c * s) • G := by
        rw [hN2]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.mul_one, smul_neg, neg_neg, smul_smul, hG]
  have hdetB : star B.det * (X * Xᴴ).det * B.det = (c * c * s) ^ r * g := by
    have h := congrArg Matrix.det hBB
    rwa [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_transpose,
      Matrix.det_smul, Fintype.card_fin, hg] at h
  have hcr : (c * c) ^ r ≠ 0 := pow_ne_zero _ (mul_ne_zero hc0 hc0)
  have hmain : star B.det * B.det = (s : GaussianInt) ^ r * g ^ 2 := by
    apply mul_left_cancel₀ hcr
    calc (c * c) ^ r * (star B.det * B.det)
        = (star B.det * (X * Xᴴ).det * B.det) * g := by rw [← hdetGX]; ring
      _ = (c * c) ^ r * ((s : GaussianInt) ^ r * g ^ 2) := by rw [hdetB, mul_pow]; ring
  -- the norm of `z`
  set w : ℤ := z.re ^ 2 + z.im ^ 2 with hw
  have hw2 : w ^ 2 = ((s : ℤ) ^ k * g) ^ 2 := by
    apply gauss_int_inj
    have e1 : ((w ^ 2 : ℤ) : GaussianInt) = star B.det * B.det := by
      rw [hz, star_pow, ← mul_pow, gauss_star_mul, ← hw, Int.cast_pow]
    rw [e1, hmain, hr]; push_cast; ring
  have hw0 : 0 ≤ w := by positivity
  refine ⟨j, z.re, z.im, ?_⟩
  have habs := (sq_eq_sq_iff_abs_eq_abs _ _).1 hw2
  rw [abs_of_nonneg hw0, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (s : ℤ) ^ k),
    Int.abs_eq_natAbs, hj] at habs
  rw [← hw, habs]; push_cast; ring

end OD4.Eades
