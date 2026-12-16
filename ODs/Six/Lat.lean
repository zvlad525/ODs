import ODs.Six.Setting
import OD3.Lattice

/-!
# Interface to the lattice lemmas

The lattice lemmas (the lattice basis lemma, the orthogonal planes lemma, the key lattice
lemma and the lemma on the forms `x^2 + y^2` and `x^2 + 2y^2`) are formalized in the library `OD3`
of this package.  This file states, in the terms of this project (rational vectors `n → ℚ` with the
dot product, subspaces as `Submodule ℚ (n → ℚ)`, bases as families `Fin d → n → ℚ`), the facts of
the lattice lemmas that the proof of `32 ∣ n` uses, and derives them from the statements of `OD3`
(namespace `OD3`).
-/

open Matrix Finset

namespace ODs
namespace Lat

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma isDy_iff_Zh (x : ℚ) : IsDy x ↔ x ∈ OD3.Zh := by
  constructor
  · rintro ⟨m, k, h⟩; exact ⟨k, m, h⟩
  · rintro ⟨k, m, h⟩; exact ⟨m, k, h⟩

lemma padicValRat_two_zpow' (j : ℤ) : padicValRat 2 ((2 : ℚ) ^ j) = j := by
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    have := padicValRat.self (p := 2) (by norm_num)
    simpa using this
  rcases j with m | m
  · rw [Int.ofNat_eq_natCast, zpow_natCast, padicValRat.pow, h2, mul_one]
  · rw [zpow_negSucc, padicValRat.inv, padicValRat.pow, h2, mul_one,
      Int.negSucc_eq]
    push_cast; ring

lemma six_ne_sq_add_sq (a b : ℤ) : (6 : ℤ) ≠ a ^ 2 + b ^ 2 := by
  intro h
  have ha1 : a ≤ 2 := by nlinarith [sq_nonneg b, sq_nonneg (a - 3)]
  have ha2 : -2 ≤ a := by nlinarith [sq_nonneg b, sq_nonneg (a + 3)]
  have hb1 : b ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg (b - 3)]
  have hb2 : -2 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg (b + 3)]
  interval_cases a <;> interval_cases b <;> omega

lemma not_isSquare_six : ¬ IsSquare (6 : ℕ) := by
  rintro ⟨r, hr⟩
  have : r ≤ 3 := by nlinarith
  interval_cases r <;> omega

lemma range_toLin' (e : Matrix n n ℚ) : LinearMap.range (Matrix.toLin' e) = OD3.rng e := rfl

/-- the lattice basis lemma: for a symmetric idempotent `e` with entries in `ℤ[1/2]`, the set
`e ℤ[1/2]^n` has a basis (a `ℤ[1/2]`-basis that is also a `ℚ`-basis of `e ℚ^n`) whose Gram
determinant is a power of `2`. -/
theorem latgen (e : Matrix n n ℚ) (hs : eᵀ = e) (hi : e * e = e) (hd : ∀ j k, IsDy (e j k)) :
    ∃ (d : ℕ) (b : Fin d → n → ℚ),
      (∀ i, e *ᵥ b i = b i ∧ ∀ j, IsDy (b i j)) ∧ LinearIndependent ℚ b ∧
      (∀ v : n → ℚ, e *ᵥ v = v → (∀ j, IsDy (v j)) →
        ∃ c : Fin d → ℚ, (∀ i, IsDy (c i)) ∧ v = ∑ i, c i • b i) ∧
      ∃ j : ℤ, (gram b).det = 2 ^ j := by
  have hZ : ∀ i j, e i j ∈ OD3.Zh := fun i j => (isDy_iff_Zh _).mp (hd i j)
  obtain ⟨s, bb, j, hj⟩ := OD3.latgen_exists_basis e hs hi hZ
  refine ⟨s, fun i => (bb i : n → ℚ), fun i => ⟨OD3.idem_fix_of_mem_lat hi (bb i).2,
    fun l => (isDy_iff_Zh _).mpr (OD3.vec_mem_Zh_of_mem_lat hZ (bb i).2 l)⟩,
    OD3.lat_basis_linIndep e bb, ?_, j, hj⟩
  intro v hv hvd
  have hvl : v ∈ OD3.lat e := OD3.mem_lat.mpr ⟨v, fun i => (isDy_iff_Zh _).mp (hvd i), hv⟩
  refine ⟨fun i => ((bb.repr ⟨v, hvl⟩ i : OD3.Zh) : ℚ),
    fun i => (isDy_iff_Zh _).mpr (bb.repr ⟨v, hvl⟩ i).2, ?_⟩
  have h := congrArg (fun w : OD3.lat e => (w : n → ℚ)) (bb.sum_repr ⟨v, hvl⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  refine h.symm.trans ?_
  rfl

/-- part (a) of the orthogonal planes lemma, in the form used (the Gram determinant of some
basis is `∏ (d x_i^2 - y_i^2)`): here for a plane, `k = 1`. -/
theorem planes2a_plane (V : Submodule ℚ (n → ℚ)) (hV : Module.finrank ℚ V = 2)
    (ζ : Matrix n n ℚ) (hsym : ζᵀ = ζ) (hmap : ∀ v ∈ V, ζ *ᵥ v ∈ V) (d : ℚ) (hdpos : 0 < d)
    (hsq : ∀ v ∈ V, ζ *ᵥ (ζ *ᵥ v) = d • v) (hd : ¬ IsSquare d) :
    ∃ (b : Fin 2 → n → ℚ) (x y : ℚ), IsQBasis V b ∧ x ≠ 0 ∧ (gram b).det = d * x ^ 2 - y ^ 2 := by
  have hns : ¬ ∃ r : ℚ, r ^ 2 = d := fun ⟨r, hr⟩ => hd ⟨r, by rw [← hr, sq]⟩
  have hsym' : ∀ u ∈ V, ∀ v ∈ V, (ζ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (ζ *ᵥ v) := by
    intro u _ v _
    rw [dotProduct_mulVec, ← vecMul_transpose, hsym]
  obtain ⟨k, w, x, y, hk, hw, hx, hdet⟩ := OD3.planes2_a V ζ d hdpos hns hmap hsym' hsq
  have hk1 : k = 1 := by omega
  subst hk1
  let σ : Fin 2 × Fin 1 ≃ Fin 2 := finProdFinEquiv.trans (finCongr (by norm_num))
  refine ⟨w ∘ σ.symm, x 0, y 0, ⟨(linearIndependent_equiv σ.symm).mpr hw.1, ?_⟩, hx 0, ?_⟩
  · rw [EquivLike.range_comp]; exact hw.2
  · have hg : gram (w ∘ σ.symm) = (OD3.gram w).submatrix σ.symm σ.symm := rfl
    rw [hg, det_submatrix_equiv_self, hdet, Fin.prod_univ_one]

/-- part (b) of the orthogonal planes lemma, for `d = 1`: if a skew `ζ` with `ζ^2 = -1` maps
`V` into itself, then the Gram determinant of every basis of `V` is the square of a rational
number. -/
theorem planes2b_one (V : Submodule ℚ (n → ℚ)) (ζ : Matrix n n ℚ) (hskew : ζᵀ = -ζ)
    (hmap : ∀ v ∈ V, ζ *ᵥ v ∈ V) (hsq : ∀ v ∈ V, ζ *ᵥ (ζ *ᵥ v) = -v)
    {d : ℕ} (b : Fin d → n → ℚ) (hb : IsQBasis V b) : IsSquare (gram b).det := by
  have hsk : ∀ u ∈ V, ∀ v ∈ V, (ζ *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ (ζ *ᵥ v)) := by
    intro u _ v _
    have h1 : u ᵥ* ζ = -(ζ *ᵥ u) := by
      rw [← neg_mulVec, ← hskew, ← vecMul_transpose, transpose_transpose]
    rw [dotProduct_mulVec, h1, neg_dotProduct, neg_neg]
  obtain ⟨k, -, h⟩ := OD3.planes2_b V ζ 1 one_pos hmap hsk
    (fun v hv => by rw [hsq v hv, neg_one_smul])
  obtain ⟨c, -, hc⟩ := h b hb
  exact ⟨c, by rw [show gram b = OD3.gram b from rfl, hc, one_pow, one_mul, sq]⟩

/-- the lemma on the forms `x^2 + y^2` and `x^2 + 2y^2`, for `d = 6`, one factor and the exponent
`0` of `2`: `6x^2 - y^2` with `x ≠ 0` is not the square of a rational number (`6` is not a sum of
two squares). -/
theorem twoforms_six (x y c : ℚ) (hx : x ≠ 0) : 6 * x ^ 2 - y ^ 2 ≠ c ^ 2 := by
  intro h
  by_cases hc : c = 0
  · subst hc
    have h6 : IsSquare ((6 : ℕ) : ℚ) := ⟨y / x, by
      rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hx hx)]; push_cast; linear_combination h⟩
    exact not_isSquare_six (Rat.isSquare_natCast_iff.mp h6)
  · obtain ⟨a, b, hab⟩ := (OD3.twoforms 6 (by norm_num) not_isSquare_six 1 odd_one 0 c hc
      (fun _ => x) (fun _ => y) (by rw [Fin.prod_univ_one, zpow_zero, one_mul, ← h]; push_cast; ring)).1
      ⟨0, by norm_num⟩
    exact six_ne_sq_add_sq a b (by exact_mod_cast hab)

/-- part (a) of the key lattice lemma for `d = 6`: if a symmetric `X` with `X^2 = 6` commutes with
`e`, and `dim e ℚ^n = 2k` with `k` odd, then the Gram determinant `2^j` of a basis of `e ℤ[1/2]^n`
has an odd exponent (otherwise `6 = x^2 + y^2` with integers). -/
theorem key_six (e : Matrix n n ℚ) (hs : eᵀ = e) (hi : e * e = e) (hd : ∀ j k, IsDy (e j k))
    (X : Matrix n n ℚ) (hXs : Xᵀ = X) (hXe : X * e = e * X) (hX2 : X * X = (6 : ℚ) • 1)
    (k : ℕ) (hk : Odd k) (hdim : e.trace = 2 * k)
    {d : ℕ} (b : Fin d → n → ℚ) (hb : IsQBasis (LinearMap.range (Matrix.toLin' e)) b)
    (j : ℤ) (hj : (gram b).det = 2 ^ j) : Odd j := by
  have hZ : ∀ i l, e i l ∈ OD3.Zh := fun i l => (isDy_iff_Zh _).mp (hd i l)
  obtain ⟨s, bb, j0, hj0⟩ := OD3.latgen_exists_basis e hs hi hZ
  rw [range_toLin'] at hb
  obtain ⟨c, hc, hcj⟩ := OD3.latgen_basis e hs hi hZ bb j0 hj0 b hb
  obtain ⟨k', hk', hodd⟩ := OD3.key_a e hs hi hZ bb j0 hj0 6 (by norm_num) not_isSquare_six X hXs
    hXe (by rw [hX2]; norm_num)
  have hkk : k' = k := by
    have h := OD3.finrank_rng hi
    rw [hk', hdim] at h
    push_cast at h
    exact_mod_cast (by linarith : (k' : ℚ) = k)
  subst hkk
  have hj0odd : Odd j0 := by
    rcases Int.even_or_odd j0 with h | h
    · obtain ⟨a, b', hab⟩ := (hodd hk).1 h
      exact absurd hab (six_ne_sq_add_sq a b')
    · exact h
  have hc2 : c ^ 2 = (2 : ℚ) ^ (j - j0) := by
    rw [zpow_sub₀ (by norm_num), ← hj, show gram b = OD3.gram b from rfl, hcj]
    field_simp
  have hv := congrArg (padicValRat 2) hc2
  rw [padicValRat.pow, padicValRat_two_zpow'] at hv
  have hev : Even (j - j0) := ⟨padicValRat 2 c, by push_cast at hv; linarith⟩
  have := hev.add_odd hj0odd
  rwa [sub_add_cancel] at this

end Lat
end ODs
