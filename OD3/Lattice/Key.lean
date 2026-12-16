import OD3.Lattice.LatGen
import OD3.Lattice.Planes
import OD3.Lattice.TwoForms

/-!
# The key lattice lemma

`e` is a symmetric idempotent matrix with entries in `Zh`, `F = rng e`, and `2^j` is the Gram
determinant of a `Zh`-basis `b` of `lat e = e Zh^ι` (the lattice basis lemma).
-/

open Matrix

namespace OD3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The key lattice lemma, part (a). -/
theorem key_a (e : Matrix ι ι ℚ) (hsym : eᵀ = e) (hidem : e * e = e) (hZ : ∀ i j, e i j ∈ Zh)
    {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ Zh (lat e)) (j : ℤ)
    (hj : (gram fun i => (b i : ι → ℚ)).det = (2 : ℚ) ^ j)
    (d : ℕ) (hd : 0 < d) (hns : ¬ IsSquare d)
    (X : Matrix ι ι ℚ) (hXsym : Xᵀ = X) (hXe : X * e = e * X)
    (hX2 : X * X = (d : ℚ) • (1 : Matrix ι ι ℚ)) :
    ∃ k : ℕ, Module.finrank ℚ (rng e) = 2 * k ∧
      (Odd k → (Even j → ∃ x y : ℤ, (d : ℤ) = x ^ 2 + y ^ 2) ∧
        (Odd j → ∃ x y : ℤ, (d : ℤ) = x ^ 2 + 2 * y ^ 2)) := by
  have hmap : ∀ u ∈ rng e, X *ᵥ u ∈ rng e := by
    intro u hu
    obtain ⟨x, rfl⟩ := mem_rng.1 hu
    exact mem_rng.2 ⟨X *ᵥ x, by rw [mulVec_mulVec, mulVec_mulVec, hXe]⟩
  have hXs : ∀ u ∈ rng e, ∀ v ∈ rng e, (X *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (X *ᵥ v) := by
    intro u _ v _
    rw [dotProduct_mulVec, ← mulVec_transpose, hXsym]
  have hsq : ∀ u ∈ rng e, X *ᵥ (X *ᵥ u) = (d : ℚ) • u := by
    intro u _
    rw [mulVec_mulVec, hX2, smul_mulVec, one_mulVec]
  have hns' : ¬ ∃ r : ℚ, r ^ 2 = (d : ℚ) := by
    rintro ⟨r, hr⟩
    apply hns
    rw [← Rat.isSquare_natCast_iff]
    exact ⟨r, by rw [← hr, sq]⟩
  obtain ⟨k, w, x, y, hk, hw, _, hdet⟩ :=
    planes2_a (rng e) X d (by positivity) hns' hmap hXs hsq
  refine ⟨k, hk, fun hkodd => ?_⟩
  obtain ⟨c, hc, hgc⟩ := latgen_basis e hsym hidem hZ b j hj w hw
  exact twoforms d hd hns k hkodd j c hc x y (by rw [← hgc, hdet])

/-- The key lattice lemma, part (b). -/
theorem key_b (e : Matrix ι ι ℚ) (_hsym : eᵀ = e) (_hidem : e * e = e) (_hZ : ∀ i j, e i j ∈ Zh)
    {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ Zh (lat e)) (j : ℤ)
    (hj : (gram fun i => (b i : ι → ℚ)).det = (2 : ℚ) ^ j)
    (d : ℕ) (hd : 0 < d)
    (Y : Matrix ι ι ℚ) (hYskew : Yᵀ = -Y) (hYe : Y * e = e * Y)
    (hY2 : Y * Y = (-(d : ℚ)) • (1 : Matrix ι ι ℚ)) :
    ∃ k : ℕ, Module.finrank ℚ (rng e) = 2 * k ∧
      (Odd k → (Even j → ∃ x : ℤ, (d : ℤ) = x ^ 2) ∧ (Odd j → ∃ x : ℤ, (d : ℤ) = 2 * x ^ 2)) := by
  have hmap : ∀ u ∈ rng e, Y *ᵥ u ∈ rng e := by
    intro u hu
    obtain ⟨x, rfl⟩ := mem_rng.1 hu
    exact mem_rng.2 ⟨Y *ᵥ x, by rw [mulVec_mulVec, mulVec_mulVec, hYe]⟩
  have hYs : ∀ u ∈ rng e, ∀ v ∈ rng e, (Y *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ (Y *ᵥ v)) := by
    intro u _ v _
    rw [dotProduct_mulVec, ← mulVec_transpose, hYskew, neg_mulVec, neg_dotProduct, neg_neg]
  have hsq : ∀ u ∈ rng e, Y *ᵥ (Y *ᵥ u) = (-(d : ℚ)) • u := by
    intro u _
    rw [mulVec_mulVec, hY2, smul_mulVec, one_mulVec]
  obtain ⟨k, hk, hall⟩ := planes2_b (rng e) Y d (by positivity) hmap hYs hsq
  refine ⟨k, hk, fun hkodd => ?_⟩
  obtain ⟨c, hc, hgc⟩ := hall (fun i => (b i : ι → ℚ)) (lat_basis_isBasis e b)
  rw [hj] at hgc
  obtain ⟨m, rfl⟩ := hkodd
  have hd0 : (d : ℚ) ≠ 0 := by positivity
  have hcd : c * (d : ℚ) ^ m ≠ 0 := mul_ne_zero hc (pow_ne_zero _ hd0)
  have hdq : (d : ℚ) = (2 : ℚ) ^ j * (1 / (c * (d : ℚ) ^ m)) ^ 2 := by
    field_simp
    rw [hgc]
    ring
  constructor
  · rintro ⟨i, rfl⟩
    have e1 : (2 : ℚ) ^ (i + i) = ((2 : ℚ) ^ i) ^ 2 := by
      rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; ring
    have hsqr : IsSquare (d : ℚ) := ⟨(2 : ℚ) ^ i * (1 / (c * (d : ℚ) ^ m)),
      hdq.trans (by rw [e1]; ring)⟩
    obtain ⟨r, hr⟩ := Rat.isSquare_natCast_iff.1 hsqr
    exact ⟨r, by rw [hr]; push_cast; ring⟩
  · rintro ⟨i, rfl⟩
    have e1 : (2 : ℚ) ^ (2 * i + 1) = 2 * ((2 : ℚ) ^ i) ^ 2 := by
      rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one, ← zpow_natCast,
        ← _root_.zpow_mul]
      push_cast
      rw [mul_comm (2 : ℤ) i]
      ring
    have e2 : (2 : ℚ) ^ (i + 1) = 2 * (2 : ℚ) ^ i := by
      rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]; ring
    have hsqr : IsSquare (((2 * d : ℕ) : ℚ)) := ⟨(2 : ℚ) ^ (i + 1) * (1 / (c * (d : ℚ) ^ m)), by
      push_cast
      rw [(congrArg (fun z => 2 * z) hdq : (2 : ℚ) * d = _)]
      rw [e1, e2]
      ring⟩
    obtain ⟨r, hr⟩ := Rat.isSquare_natCast_iff.1 hsqr
    have h2r : 2 ∣ r := by
      have : 2 ∣ r * r := ⟨d, by rw [← hr]⟩
      exact (Nat.Prime.dvd_mul Nat.prime_two).1 this |>.elim id id
    obtain ⟨v, rfl⟩ := h2r
    refine ⟨v, ?_⟩
    have : d = 2 * (v * v) := by nlinarith
    rw [this]; push_cast; ring

end OD3
