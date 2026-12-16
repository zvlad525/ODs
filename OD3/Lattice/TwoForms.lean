import OD3.Lattice.Basic

/-!
# The lemma on the forms `x² + y²` and `x² + 2y²`, and the lemma of Davenport and Cassels

`davenport_cassels`: for `δ ∈ {1, 2}`, an integer of the form `x² + δ y²` with rational
`x, y` is of this form with integers `x, y` (the lemma of Davenport and Cassels for these two
forms, proved here by the usual descent: a rational solution with the common denominator `T`
gives one with a smaller common denominator, through the second intersection point of the
conic with the line through the solution and a nearest integer point).
-/

open Matrix

namespace OD3

lemma round_int (A t : ℤ) (ht : 0 < t) : ∃ y r : ℤ, A = y * t + r ∧ 2 * r ≤ t ∧ -t ≤ 2 * r := by
  have h1 := Int.mul_ediv_add_emod A t
  have h2 := Int.emod_nonneg A ht.ne'
  have h3 := Int.emod_lt_of_pos A ht
  by_cases h : 2 * (A % t) ≤ t
  · exact ⟨A / t, A % t, by linarith, h, by linarith⟩
  · exact ⟨A / t + 1, A % t - t, by linarith, by linarith, by linarith⟩

/-- The descent for integer solutions with a common denominator `T`. -/
lemma dc_descent (δ : ℤ) (hδ1 : 1 ≤ δ) (hδ2 : δ ≤ 2) (N : ℤ) :
    ∀ T : ℕ, 0 < T → ∀ A B : ℤ, N * (T : ℤ) ^ 2 = A ^ 2 + δ * B ^ 2 →
      ∃ a b : ℤ, N = a ^ 2 + δ * b ^ 2 := by
  intro T
  induction T using Nat.strong_induction_on with
  | _ T ih =>
  intro hT A B h
  have ht : (0 : ℤ) < T := by exact_mod_cast hT
  set t : ℤ := (T : ℤ) with htdef
  obtain ⟨y1, r1, hA, hr1, hr1'⟩ := round_int A t ht
  obtain ⟨y2, r2, hB, hr2, hr2'⟩ := round_int B t ht
  by_cases h0 : r1 = 0 ∧ r2 = 0
  · obtain ⟨rfl, rfl⟩ := h0
    refine ⟨y1, y2, ?_⟩
    have h' : N * t ^ 2 = (y1 ^ 2 + δ * y2 ^ 2) * t ^ 2 := by rw [h, hA, hB]; ring
    exact mul_right_cancel₀ (by positivity) h'
  · -- the new denominator
    set s := y1 ^ 2 + δ * y2 ^ 2 - N with hs
    set u := A * y1 + δ * B * y2 - t * N with hu
    set t' := t * s - 2 * u with ht'
    have hF : r1 ^ 2 + δ * r2 ^ 2 = t * t' := by
      have hr1e : r1 = A - y1 * t := by linarith
      have hr2e : r2 = B - y2 * t := by linarith
      rw [hr1e, hr2e, ht', hs, hu]
      linear_combination (-1 : ℤ) * h
    have hFpos : 0 < r1 ^ 2 + δ * r2 ^ 2 := by
      rcases not_and_or.1 h0 with h1 | h1
      · have : 0 < r1 ^ 2 := by positivity
        have : 0 ≤ δ * r2 ^ 2 := by positivity
        linarith
      · have : 0 < r2 ^ 2 := by positivity
        have : 0 < δ * r2 ^ 2 := by positivity
        have : 0 ≤ r1 ^ 2 := by positivity
        linarith
    have hFlt : r1 ^ 2 + δ * r2 ^ 2 < t ^ 2 := by
      have e1 : 4 * r1 ^ 2 ≤ t ^ 2 := by nlinarith
      have e2 : 4 * r2 ^ 2 ≤ t ^ 2 := by nlinarith
      have e3 : δ * r2 ^ 2 ≤ 2 * r2 ^ 2 := by nlinarith
      nlinarith
    have ht'pos : 0 < t' := by
      by_contra hneg
      push Not at hneg
      have : t * t' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le hneg
      linarith
    have ht'lt : t' < t := by
      by_contra hge
      push Not at hge
      have : t * t ≤ t * t' := mul_le_mul_of_nonneg_left hge ht.le
      nlinarith
    have hT' : t'.toNat < T := by
      have : (t'.toNat : ℤ) = t' := Int.toNat_of_nonneg ht'pos.le
      omega
    have hT'pos : 0 < t'.toNat := by omega
    refine ih t'.toNat hT' hT'pos (s * A - 2 * u * y1) (s * B - 2 * u * y2) ?_
    rw [Int.toNat_of_nonneg ht'pos.le, ht', hs, hu]
    linear_combination (y1 ^ 2 + δ * y2 ^ 2 - N) ^ 2 * h

/-- The lemma of Davenport and Cassels for the forms `x² + y²` and `x² + 2 y²`. -/
theorem davenport_cassels (δ : ℤ) (hδ : δ = 1 ∨ δ = 2) (N : ℤ) (x y : ℚ)
    (h : (N : ℚ) = x ^ 2 + δ * y ^ 2) : ∃ a b : ℤ, N = a ^ 2 + δ * b ^ 2 := by
  have hδ1 : 1 ≤ δ := by rcases hδ with rfl | rfl <;> norm_num
  have hδ2 : δ ≤ 2 := by rcases hδ with rfl | rfl <;> norm_num
  -- common denominator
  set T : ℕ := x.den * y.den
  have hT : 0 < T := Nat.mul_pos x.den_pos y.den_pos
  have hx : (x : ℚ) * T = (x.num * y.den : ℤ) := by
    simp only [T]; push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]
  have hy : (y : ℚ) * T = (y.num * x.den : ℤ) := by
    simp only [T]; push_cast; rw [mul_comm (x.den : ℚ), ← mul_assoc, Rat.mul_den_eq_num]
  apply dc_descent δ hδ1 hδ2 N T hT (x.num * y.den) (y.num * x.den)
  have : (N : ℚ) * (T : ℚ) ^ 2 = ((x.num * y.den : ℤ) : ℚ) ^ 2 + δ * ((y.num * x.den : ℤ) : ℚ) ^ 2 := by
    rw [← hx, ← hy, h]; ring
  exact_mod_cast this

lemma prod_norm_form (d : ℚ) {k : ℕ} (x y : Fin k → ℚ) :
    ∃ μ l : ℚ, ∏ i, (y i ^ 2 - d * x i ^ 2) = μ ^ 2 - d * l ^ 2 := by
  apply Finset.prod_induction _ (fun z => ∃ μ l : ℚ, z = μ ^ 2 - d * l ^ 2)
  · rintro a b ⟨μ, l, rfl⟩ ⟨μ', l', rfl⟩
    exact ⟨μ * μ' + d * l * l', μ * l' + l * μ', by ring⟩
  · exact ⟨1, 0, by ring⟩
  · intro i _
    exact ⟨y i, x i, rfl⟩

/-- The lemma on the forms `x² + y²` and `x² + 2y²`. -/
theorem twoforms (d : ℕ) (_hd : 0 < d) (_hns : ¬ IsSquare d) (k : ℕ) (hk : Odd k) (j : ℤ)
    (c : ℚ) (hc : c ≠ 0) (x y : Fin k → ℚ)
    (h : (2 : ℚ) ^ j * c ^ 2 = ∏ i, ((d : ℚ) * x i ^ 2 - y i ^ 2)) :
    (Even j → ∃ a b : ℤ, (d : ℤ) = a ^ 2 + b ^ 2) ∧
    (Odd j → ∃ a b : ℤ, (d : ℤ) = a ^ 2 + 2 * b ^ 2) := by
  obtain ⟨μ, l, hμ⟩ := prod_norm_form (d : ℚ) x y
  have hneg : ∏ i, ((d : ℚ) * x i ^ 2 - y i ^ 2) = (d : ℚ) * l ^ 2 - μ ^ 2 := by
    have : ∏ i, ((d : ℚ) * x i ^ 2 - y i ^ 2) = ∏ i, ((-1) * (y i ^ 2 - (d : ℚ) * x i ^ 2)) := by
      refine Finset.prod_congr rfl fun i _ => by ring
    rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hk.neg_one_pow, hμ]
    ring
  rw [hneg] at h
  have hpos : 0 < (2 : ℚ) ^ j * c ^ 2 := by positivity
  have hl : l ≠ 0 := by
    intro hl0
    rw [hl0] at h
    nlinarith [sq_nonneg μ]
  have hd' : (d : ℚ) = (μ / l) ^ 2 + (2 : ℚ) ^ j * (c / l) ^ 2 := by
    field_simp
    linarith
  refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩
  · have e : (2 : ℚ) ^ j = ((2 : ℚ) ^ i) ^ 2 := by
      rw [hi, ← zpow_natCast, ← _root_.zpow_mul]; congr 1; push_cast; ring
    obtain ⟨a, b, hab⟩ := davenport_cassels 1 (Or.inl rfl) d (μ / l) ((2 : ℚ) ^ i * (c / l))
      (by push_cast; rw [hd', e]; ring)
    exact ⟨a, b, by rw [hab]; ring⟩
  · have e : (2 : ℚ) ^ j = 2 * ((2 : ℚ) ^ i) ^ 2 := by
      rw [hi, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one, ← zpow_natCast,
        ← _root_.zpow_mul]
      push_cast
      rw [mul_comm (2 : ℤ) i]
      ring
    obtain ⟨a, b, hab⟩ := davenport_cassels 2 (Or.inr rfl) d (μ / l) ((2 : ℚ) ^ i * (c / l))
      (by push_cast; rw [hd', e]; ring)
    exact ⟨a, b, hab⟩

end OD3
