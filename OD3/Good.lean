import OD3.Lattice.TwoForms

/-!
# The end of the proof of the proposition on the types `(1_{8q+7}, t)` to `(1_{8q+9}, t)`, part (c)

For `δ ∈ {1, 2}`: if `-δ` is a square modulo every odd prime that divides the positive integer
`t` to an odd power, then `t = x² + δ y²` with integers `x, y`. The steps: "good"
rational numbers (`GoodQ`), closure under products and inverses, every odd prime `p` with `-δ`
a square modulo `p` is good (induction), and the lemma of Davenport and Cassels.
-/

namespace OD3

/-- `r = x² + δ y²` with rational `x, y` -/
def GoodQ (δ : ℚ) (r : ℚ) : Prop := ∃ x y : ℚ, r = x ^ 2 + δ * y ^ 2

lemma GoodQ.mul {δ r r' : ℚ} (h : GoodQ δ r) (h' : GoodQ δ r') : GoodQ δ (r * r') := by
  obtain ⟨x, y, rfl⟩ := h
  obtain ⟨x', y', rfl⟩ := h'
  exact ⟨x * x' - δ * y * y', x * y' + x' * y, by ring⟩

lemma GoodQ.inv {δ r : ℚ} (h : GoodQ δ r) : GoodQ δ r⁻¹ := by
  obtain ⟨x, y, rfl⟩ := h
  by_cases h0 : x ^ 2 + δ * y ^ 2 = 0
  · rw [h0, inv_zero]; exact ⟨0, 0, by ring⟩
  · refine ⟨x / (x ^ 2 + δ * y ^ 2), y / (x ^ 2 + δ * y ^ 2), ?_⟩
    field_simp

lemma goodQ_sq_add (δ : ℚ) (a b : ℚ) : GoodQ δ (a ^ 2 + δ * b ^ 2) := ⟨a, b, rfl⟩

/-- Every positive integer whose odd prime factors `q` all have `-δ` a square modulo `q` is
good. -/
lemma goodQ_of_local (δ : ℕ) (hδ : δ = 1 ∨ δ = 2) :
    ∀ m : ℕ, 0 < m → (∀ q : ℕ, q.Prime → q ∣ m → q ≠ 2 → IsSquare ((-(δ : ℤ) : ℤ) : ZMod q)) →
      GoodQ δ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm hloc
  by_cases h1 : m = 1
  · subst h1; exact ⟨1, 0, by norm_num⟩
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd h1
  obtain ⟨m', rfl⟩ := hqm
  have hq1 := hq.one_lt
  have hm' : 0 < m' := Nat.pos_of_mul_pos_left hm
  have hgood' : GoodQ δ m' := ih m' (by nlinarith) hm'
    (fun q' hq' hd h2 => hloc q' hq' (dvd_mul_of_dvd_right hd q) h2)
  have hgoodq : GoodQ δ q := by
    by_cases hq2 : q = 2
    · subst hq2
      rcases hδ with rfl | rfl
      · exact ⟨1, 1, by norm_num⟩
      · exact ⟨0, 1, by norm_num⟩
    haveI := Fact.mk hq
    obtain ⟨r, hr⟩ := hloc q hq (dvd_mul_right q m') hq2
    -- an integer square root `r0` of `-δ` modulo `q` with `r0 ≤ q / 2`
    obtain ⟨r0, hr0le, hr0⟩ : ∃ r0 : ℕ, 2 * r0 ≤ q ∧ q ∣ r0 ^ 2 + δ := by
      have hrv : ((r.val : ℕ) : ZMod q) = r := ZMod.natCast_zmod_val r
      have hdvd1 : q ∣ r.val ^ 2 + δ := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        rw [hrv, sq, ← hr]
        push_cast; ring
      have hlt := ZMod.val_lt r
      by_cases hle : 2 * r.val ≤ q
      · exact ⟨r.val, hle, hdvd1⟩
      · refine ⟨q - r.val, by omega, ?_⟩
        have : ((q - r.val : ℕ) : ℤ) ^ 2 + δ = (r.val ^ 2 + δ : ℕ) + q * (q - 2 * r.val) := by
          push_cast [Nat.cast_sub hlt.le]; ring
        have h2 : (q : ℤ) ∣ ((q - r.val : ℕ) : ℤ) ^ 2 + δ := by
          rw [this]
          exact dvd_add (by exact_mod_cast hdvd1) (dvd_mul_right _ _)
        exact_mod_cast h2
    obtain ⟨h, hh⟩ := hr0
    have hδ2 : δ ≤ 2 := by rcases hδ with rfl | rfl <;> norm_num
    have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have hhpos : 0 < h := by
      rcases Nat.eq_zero_or_pos h with h0 | h0
      · rw [h0, mul_zero] at hh; have : 0 < r0 ^ 2 + δ := by rcases hδ with rfl | rfl <;> positivity
        omega
      · exact h0
    have hhlt : h < q := by
      by_contra hge
      push Not at hge
      have : q * q ≤ q * h := Nat.mul_le_mul_left q hge
      nlinarith
    have hgoodh : GoodQ δ h := ih h (by nlinarith) hhpos (fun q' hq' hd h2 => by
      haveI := Fact.mk hq'
      have hd' : q' ∣ r0 ^ 2 + δ := by rw [hh]; exact dvd_mul_of_dvd_right hd q
      have h0 : ((r0 ^ 2 + δ : ℕ) : ZMod q') = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd'
      refine ⟨(r0 : ZMod q'), ?_⟩
      push_cast at h0 ⊢
      linear_combination (-1 : ZMod q') * h0)
    have hqe : (q : ℚ) = ((r0 : ℚ) ^ 2 + δ * 1 ^ 2) * (h : ℚ)⁻¹ := by
      have hh' : ((r0 ^ 2 + δ : ℕ) : ℚ) = q * h := by exact_mod_cast hh
      have hh0 : (h : ℚ) ≠ 0 := by exact_mod_cast hhpos.ne'
      push_cast at hh'
      field_simp
      linarith
    rw [hqe]
    exact (goodQ_sq_add δ r0 1).mul hgoodh.inv
  push_cast
  exact hgoodq.mul hgood'

/-- If `-δ` is a square modulo every odd prime that divides `t` to an odd power, then
`t = x² + δ y²` with integers `x, y`. -/
theorem rep_of_local (δ : ℕ) (hδ : δ = 1 ∨ δ = 2) (t : ℕ) (ht : 0 < t)
    (hloc : ∀ p : ℕ, p.Prime → p ≠ 2 → Odd (padicValNat p t) →
      IsSquare ((-(δ : ℤ) : ℤ) : ZMod p)) :
    ∃ x y : ℤ, (t : ℤ) = x ^ 2 + δ * y ^ 2 := by
  obtain ⟨a, b, ha, hb, hab, hsf⟩ := Nat.sq_mul_squarefree_of_pos ht
  have hgoodA : GoodQ δ a := goodQ_of_local δ hδ a ha (fun q hq hd h2 => by
    apply hloc q hq h2
    haveI := Fact.mk hq
    rw [← hab, padicValNat.mul (by positivity) ha.ne', padicValNat.pow b 2]
    have h1 : padicValNat q a = 1 := by
      have hge : 1 ≤ padicValNat q a := one_le_padicValNat_of_dvd ha.ne' hd
      have hle : padicValNat q a < 2 := by
        by_contra hc
        push Not at hc
        have : q ^ 2 ∣ a := (padicValNat_dvd_iff_le ha.ne').2 hc
        have := hsf q (by rw [← sq]; exact this)
        exact hq.not_isUnit this
      omega
    rw [h1]
    exact ⟨padicValNat q b, by ring⟩)
  have hgoodT : GoodQ δ t := by
    rw [← hab]; push_cast
    exact (goodQ_sq_add δ b 0).mul hgoodA |>.elim fun x hx => by
      obtain ⟨y, hy⟩ := hx
      exact ⟨x, y, by rw [← hy]; ring⟩
  obtain ⟨x, y, hxy⟩ := hgoodT
  have hδ' : (δ : ℤ) = 1 ∨ (δ : ℤ) = 2 := by rcases hδ with rfl | rfl <;> norm_num
  exact davenport_cassels δ hδ' t x y (by push_cast; exact hxy)

end OD3
