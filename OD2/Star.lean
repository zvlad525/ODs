import OD2.Orbits

/-!
# The star lemma

For coordinates `j, l` of one orbit, `C (star j) (star l) ≠ 0` exactly when `C j l ≠ 0`.
The proof: write `l = δ j`, `N(j) = {k1,k2}`, `N(l) = {δ k1, δ k2}`, and use
the identity `B C Bᵀ = -2 C` at `(j,l)` and at `(star j, star l)`, the orthogonality of the rows `j`
and `star j` (and `l`, `star l`) of `B`, and the fact that `C k1 (δ k2)` and `C k2 (δ k1)` are both
zero or both nonzero. The final arithmetic is `star_arith`, proved by a case analysis on the eight
signs; it needs no bounds on the entries `C k1 (δ k1)` and `C k2 (δ k2)`.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace OD2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The arithmetic core of the star lemma. -/
lemma star_arith (p1 p2 p1' p2' q1 q2 q1' q2' x11 x12 x21 x22 c c' : ℤ)
    (hp1 : p1 = 1 ∨ p1 = -1) (hp2 : p2 = 1 ∨ p2 = -1)
    (hp1' : p1' = 1 ∨ p1' = -1) (hp2' : p2' = 1 ∨ p2' = -1)
    (hq1 : q1 = 1 ∨ q1 = -1) (hq2 : q2 = 1 ∨ q2 = -1)
    (hq1' : q1' = 1 ∨ q1' = -1) (hq2' : q2' = 1 ∨ q2' = -1)
    (hx12 : -1 ≤ x12 ∧ x12 ≤ 1) (hx21 : -1 ≤ x21 ∧ x21 ≤ 1)
    (hc : -1 ≤ c ∧ c ≤ 1) (hc' : -1 ≤ c' ∧ c' ≤ 1)
    (ho1 : p1 * p1' + p2 * p2' = 0) (ho2 : q1 * q1' + q2 * q2' = 0)
    (hx : x12 = 0 ↔ x21 = 0)
    (h1 : -2 * c = p1 * x11 * q1 + p1 * x12 * q2 + (p2 * x21 * q1 + p2 * x22 * q2))
    (h2 : -2 * c' = p1' * x11 * q1' + p1' * x12 * q2' + (p2' * x21 * q1' + p2' * x22 * q2')) :
    c' ≠ 0 ↔ c ≠ 0 := by
  rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl <;> rcases hp1' with rfl | rfl <;>
    rcases hp2' with rfl | rfl <;> rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl <;>
    rcases hq1' with rfl | rfl <;> rcases hq2' with rfl | rfl <;>
    simp only [one_mul, mul_one, neg_mul, mul_neg, neg_neg] at ho1 ho2 h1 h2 <;>
    omega

namespace Fam

variable {t : ℕ} (F : Fam ι t)

lemma C_bound (x y : ι) : -1 ≤ F.C x y ∧ F.C x y ≤ 1 := by
  rcases F.entC x y with h | h | h <;> omega

/-- The star lemma. -/
theorem C_star_iff {j l : ι} (hl : l ∈ F.orb j) :
    F.C (F.star j) (F.star l) ≠ 0 ↔ F.C j l ≠ 0 := by
  obtain ⟨g, rfl⟩ := F.mem_orb.1 hl
  obtain ⟨k1, k2, hk12, hN⟩ := card_eq_two.1 (F.card_Nb j)
  have hd12 : F.act g k1 ≠ F.act g k2 := fun h => hk12 ((F.act g).injective h)
  have hNl : F.Nb (F.act g j) = {F.act g k1, F.act g k2} := by
    rw [F.Nb_act, hN, image_insert, image_singleton]
  have hNj' : F.Nb (F.star j) = {k1, k2} := by rw [F.Nb_star, hN]
  have hNl' : F.Nb (F.star (F.act g j)) = {F.act g k1, F.act g k2} := by
    rw [F.Nb_star, hNl]
  have e1 := F.bcb j (F.act g j)
  rw [hN, hNl, sum_pair hk12, sum_pair hd12, sum_pair hd12] at e1
  have e2 := F.bcb (F.star j) (F.star (F.act g j))
  rw [hNj', hNl', sum_pair hk12, sum_pair hd12, sum_pair hd12] at e2
  have o1 := F.B_orth_pair hk12 hN
  have o2 := F.B_orth_pair hd12 hNl
  have hx : F.C k1 (F.act g k2) = 0 ↔ F.C k2 (F.act g k1) = 0 := by
    have h1 : F.C k2 (F.act g k1) ≠ 0 ↔ F.C (F.act g k1) k2 ≠ 0 := skew_ne_zero F.skewC
    have h2 := F.supp_act F.antiAC g (F.act g k1) k2
    rw [F.act_act_self] at h2
    rw [← not_iff_not]
    exact h2.trans h1.symm
  have s1 : F.B j k1 = 1 ∨ F.B j k1 = -1 := F.B_pm (by rw [hN]; simp)
  have s2 : F.B j k2 = 1 ∨ F.B j k2 = -1 := F.B_pm (by rw [hN]; simp)
  have s3 : F.B (F.star j) k1 = 1 ∨ F.B (F.star j) k1 = -1 := F.B_pm (by rw [hNj']; simp)
  have s4 : F.B (F.star j) k2 = 1 ∨ F.B (F.star j) k2 = -1 := F.B_pm (by rw [hNj']; simp)
  have s5 : F.B (F.act g j) (F.act g k1) = 1 ∨ F.B (F.act g j) (F.act g k1) = -1 :=
    F.B_pm (by rw [hNl]; simp)
  have s6 : F.B (F.act g j) (F.act g k2) = 1 ∨ F.B (F.act g j) (F.act g k2) = -1 :=
    F.B_pm (by rw [hNl]; simp)
  have s7 : F.B (F.star (F.act g j)) (F.act g k1) = 1 ∨
      F.B (F.star (F.act g j)) (F.act g k1) = -1 := F.B_pm (by rw [hNl']; simp)
  have s8 : F.B (F.star (F.act g j)) (F.act g k2) = 1 ∨
      F.B (F.star (F.act g j)) (F.act g k2) = -1 := F.B_pm (by rw [hNl']; simp)
  exact star_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ s1 s2 s3 s4 s5 s6 s7 s8
    (F.C_bound _ _) (F.C_bound _ _) (F.C_bound _ _) (F.C_bound _ _) o1 o2 hx e1 e2

end Fam

end OD2
