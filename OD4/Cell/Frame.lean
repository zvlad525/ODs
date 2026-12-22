import OD4.Cell.Defs

/-!
# The matrix `fr S R`

For sets `S`, `R` of coordinates, `fr S R` is the matrix `- P_S B P_R B P_S`, where `P_S` is the
projection onto the coordinates of `S`. If `S` and `R` are closed, it commutes with all `A i` and
with `C`. Its row `j` (`j ∈ S`) has the entry `cnt j R` (the number of neighbours of `j` in `R`) in
the column `j`, an entry in the column `star j`, and zeros.
-/

open Matrix Finset ODs

set_option linter.unusedSectionVars false

namespace OD4.Cell

/-- the projection onto the coordinates of `S` -/
def prj {ι : Type*} [DecidableEq ι] (S : Finset ι) : Matrix ι ι ℤ :=
  diagonal fun j => if j ∈ S then 1 else 0

lemma comm5 {R : Type*} [Ring R] {X P Q B : R} (h1 : X * P = P * X) (h2 : X * Q = Q * X)
    (h3 : X * B = -(B * X)) : X * (P * B * Q * B * P) = P * B * Q * B * P * X := by
  calc X * (P * B * Q * B * P) = X * P * B * Q * B * P := by noncomm_ring
    _ = P * (X * B) * Q * B * P := by rw [h1]; noncomm_ring
    _ = -(P * B * (X * Q) * B * P) := by rw [h3]; noncomm_ring
    _ = -(P * B * Q * (X * B) * P) := by rw [h2]; noncomm_ring
    _ = P * B * Q * B * (X * P) := by rw [h3]; noncomm_ring
    _ = P * B * Q * B * P * X := by rw [h1]; noncomm_ring

namespace MList

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (F : MList ι r)

/-! ### Neighbours in a set -/

/-- the number of neighbours of `j` in `R` -/
def cnt (j : ι) (R : Finset ι) : ℕ := (F.N j ∩ R).card

lemma cnt_eq {j a : ι} (ha : a ∈ F.N j) (R : Finset ι) :
    F.cnt j R = (if a ∈ R then 1 else 0) + (if F.star a ∈ R then 1 else 0) := by
  unfold cnt
  rw [← Finset.filter_mem_eq_inter, Finset.card_filter, F.N_eq_pair ha,
    Finset.sum_pair (F.star_ne a).symm]

lemma cnt_le (j : ι) (R : Finset ι) : F.cnt j R ≤ 2 := by
  unfold cnt
  rw [← F.card_N j]; exact Finset.card_le_card Finset.inter_subset_left

lemma cnt_star (j : ι) (R : Finset ι) : F.cnt (F.star j) R = F.cnt j R := by
  unfold cnt; rw [F.N_star]

/-- a sum with the entries of a row of `B` -/
lemma sum_B {j a : ι} (ha : a ∈ F.N j) (R : Finset ι) (y : ι → ℤ) :
    ∑ l ∈ R, F.B j l * y l = (if a ∈ R then F.B j a * y a else 0) +
      (if F.star a ∈ R then F.B j (F.star a) * y (F.star a) else 0) := by
  rw [← Finset.sum_pair (f := fun l => if l ∈ R then F.B j l * y l else 0) (F.star_ne a).symm,
    ← F.N_eq_pair ha, ← Finset.sum_filter]
  symm
  refine Finset.sum_subset (fun l hl => (Finset.mem_filter.mp hl).2) fun l hl hl' => ?_
  have : F.B j l = 0 := by
    by_contra h
    exact hl' (Finset.mem_filter.mpr ⟨F.mem_N.mpr h, hl⟩)
  rw [this, zero_mul]

/-! ### The matrix `fr S R` -/

/-- the matrix `- P_S B P_R B P_S` -/
def fr (S R : Finset ι) : Matrix ι ι ℤ :=
  fun j k => if j ∈ S ∧ k ∈ S then ∑ l ∈ R, F.B j l * F.B k l else 0

lemma fr_eq (S R : Finset ι) : F.fr S R = -(prj S * F.B * prj R * F.B * prj S) := by
  ext j k
  rw [neg_apply]
  unfold prj
  rw [mul_diagonal, mul_apply]
  simp only [mul_diagonal, diagonal_mul]
  unfold fr
  by_cases hj : j ∈ S
  · by_cases hk : k ∈ S
    · rw [if_pos ⟨hj, hk⟩, if_pos hk, if_pos hj, mul_one, ← Finset.sum_neg_distrib]
      have h : ∀ l, -(1 * F.B j l * (if l ∈ R then 1 else 0) * F.B l k) =
          if l ∈ R then F.B j l * F.B k l else 0 := by
        intro l
        rw [skew_apply F.skB k l]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun l _ => h l, Finset.sum_ite_mem, Finset.univ_inter]
    · rw [if_neg fun h => hk h.2, if_neg hk, mul_zero, neg_zero]
  · rw [if_neg fun h => hj h.1, if_neg hj]
    simp

variable {F} in
lemma Closed.prj_comm {S : Finset ι} (hS : F.Closed S) {X : Matrix ι ι ℤ}
    (hX : ∀ j k, X j k ≠ 0 → F.Adj j k) : X * prj S = prj S * X := by
  ext j k
  unfold prj
  rw [mul_diagonal, diagonal_mul]
  by_cases h : X j k = 0
  · rw [h, zero_mul, mul_zero]
  · have := hS.mem_iff (hX j k h)
    by_cases hj : j ∈ S
    · rw [if_pos hj, if_pos (this.mp hj), mul_one, one_mul]
    · rw [if_neg hj, if_neg fun hk => hj (this.mpr hk), mul_zero, zero_mul]

lemma fr_comm {S R : Finset ι} (hS : F.Closed S) (hR : F.Closed R) {X : Matrix ι ι ℤ}
    (hX : ∀ j k, X j k ≠ 0 → F.Adj j k) (hXB : X * F.B = -(F.B * X)) :
    X * F.fr S R = F.fr S R * X := by
  rw [fr_eq, Matrix.mul_neg, Matrix.neg_mul, comm5 (hS.prj_comm hX) (hR.prj_comm hX) hXB]

lemma fr_comm_A {S R : Finset ι} (hS : F.Closed S) (hR : F.Closed R) (i : Fin r) :
    F.A i * F.fr S R = F.fr S R * F.A i :=
  F.fr_comm hS hR (fun _ _ h => Or.inl ⟨i, h⟩) (F.acAB i)

lemma CB : F.C * F.B = -(F.B * F.C) := by rw [F.acBC, neg_neg]

lemma fr_comm_C {S R : Finset ι} (hS : F.Closed S) (hR : F.Closed R) :
    F.C * F.fr S R = F.fr S R * F.C :=
  F.fr_comm hS hR (fun _ _ h => Or.inr h) F.CB

lemma fr_symm (S R : Finset ι) (j k : ι) : F.fr S R j k = F.fr S R k j := by
  unfold fr
  simp only [and_comm (a := j ∈ S), mul_comm (F.B j _)]

lemma fr_transpose (S R : Finset ι) : (F.fr S R)ᵀ = F.fr S R := by
  ext j k; exact F.fr_symm S R k j

lemma fr_left {S : Finset ι} (R : Finset ι) {j : ι} (hj : j ∉ S) (k : ι) : F.fr S R j k = 0 :=
  if_neg fun h => hj h.1

lemma fr_right {S : Finset ι} (R : Finset ι) (j : ι) {k : ι} (hk : k ∉ S) : F.fr S R j k = 0 :=
  if_neg fun h => hk h.2

lemma fr_zero (S R : Finset ι) {j k : ι} (h : k ≠ j) (h' : k ≠ F.star j) : F.fr S R j k = 0 := by
  unfold fr
  split_ifs
  · refine Finset.sum_eq_zero fun l _ => ?_
    by_contra hne
    have h1 : l ∈ F.N j := F.mem_N.mpr (left_ne_zero_of_mul hne)
    have h2 : k ∈ F.N l := F.mem_N_comm.mp (F.mem_N.mpr (right_ne_zero_of_mul hne))
    rw [F.N_of_mem_N h1, Finset.mem_insert, Finset.mem_singleton] at h2
    exact h2.elim h h'
  · rfl

lemma fr_self {S : Finset ι} (R : Finset ι) {j : ι} (hj : j ∈ S) :
    F.fr S R j j = (F.cnt j R : ℤ) := by
  obtain ⟨a, ha⟩ := F.N_nonempty j
  unfold fr
  rw [if_pos ⟨hj, hj⟩, F.sum_B ha R, F.cnt_eq ha R, ent_sq_of_ne F.entB (F.mem_N.mp ha),
    ent_sq_of_ne F.entB (F.mem_N.mp (F.star_mem_N ha))]
  push_cast
  rfl

/-- the entry of `fr S R` in the position `(j, star j)` is `1` or `-1` if `j` has exactly one
neighbour in `R`, and `0` otherwise -/
lemma fr_star_sq {S : Finset ι} (R : Finset ι) {j : ι} (hj : j ∈ S) (hs : F.star j ∈ S) :
    F.fr S R j (F.star j) * F.fr S R j (F.star j) = if F.cnt j R = 1 then 1 else 0 := by
  obtain ⟨a, ha⟩ := F.N_nonempty j
  have ha' : a ∈ F.N (F.star j) := by rw [F.N_star]; exact ha
  have h1 := ent_sq_of_ne F.entB (F.mem_N.mp ha)
  have h2 := ent_sq_of_ne F.entB (F.mem_N.mp ha')
  have h0 := F.B_star_orth ha
  unfold fr
  rw [if_pos ⟨hj, hs⟩, F.sum_B ha R, F.cnt_eq ha R]
  have h3 : F.B j a * F.B (F.star j) a * (F.B j a * F.B (F.star j) a) = 1 := by
    linear_combination (F.B (F.star j) a * F.B (F.star j) a) * h1 + h2
  have h4 : F.B j (F.star a) * F.B (F.star j) (F.star a) = -(F.B j a * F.B (F.star j) a) := by
    linear_combination h0
  rw [h4]
  by_cases c1 : a ∈ R <;> by_cases c2 : F.star a ∈ R <;> simp [c1, c2, h3]

lemma fr_mul_apply (S R : Finset ι) (X : Matrix ι ι ℤ) (j k : ι) :
    (F.fr S R * X) j k = F.fr S R j j * X j k + F.fr S R j (F.star j) * X (F.star j) k := by
  rw [mul_apply, ← Finset.sum_pair (f := fun l => F.fr S R j l * X l k) (F.star_ne j).symm]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  rw [F.fr_zero S R hl.1 hl.2, zero_mul]

lemma mul_fr_apply (S R : Finset ι) (X : Matrix ι ι ℤ) (j k : ι) :
    (X * F.fr S R) j k = X j k * F.fr S R k k + X j (F.star k) * F.fr S R k (F.star k) := by
  rw [F.fr_symm S R k (F.star k), mul_apply,
    ← Finset.sum_pair (f := fun l => X j l * F.fr S R l k) (F.star_ne k).symm]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  have h : F.fr S R l k = 0 := by rw [F.fr_symm]; exact F.fr_zero S R hl.1 hl.2
  rw [h, mul_zero]

/-- the entries of a matrix that commutes with `fr S R` -/
lemma fr_key {S R : Finset ι} {X : Matrix ι ι ℤ} (h : X * F.fr S R = F.fr S R * X) (j k : ι) :
    F.fr S R j j * X j k + F.fr S R j (F.star j) * X (F.star j) k =
      X j k * F.fr S R k k + X j (F.star k) * F.fr S R k (F.star k) := by
  rw [← F.fr_mul_apply, ← F.mul_fr_apply, h]

end

end MList

end OD4.Cell
