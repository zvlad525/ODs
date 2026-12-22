import OD4.Cell.LemmaC

/-!
# The rows of `C` in a cell without twisted coordinates

Let `S` be a cell without twisted coordinates, and suppose that some coordinate of `S` has exactly one
neighbour in `S`. The number `cnt j S` of the neighbours of `j` in `S` is called the class of `j`.
We show (`rows_one`, `rows_two`): if `j` has the class 1, the row `j` of `C` has one nonzero entry in a
column of each of the classes 0, 1, 2; if `x` has the class 2, the row `x` of `C` has its nonzero
entries in two columns `j`, `star j` of the class 1 and in one column of the class 2.
-/

open Matrix Finset ODs

set_option linter.unusedSectionVars false

namespace OD4.Cell
namespace MList

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (F : MList ι r)

/-- the properties of a cell without twisted coordinates that are used -/
structure NT (S : Finset ι) : Prop where
  closed : F.Closed S
  min : ∀ U ⊆ S, F.Closed U → U.Nonempty → U = S
  st : ∀ j ∈ S, F.cnt j S = 1 → F.star j ∈ S

lemma nt_cell {j : ι} (h : ¬F.Tw j) : F.NT (F.cell j) where
  closed := F.cell_closed j
  min _ hsub hU hne := F.eq_cell_of_closed hU hsub hne
  st _ hi hc := F.star_mem_cell_of_not_tw h (F.cell_closed j) hi hc

namespace NT

variable {F} {S : Finset ι} (P : F.NT S)
include P

lemma sq_one {j : ι} (hj : j ∈ S) (hc : F.cnt j S = 1) :
    F.fr S S j (F.star j) * F.fr S S j (F.star j) = 1 := by
  rw [F.fr_star_sq S hj (P.st j hj hc), if_pos hc]

lemma key (j k : ι) (hj : j ∈ S) (hk : k ∈ S) :
    (F.cnt j S : ℤ) * F.C j k + F.fr S S j (F.star j) * F.C (F.star j) k =
      F.C j k * (F.cnt k S : ℤ) + F.C j (F.star k) * F.fr S S k (F.star k) := by
  have := F.fr_key (F.fr_comm_C P.closed P.closed) j k
  rwa [F.fr_self S hj, F.fr_self S hk] at this

/-- no entry of `C` between the classes 0 and 2 -/
lemma zero_of_ne {x y : ι} (hx : x ∈ S) (hy : y ∈ S) (h1 : F.cnt x S ≠ 1) (h2 : F.cnt y S ≠ 1)
    (h : F.cnt x S ≠ F.cnt y S) : F.C x y = 0 := by
  have := P.key x y hx hy
  rw [F.fr_star_zero S hx h1, F.fr_star_zero S hy h2, zero_mul, mul_zero, add_zero, add_zero] at this
  have h3 : ((F.cnt x S : ℤ) - F.cnt y S) * F.C x y = 0 := by linear_combination this
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact absurd (by exact_mod_cast sub_eq_zero.mp h4) h
  · exact h4

/-- the rules (ii) and (iii) -/
lemma star_right {x j : ι} (hx : x ∈ S) (hj : j ∈ S) (h1 : F.cnt x S ≠ 1) (h2 : F.cnt j S = 1) :
    F.C x (F.star j) * F.fr S S j (F.star j) = ((F.cnt x S : ℤ) - 1) * F.C x j := by
  have := P.key x j hx hj
  rw [F.fr_star_zero S hx h1, h2, zero_mul, add_zero] at this
  push_cast at this
  linear_combination -this

lemma star_right_ne {x j : ι} (hx : x ∈ S) (hj : j ∈ S) (h1 : F.cnt x S ≠ 1)
    (h2 : F.cnt j S = 1) (h : F.C x j ≠ 0) : F.C x (F.star j) ≠ 0 := by
  intro h0
  have := P.star_right hx hj h1 h2
  rw [h0, zero_mul] at this
  rcases mul_eq_zero.mp this.symm with h3 | h3
  · apply h1
    have : (F.cnt x S : ℤ) = 1 := by linear_combination h3
    exact_mod_cast this
  · exact h h3

/-- the rule (iv) -/
lemma star_left_ne {j l : ι} (hj : j ∈ S) (hl : l ∈ S) (h1 : F.cnt j S = 1) (h2 : F.cnt l S = 1)
    (h : F.C (F.star j) l ≠ 0) : F.C j (F.star l) ≠ 0 := by
  intro h0
  have h3 := P.key j l hj hl
  rw [h0, h1, h2, zero_mul, add_zero] at h3
  push_cast at h3
  have h4 : F.fr S S j (F.star j) * F.C (F.star j) l = 0 := by linear_combination h3
  rcases mul_eq_zero.mp h4 with h5 | h5
  · have := P.sq_one hj h1
    rw [h5] at this
    simp at this
  · exact h h5


/-- the row of `C` with the number `x` of the class 0 or 2, if it has a nonzero entry in a column of
the class 1 -/
lemma row_x {x j : ι} (hx : x ∈ S) (hj : j ∈ S) (h1 : F.cnt x S ≠ 1) (h2 : F.cnt j S = 1)
    (h : F.C x j ≠ 0) :
    ∃ x' ∈ S, F.cnt x' S = F.cnt x S ∧ rowS F.C x = {j, F.star j, x'} := by
  have h' := P.star_right_ne hx hj h1 h2 h
  have hsub : ({j, F.star j} : Finset ι) ⊆ rowS F.C x := by
    intro a ha
    rw [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact mem_rowS.mpr h
    · exact mem_rowS.mpr h'
  have hc : (rowS F.C x \ {j, F.star j}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, F.card_rowC, Finset.card_pair (F.star_ne j).symm]
  obtain ⟨x', hx'⟩ := Finset.card_eq_one.mp hc
  have hm : x' ∈ rowS F.C x \ {j, F.star j} := by rw [hx']; exact Finset.mem_singleton_self x'
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  obtain ⟨hm1, hm2, hm3⟩ := hm
  have hrow : rowS F.C x = {j, F.star j, x'} := by
    rw [← Finset.sdiff_union_of_subset hsub, hx']
    ext a
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hCx' : F.C x x' ≠ 0 := mem_rowS.mp hm1
  have hx'S : x' ∈ S := P.closed x hx x' (Or.inr hCx')
  refine ⟨x', hx'S, ?_, hrow⟩
  by_contra hne
  by_cases h3 : F.cnt x' S = 1
  · have h4 : F.star x' ∈ rowS F.C x := mem_rowS.mpr (P.star_right_ne hx hx'S h1 h3 hCx')
    rw [hrow, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h4
    rcases h4 with h4 | h4 | h4
    · exact hm3 (by rw [← h4, F.star_star])
    · exact hm2 (F.star_injective h4)
    · exact F.star_ne x' h4
  · exact hCx' (P.zero_of_ne hx hx'S h1 h3 (Ne.symm hne))

/-- the products of the entries of the rows `j` and `star j` of `C`, `j` of the class 1 -/
lemma prod_two {j k : ι} (hj : j ∈ S) (hk : k ∈ S) (h1 : F.cnt j S = 1) (h2 : F.cnt k S ≠ 1)
    (h : F.C j k ≠ 0) :
    F.C j k * F.C (F.star j) k = ((F.cnt k S : ℤ) - 1) * F.fr S S j (F.star j) := by
  have h3 := P.key j k hj hk
  rw [F.fr_star_zero S hk h2, h1, mul_zero, add_zero] at h3
  push_cast at h3
  have h4 := P.sq_one hj h1
  have h5 := ent_sq_of_ne F.entC h
  generalize F.fr S S j (F.star j) = s at *
  linear_combination (s * F.C j k) * h3 - (F.C j k * F.C (F.star j) k) * h4 +
    (((F.cnt k S : ℤ) - 1) * s) * h5

lemma prod_one {j k : ι} (hj : j ∈ S) (hk : k ∈ S) (h1 : F.cnt j S = 1) (h2 : F.cnt k S = 1) :
    F.C j k * F.C (F.star j) k =
      F.fr S S j (F.star j) * F.fr S S k (F.star k) * (F.C j k * F.C j (F.star k)) := by
  have h3 := P.key j k hj hk
  rw [h1, h2] at h3
  push_cast at h3
  have h4 := P.sq_one hj h1
  generalize F.fr S S j (F.star j) = s at *
  linear_combination (s * F.C j k) * h3 - (F.C j k * F.C (F.star j) k) * h4

omit P in
/-- the rows `j` and `star j` of `C` are orthogonal -/
lemma orth_row {j a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hrow : rowS F.C j = {a, b, c}) :
    F.C j a * F.C (F.star j) a + F.C j b * F.C (F.star j) b + F.C j c * F.C (F.star j) c = 0 := by
  have h0 : (F.C * F.Cᵀ) j (F.star j) = 0 := by
    rw [F.skC, Matrix.mul_neg, F.sqC, neg_apply, Matrix.smul_apply,
      one_apply_ne (F.star_ne j).symm, smul_zero, neg_zero]
  rw [mul_apply] at h0
  simp only [transpose_apply] at h0
  rw [← Finset.sum_subset (Finset.subset_univ (rowS F.C j)) fun k _ hk => by
    have : F.C j k = 0 := by
      by_contra h; exact hk (mem_rowS.mpr h)
    rw [this, zero_mul], hrow, Finset.sum_insert (by simp [hab, hac]),
    Finset.sum_insert (by simp [hbc]), Finset.sum_singleton] at h0
  linear_combination h0

/-- the row of `C` with the number `j` of the class 1, if it has a nonzero entry in a column `x` of the
class 2 -/
lemma row_j {j x : ι} (hj : j ∈ S) (hx : x ∈ S) (h1 : F.cnt j S = 1) (h2 : F.cnt x S = 2)
    (h : F.C j x ≠ 0) :
    ∃ l ∈ S, ∃ y ∈ S, F.cnt l S = 1 ∧ F.cnt y S = 0 ∧ rowS F.C j = {x, l, y} := by
  have hxr : x ∈ rowS F.C j := mem_rowS.mpr h
  have hc : ((rowS F.C j).erase x).card = 2 := by
    rw [Finset.card_erase_of_mem hxr, F.card_rowC]
  obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.mp hc
  have hrow : rowS F.C j = {x, p, q} := by rw [← Finset.insert_erase hxr, he]
  have hp : p ∈ (rowS F.C j).erase x := by rw [he]; simp
  have hq : q ∈ (rowS F.C j).erase x := by rw [he]; simp
  obtain ⟨hpx, hp'⟩ := Finset.mem_erase.mp hp
  obtain ⟨hqx, hq'⟩ := Finset.mem_erase.mp hq
  have hCp := mem_rowS.mp hp'
  have hCq := mem_rowS.mp hq'
  have hpS : p ∈ S := P.closed j hj p (Or.inr hCp)
  have hqS : q ∈ S := P.closed j hj q (Or.inr hCq)
  have h0 := orth_row (F := F) hpx.symm hqx.symm hpq hrow
  have hsx := P.prod_two hj hx h1 (by omega) h
  rw [h2] at hsx
  have hs := P.sq_one hj h1
  have hs' : F.fr S S j (F.star j) = 1 ∨ F.fr S S j (F.star j) = -1 := mul_self_eq_one_iff.mp hs
  have hlp := F.cnt_le p S
  have hlq := F.cnt_le q S
  -- `star p` can only be `q`
  have hstar : ∀ a, a ∈ S → F.cnt a S = 1 → F.star a ∉ rowS F.C j →
      F.C j a * F.C (F.star j) a = 0 := by
    intro a ha hca hna
    have h3 : F.C j (F.star a) = 0 := by
      by_contra h3; exact hna (mem_rowS.mpr h3)
    rw [P.prod_one hj ha h1 hca, h3, mul_zero, mul_zero]
  have hstarx : ∀ a, F.cnt a S = 1 → F.star a ≠ x := by
    intro a hca e
    have := F.cnt_star a S
    rw [e, h2, hca] at this
    omega
  by_cases cp : F.cnt p S = 1
  · by_cases cq : F.cnt q S = 1
    · exfalso
      by_cases hsp : F.star p = q
      · have hsq : F.star q = p := by rw [← hsp, F.star_star]
        have e1 := P.prod_one hj hpS h1 cp
        have e2 := P.prod_one hj hqS h1 cq
        have e3 : F.fr S S q (F.star q) = F.fr S S p (F.star p) := by
          rw [hsq, hsp, F.fr_symm S S q p]
        rw [hsp] at e1
        rw [e3, hsq, hsp] at e2
        have e4 : F.C j p * F.C (F.star j) p = F.C j q * F.C (F.star j) q := by
          rw [e1, e2]; ring
        rw [hsx, e4] at h0
        push_cast at h0
        rcases hs' with s | s <;> rw [s] at h0 <;> omega
      · have hsq : F.star q ≠ p := fun e => hsp (by rw [← e, F.star_star])
        have e1 := hstar p hpS cp (by
          rw [hrow, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or]
          exact ⟨hstarx p cp, F.star_ne p, hsp⟩)
        have e2 := hstar q hqS cq (by
          rw [hrow, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or]
          exact ⟨hstarx q cq, hsq, F.star_ne q⟩)
        rw [hsx, e1, e2] at h0
        push_cast at h0
        rcases hs' with s | s <;> rw [s] at h0 <;> omega
    · have e1 := hstar p hpS cp (by
        rw [hrow, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or]
        refine ⟨hstarx p cp, F.star_ne p, fun e => cq ?_⟩
        rw [← e, F.cnt_star, cp])
      have e2 := P.prod_two hj hqS h1 cq hCq
      rw [hsx, e1, e2] at h0
      have cq0 : F.cnt q S = 0 := by
        have h3 : F.cnt q S = 0 ∨ F.cnt q S = 2 := by omega
        rcases h3 with h3 | h3
        · exact h3
        · exfalso
          rw [h3] at h0
          push_cast at h0
          rcases hs' with s | s <;> rw [s] at h0 <;> omega
      exact ⟨p, hpS, q, hqS, cp, cq0, hrow⟩
  · have e1 := P.prod_two hj hpS h1 cp hCp
    by_cases cq : F.cnt q S = 1
    · have e2 := hstar q hqS cq (by
        rw [hrow, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or]
        refine ⟨hstarx q cq, fun e => cp ?_, F.star_ne q⟩
        rw [← e, F.cnt_star, cq])
      rw [hsx, e1, e2] at h0
      have cp0 : F.cnt p S = 0 := by
        have h3 : F.cnt p S = 0 ∨ F.cnt p S = 2 := by omega
        rcases h3 with h3 | h3
        · exact h3
        · exfalso
          rw [h3] at h0
          push_cast at h0
          rcases hs' with s | s <;> rw [s] at h0 <;> omega
      refine ⟨q, hqS, p, hpS, cq, cp0, ?_⟩
      rw [hrow]
      ext a
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · exfalso
      have e2 := P.prod_two hj hqS h1 cq hCq
      rw [hsx, e1, e2] at h0
      have h3 : F.cnt p S = 0 ∨ F.cnt p S = 2 := by omega
      have h4 : F.cnt q S = 0 ∨ F.cnt q S = 2 := by omega
      rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> rw [h3, h4] at h0 <;>
        push_cast at h0 <;> rcases hs' with s | s <;> rw [s] at h0 <;> omega

end NT

end

end MList
end OD4.Cell
