import OD2.Perm

/-!
# The four-cycles of `B` (the four-cycle lemma)

`Nb j` is the set of the two neighbours of `j` in the support graph of `B`, and `star j` is the
vertex opposite to `j` in its four-cycle: the unique vertex other than `j` with the same
neighbours. We prove (a) `Nb (star j) = Nb j`, (b) the equivariance of `Nb` and `star` under
the group, and (c) the identity `B C Bᵀ = -2 C`.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace OD2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Fam

variable {t : ℕ} (F : Fam ι t)

/-- the two neighbours of `j` in the support graph of `B` -/
def Nb (j : ι) : Finset ι := univ.filter fun k => F.B j k ≠ 0

lemma mem_Nb {j k : ι} : k ∈ F.Nb j ↔ F.B j k ≠ 0 := by simp [Nb]

lemma card_Nb (j : ι) : (F.Nb j).card = 2 := F.card_row_B j

lemma mem_Nb_comm {j k : ι} : k ∈ F.Nb j ↔ j ∈ F.Nb k := by
  rw [F.mem_Nb, F.mem_Nb, skew_ne_zero F.skewB]

lemma not_mem_Nb_self (j : ι) : j ∉ F.Nb j := by
  rw [F.mem_Nb, diag_zero_of_skew F.skewB]; simp

lemma B_pm {j k : ι} (h : k ∈ F.Nb j) : F.B j k = 1 ∨ F.B j k = -1 :=
  ent_pm (F.entB j k) (F.mem_Nb.1 h)

lemma B_eq_zero_of_not_mem {j k : ι} (h : k ∉ F.Nb j) : F.B j k = 0 := by
  by_contra h'; exact h (F.mem_Nb.2 h')

/-- Two different vertices have an even number of common neighbours. -/
lemma inter_even {j j' : ι} (h : j ≠ j') : Even (F.Nb j ∩ F.Nb j').card := by
  have h0 : (F.B * F.Bᵀ) j j' = 0 := by
    rw [F.B_mul_transpose, Matrix.smul_apply, one_apply_ne h]; simp
  rw [mul_apply] at h0
  have h1 : ((∑ k, F.B j k * F.Bᵀ k j' : ℤ) : ZMod 2) = 0 := by rw [h0]; simp
  push_cast at h1
  have hm1 : (-1 : ZMod 2) = 1 := by decide
  have h2 : ∀ k, ((F.B j k : ℤ) : ZMod 2) * ((F.Bᵀ k j' : ℤ) : ZMod 2) =
      if k ∈ F.Nb j ∩ F.Nb j' then 1 else 0 := by
    intro k
    simp only [transpose_apply, mem_inter, F.mem_Nb]
    rcases F.entB j k with h | h | h <;> rcases F.entB j' k with h' | h' | h' <;> simp [h, h', hm1]
  rw [sum_congr rfl (fun k _ => h2 k), sum_boole] at h1
  have h3 : (univ.filter fun k => k ∈ F.Nb j ∩ F.Nb j') = F.Nb j ∩ F.Nb j' := by
    ext k; simp
  rw [h3] at h1
  exact (ZMod.natCast_eq_zero_iff_even).1 h1

lemma exists_star (j : ι) : ∃ j', j' ≠ j ∧ F.Nb j' = F.Nb j := by
  obtain ⟨k, hk⟩ : (F.Nb j).Nonempty := card_pos.1 (by rw [F.card_Nb]; norm_num)
  have hjk : j ∈ F.Nb k := F.mem_Nb_comm.1 hk
  obtain ⟨a, b, hab, hNk⟩ := card_eq_two.1 (F.card_Nb k)
  have : ∃ j' ∈ F.Nb k, j' ≠ j := by
    by_cases ha : a = j
    · exact ⟨b, by rw [hNk]; simp, by rw [← ha]; exact hab.symm⟩
    · exact ⟨a, by rw [hNk]; simp, ha⟩
  obtain ⟨j', hj'k, hj'j⟩ := this
  refine ⟨j', hj'j, ?_⟩
  have hk' : k ∈ F.Nb j' := F.mem_Nb_comm.2 hj'k
  have hint : (F.Nb j ∩ F.Nb j').card = 2 := by
    have h1 : 0 < (F.Nb j ∩ F.Nb j').card := card_pos.2 ⟨k, mem_inter.2 ⟨hk, hk'⟩⟩
    have h2 : (F.Nb j ∩ F.Nb j').card ≤ 2 := by
      rw [← F.card_Nb j]; exact card_le_card inter_subset_left
    obtain ⟨m, hm⟩ := F.inter_even (Ne.symm hj'j)
    omega
  have e1 : F.Nb j ∩ F.Nb j' = F.Nb j :=
    eq_of_subset_of_card_le inter_subset_left (by rw [hint, F.card_Nb])
  have e2 : F.Nb j ∩ F.Nb j' = F.Nb j' :=
    eq_of_subset_of_card_le inter_subset_right (by rw [hint, F.card_Nb])
  rw [← e2, e1]

/-- the vertex opposite to `j` in its four-cycle -/
noncomputable def star (j : ι) : ι := (F.exists_star j).choose

lemma star_ne (j : ι) : F.star j ≠ j := (F.exists_star j).choose_spec.1

lemma Nb_star (j : ι) : F.Nb (F.star j) = F.Nb j := (F.exists_star j).choose_spec.2

lemma star_unique {j x y : ι} (h1 : x ≠ j) (h2 : F.Nb x = F.Nb j) (h3 : y ≠ j)
    (h4 : F.Nb y = F.Nb j) : x = y := by
  obtain ⟨k, hk⟩ : (F.Nb j).Nonempty := card_pos.1 (by rw [F.card_Nb]; norm_num)
  have hj : j ∈ F.Nb k := F.mem_Nb_comm.1 hk
  have hx : x ∈ F.Nb k := F.mem_Nb_comm.1 (by rw [h2]; exact hk)
  have hy : y ∈ F.Nb k := F.mem_Nb_comm.1 (by rw [h4]; exact hk)
  obtain ⟨a, b, _, hNk⟩ := card_eq_two.1 (F.card_Nb k)
  rw [hNk, mem_insert, mem_singleton] at hj hx hy
  rcases hj with rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | rfl | exact absurd rfl h1 | exact absurd rfl h3

lemma eq_star {j x : ι} (h1 : x ≠ j) (h2 : F.Nb x = F.Nb j) : x = F.star j :=
  F.star_unique h1 h2 (F.star_ne j) (F.Nb_star j)

lemma star_star (j : ι) : F.star (F.star j) = j :=
  (F.eq_star (Ne.symm (F.star_ne j)) (F.Nb_star j).symm).symm

lemma star_injective : Function.Injective F.star := by
  intro a b h
  rw [← F.star_star a, h, F.star_star]

lemma Nb_of_mem {j k : ι} (hk : k ∈ F.Nb j) : F.Nb k = {j, F.star j} := by
  have h1 : j ∈ F.Nb k := F.mem_Nb_comm.1 hk
  have h2 : F.star j ∈ F.Nb k := F.mem_Nb_comm.1 (by rw [F.Nb_star]; exact hk)
  have hsub : ({j, F.star j} : Finset ι) ⊆ F.Nb k := by
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  exact (eq_of_subset_of_card_le hsub
    (by rw [F.card_Nb, card_pair (Ne.symm (F.star_ne j))])).symm

lemma star_mem_Nb {j k : ι} (hk : k ∈ F.Nb j) : F.star k ∈ F.Nb j := by
  rw [F.mem_Nb_comm, F.Nb_star]
  exact F.mem_Nb_comm.1 hk

lemma Nb_eq_pair {j k : ι} (hk : k ∈ F.Nb j) : F.Nb j = {k, F.star k} := by
  have hsub : ({k, F.star k} : Finset ι) ⊆ F.Nb j := by
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hk
    · exact F.star_mem_Nb hk
  exact (eq_of_subset_of_card_le hsub
    (by rw [F.card_Nb, card_pair (Ne.symm (F.star_ne k))])).symm

/-- The rows `j` and `star j` of `B` are orthogonal. -/
lemma B_orth (j : ι) : ∑ k, F.B j k * F.B (F.star j) k = 0 := by
  have h0 : (F.B * F.Bᵀ) j (F.star j) = 0 := by
    rw [F.B_mul_transpose, Matrix.smul_apply, one_apply_ne (Ne.symm (F.star_ne j))]; simp
  rw [mul_apply] at h0
  simpa [transpose_apply] using h0

lemma B_orth_pair {j k1 k2 : ι} (hk12 : k1 ≠ k2) (hN : F.Nb j = {k1, k2}) :
    F.B j k1 * F.B (F.star j) k1 + F.B j k2 * F.B (F.star j) k2 = 0 := by
  rw [← sum_pair hk12 (f := fun k => F.B j k * F.B (F.star j) k), ← F.B_orth j]
  refine sum_subset (subset_univ _) fun k _ hk => ?_
  rw [← hN] at hk
  rw [F.B_eq_zero_of_not_mem hk, zero_mul]

/-! ## Equivariance (the four-cycle lemma, part (b)) -/

lemma Nb_act (g : Fin 4 → ZMod 2) (j : ι) : F.Nb (F.act g j) = (F.Nb j).image (F.act g) := by
  ext k
  rw [mem_image]
  constructor
  · intro hk
    refine ⟨(F.act g)⁻¹ k, ?_, by simp⟩
    rw [F.mem_Nb] at hk ⊢
    rw [← F.supp_act F.antiAB g]
    simpa using hk
  · rintro ⟨k', hk', rfl⟩
    rw [F.mem_Nb] at hk' ⊢
    exact (F.supp_act F.antiAB g j k').2 hk'

lemma star_act (g : Fin 4 → ZMod 2) (j : ι) : F.star (F.act g j) = F.act g (F.star j) := by
  symm
  apply F.eq_star
  · intro h
    exact F.star_ne j ((F.act g).injective h)
  · rw [F.Nb_act, F.Nb_act, F.Nb_star]

/-! ## The identity `B C Bᵀ = -2 C` (the four-cycle lemma, part (c)) -/

lemma BCBt : F.B * F.C * F.Bᵀ = (-2 : ℤ) • F.C := by
  rw [F.skewB, Matrix.mul_neg, F.antiBC, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, F.sqB,
    Matrix.mul_smul, Matrix.mul_one]

lemma bcb (p q : ι) :
    -2 * F.C p q = ∑ k ∈ F.Nb p, ∑ m ∈ F.Nb q, F.B p k * F.C k m * F.B q m := by
  have h := congrFun (congrFun F.BCBt p) q
  rw [Matrix.smul_apply, smul_eq_mul] at h
  rw [← h]
  simp only [mul_apply, transpose_apply, sum_mul]
  rw [sum_comm]
  simp only [Nb, sum_filter]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : F.B p k = 0
  · simp [hk]
  · rw [if_pos hk]
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : F.B q m = 0 <;> simp [hm]

end Fam

end OD2
