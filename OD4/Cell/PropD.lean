import OD4.Cell.Struct

/-!
# Cells in which some coordinate has a neighbour outside

If `S` is a cell without twisted coordinates and not every coordinate of `S` has both neighbours in `S`,
then `4 d` divides `nb S S` (`four_dd_dvd_nb`).

If no coordinate has the class 1, then all have the class 0 and `nb S S = 0`. Otherwise let `S2` be the
set of the coordinates of the class 2. On `S2` the matrix `C` is `M`, a skew matrix with one nonzero
entry in every row, and `Y = B C` restricted to `S2` satisfies `Y Y = -4` and commutes with `M` and
with the `A i`. So `M` and `t = Y / 2` satisfy the hypotheses of `dd_dvd_card`, and `d` divides `|S2|`.
-/

open Matrix Finset ODs

set_option linter.unusedSectionVars false

namespace OD4.Cell
namespace MList

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (F : MList ι r)

lemma mul_subA {S : Finset ι} (hS : ∀ i, ∀ j ∈ S, F.pi i j ∈ S) (i : Fin r) (X : Matrix ι ι ℤ)
    (T : Finset ι) : sub (X * F.A i) T S = sub X T S * sub (F.A i) S S :=
  sub_mul_eq _ _ _ _ _ fun j _ k hk m hm => by
    have h : F.A i m k = 0 := by
      by_contra h
      exact hm (by
        rw [(F.A_ne_zero_iff i k m).mp ((skew_ne_zero_iff (F.skA i) m k).mpr h)]
        exact hS i k hk)
    rw [h, mul_zero]

namespace NT

variable {F} {S : Finset ι} (P : F.NT S)

/-- the coordinates of the class `c` -/
abbrev cls (F : MList ι r) (S : Finset ι) (c : ℕ) : Finset ι := S.filter fun j => F.cnt j S = c

lemma mem_cls {c : ℕ} {j : ι} : j ∈ cls F S c ↔ j ∈ S ∧ F.cnt j S = c := Finset.mem_filter

lemma cls_disj {c c' : ℕ} (h : c ≠ c') : Disjoint (cls F S c) (cls F S c') := by
  rw [Finset.disjoint_left]
  intro a ha ha'
  exact h ((mem_cls.mp ha).2.symm.trans (mem_cls.mp ha').2)

include P

lemma cls_pi (c : ℕ) (i : Fin r) : ∀ j ∈ cls F S c, F.pi i j ∈ cls F S c := by
  intro j hj
  obtain ⟨h1, h2⟩ := mem_cls.mp hj
  exact mem_cls.mpr ⟨(P.closed.pi_mem i).mpr h1, by rw [P.closed.cnt_pi, h2]⟩

/-- a nonzero entry of `C` in a row of the class 2 is in a column of the class 1 or 2 -/
lemma C_two {x m : ι} (hx : x ∈ cls F S 2) (h1 : m ∉ cls F S 1) (h2 : m ∉ cls F S 2) :
    F.C x m = 0 := by
  by_contra h
  obtain ⟨hxS, hcx⟩ := mem_cls.mp hx
  have hm : m ∈ S := P.closed x hxS m (Or.inr h)
  have h3 : F.cnt m S ≠ 1 := fun e => h1 (mem_cls.mpr ⟨hm, e⟩)
  have h4 : F.cnt m S ≠ 2 := fun e => h2 (mem_cls.mpr ⟨hm, e⟩)
  exact h (P.zero_of_ne hxS hm (by omega) h3 (by omega))

/-- a neighbour in `S` of a coordinate of the class 1 has the class 2 -/
lemma B_one {j k : ι} (hj : j ∈ cls F S 1) (hk : k ∈ S) (hk2 : k ∉ cls F S 2) : F.B j k = 0 := by
  by_contra h
  obtain ⟨hjS, hcj⟩ := mem_cls.mp hj
  apply hk2
  refine mem_cls.mpr ⟨hk, ?_⟩
  rw [F.cnt_eq (F.mem_N_comm.mp (F.mem_N.mpr h)), if_pos hjS, if_pos (P.st j hjS hcj)]

variable (h1 : ∃ j ∈ S, F.cnt j S = 1)
include h1

lemma B_two {x m : ι} (hx : x ∈ cls F S 2) (hm : m ∉ cls F S 1) : F.B x m = 0 := by
  by_contra h
  obtain ⟨hxS, hcx⟩ := mem_cls.mp hx
  exact hm (mem_cls.mpr (P.nbr_two h1 hxS hcx (F.mem_N.mpr h)))

/-! ### The matrix identities -/

lemma M_sq : sub F.C (cls F S 2) (cls F S 2) * sub F.C (cls F S 2) (cls F S 2) = -1 := by
  ext ⟨x, hx⟩ ⟨z, hz⟩
  obtain ⟨hxS, hcx⟩ := mem_cls.mp hx
  obtain ⟨hzS, hcz⟩ := mem_cls.mp hz
  obtain ⟨j, hj, x', hx', hcj, hcx', hrow⟩ := P.rows_two h1 hxS hcx
  obtain ⟨j', hj', x'', hx'', hcj', hcx'', hrow'⟩ := P.rows_two h1 hx' hcx'
  have hx'2 : x' ∈ cls F S 2 := mem_cls.mpr ⟨hx', hcx'⟩
  -- the only column of the class 2 in a row
  have huniq : ∀ {a j a' b : ι}, F.cnt j S = 1 → rowS F.C a = {j, F.star j, a'} →
      F.cnt b S = 2 → F.C a b ≠ 0 → b = a' := by
    intro a j a' b hcj hrow hcb h
    have hb : b ∈ rowS F.C a := mem_rowS.mpr h
    rw [hrow, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with e | e | e
    · rw [e] at hcb; omega
    · rw [e, F.cnt_star] at hcb; omega
    · exact e
  have hCx : F.C x x' ≠ 0 := mem_rowS.mp (by rw [hrow]; simp)
  rw [mul_apply, Finset.sum_eq_single ⟨x', hx'2⟩]
  · simp only [sub_apply]
    rw [neg_apply, one_apply]
    by_cases hxz : x = z
    · subst hxz
      rw [if_pos rfl, skew_apply F.skC x x', mul_neg, ent_sq_of_ne F.entC hCx]
    · rw [if_neg fun e => hxz (congrArg Subtype.val e), neg_zero]
      have : F.C x' z = 0 := by
        by_contra h
        have e1 := huniq hcj' hrow' hcz h
        have e2 := huniq hcj' hrow' hcx (F.C_symm hCx)
        exact hxz (e2.trans e1.symm)
      rw [this, mul_zero]
  · rintro ⟨w, hw⟩ _ hne
    simp only [sub_apply]
    have : F.C x w = 0 := by
      by_contra h
      exact hne (Subtype.ext (huniq hcj hrow (mem_cls.mp hw).2 h))
    rw [this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Y_eq : sub (F.B * F.C) (cls F S 2) (cls F S 2) =
    sub F.B (cls F S 2) (cls F S 1) * sub F.C (cls F S 1) (cls F S 2) :=
  sub_mul_eq _ _ _ _ _ fun j hj k _ m hm => by rw [P.B_two h1 hj hm, zero_mul]

lemma Y_eq' : sub (F.B * F.C) (cls F S 2) (cls F S 2) =
    -(sub F.C (cls F S 2) (cls F S 1) * sub F.B (cls F S 1) (cls F S 2)) := by
  rw [F.acBC, sub_neg]
  congr 1
  refine sub_mul_eq _ _ _ _ _ fun j _ k hk m hm => ?_
  rw [skew_apply F.skB k m, P.B_two h1 hk hm, neg_zero, mul_zero]

/-- `C C = -3` in the block of the class 2 -/
lemma CC_two : sub F.C (cls F S 2) (cls F S 1) * sub F.C (cls F S 1) (cls F S 2) =
    (-2 : ℤ) • 1 := by
  have h : sub (F.C * F.C) (cls F S 2) (cls F S 2) =
      sub ((-3 : ℤ) • (1 : Matrix ι ι ℤ)) (cls F S 2) (cls F S 2) := by rw [F.sqC]
  rw [sub_smul_one, sub_mul_eq₂ F.C F.C (cls F S 2) (cls F S 1) (cls F S 2) (cls F S 2)
    (cls_disj (by norm_num)) (fun j hj k _ m hm1 hm2 => by rw [P.C_two hj hm1 hm2, zero_mul]),
    P.M_sq h1] at h
  have h' : sub F.C (cls F S 2) (cls F S 1) * sub F.C (cls F S 1) (cls F S 2) =
      (-3 : ℤ) • 1 + 1 := by rw [← h]; abel
  rw [h']
  module

lemma BBC : sub F.B (cls F S 1) (cls F S 2) * sub F.B (cls F S 2) (cls F S 1) *
    sub F.C (cls F S 1) (cls F S 2) = (-2 : ℤ) • sub F.C (cls F S 1) (cls F S 2) := by
  -- `B P B` on the class 1 is `- fr S S`
  have e1 : sub F.B (cls F S 1) (cls F S 2) * sub F.B (cls F S 2) (cls F S 1) =
      -sub (F.fr S S) (cls F S 1) (cls F S 1) := by
    ext ⟨j, hj⟩ ⟨l, hl⟩
    have hjS := (mem_cls.mp hj).1
    have hlS := (mem_cls.mp hl).1
    rw [neg_apply, sub_apply, mul_apply]
    simp only [sub_apply]
    unfold fr
    rw [if_pos ⟨hjS, hlS⟩, Finset.sum_coe_sort (cls F S 2) (fun k => F.B j k * F.B k l),
      ← Finset.sum_neg_distrib]
    have h2 : ∀ k, -(F.B j k * F.B l k) = F.B j k * F.B k l := fun k => by
      rw [skew_apply F.skB l k]; ring
    rw [Finset.sum_congr rfl fun k _ => h2 k]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hk2 => ?_
    rw [P.B_one hj hk hk2, zero_mul]
  -- `fr S S` commutes with `C` and is 2 on the class 2
  have e2 : sub (F.fr S S * F.C) (cls F S 1) (cls F S 2) =
      sub (F.fr S S) (cls F S 1) (cls F S 1) * sub F.C (cls F S 1) (cls F S 2) := by
    refine sub_mul_eq _ _ _ _ _ fun j hj k _ m hm => ?_
    obtain ⟨hjS, hcj⟩ := mem_cls.mp hj
    rw [F.fr_zero S S, zero_mul]
    · rintro rfl; exact hm hj
    · rintro rfl
      exact hm (mem_cls.mpr ⟨P.st j hjS hcj, by rw [F.cnt_star, hcj]⟩)
  have e3 : sub (F.fr S S * F.C) (cls F S 1) (cls F S 2) =
      (2 : ℤ) • sub F.C (cls F S 1) (cls F S 2) := by
    rw [← F.fr_comm_C P.closed P.closed]
    ext ⟨j, hj⟩ ⟨x, hx⟩
    obtain ⟨hxS, hcx⟩ := mem_cls.mp hx
    rw [sub_apply, F.mul_fr_apply, F.fr_star_zero S hxS (by omega), F.fr_self S hxS, hcx,
      Matrix.smul_apply, sub_apply, smul_eq_mul]
    push_cast
    ring
  rw [e1, Matrix.neg_mul, ← e2, e3, neg_smul]

lemma Y_sq : sub (F.B * F.C) (cls F S 2) (cls F S 2) * sub (F.B * F.C) (cls F S 2) (cls F S 2) =
    (-4 : ℤ) • 1 := by
  calc sub (F.B * F.C) (cls F S 2) (cls F S 2) * sub (F.B * F.C) (cls F S 2) (cls F S 2)
      = -(sub F.C (cls F S 2) (cls F S 1) * sub F.B (cls F S 1) (cls F S 2)) *
        (sub F.B (cls F S 2) (cls F S 1) * sub F.C (cls F S 1) (cls F S 2)) := by
        exact congrArg₂ (· * ·) (P.Y_eq' h1) (P.Y_eq h1)
    _ = -(sub F.C (cls F S 2) (cls F S 1) * (sub F.B (cls F S 1) (cls F S 2) *
        sub F.B (cls F S 2) (cls F S 1) * sub F.C (cls F S 1) (cls F S 2))) := by
        rw [Matrix.neg_mul]
        simp only [Matrix.mul_assoc]
    _ = (-4 : ℤ) • 1 := by
        rw [P.BBC h1, Matrix.mul_smul, P.CC_two h1, smul_smul]
        module

lemma MY : sub F.C (cls F S 2) (cls F S 2) * sub (F.B * F.C) (cls F S 2) (cls F S 2) =
    sub (F.B * F.C) (cls F S 2) (cls F S 2) * sub F.C (cls F S 2) (cls F S 2) := by
  -- `C C = 0` in the block (1, 2)
  have e1 : sub F.C (cls F S 1) (cls F S 1) * sub F.C (cls F S 1) (cls F S 2) +
      sub F.C (cls F S 1) (cls F S 2) * sub F.C (cls F S 2) (cls F S 2) = 0 := by
    rw [← sub_mul_eq₂ F.C F.C (cls F S 1) (cls F S 1) (cls F S 2) (cls F S 2)
      (cls_disj (by norm_num)) (fun j _ k hk m hm1 hm2 => by
        rw [skew_apply F.skC k m, P.C_two hk hm1 hm2, neg_zero, mul_zero]), F.sqC]
    exact sub_smul_one_of_disjoint _ (cls_disj (by norm_num))
  -- `B C = - C B` in the block (2, 1)
  have e2 : sub F.B (cls F S 2) (cls F S 1) * sub F.C (cls F S 1) (cls F S 1) =
      -(sub F.C (cls F S 2) (cls F S 2) * sub F.B (cls F S 2) (cls F S 1)) := by
    rw [← sub_mul_eq F.B F.C (cls F S 2) (cls F S 1) (cls F S 1)
      (fun j hj k _ m hm => by rw [P.B_two h1 hj hm, zero_mul]), F.acBC, sub_neg]
    congr 1
    refine sub_mul_eq _ _ _ _ _ fun j hj k hk m hm => ?_
    by_cases hmS : m ∈ S
    · rw [skew_apply F.skB k m, P.B_one hk hmS hm, neg_zero, mul_zero]
    · have : F.C j m = 0 := by
        by_contra h
        exact hmS (P.closed j (mem_cls.mp hj).1 m (Or.inr h))
      rw [this, zero_mul]
  have e3 : sub F.C (cls F S 1) (cls F S 2) * sub F.C (cls F S 2) (cls F S 2) =
      -(sub F.C (cls F S 1) (cls F S 1) * sub F.C (cls F S 1) (cls F S 2)) :=
    eq_neg_of_add_eq_zero_right e1
  rw [P.Y_eq h1, Matrix.mul_assoc, e3, Matrix.mul_neg, ← Matrix.mul_assoc (sub F.B _ _), e2,
    Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

theorem dd_dvd_two (hr : r % 8 = 3 ∨ r % 8 = 5) : dd r ∣ (cls F S 2).card := by
  have hpi : ∀ i, ∀ j ∈ cls F S 2, F.pi i j ∈ cls F S 2 := fun i => P.cls_pi 2 i
  have h := OD4.Cell.dd_dvd_card hr (fun i => toQ (sub (F.A i) (cls F S 2) (cls F S 2)))
    (toQ (sub F.C (cls F S 2) (cls F S 2)))
    ((1 / 2 : ℚ) • toQ (sub (F.B * F.C) (cls F S 2) (cls F S 2)))
    (fun i => by rw [← toQ_mul, ← F.subA_mul hpi, F.sqA i, sub_neg, sub_one, toQ_neg, toQ_one])
    (fun i l hil => by
      rw [← toQ_mul, ← toQ_mul, ← F.subA_mul hpi, ← F.subA_mul hpi, F.acAA i l hil, sub_neg,
        toQ_neg])
    (fun i => by
      rw [← toQ_mul, ← toQ_mul, ← F.subA_mul hpi, ← F.mul_subA hpi, F.acAC i, sub_neg, toQ_neg])
    (fun i => by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← toQ_mul, ← toQ_mul, ← F.subA_mul hpi,
        ← F.mul_subA hpi, ← Matrix.mul_assoc, F.acAB i, Matrix.neg_mul, Matrix.mul_assoc, F.acAC i,
        Matrix.mul_neg, neg_neg, Matrix.mul_assoc])
    (by rw [Matrix.mul_smul, Matrix.smul_mul, ← toQ_mul, ← toQ_mul, P.MY h1])
    (by rw [← toQ_mul, P.M_sq h1, toQ_neg, toQ_one])
    (by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← toQ_mul, P.Y_sq h1, toQ_smul, toQ_one, smul_smul,
        smul_smul]
      norm_num)
  rwa [Fintype.card_coe] at h

end NT

/-- the number `nb S S` in terms of the classes 1 and 2 -/
lemma nb_self (S : Finset ι) :
    F.nb S S = (NT.cls F S 1).card + 2 * (NT.cls F S 2).card := by
  unfold nb
  rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := F.cnt_le j S
  split_ifs <;> omega

/-- the proposition on cells in which some coordinate has a neighbour outside -/
theorem four_dd_dvd_nb (hr : r % 8 = 3 ∨ r % 8 = 5) {j : ι} (h : ¬F.Tw j)
    (hne : ∃ i ∈ F.cell j, F.cnt i (F.cell j) ≠ 2) :
    4 * dd r ∣ F.nb (F.cell j) (F.cell j) := by
  have P := F.nt_cell h
  generalize F.cell j = S at hne P
  by_cases h1 : ∃ j ∈ S, F.cnt j S = 1
  · obtain ⟨c, hc⟩ := P.dd_dvd_two h1 hr
    refine ⟨c, ?_⟩
    have h2 := P.card_one h1
    rw [F.nb_self, h2, hc]
    ring
  · -- the class 2 is closed, so it is empty
    have h2 : NT.cls F S 2 = ∅ := by
      by_contra hn
      have hUS : NT.cls F S 2 = S := by
        refine P.min _ (Finset.filter_subset _ _) ((F.closed_iff _).mpr
          ⟨fun i => P.cls_pi 2 i, fun a ha b hab => ?_⟩) (Finset.nonempty_iff_ne_empty.mpr hn)
        by_contra hb
        refine hab (P.C_two ha (fun hb1 => h1 ⟨b, NT.mem_cls.mp hb1⟩) hb)
      obtain ⟨i, hi, hci⟩ := hne
      rw [← hUS] at hi
      exact hci (NT.mem_cls.mp hi).2
    have h3 : NT.cls F S 1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro b hb
      exact h1 ⟨b, NT.mem_cls.mp hb⟩
    rw [F.nb_self, h2, h3]
    simp

end

end MList
end OD4.Cell
