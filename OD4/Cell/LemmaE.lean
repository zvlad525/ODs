import OD4.Cell.Defs
import OD4.Cell.G1

/-!
# Lemma E: the number of the coordinates of a cell is a power of 2

`NC j` is the set of the three columns in which the row `j` of `C` is not zero. Two different rows
of `C` that have a common nonzero column have exactly two. So "`NC j` meets `NC k`" (`Rel j k`) is an
equivalence relation, and each class has 4 elements (`card_class`). The map that sends the class of
`j` to the class of an element of `NC j` is an involution of the set of the classes, and it commutes
with the involutions given by the `A i`. The classes in a cell are one orbit of the group that these
commuting involutions generate, so their number is a power of 2.
-/

open Matrix Finset ODs

set_option linter.unusedSectionVars false

namespace OD4.Cell

namespace MList

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (F : MList ι r)

/-- the columns in which the row `j` of `C` is not zero -/
def NC (j : ι) : Finset ι := rowS F.C j

lemma mem_NC {j k : ι} : k ∈ F.NC j ↔ F.C j k ≠ 0 := mem_rowS

lemma card_NC (j : ι) : (F.NC j).card = 3 := F.card_rowC j

lemma mem_NC_comm {j k : ι} : k ∈ F.NC j ↔ j ∈ F.NC k := by
  rw [mem_NC, mem_NC, skew_ne_zero_iff F.skC]

lemma pi_mem_NC (i : Fin r) {j k : ι} (h : k ∈ F.NC j) : F.pi i k ∈ F.NC (F.pi i j) := by
  rw [mem_NC] at h ⊢
  exact (F.C_conj_ne_zero_iff i j k).2 h

/-- the rows `j` and `k` of `C` have a common nonzero column -/
def Rel (j k : ι) : Prop := (F.NC j ∩ F.NC k).Nonempty

lemma rel_of_mem {j k x : ι} (hj : j ∈ F.NC x) (hk : k ∈ F.NC x) : F.Rel j k :=
  ⟨x, Finset.mem_inter.2 ⟨F.mem_NC_comm.1 hj, F.mem_NC_comm.1 hk⟩⟩

lemma Rel.exists {j k : ι} (h : F.Rel j k) : ∃ x, j ∈ F.NC x ∧ k ∈ F.NC x := by
  obtain ⟨x, hx⟩ := h
  rw [Finset.mem_inter] at hx
  exact ⟨x, F.mem_NC_comm.1 hx.1, F.mem_NC_comm.1 hx.2⟩

lemma rel_card {j k : ι} (hjk : j ≠ k) (h : F.Rel j k) : (F.NC j ∩ F.NC k).card = 2 := by
  have h1 : Even (F.NC j ∩ F.NC k).card := F.even_common_C hjk
  have h2 : 0 < (F.NC j ∩ F.NC k).card := Finset.card_pos.2 h
  have h3 : (F.NC j ∩ F.NC k).card ≤ 3 := by
    rw [← F.card_NC j]; exact Finset.card_le_card Finset.inter_subset_left
  obtain ⟨m, hm⟩ := h1
  omega

lemma rel_refl (j : ι) : F.Rel j j := by
  unfold Rel
  rw [Finset.inter_self, ← Finset.card_pos, F.card_NC]
  norm_num

lemma rel_symm {j k : ι} (h : F.Rel j k) : F.Rel k j := by
  unfold Rel at h ⊢
  rwa [Finset.inter_comm]

lemma rel_trans {j k l : ι} (h1 : F.Rel j k) (h2 : F.Rel k l) : F.Rel j l := by
  by_cases hjk : j = k
  · rw [hjk]; exact h2
  by_cases hkl : k = l
  · rw [← hkl]; exact h1
  have c1 := F.rel_card hjk h1
  have c2 := F.rel_card hkl h2
  have h3 : ((F.NC j ∩ F.NC k) ∪ (F.NC k ∩ F.NC l)).card ≤ 3 := by
    rw [← F.card_NC k]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
      Finset.inter_subset_left)
  have h4 := Finset.card_union_add_card_inter (F.NC j ∩ F.NC k) (F.NC k ∩ F.NC l)
  have h5 : 0 < ((F.NC j ∩ F.NC k) ∩ (F.NC k ∩ F.NC l)).card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.1 h5
  simp only [Finset.mem_inter] at hx
  exact ⟨x, Finset.mem_inter.2 ⟨hx.1.1, hx.2.2⟩⟩

lemma rel_pi (i : Fin r) {j k : ι} (h : F.Rel j k) : F.Rel (F.pi i j) (F.pi i k) := by
  obtain ⟨x, hj, hk⟩ := Rel.exists F h
  exact F.rel_of_mem (F.pi_mem_NC i hj) (F.pi_mem_NC i hk)

open scoped Classical in
/-- each class has four elements -/
lemma card_class (j : ι) : (univ.filter (fun k => F.Rel j k)).card = 4 := by
  have h1 : ∑ k, (F.NC j ∩ F.NC k).card = 9 := by
    have e : ∀ k, (F.NC j ∩ F.NC k).card = ∑ x ∈ F.NC j, if x ∈ F.NC k then 1 else 0 := by
      intro k
      rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
    simp only [e]
    rw [Finset.sum_comm]
    have e2 : ∀ x ∈ F.NC j, (∑ k, if x ∈ F.NC k then 1 else 0) = 3 := by
      intro x _
      rw [← Finset.card_filter, ← F.card_NC x]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact F.mem_NC_comm
    rw [Finset.sum_congr rfl e2, Finset.sum_const, F.card_NC]
    rfl
  have h2 : ∑ k, (F.NC j ∩ F.NC k).card =
      ∑ k ∈ univ.filter (fun k => F.Rel j k), (F.NC j ∩ F.NC k).card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rfl
    · exact Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 h)
  have hj : j ∈ univ.filter (fun k => F.Rel j k) := by simp [F.rel_refl j]
  rw [h2, ← Finset.add_sum_erase _ _ hj, Finset.inter_self, F.card_NC] at h1
  have h3 : ∑ k ∈ (univ.filter (fun k => F.Rel j k)).erase j, (F.NC j ∩ F.NC k).card =
      ((univ.filter (fun k => F.Rel j k)).erase j).card * 2 := by
    apply Finset.sum_const_nat
    intro k hk
    rw [Finset.mem_erase, Finset.mem_filter] at hk
    exact F.rel_card (Ne.symm hk.1) hk.2.2
  rw [h3, Finset.card_erase_of_mem hj] at h1
  have h4 : 0 < (univ.filter (fun k => F.Rel j k)).card := Finset.card_pos.2 ⟨j, hj⟩
  omega

/-! ### The involutions on the classes -/

/-- the equivalence relation -/
def relS : Setoid ι := ⟨F.Rel, F.rel_refl, fun h => F.rel_symm h, fun h h' => F.rel_trans h h'⟩

/-- the classes -/
def Cls : Type _ := Quotient F.relS

/-- the class of `j` -/
def cls (j : ι) : F.Cls := Quotient.mk F.relS j

lemma cls_eq {j k : ι} : F.cls j = F.cls k ↔ F.Rel j k := Quotient.eq (r := F.relS)

lemma cls_surj (c : F.Cls) : ∃ j, F.cls j = c := Quotient.exists_rep c

instance : Finite F.Cls := Finite.of_surjective F.cls F.cls_surj

lemma NC_nonempty (j : ι) : (F.NC j).Nonempty := by
  rw [← Finset.card_pos, F.card_NC]; norm_num

/-- one element of `NC j` -/
def nbC (j : ι) : ι := (F.NC_nonempty j).choose

lemma nb_mem (j : ι) : F.nbC j ∈ F.NC j := (F.NC_nonempty j).choose_spec

lemma rel_nb {j k : ι} (h : F.Rel j k) : F.Rel (F.nbC j) (F.nbC k) := by
  obtain ⟨x, hj, hk⟩ := Rel.exists F h
  exact F.rel_trans (F.rel_of_mem (F.nb_mem j) (F.mem_NC_comm.1 hj))
    (F.rel_of_mem (F.mem_NC_comm.1 hk) (F.nb_mem k))

/-- the maps on the coordinates: `nbC` and the `pi i` -/
def gm : Option (Fin r) → ι → ι
  | none => F.nbC
  | some i => F.pi i

lemma rel_gm (o : Option (Fin r)) {j k : ι} (h : F.Rel j k) : F.Rel (F.gm o j) (F.gm o k) := by
  cases o with
  | none => exact F.rel_nb h
  | some i => exact F.rel_pi i h

/-- the maps on the classes -/
def gq (o : Option (Fin r)) : F.Cls → F.Cls :=
  Quotient.map' (s₁ := F.relS) (s₂ := F.relS) (F.gm o) fun _ _ h => F.rel_gm o h

lemma gq_cls (o : Option (Fin r)) (j : ι) : F.gq o (F.cls j) = F.cls (F.gm o j) := rfl

lemma gq_gq (o : Option (Fin r)) : Function.Involutive (F.gq o) := by
  intro c
  obtain ⟨j, rfl⟩ := F.cls_surj c
  rw [gq_cls, gq_cls, cls_eq]
  cases o with
  | none => exact F.rel_of_mem (F.nb_mem (F.nbC j)) (F.mem_NC_comm.1 (F.nb_mem j))
  | some i => simp only [gm, F.pi_pi]; exact F.rel_refl j

lemma nb_pi (i : Fin r) (j : ι) : F.Rel (F.nbC (F.pi i j)) (F.pi i (F.nbC j)) :=
  F.rel_of_mem (F.nb_mem _) (F.pi_mem_NC i (F.nb_mem j))

lemma gq_comm (o o' : Option (Fin r)) (c : F.Cls) : F.gq o (F.gq o' c) = F.gq o' (F.gq o c) := by
  obtain ⟨j, rfl⟩ := F.cls_surj c
  rw [gq_cls, gq_cls, gq_cls, gq_cls, cls_eq]
  cases o with
  | none =>
    cases o' with
    | none => exact F.rel_refl _
    | some i => exact F.nb_pi i j
  | some l =>
    cases o' with
    | none => exact F.rel_symm (F.nb_pi l j)
    | some i => simp only [gm]; rw [F.pi_comm]; exact F.rel_refl _

/-- the involutions as permutations of the classes -/
def gp (o : Option (Fin r)) : Equiv.Perm F.Cls := (F.gq_gq o).toPerm

lemma gp_apply (o : Option (Fin r)) (c : F.Cls) : F.gp o c = F.gq o c := rfl

lemma gp_sq (o : Option (Fin r)) : F.gp o * F.gp o = 1 := by
  ext c
  exact F.gq_gq o c

lemma gp_comm (o o' : Option (Fin r)) : F.gp o * F.gp o' = F.gp o' * F.gp o := by
  ext c
  exact F.gq_comm o o' c

/-! ### The classes in a cell -/

lemma cell_of_rel {j k : ι} (h : F.Rel j k) : F.cell j = F.cell k := by
  obtain ⟨x, hj, hk⟩ := Rel.exists F h
  rw [F.cell_of_C (F.mem_NC.1 hj), F.cell_of_C (F.mem_NC.1 hk)]

lemma cell_gm (o : Option (Fin r)) (j : ι) : F.cell (F.gm o j) = F.cell j := by
  cases o with
  | none => exact F.cell_of_C (F.mem_NC.1 (F.nb_mem j))
  | some i => exact F.cell_pi i j

/-- the group moves a class only inside its cell -/
lemma cell_of_gam {g : Equiv.Perm F.Cls} (hg : g ∈ Gam F.gp) :
    ∀ j k, F.cls k = g (F.cls j) → F.cell k = F.cell j := by
  unfold Gam at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨o, rfl⟩ := hx
    intro j k h
    rw [gp_apply, gq_cls, cls_eq] at h
    rw [F.cell_of_rel h, F.cell_gm]
  | one =>
    intro j k h
    exact F.cell_of_rel (F.cls_eq.1 h)
  | mul x y _ _ hx hy =>
    intro j k h
    obtain ⟨l, hl⟩ := F.cls_surj (y (F.cls j))
    rw [Equiv.Perm.mul_apply, ← hl] at h
    rw [hx l k h, hy j l hl]
  | inv x _ hx =>
    intro j k h
    refine (hx k j ?_).symm
    rw [h, perm_inv]

lemma mem_cell_iff_orbit (j k : ι) :
    k ∈ F.cell j ↔ F.cls k ∈ MulAction.orbit (Gam F.gp) (F.cls j) := by
  constructor
  · intro h
    have h' := F.mem_cell.1 h
    clear h
    induction h' with
    | refl => exact MulAction.mem_orbit_self _
    | @tail b c _ hbc ih =>
      obtain ⟨o, ho⟩ : ∃ o, F.cls c = F.gp o (F.cls b) := by
        rcases hbc with ⟨i, hi⟩ | hC
        · refine ⟨some i, ?_⟩
          rw [(F.A_ne_zero_iff i b c).1 hi]; rfl
        · refine ⟨none, ?_⟩
          rw [gp_apply, gq_cls, cls_eq]
          exact F.rel_of_mem (F.mem_NC.2 hC) (F.nb_mem b)
      rw [ho]
      obtain ⟨g, hg⟩ := ih
      refine ⟨⟨F.gp o, gen_mem F.gp o⟩ * g, ?_⟩
      have hg' : g • F.cls j = F.cls b := hg
      show (⟨F.gp o, gen_mem F.gp o⟩ * g) • F.cls j = F.gp o (F.cls b)
      rw [mul_smul, hg']
      rfl
  · rintro ⟨g, hg⟩
    have h : F.cls k = (g : Equiv.Perm F.Cls) (F.cls j) := hg.symm
    rw [F.mem_cell_iff]
    exact F.cell_of_gam g.2 j k h

/-- Lemma E: the number of the coordinates of a cell is a power of 2. -/
theorem card_cell (j : ι) : ∃ k, (F.cell j).card = 2 ^ k := by
  classical
  obtain ⟨k, hk⟩ := card_orbit_two_pow F.gp_sq F.gp_comm (F.cls j)
  refine ⟨k + 2, ?_⟩
  set O := MulAction.orbit (Gam F.gp) (F.cls j) with hO
  have hfin : O.Finite := Set.toFinite _
  have h1 := Finset.card_eq_sum_card_fiberwise (f := F.cls) (s := F.cell j) (t := hfin.toFinset)
    (fun x hx => by
      rw [Finset.mem_coe] at hx ⊢
      rw [Set.Finite.mem_toFinset]
      exact (F.mem_cell_iff_orbit j x).1 hx)
  rw [h1, Finset.sum_const_nat (m := 4)]
  · rw [← Set.ncard_eq_toFinset_card O hfin, ← Nat.card_coe_set_eq, hk]
    ring
  · intro c hc
    rw [Set.Finite.mem_toFinset] at hc
    obtain ⟨l, rfl⟩ := F.cls_surj c
    rw [← F.card_class l]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [cls_eq]
    constructor
    · rintro ⟨-, h⟩; exact F.rel_symm h
    · intro h
      refine ⟨?_, F.rel_symm h⟩
      rw [F.mem_cell_iff, ← F.cell_of_rel h, ← F.mem_cell_iff]
      exact (F.mem_cell_iff_orbit j l).2 hc

end

end MList

end OD4.Cell
