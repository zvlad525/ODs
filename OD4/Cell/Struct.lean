import OD4.Cell.Rows

/-!
# The classes 1 and 2 of a cell without twisted coordinates

`S` is a cell without twisted coordinates in which some coordinate has the class 1. All coordinates of
the class 1 have a nonzero entry of `C` in a column of the class 2 (`rows_one`), and every coordinate of
the class 2 has such an entry in a column of the class 1 (`rows_two`). The number of the coordinates of
the class 1 is twice the number of those of the class 2 (`card_one`), and the neighbours of a
coordinate of the class 2 have the class 1 (`nbr_two`).
-/

open Matrix Finset ODs

set_option linter.unusedSectionVars false

namespace OD4.Cell
namespace MList

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (F : MList ι r)

lemma C_symm {j k : ι} (h : F.C j k ≠ 0) : F.C k j ≠ 0 := (skew_ne_zero_iff F.skC j k).mpr h

variable {F} in
lemma Closed.cnt_pi {S : Finset ι} (hS : F.Closed S) (i : Fin r) (j : ι) :
    F.cnt (F.pi i j) S = F.cnt j S := by
  obtain ⟨a, ha⟩ := F.N_nonempty j
  have ha' : F.pi i a ∈ F.N (F.pi i j) := by
    rw [F.N_pi]; exact Finset.mem_image_of_mem _ ha
  rw [F.cnt_eq ha, F.cnt_eq ha', F.star_pi]
  simp only [hS.pi_mem]

/-- `j` has the class 1, and the row `j` of `C` has a nonzero entry in a column of the class 2 -/
def TT (S : Finset ι) (j : ι) : Prop :=
  j ∈ S ∧ F.cnt j S = 1 ∧ ∃ x ∈ S, F.cnt x S = 2 ∧ F.C j x ≠ 0

namespace NT

variable {F} {S : Finset ι} (P : F.NT S)
include P

lemma tt_star {j : ι} (h : F.TT S j) : F.TT S (F.star j) := by
  obtain ⟨hj, hc, x, hx, hcx, hC⟩ := h
  refine ⟨P.st j hj hc, by rw [F.cnt_star, hc], x, hx, hcx, ?_⟩
  exact F.C_symm (P.star_right_ne hx hj (by omega) hc (F.C_symm hC))

lemma tt_pi {j : ι} (h : F.TT S j) (i : Fin r) : F.TT S (F.pi i j) := by
  obtain ⟨hj, hc, x, hx, hcx, hC⟩ := h
  exact ⟨(P.closed.pi_mem i).mpr hj, by rw [P.closed.cnt_pi, hc], F.pi i x,
    (P.closed.pi_mem i).mpr hx, by rw [P.closed.cnt_pi, hcx], (F.C_conj_ne_zero_iff i j x).mpr hC⟩

/-- two rows of `C` with a common column `j` have a second common column -/
lemma link {a j l a' : ι} (hj : j ∈ S) (hl : l ∈ S) (hcj : F.cnt j S = 1) (hcl : F.cnt l S = 1)
    (hca : F.cnt a S ≠ 1) (hrow : rowS F.C a = {j, F.star j, a'}) (hC : F.C j l ≠ 0)
    (hC' : F.C j (F.star l) = 0) : F.C l a' ≠ 0 := by
  intro h0
  have hal : a ≠ l := fun e => hca (by rw [e, hcl])
  have hev := F.even_common_C hal
  have hone : rowS F.C a ∩ rowS F.C l = {j} := by
    ext b
    rw [Finset.mem_inter, hrow, mem_rowS, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hb⟩
      · rfl
      · exact absurd hC' (P.star_left_ne hj hl hcj hcl (F.C_symm hb))
      · exact absurd h0 hb
    · rintro rfl
      exact ⟨Or.inl rfl, F.C_symm hC⟩
  rw [hone, Finset.card_singleton] at hev
  exact absurd hev (by decide)

/-- the data of the row `j` for `TT S j` -/
lemma tt_row {j : ι} (h : F.TT S j) : ∃ x ∈ S, ∃ l ∈ S, ∃ y ∈ S, F.cnt x S = 2 ∧ F.cnt l S = 1 ∧
    F.cnt y S = 0 ∧ rowS F.C j = {x, l, y} := by
  obtain ⟨hj, hc, x, hx, hcx, hC⟩ := h
  obtain ⟨l, hl, y, hy, hcl, hcy, hrow⟩ := P.row_j hj hx hc hcx hC
  exact ⟨x, hx, l, hl, y, hy, hcx, hcl, hcy, hrow⟩

omit P in
lemma row_star_zero {j x l y : ι} (hcx : F.cnt x S = 2) (hcl : F.cnt l S = 1)
    (hcy : F.cnt y S = 0) (hrow : rowS F.C j = {x, l, y}) : F.C j (F.star l) = 0 := by
  by_contra h
  have h1 : F.star l ∈ rowS F.C j := mem_rowS.mpr h
  have h2 := F.cnt_star l S
  rw [hrow, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h1
  rcases h1 with h1 | h1 | h1
  · rw [h1] at h2; omega
  · exact F.star_ne l h1
  · rw [h1] at h2; omega

/-- if `a` has the class 0 or 2 and `C a j ≠ 0` for some `j` with `TT S j`, and `l` is the column of the
class 1 in the row `j`, then the third column `a'` of the row `a` is a column of the row `l` -/
lemma tt_link {j x l y a : ι} (h : F.TT S j) (hl : l ∈ S) (hcx : F.cnt x S = 2)
    (hcl : F.cnt l S = 1) (hcy : F.cnt y S = 0) (hrow : rowS F.C j = {x, l, y}) (ha : a ∈ S)
    (hca : F.cnt a S ≠ 1) (hC : F.C a j ≠ 0) :
    ∃ a' ∈ S, F.cnt a' S = F.cnt a S ∧ rowS F.C a = {j, F.star j, a'} ∧ F.C l a' ≠ 0 := by
  obtain ⟨a', ha', hca', hrow'⟩ := P.row_x ha h.1 hca h.2.1 hC
  have hCl : F.C j l ≠ 0 := mem_rowS.mp (by rw [hrow]; simp)
  exact ⟨a', ha', hca', hrow',
    P.link h.1 hl h.2.1 hcl hca hrow' hCl (row_star_zero hcx hcl hcy hrow)⟩

lemma tt_next {j x l y : ι} (h : F.TT S j) (hx : x ∈ S) (hl : l ∈ S) (hcx : F.cnt x S = 2)
    (hcl : F.cnt l S = 1) (hcy : F.cnt y S = 0) (hrow : rowS F.C j = {x, l, y}) : F.TT S l := by
  have hCx : F.C j x ≠ 0 := mem_rowS.mp (by rw [hrow]; simp)
  obtain ⟨x', hx', hcx', -, hC⟩ := P.tt_link h hl hcx hcl hcy hrow hx (by omega) (F.C_symm hCx)
  exact ⟨hl, hcl, x', hx', by rw [hcx', hcx], hC⟩

/-- all coordinates of the cell are reached from the coordinates with `TT` -/
theorem all_tt (hT : ∃ j, F.TT S j) {a : ι} (ha : a ∈ S) :
    ∃ j, F.TT S j ∧ (a = j ∨ (F.cnt a S ≠ 1 ∧ F.C a j ≠ 0)) := by
  classical
  set U := S.filter fun a => ∃ j, F.TT S j ∧ (a = j ∨ (F.cnt a S ≠ 1 ∧ F.C a j ≠ 0)) with hU
  have hmem : ∀ a, a ∈ U ↔ a ∈ S ∧ ∃ j, F.TT S j ∧ (a = j ∨ (F.cnt a S ≠ 1 ∧ F.C a j ≠ 0)) :=
    fun a => by rw [hU, Finset.mem_filter]
  have hTU : ∀ j, F.TT S j → j ∈ U := fun j h => (hmem j).mpr ⟨h.1, j, h, Or.inl rfl⟩
  have hUS : U = S := by
    refine P.min U (Finset.filter_subset _ _) ((F.closed_iff U).mpr ⟨?_, ?_⟩) ?_
    · intro i a ha
      obtain ⟨haS, j, hj, h⟩ := (hmem a).mp ha
      refine (hmem _).mpr ⟨(P.closed.pi_mem i).mpr haS, F.pi i j, P.tt_pi hj i, ?_⟩
      rcases h with rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨by rwa [P.closed.cnt_pi], (F.C_conj_ne_zero_iff i a j).mpr h2⟩
    · intro a ha b hab
      obtain ⟨haS, j, hj, h⟩ := (hmem a).mp ha
      have hbS : b ∈ S := P.closed a haS b (Or.inr hab)
      obtain ⟨x, hx, l, hl, y, hy, hcx, hcl, hcy, hrow⟩ := P.tt_row hj
      have hTl := P.tt_next hj hx hl hcx hcl hcy hrow
      rcases h with rfl | ⟨h1, h2⟩
      · have hb : b ∈ rowS F.C a := mem_rowS.mpr hab
        rw [hrow, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl
        · exact (hmem _).mpr ⟨hbS, a, hj, Or.inr ⟨by omega, F.C_symm hab⟩⟩
        · exact hTU _ hTl
        · exact (hmem _).mpr ⟨hbS, a, hj, Or.inr ⟨by omega, F.C_symm hab⟩⟩
      · obtain ⟨a', ha', hca', hrow', hC⟩ := P.tt_link hj hl hcx hcl hcy hrow haS h1 h2
        have hb : b ∈ rowS F.C a := mem_rowS.mpr hab
        rw [hrow', Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl
        · exact hTU _ hj
        · exact hTU _ (P.tt_star hj)
        · exact (hmem _).mpr ⟨hbS, l, hTl, Or.inr ⟨by rwa [hca'], F.C_symm hC⟩⟩
    · obtain ⟨j, hj⟩ := hT
      exact ⟨j, hTU j hj⟩
  exact ((hmem a).mp (hUS ▸ ha)).2

lemma nbr_of_one {j : ι} (hj : j ∈ S) (hc : F.cnt j S = 1) : ∃ k ∈ F.N j, k ∈ S ∧ F.cnt k S = 2 := by
  have hpos : 0 < (F.N j ∩ S).card := by
    have : (F.N j ∩ S).card = 1 := hc
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
  obtain ⟨hk1, hk2⟩ := Finset.mem_inter.mp hk
  refine ⟨k, hk1, hk2, ?_⟩
  rw [F.cnt_eq (F.mem_N_comm.mp hk1), if_pos hj, if_pos (P.st j hj hc)]

theorem exists_tt (h1 : ∃ j ∈ S, F.cnt j S = 1) : ∃ j, F.TT S j := by
  by_contra hno
  obtain ⟨j, hj, hc⟩ := h1
  have hUS : (S.filter fun a => F.cnt a S = 2) = S := by
    refine P.min _ (Finset.filter_subset _ _) ((F.closed_iff _).mpr ⟨?_, ?_⟩) ?_
    · intro i a ha
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨(P.closed.pi_mem i).mpr ha1, by rw [P.closed.cnt_pi, ha2]⟩
    · intro a ha b hab
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
      have hb : b ∈ S := P.closed a ha1 b (Or.inr hab)
      refine Finset.mem_filter.mpr ⟨hb, ?_⟩
      by_contra hcb
      by_cases hcb1 : F.cnt b S = 1
      · exact hno ⟨b, hb, hcb1, a, ha1, ha2, F.C_symm hab⟩
      · exact hab (P.zero_of_ne ha1 hb (by omega) hcb1 (by omega))
    · obtain ⟨k, -, hk, hck⟩ := P.nbr_of_one hj hc
      exact ⟨k, Finset.mem_filter.mpr ⟨hk, hck⟩⟩
  have : j ∈ S.filter fun a => F.cnt a S = 2 := by rw [hUS]; exact hj
  have := (Finset.mem_filter.mp this).2
  omega

/-! ### The results -/

variable (h1 : ∃ j ∈ S, F.cnt j S = 1)
include h1

theorem rows_one {j : ι} (hj : j ∈ S) (hc : F.cnt j S = 1) : ∃ x ∈ S, ∃ l ∈ S, ∃ y ∈ S,
    F.cnt x S = 2 ∧ F.cnt l S = 1 ∧ F.cnt y S = 0 ∧ rowS F.C j = {x, l, y} := by
  obtain ⟨j', hj', h | h⟩ := P.all_tt (P.exists_tt h1) hj
  · subst h; exact P.tt_row hj'
  · exact absurd hc h.1

theorem rows_two {x : ι} (hx : x ∈ S) (hc : F.cnt x S = 2) : ∃ j ∈ S, ∃ x' ∈ S,
    F.cnt j S = 1 ∧ F.cnt x' S = 2 ∧ rowS F.C x = {j, F.star j, x'} := by
  obtain ⟨j, hj, h | h⟩ := P.all_tt (P.exists_tt h1) hx
  · subst h
    have := hj.2.1
    omega
  · obtain ⟨x', hx', hcx', hrow⟩ := P.row_x hx hj.1 h.1 hj.2.1 h.2
    exact ⟨j, hj.1, x', hx', hj.2.1, by rw [hcx', hc], hrow⟩

/-- there are twice as many coordinates of the class 1 as of the class 2 -/
theorem card_one : (S.filter fun j => F.cnt j S = 1).card =
    2 * (S.filter fun j => F.cnt j S = 2).card := by
  have e1 : ∀ x ∈ S.filter fun j => F.cnt j S = 2,
      ((S.filter fun j => F.cnt j S = 1).filter fun j => F.C x j ≠ 0).card = 2 := by
    intro x hx
    obtain ⟨hxS, hcx⟩ := Finset.mem_filter.mp hx
    obtain ⟨j, hj, x', hx', hcj, hcx', hrow⟩ := P.rows_two h1 hxS hcx
    rw [← Finset.card_pair (F.star_ne j).symm]
    congr 1
    ext b
    rw [Finset.mem_filter, Finset.mem_filter, ← mem_rowS, hrow]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨-, hb⟩, h | h | h⟩
      · exact Or.inl h
      · exact Or.inr h
      · rw [h] at hb; omega
    · rintro (rfl | rfl)
      · exact ⟨⟨hj, hcj⟩, Or.inl rfl⟩
      · exact ⟨⟨P.st j hj hcj, by rw [F.cnt_star, hcj]⟩, Or.inr (Or.inl rfl)⟩
  have e2 : ∀ j ∈ S.filter fun j => F.cnt j S = 1,
      ((S.filter fun j => F.cnt j S = 2).filter fun x => F.C x j ≠ 0).card = 1 := by
    intro j hj
    obtain ⟨hjS, hcj⟩ := Finset.mem_filter.mp hj
    obtain ⟨x, hx, l, hl, y, hy, hcx, hcl, hcy, hrow⟩ := P.rows_one h1 hjS hcj
    rw [Finset.card_eq_one]
    refine ⟨x, ?_⟩
    ext b
    rw [Finset.mem_filter, Finset.mem_filter, skew_ne_zero_iff F.skC, ← mem_rowS, hrow]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨-, hb⟩, h | h | h⟩
      · exact h
      · rw [h] at hb; omega
      · rw [h] at hb; omega
    · rintro rfl
      exact ⟨⟨hx, hcx⟩, Or.inl rfl⟩
  have h2 : ∑ x ∈ S.filter (fun j => F.cnt j S = 2),
      ((S.filter fun j => F.cnt j S = 1).filter fun j => F.C x j ≠ 0).card =
      ∑ j ∈ S.filter (fun j => F.cnt j S = 1),
      ((S.filter fun j => F.cnt j S = 2).filter fun x => F.C x j ≠ 0).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul, mul_one] at h2
  omega

/-- the neighbours of a coordinate of the class 2 have the class 1 -/
theorem nbr_two {x k : ι} (hx : x ∈ S) (hc : F.cnt x S = 2) (hk : k ∈ F.N x) :
    k ∈ S ∧ F.cnt k S = 1 := by
  set S1 := S.filter fun j => F.cnt j S = 1 with hS1
  set S2 := S.filter fun j => F.cnt j S = 2 with hS2
  have e1 : ∀ j ∈ S1, F.cnt j S2 = 1 := by
    intro j hj
    obtain ⟨hjS, hcj⟩ := Finset.mem_filter.mp hj
    rw [← hcj]
    unfold cnt
    congr 1
    ext b
    rw [Finset.mem_inter, Finset.mem_inter, hS2, Finset.mem_filter]
    refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
    rw [F.cnt_eq (F.mem_N_comm.mp h.1), if_pos hjS, if_pos (P.st j hjS hcj)]
  have h2 : F.nb S2 S1 = 2 * S2.card := by
    rw [F.nb_comm]
    unfold nb
    rw [Finset.sum_congr rfl e1, Finset.sum_const, smul_eq_mul, mul_one]
    exact P.card_one h1
  have h3 : ∀ x ∈ S2, F.cnt x S1 = 2 := by
    refine (Finset.sum_eq_sum_iff_of_le fun x _ => F.cnt_le x S1).mp ?_
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact h2
  have h4 := h3 x (Finset.mem_filter.mpr ⟨hx, hc⟩)
  have h5 : F.N x ∩ S1 = F.N x :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by
      rw [F.card_N]; exact h4.ge)
  have h6 : k ∈ F.N x ∩ S1 := by rw [h5]; exact hk
  exact Finset.mem_filter.mp (Finset.mem_inter.mp h6).2

end NT

end

end MList
end OD4.Cell
