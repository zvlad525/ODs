import OD4.Cell.F0

/-!
# Lemma F, two orbits: counting

The order is `d` and the orbit of the coordinate `i` has `d / 2` elements.

* `col_count`: if the elements of the group that fix `i` fix every element of the set `O`
  (`|O| = d / 2`), then `B + C` has at most 4 (`r % 8 = 3`) or at most 2 (`r % 8 = 5`) nonzero
  entries in the column `i` and the rows of `O`.
* `col_facts`: `r % 8 = 5`, the row `i` of `C` has exactly one nonzero entry in the columns of the
  orbit of `i`, and the row `i` of `B` has none.
-/

open Matrix Finset ODs

set_option linter.unusedSectionVars false

namespace OD4.Cell

/-- a set with a permutation of order 2 without fixed elements has an even number of elements -/
lemma even_of_invol {α : Type*} [DecidableEq α] {S : Finset α} (g : Equiv.Perm α)
    (hS : ∀ x ∈ S, g x ∈ S) (hg : ∀ x, g (g x) = x) (hf : ∀ x ∈ S, g x ≠ x) : Even S.card := by
  have h : ∑ _x ∈ S, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun x _ => g x) (fun _ _ => by decide) (fun x hx _ => hf x hx) hS
      (fun x _ => hg x)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h

lemma L_single {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℤ) (i j : ι) :
    L X (Pi.single i 1) j = (X j i : ℚ) := by
  rw [L_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, mul_one]
  · intro k _ hk; rw [Pi.single_eq_of_ne hk, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

namespace MList

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} {F : MList ι r}

lemma closed_g {O : Finset ι} (hO : ∀ i, ∀ j, F.pi i j ∈ O ↔ j ∈ O) {g : Equiv.Perm ι}
    (hg : g ∈ F.GG) : ∀ j, g j ∈ O ↔ j ∈ O := by
  unfold GG Gam at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact fun j => hO i j
  | one => exact fun j => Iff.rfl
  | mul x y _ _ hx hy => exact fun j => (hx (y j)).trans (hy j)
  | inv x _ hx =>
    intro j
    have := hx (x⁻¹ j)
    rw [perm_inv] at this
    exact this.symm

lemma single_mem_orb (i : ι) : (Pi.single i 1 : ι → ℚ) ∈ supSp (F.orb i) := by
  intro j hj
  apply Pi.single_eq_of_ne
  rintro rfl
  exact hj (F.self_mem_orb j)

lemma BC_ne_zero {j k : ι} : (F.B + F.C) j k ≠ 0 ↔ F.B j k ≠ 0 ∨ F.C j k ≠ 0 := by
  rw [Matrix.add_apply]
  rcases F.dBC j k with h | h <;> simp [h]

theorem col_count {i : ι} {O : Finset ι}
    (hO : ∀ i, ∀ j, F.pi i j ∈ O ↔ j ∈ O) (hdO : 2 * O.card = dd r)
    (hdi : 2 * (F.orb i).card = dd r)
    (triv : ∀ g ∈ F.GG, g i = i → ∀ x ∈ O, g x = x) :
    (r % 8 = 3 → (O.filter fun x => (F.B + F.C) x i ≠ 0).card ≤ 4) ∧
    (r % 8 = 5 → (O.filter fun x => (F.B + F.C) x i ≠ 0).card ≤ 2) := by
  set S := O.filter fun x => (F.B + F.C) x i ≠ 0 with hS
  let Th : ι → ι → ι → Prop := fun x j k => ∃ g ∈ F.GG, g x = j ∧ g i = k
  let X : S → Module.End ℚ (ι → ℚ) := fun x => L (mask (Th x.1) (F.B + F.C))
  have hac : F.AC (F.B + F.C) := AC.add F.acAB F.acAC
  have hTh : ∀ x l j k, Th x (F.pi l j) (F.pi l k) ↔ Th x j k := by
    intro x l j k
    constructor
    · rintro ⟨g, hg, h1, h2⟩
      refine ⟨F.sigP l * g, mul_mem (sigP_mem l) hg, ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, h1, sigP_apply, F.pi_pi]
      · rw [Equiv.Perm.mul_apply, h2, sigP_apply, F.pi_pi]
    · rintro ⟨g, hg, h1, h2⟩
      refine ⟨F.sigP l * g, mul_mem (sigP_mem l) hg, ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, h1, sigP_apply]
      · rw [Equiv.Perm.mul_apply, h2, sigP_apply]
  have hXa : ∀ x, ∀ l < r, X x * F.Acl l = -(F.Acl l * X x) := fun x =>
    (hac.mask (hTh x.1)).acl
  have hXU : ∀ x, ∀ v ∈ supSp (F.orb i), X x v ∈ supSp O := by
    intro x
    apply L_supSp
    intro j hj k _
    apply mask_neg
    rintro ⟨g, hg, h1, -⟩
    apply hj
    rw [← h1, closed_g hO hg]
    exact (Finset.mem_filter.1 x.2).1
  have hind : ∀ c : S → ℚ, (∀ u ∈ supSp (F.orb i), ∑ x, c x • X x u = 0) → c = 0 := by
    intro c hc
    funext x
    have h1 := congrFun (hc _ (single_mem_orb i)) x.1
    rw [Finset.sum_apply, Finset.sum_eq_single x] at h1
    · rw [Pi.smul_apply, L_single, mask_pos ⟨1, one_mem _, rfl, rfl⟩, Pi.zero_apply,
        smul_eq_mul] at h1
      refine (mul_eq_zero.1 h1).resolve_right ?_
      exact_mod_cast (Finset.mem_filter.1 x.2).2
    · intro y _ hy
      rw [Pi.smul_apply, L_single, mask_neg]
      · simp
      · rintro ⟨g, hg, h2, h3⟩
        apply hy
        apply Subtype.ext
        rw [← h2]
        exact (triv g hg h3 y.1 (Finset.mem_filter.1 y.2).1).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  have hU := F.stab_supSp hO
  have hU' := F.stab_supSp (S := F.orb i) fun l j => F.pi_mem_orb l
  have e1 : 2 * Module.finrank ℚ (supSp O) = dd r := by rw [finrank_supSp, hdO]
  have e2 : 2 * Module.finrank ℚ (supSp (F.orb i)) = dd r := by rw [finrank_supSp, hdi]
  constructor
  · intro h
    have := count_three hU hU' e1 e2 hXa hXU hind h F.acl_cl
    rwa [Fintype.card_coe] at this
  · intro h
    have := count_five hU hU' e1 e2 hXa hXU hind h F.acl_cl
    rwa [Fintype.card_coe] at this

/-- for `r % 8 = 3` a matrix that anticommutes with the `A i` is `0` between coordinates of one orbit
with `d / 2` elements -/
lemma orb_zero (hr : r % 8 = 3) {i : ι} (hdi : 2 * (F.orb i).card = dd r) {X : Matrix ι ι ℤ}
    (hX : F.AC X) {j : ι} (hj : j ∈ F.orb i) : X j i = 0 := by
  have hm : F.AC (mask (fun j k => j ∈ F.orb i ∧ k ∈ F.orb i) X) :=
    hX.mask fun l j k => by rw [F.pi_mem_orb, F.pi_mem_orb]
  have h := anti_zero hr F.acl_cl (F.stab_supSp (S := F.orb i) fun l j => F.pi_mem_orb l)
    (by rw [finrank_supSp, hdi]) (X := L (mask (fun j k => j ∈ F.orb i ∧ k ∈ F.orb i) X))
    (L_supSp fun a ha k _ => mask_neg fun h => ha h.1) hm.acl _ (single_mem_orb i)
  have h1 := congrFun h j
  rw [L_single, mask_pos (P := fun j k => j ∈ F.orb i ∧ k ∈ F.orb i) ⟨hj, F.self_mem_orb i⟩,
    Pi.zero_apply] at h1
  exact_mod_cast h1

/-- the complement of an orbit with `d / 2` elements is an orbit -/
lemma orb_compl (hr : r % 8 = 3 ∨ r % 8 = 5) (hd : Fintype.card ι = dd r) {i : ι}
    (hdi : 2 * (F.orb i).card = dd r) {x : ι} (hx : x ∉ F.orb i) : F.orb x = (F.orb i)ᶜ := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rw [Finset.mem_compl]
    intro hy'
    obtain ⟨g, hg, rfl⟩ := F.mem_orb.1 hy
    exact hx ((F.g_mem_orb hg).1 hy')
  · rw [Finset.card_compl, hd]
    have h1 := F.dd_dvd_card_two (S := F.orb x) hr fun l j => F.pi_mem_orb l
    have h2 : 0 < (F.orb x).card := Finset.card_pos.2 ⟨x, F.self_mem_orb x⟩
    have h3 := Nat.le_of_dvd (by omega) h1
    omega

theorem col_facts (hr : r % 8 = 3 ∨ r % 8 = 5) (hd : Fintype.card ι = dd r) (i : ι)
    (hdi : 2 * (F.orb i).card = dd r) :
    r % 8 = 5 ∧ ((F.orb i).filter fun x => F.C x i ≠ 0).card = 1 ∧
      ((F.orb i).filter fun x => F.B x i ≠ 0).card = 0 := by
  have hdO : 2 * ((F.orb i)ᶜ).card = dd r := by
    rw [Finset.card_compl, hd]; omega
  have hOc : ∀ l, ∀ j, F.pi l j ∈ (F.orb i)ᶜ ↔ j ∈ (F.orb i)ᶜ := by
    intro l j
    rw [Finset.mem_compl, Finset.mem_compl, F.pi_mem_orb]
  -- the number of nonzero entries of `B + C` in a set of rows
  have split : ∀ O : Finset ι, (O.filter fun x => (F.B + F.C) x i ≠ 0).card =
      (O.filter fun x => F.B x i ≠ 0).card + (O.filter fun x => F.C x i ≠ 0).card := by
    intro O
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_union, BC_ne_zero]
      tauto
    · rw [Finset.disjoint_filter]
      intro x _ h1 h2
      rcases F.dBC x i with h | h
      · exact h1 h
      · exact h2 h
  have parts : ∀ {X : Matrix ι ι ℤ} (_ : Xᵀ = -X), ((F.orb i).filter fun x => X x i ≠ 0).card +
      (((F.orb i)ᶜ).filter fun x => X x i ≠ 0).card = (rowS X i).card := by
    intro X hs
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_compl, mem_rowS,
        skew_ne_zero_iff hs i x]
      tauto
    · exact Finset.disjoint_filter_filter (Finset.disjoint_left.2 fun x h1 h2 =>
        (Finset.mem_compl.1 h2) h1)
  have pB := parts F.skB
  have pC := parts F.skC
  rw [F.card_rowB] at pB
  rw [F.card_rowC] at pC
  have cnt1 := col_count (O := F.orb i) (fun l j => F.pi_mem_orb l) hdi hdi (by
    intro g hg hgi x hx
    obtain ⟨t, ht, rfl⟩ := F.mem_orb.1 hx
    rw [g_comm hg ht, hgi])
  rw [split] at cnt1
  have zero3 : r % 8 = 3 → ∀ {X : Matrix ι ι ℤ}, F.AC X →
      ((F.orb i).filter fun x => X x i ≠ 0).card = 0 := by
    intro h3 X hX
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx h
    exact h (orb_zero h3 hdi hX hx)
  by_cases triv : ∀ g ∈ F.GG, g i = i → ∀ x ∈ (F.orb i)ᶜ, g x = x
  · exfalso
    have cnt2 := col_count hOc hdO hdi triv
    rw [split] at cnt2
    rcases hr with h3 | h5
    · have h1 := cnt2.1 h3
      have h2 := zero3 h3 (X := F.B) F.acAB
      have h4 := zero3 h3 (X := F.C) F.acAC
      omega
    · have h1 := cnt2.2 h5
      have h2 := cnt1.2 h5
      omega
  · push Not at triv
    obtain ⟨g, hg, hgi, x0, hx0, hgx⟩ := triv
    have hfree : ∀ x ∈ (F.orb i)ᶜ, g x ≠ x := by
      intro x hx h
      rw [← orb_compl hr hd hdi (Finset.mem_compl.1 hx0)] at hx
      obtain ⟨t, ht, rfl⟩ := F.mem_orb.1 hx
      rw [g_comm hg ht] at h
      exact hgx (t.injective h)
    have hev : ∀ {X : Matrix ι ι ℤ}, F.AC X →
        Even (((F.orb i)ᶜ).filter fun x => X x i ≠ 0).card := by
      intro X hX
      refine even_of_invol g (fun x hx => ?_) (g_g hg) (fun x hx => hfree x (Finset.mem_filter.1 hx).1)
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨(closed_g hOc hg x).2 hx.1, ?_⟩
      have := (hX.inv.g hg x i).2 hx.2
      rwa [hgi] at this
    obtain ⟨b, hb⟩ := hev (X := F.B) F.acAB
    obtain ⟨c, hc⟩ := hev (X := F.C) F.acAC
    rcases hr with h3 | h5
    · have h4 := zero3 h3 (X := F.C) F.acAC
      omega
    · have h2 := cnt1.2 h5
      refine ⟨h5, ?_, ?_⟩ <;> omega

end

end MList

end OD4.Cell
