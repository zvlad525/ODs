import OD4.FiveQ.Family
import OD4.FiveQ.Count

/-!
# The pairing lemma and the main theorem for families

The number of the orbits `O` with `8 * 16^q` elements and `c(O,O) ≥ 2` is even: they are paired by
`O ↦ O*` if `O* ≠ O` and by `O ↦ N(O)` if `O* = O`. With the orbit count this gives
`t ≡ 0` or `1 (mod 4)` (`Fam5.main`).
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace OD4.FiveQ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Fam5

variable {q t : ℕ} (F : Fam5 ι q t)

/-- In a row `j` of an orbit `O` of the smallest size, `B` and `C` together have at most three nonzero
entries in the columns of `O`. -/
lemma cnt_add_le_three {O : Finset ι} (hO : O ∈ F.Orbs) (h8 : O.card = 8 * 16 ^ q) {j : ι}
    (hj : j ∈ O) : (O.filter fun l => F.B j l ≠ 0).card + F.fam4.cnt j O ≤ 3 := by
  have hOj := (F.mem_of_Orbs hO).1 hj
  subst hOj
  have h := free_le_three F.toAFam j h8 F.entB F.skewB F.antiAB F.entC F.skewC F.antiAC
  rw [filter_or, card_union_of_disjoint] at h
  · exact h
  · rw [disjoint_left]
    intro l h1 h2
    rcases F.disjBC j l with h' | h'
    · exact (mem_filter.1 h1).2 h'
    · exact (mem_filter.1 h2).2 h'

/-- H4: `c(O,O) ≤ 3` for an orbit of the smallest size. -/
lemma H4 {O : Finset ι} (hO : O ∈ F.Orbs) (h8 : O.card = 8 * 16 ^ q) : F.fam4.cO O O ≤ 3 := by
  obtain ⟨j, hj⟩ := F.exists_mem_Orbs hO
  rw [F.cO_eq hO hO hj]
  have := F.cnt_add_le_three hO h8 hj
  omega

/-- If `O* = O` and some `j ∈ O` has a neighbour in `O`, then `c(O,O) ≤ 1`. -/
lemma cO_le_one {O : Finset ι} (hO : O ∈ F.Orbs) (h8 : O.card = 8 * 16 ^ q)
    (hst : F.fam4.starS O = O) {j k : ι} (hj : j ∈ O) (hk : k ∈ F.fam4.Nb j) (hkO : k ∈ O) :
    F.fam4.cO O O ≤ 1 := by
  rw [F.cO_eq hO hO hj]
  have hNj : F.fam4.Nb j ⊆ O.filter fun l => F.B j l ≠ 0 := by
    intro x hx
    refine mem_filter.2 ⟨?_, F.mem_Nb.1 hx⟩
    rw [F.fam4.Nb_eq_pair hk, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hkO
    · rw [← hst]; exact mem_image_of_mem _ hkO
  have h2 := card_le_card hNj
  rw [F.fam4.card_Nb] at h2
  have := F.cnt_add_le_three hO h8 hj
  omega

lemma starS_orb (j : ι) : F.fam4.starS (F.orb j) = F.orb (F.fam4.star j) := by
  ext x
  simp only [OD2.Fam.starS, mem_image, F.mem_orb]
  constructor
  · rintro ⟨y, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨g, hg, (F.star_act hg j).symm⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g j, ⟨g, hg, rfl⟩, F.star_act hg j⟩

lemma starS_mem_Orbs {O : Finset ι} (hO : O ∈ F.Orbs) : F.fam4.starS O ∈ F.Orbs := by
  obtain ⟨j, rfl⟩ := F.mem_Orbs.1 hO
  rw [F.starS_orb]
  exact F.orb_mem_Orbs _

/-- `C_{O*}` and `C_O` have the same number of nonzero entries (from the star lemma). -/
lemma D_starS {O : Finset ι} (hO : O ∈ F.Orbs) :
    F.fam4.D (F.fam4.starS O) (F.fam4.starS O) = F.fam4.D O O := by
  unfold OD2.Fam.D OD2.Fam.starS
  simp only [OD2.Fam.cnt_eq_sum]
  have inj : Set.InjOn F.fam4.star (O : Set ι) := fun a _ b _ h => F.fam4.star_injective h
  rw [sum_image inj]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_image inj]
  refine sum_congr rfl fun l hl => ?_
  have key : F.fam4.C (F.fam4.star j) (F.fam4.star l) ≠ 0 ↔ F.fam4.C j l ≠ 0 :=
    F.C_star_iff (F.same_orbit hO hj hl)
  by_cases h : F.fam4.C j l = 0
  · have h' : F.fam4.C (F.fam4.star j) (F.fam4.star l) = 0 := by
      by_contra h'; exact (key.1 h') h
    simp [h, h']
  · simp [h, key.2 h]

section NO

variable {F} {O : Finset ι} (hO : O ∈ F.Orbs) (h8 : O.card = 8 * 16 ^ q)
  (hst : F.fam4.starS O = O) (hno : ∀ j ∈ O, ∀ k ∈ F.fam4.Nb j, k ∉ O)

include h8 hst in
lemma card_NS : (F.fam4.NS O).card = 8 * 16 ^ q := by
  have hsum1 : ∑ j ∈ O, (F.fam4.Nb j).card = (8 * 16 ^ q) * 2 := by
    rw [sum_congr rfl (fun j _ => F.fam4.card_Nb j), sum_const, h8, smul_eq_mul]
  have e1 : ∀ j ∈ O, (F.fam4.Nb j).card = ∑ k ∈ F.fam4.NS O, if k ∈ F.fam4.Nb j then 1 else 0 := by
    intro j hj
    rw [← card_filter]
    congr 1
    ext k
    simp only [mem_filter]
    constructor
    · intro h; exact ⟨OD2.Fam.Nb_sub_NS hj h, h⟩
    · intro h; exact h.2
  have e2 : ∀ k ∈ F.fam4.NS O, ∑ j ∈ O, (if k ∈ F.fam4.Nb j then 1 else 0) = 2 := by
    intro k hk
    rw [← card_filter]
    have : O.filter (fun j => k ∈ F.fam4.Nb j) = F.fam4.Nb k := by
      ext j
      simp only [mem_filter]
      constructor
      · rintro ⟨_, h⟩; exact F.fam4.mem_Nb_comm.1 h
      · intro h; exact ⟨OD2.Fam.NS_sub hst hk h, F.fam4.mem_Nb_comm.2 h⟩
    rw [this, F.fam4.card_Nb]
  rw [sum_congr rfl e1, sum_comm, sum_congr rfl e2, sum_const, smul_eq_mul] at hsum1
  omega

include hO h8 hst in
lemma NS_mem_Orbs : F.fam4.NS O ∈ F.Orbs := by
  obtain ⟨j0, hj0⟩ := F.exists_mem_Orbs hO
  obtain ⟨k0, hk0⟩ : (F.fam4.Nb j0).Nonempty := card_pos.1 (by rw [F.fam4.card_Nb]; norm_num)
  have hsub : F.orb k0 ⊆ F.fam4.NS O := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := F.mem_orb.1 hx
    apply mem_biUnion.2
    refine ⟨g j0, (F.act_mem_iff hO hg j0).2 hj0, ?_⟩
    rw [F.Nb_act hg]
    exact mem_image_of_mem _ hk0
  have : F.orb k0 = F.fam4.NS O := by
    apply eq_of_subset_of_card_le hsub
    rw [card_NS h8 hst]
    exact F.le_card_orb k0
  rw [← this]
  exact F.orb_mem_Orbs k0

include hO hno in
lemma NS_ne : F.fam4.NS O ≠ O := by
  intro h
  obtain ⟨j, hj⟩ := F.exists_mem_Orbs hO
  obtain ⟨k, hk⟩ : (F.fam4.Nb j).Nonempty := card_pos.1 (by rw [F.fam4.card_Nb]; norm_num)
  have : k ∈ O := by rw [← h]; exact OD2.Fam.Nb_sub_NS hj hk
  exact hno j hj k hk this

end NO

/-- H5, the pairing lemma: the number of the orbits with `8 * 16^q` elements and `c(O,O) ≥ 2` is
even. -/
theorem pairs_even :
    Even (F.Orbs.filter fun O => O.card = 8 * 16 ^ q ∧ 2 ≤ F.fam4.cO O O).card := by
  have hD : 0 < 8 * 16 ^ q := by positivity
  set P := F.Orbs.filter fun O => O.card = 8 * 16 ^ q ∧ 2 ≤ F.fam4.cO O O with hP
  have memP : ∀ {O}, O ∈ P ↔ O ∈ F.Orbs ∧ O.card = 8 * 16 ^ q ∧ 2 ≤ F.fam4.cO O O := by
    intro O; rw [hP, mem_filter]
  -- in the second case no coordinate of O has a neighbour in O
  have hno : ∀ {O}, O ∈ P → F.fam4.starS O = O → ∀ j ∈ O, ∀ k ∈ F.fam4.Nb j, k ∉ O := by
    intro O hOP hst j hj k hk hkO
    obtain ⟨hO, h8, h2⟩ := memP.1 hOP
    have := F.cO_le_one hO h8 hst hj hk hkO
    omega
  -- c(O,O) for sets of size 8 * 16^q from D
  have cO_of_D : ∀ {O O' : Finset ι}, O ∈ F.Orbs → O' ∈ F.Orbs → O.card = 8 * 16 ^ q →
      O'.card = 8 * 16 ^ q → F.fam4.D O' O' = F.fam4.D O O → F.fam4.cO O' O' = F.fam4.cO O O := by
    intro O O' hO hO' h8 h8' hDD
    rw [F.D_eq_cO hO hO, F.D_eq_cO hO' hO', h8, h8'] at hDD
    exact Nat.eq_of_mul_eq_mul_left hD hDD
  let f : Finset ι → Finset ι :=
    fun O => if F.fam4.starS O ≠ O then F.fam4.starS O else F.fam4.NS O
  have f_mem : ∀ O ∈ P, f O ∈ P := by
    intro O hOP
    obtain ⟨hO, h8, h2⟩ := memP.1 hOP
    by_cases hst : F.fam4.starS O ≠ O
    · simp only [f, if_pos hst]
      have hO' := F.starS_mem_Orbs hO
      have h8' : (F.fam4.starS O).card = 8 * 16 ^ q := by rw [F.fam4.card_starS, h8]
      refine memP.2 ⟨hO', h8', ?_⟩
      rw [cO_of_D hO hO' h8 h8' (F.D_starS hO)]
      exact h2
    · have hst' : F.fam4.starS O = O := not_not.1 hst
      simp only [f, if_neg hst]
      have hO' := NS_mem_Orbs hO h8 hst'
      have h8' := card_NS h8 hst'
      refine memP.2 ⟨hO', h8', ?_⟩
      rw [cO_of_D hO hO' h8 h8' (OD2.Fam.D_NS hst')]
      exact h2
  have f_ne : ∀ O ∈ P, f O ≠ O := by
    intro O hOP
    by_cases hst : F.fam4.starS O ≠ O
    · simp only [f, if_pos hst]; exact hst
    · have hst' : F.fam4.starS O = O := not_not.1 hst
      simp only [f, if_neg hst]
      exact NS_ne (memP.1 hOP).1 (hno hOP hst')
  have f_inv : ∀ O ∈ P, f (f O) = O := by
    intro O hOP
    by_cases hst : F.fam4.starS O ≠ O
    · have e : f O = F.fam4.starS O := by simp only [f, if_pos hst]
      rw [e]
      have : F.fam4.starS (F.fam4.starS O) ≠ F.fam4.starS O := by
        rw [F.fam4.starS_starS]; exact fun h => hst h.symm
      simp only [f, if_pos this, F.fam4.starS_starS]
    · have hst' : F.fam4.starS O = O := not_not.1 hst
      have e : f O = F.fam4.NS O := by simp only [f, if_neg hst]
      rw [e]
      have : ¬ F.fam4.starS (F.fam4.NS O) ≠ F.fam4.NS O := not_not.2 OD2.Fam.starS_NS
      simp only [f, if_neg this, OD2.Fam.NS_NS hst']
  have key : ∑ O ∈ P, (1 : ZMod 2) = 0 := by
    refine sum_involution (fun O _ => f O) ?_ ?_ ?_ ?_
    · intro O _; decide
    · intro O hO _; exact f_ne O hO
    · intro O hO; exact f_mem O hO
    · intro O hO; exact f_inv O hO
  rw [sum_const, nsmul_eq_mul, mul_one] at key
  exact (ZMod.natCast_eq_zero_iff_even).1 key

include F in
/-- A family of order `8 * 16^q * k`, `k` odd, has `t ≡ 0` or `1 (mod 4)`. -/
theorem main {k : ℕ} (hn : Fintype.card ι = 8 * 16 ^ q * k) (hk : Odd k) :
    t % 4 = 0 ∨ t % 4 = 1 :=
  count_general F.Orbs Finset.card F.fam4.cO (8 * 16 ^ q) t (by positivity)
    (fun _ hO => F.card_Orbs_mem hO)
    (fun _ hO _ hO' => F.H1 hO hO')
    (fun _ hO => F.H2 hO)
    (fun _ hO _ hO'' => F.H3 hO hO'')
    (fun _ hO h8 => F.H4 hO h8)
    F.pairs_even
    (F.H6 hn hk)

end Fam5

end OD4.FiveQ
