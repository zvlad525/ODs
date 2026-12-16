import OD2.Star
import OD2.Frob

/-!
# The pairing lemma

The number of the orbits `O` with 8 elements and `c(O,O) ≥ 2` is even. These
orbits are paired by the fixed point free involution `O ↦ O*` if `O* ≠ O` and `O ↦ N(O)` if
`O* = O`; when `O* = O` and some `j ∈ O` has a neighbour in `O`, then `c(O,O) ≤ 1`.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace OD2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Fam

variable {t : ℕ} (F : Fam ι t)

/-- `O*`: the image of a set under `j ↦ star j` -/
noncomputable def starS (S : Finset ι) : Finset ι := S.image F.star

/-- `N(O)`: the union of the neighbourhoods -/
def NS (S : Finset ι) : Finset ι := S.biUnion F.Nb

lemma starS_orb (j : ι) : F.starS (F.orb j) = F.orb (F.star j) := by
  ext x
  simp only [starS, mem_image, F.mem_orb]
  constructor
  · rintro ⟨y, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, (F.star_act g j).symm⟩
  · rintro ⟨g, rfl⟩
    exact ⟨F.act g j, ⟨g, rfl⟩, F.star_act g j⟩

lemma starS_mem_Orbs {O : Finset ι} (hO : O ∈ F.Orbs) : F.starS O ∈ F.Orbs := by
  obtain ⟨j, rfl⟩ := F.mem_Orbs.1 hO
  rw [F.starS_orb]
  exact F.orb_mem_Orbs _

lemma card_starS (S : Finset ι) : (F.starS S).card = S.card :=
  card_image_of_injective _ F.star_injective

lemma starS_starS (S : Finset ι) : F.starS (F.starS S) = S := by
  ext x
  simp only [starS, mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    rw [F.star_star]; exact hz
  · intro hx
    exact ⟨F.star x, ⟨x, hx, rfl⟩, F.star_star x⟩

/-- `C_{O*}` and `C_O` have the same number of nonzero entries (from the star lemma). -/
lemma D_starS {O : Finset ι} (hO : O ∈ F.Orbs) : F.D (F.starS O) (F.starS O) = F.D O O := by
  unfold D starS
  simp only [cnt_eq_sum]
  have inj : Set.InjOn F.star (O : Set ι) := fun a _ b _ h => F.star_injective h
  rw [sum_image inj]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_image inj]
  refine sum_congr rfl fun l hl => ?_
  have key := F.C_star_iff (F.same_orbit hO hj hl)
  by_cases h : F.C j l = 0
  · have h' : F.C (F.star j) (F.star l) = 0 := by
      by_contra h'; exact (key.1 h') h
    simp [h, h']
  · simp [h, key.2 h]

/-- If `O* = O` and some `j ∈ O` has a neighbour in `O`, then `c(O,O) ≤ 1`. -/
lemma cO_le_one {O : Finset ι} (hO : O ∈ F.Orbs) (h8 : O.card = 8) (hst : F.starS O = O)
    {j k : ι} (hj : j ∈ O) (hk : k ∈ F.Nb j) (hkO : k ∈ O) : F.cO O O ≤ 1 := by
  rw [F.cO_eq hO hO hj]
  have hNj : F.Nb j ⊆ O := by
    rw [F.Nb_eq_pair hk]
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hkO
    · rw [← hst]; exact mem_image_of_mem _ hkO
  have hdisj : Disjoint (F.Zset j) (F.Nb j) := by
    rw [disjoint_left]
    intro z hz hzN
    rw [Zset, mem_insert, mem_image] at hz
    rcases hz with rfl | ⟨i, _, rfl⟩
    · exact F.not_mem_Nb_self z hzN
    · rcases F.disjAB i j (F.pi i j) with h | h
      · exact F.A_pi_ne i j h
      · exact F.mem_Nb.1 hzN h
  have hsub : F.Zset j ∪ F.Nb j ⊆ O := union_subset (F.Zset_sub hO hj) hNj
  have h0 : ∀ z ∈ F.Zset j ∪ F.Nb j, F.C j z = 0 := by
    intro z hz
    rcases mem_union.1 hz with h | h
    · exact F.C_Zset h
    · rcases F.disjBC j z with h' | h'
      · exact absurd h' (F.mem_Nb.1 h)
      · exact h'
  have := F.cnt_add_le hsub h0
  rw [card_union_of_disjoint hdisj, F.card_Zset, F.card_Nb, h8] at this
  omega

section NO

variable {F} {O : Finset ι} (hO : O ∈ F.Orbs) (h8 : O.card = 8) (hst : F.starS O = O)
  (hno : ∀ j ∈ O, ∀ k ∈ F.Nb j, k ∉ O)

include hst in
lemma NS_sub {k : ι} (hk : k ∈ F.NS O) : F.Nb k ⊆ O := by
  obtain ⟨j, hj, hkj⟩ := mem_biUnion.1 hk
  rw [F.Nb_of_mem hkj]
  intro x hx
  rw [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact hj
  · rw [← hst]; exact mem_image_of_mem _ hj

lemma Nb_sub_NS {j : ι} (hj : j ∈ O) : F.Nb j ⊆ F.NS O := fun _ hk => mem_biUnion.2 ⟨j, hj, hk⟩

include h8 hst in
lemma card_NS : (F.NS O).card = 8 := by
  have hsum1 : ∑ j ∈ O, (F.Nb j).card = 16 := by
    rw [sum_congr rfl (fun j _ => F.card_Nb j), sum_const, h8]; rfl
  have e1 : ∀ j ∈ O, (F.Nb j).card = ∑ k ∈ F.NS O, if k ∈ F.Nb j then 1 else 0 := by
    intro j hj
    rw [← card_filter]
    congr 1
    ext k
    simp only [mem_filter]
    constructor
    · intro h; exact ⟨Nb_sub_NS hj h, h⟩
    · intro h; exact h.2
  have e2 : ∀ k ∈ F.NS O, ∑ j ∈ O, (if k ∈ F.Nb j then 1 else 0) = 2 := by
    intro k hk
    rw [← card_filter]
    have : O.filter (fun j => k ∈ F.Nb j) = F.Nb k := by
      ext j
      simp only [mem_filter]
      constructor
      · rintro ⟨_, h⟩; exact F.mem_Nb_comm.1 h
      · intro h; exact ⟨NS_sub hst hk h, F.mem_Nb_comm.2 h⟩
    rw [this, F.card_Nb]
  rw [sum_congr rfl e1, sum_comm, sum_congr rfl e2, sum_const, smul_eq_mul] at hsum1
  omega

include hO h8 hst in
lemma NS_mem_Orbs : F.NS O ∈ F.Orbs := by
  obtain ⟨j0, hj0⟩ := F.exists_mem_Orbs hO
  obtain ⟨k0, hk0⟩ : (F.Nb j0).Nonempty := card_pos.1 (by rw [F.card_Nb]; norm_num)
  have hsub : F.orb k0 ⊆ F.NS O := by
    intro x hx
    obtain ⟨g, rfl⟩ := F.mem_orb.1 hx
    apply mem_biUnion.2
    refine ⟨F.act g j0, (F.act_mem_iff hO g j0).2 hj0, ?_⟩
    rw [F.Nb_act]
    exact mem_image_of_mem _ hk0
  have : F.orb k0 = F.NS O := by
    apply eq_of_subset_of_card_le hsub
    rw [card_NS h8 hst]
    exact F.eight_le_card_orb k0
  rw [← this]
  exact F.orb_mem_Orbs k0

lemma starS_NS : F.starS (F.NS O) = F.NS O := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
    obtain ⟨j, hj, hkj⟩ := mem_biUnion.1 hk
    exact mem_biUnion.2 ⟨j, hj, F.star_mem_Nb hkj⟩
  · rw [F.card_starS]

include hst in
lemma NS_NS : F.NS (F.NS O) = O := by
  ext j
  constructor
  · intro h
    obtain ⟨k, hk, hjk⟩ := mem_biUnion.1 h
    exact NS_sub hst hk hjk
  · intro hj
    obtain ⟨k, hk⟩ : (F.Nb j).Nonempty := card_pos.1 (by rw [F.card_Nb]; norm_num)
    exact mem_biUnion.2 ⟨k, Nb_sub_NS hj hk, F.mem_Nb_comm.1 hk⟩

include hO hno in
lemma NS_ne : F.NS O ≠ O := by
  intro h
  obtain ⟨j, hj⟩ := F.exists_mem_Orbs hO
  obtain ⟨k, hk⟩ : (F.Nb j).Nonempty := card_pos.1 (by rw [F.card_Nb]; norm_num)
  have : k ∈ O := by rw [← h]; exact Nb_sub_NS hj hk
  exact hno j hj k hk this

include hst in
lemma D_NS : F.D (F.NS O) (F.NS O) = F.D O O :=
  (F.D_eq_of_nb O (F.NS O) (fun _ hj => Nb_sub_NS hj) (fun _ hk => NS_sub hst hk)).symm

end NO

/-- The pairing lemma: the number of the orbits with 8 elements and `c(O,O) ≥ 2` is even. -/
theorem pairs_even : Even (F.Orbs.filter fun O => O.card = 8 ∧ 2 ≤ F.cO O O).card := by
  set P := F.Orbs.filter fun O => O.card = 8 ∧ 2 ≤ F.cO O O with hP
  have memP : ∀ {O}, O ∈ P ↔ O ∈ F.Orbs ∧ O.card = 8 ∧ 2 ≤ F.cO O O := by
    intro O; rw [hP, mem_filter]
  -- in the second case no coordinate of O has a neighbour in O
  have hno : ∀ {O}, O ∈ P → F.starS O = O → ∀ j ∈ O, ∀ k ∈ F.Nb j, k ∉ O := by
    intro O hOP hst j hj k hk hkO
    obtain ⟨hO, h8, h2⟩ := memP.1 hOP
    have := F.cO_le_one hO h8 hst hj hk hkO
    omega
  -- c(O,O) for sets of size 8 from D
  have cO_of_D : ∀ {O O' : Finset ι}, O ∈ F.Orbs → O' ∈ F.Orbs → O.card = 8 → O'.card = 8 →
      F.D O' O' = F.D O O → F.cO O' O' = F.cO O O := by
    intro O O' hO hO' h8 h8' hD
    rw [F.D_eq_cO hO hO, F.D_eq_cO hO' hO', h8, h8'] at hD
    omega
  let f : Finset ι → Finset ι := fun O => if F.starS O ≠ O then F.starS O else F.NS O
  have f_mem : ∀ O ∈ P, f O ∈ P := by
    intro O hOP
    obtain ⟨hO, h8, h2⟩ := memP.1 hOP
    by_cases hst : F.starS O ≠ O
    · simp only [f, if_pos hst]
      have hO' := F.starS_mem_Orbs hO
      have h8' : (F.starS O).card = 8 := by rw [F.card_starS, h8]
      refine memP.2 ⟨hO', h8', ?_⟩
      rw [cO_of_D hO hO' h8 h8' (F.D_starS hO)]
      exact h2
    · have hst' : F.starS O = O := not_not.1 hst
      simp only [f, if_neg hst]
      have hO' := NS_mem_Orbs hO h8 hst'
      have h8' := card_NS h8 hst'
      refine memP.2 ⟨hO', h8', ?_⟩
      rw [cO_of_D hO hO' h8 h8' (D_NS hst')]
      exact h2
  have f_ne : ∀ O ∈ P, f O ≠ O := by
    intro O hOP
    by_cases hst : F.starS O ≠ O
    · simp only [f, if_pos hst]; exact hst
    · have hst' : F.starS O = O := not_not.1 hst
      simp only [f, if_neg hst]
      exact NS_ne (memP.1 hOP).1 (hno hOP hst')
  have f_inv : ∀ O ∈ P, f (f O) = O := by
    intro O hOP
    by_cases hst : F.starS O ≠ O
    · have e : f O = F.starS O := by simp only [f, if_pos hst]
      rw [e]
      have : F.starS (F.starS O) ≠ F.starS O := by
        rw [F.starS_starS]; exact fun h => hst h.symm
      simp only [f, if_pos this, F.starS_starS]
    · have hst' : F.starS O = O := not_not.1 hst
      have e : f O = F.NS O := by simp only [f, if_neg hst]
      rw [e]
      have : ¬ F.starS (F.NS O) ≠ F.NS O := not_not.2 starS_NS
      simp only [f, if_neg this, NS_NS hst']
  have key : ∑ O ∈ P, (1 : ZMod 2) = 0 := by
    refine sum_involution (fun O _ => f O) ?_ ?_ ?_ ?_
    · intro O _; decide
    · intro O hO _; exact f_ne O hO
    · intro O hO; exact f_mem O hO
    · intro O hO; exact f_inv O hO
  rw [sum_const, nsmul_eq_mul, mul_one] at key
  exact (ZMod.natCast_eq_zero_iff_even).1 key

end Fam

end OD2
