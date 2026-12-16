import OD2.Cycle

/-!
# The numbers c(O,O') (the orbit lemma)

`cnt j S` is the number of nonzero entries of `C` in the row `j` and the columns of `S`;
`Orbs` is the set of the orbits; `D O O'` is the number of nonzero entries of `C` in the rows
of `O` and the columns of `O'`, and `cO O O' = D O O' / |O|`, which is `cnt j O'` for every
`j ∈ O` (the orbit lemma, part (b)). We prove the facts `H0`, `H1`, `H2`, `H3`, `H4`, `H6` of the
abstract count (`OD2/Count.lean`).
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace OD2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Fam

variable {t : ℕ} (F : Fam ι t)

/-- the number of nonzero entries of `C` in the row `j` and the columns of `S` -/
def cnt (j : ι) (S : Finset ι) : ℕ := (S.filter fun l => F.C j l ≠ 0).card

/-- the set of the orbits -/
noncomputable def Orbs : Finset (Finset ι) := univ.image F.orb

/-- the number of nonzero entries of `C` in the rows of `O` and the columns of `O'` -/
def D (O O' : Finset ι) : ℕ := ∑ j ∈ O, F.cnt j O'

/-- the number `c(O,O')` -/
def cO (O O' : Finset ι) : ℕ := F.D O O' / O.card

lemma mem_Orbs {O : Finset ι} : O ∈ F.Orbs ↔ ∃ j, F.orb j = O := by simp [Orbs]

lemma orb_mem_Orbs (j : ι) : F.orb j ∈ F.Orbs := F.mem_Orbs.2 ⟨j, rfl⟩

lemma mem_of_Orbs {O : Finset ι} (hO : O ∈ F.Orbs) {j : ι} : j ∈ O ↔ F.orb j = O := by
  obtain ⟨x, rfl⟩ := F.mem_Orbs.1 hO
  constructor
  · intro h; exact F.orb_eq_of_mem h
  · intro h; rw [← h]; exact F.self_mem_orb j

lemma exists_mem_Orbs {O : Finset ι} (hO : O ∈ F.Orbs) : ∃ j, j ∈ O := by
  obtain ⟨x, rfl⟩ := F.mem_Orbs.1 hO
  exact ⟨x, F.self_mem_orb x⟩

lemma card_Orbs_mem {O : Finset ι} (hO : O ∈ F.Orbs) : O.card = 8 ∨ O.card = 16 := by
  obtain ⟨x, rfl⟩ := F.mem_Orbs.1 hO
  exact F.card_orb x

lemma act_mem_iff {O : Finset ι} (hO : O ∈ F.Orbs) (g : Fin 4 → ZMod 2) (l : ι) :
    F.act g l ∈ O ↔ l ∈ O := by
  obtain ⟨x, rfl⟩ := F.mem_Orbs.1 hO
  exact F.act_mem_orb_iff g x l

lemma same_orbit {O : Finset ι} (hO : O ∈ F.Orbs) {j j' : ι} (hj : j ∈ O) (hj' : j' ∈ O) :
    j' ∈ F.orb j := by
  rw [(F.mem_of_Orbs hO).1 hj]; exact hj'

lemma Orbs_eq_of_mem {O O' : Finset ι} (hO : O ∈ F.Orbs) (hO' : O' ∈ F.Orbs) {j : ι}
    (hj : j ∈ O) (hj' : j ∈ O') : O = O' := by
  rw [← (F.mem_of_Orbs hO).1 hj, ← (F.mem_of_Orbs hO').1 hj']

/-- The orbits divide the coordinates. -/
lemma sum_Orbs {M : Type*} [AddCommMonoid M] (f : ι → M) :
    ∑ j, f j = ∑ O ∈ F.Orbs, ∑ j ∈ O, f j := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := F.Orbs) (g := F.orb)
    (fun j _ => F.orb_mem_Orbs j) f]
  refine sum_congr rfl fun O hO => ?_
  apply sum_congr _ (fun _ _ => rfl)
  ext j
  simp [F.mem_of_Orbs hO]

/-! ## The orbit lemma, part (b) -/

lemma cnt_act {O' : Finset ι} (hO' : O' ∈ F.Orbs) (g : Fin 4 → ZMod 2) (j : ι) :
    F.cnt (F.act g j) O' = F.cnt j O' := by
  unfold cnt
  have : (O'.filter fun l => F.C (F.act g j) l ≠ 0) =
      (O'.filter fun l => F.C j l ≠ 0).image (F.act g) := by
    ext m
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hm, hc⟩
      refine ⟨F.act g m, ⟨(F.act_mem_iff hO' g m).2 hm, ?_⟩, F.act_act_self g m⟩
      rw [← F.supp_act F.antiAC g j (F.act g m), F.act_act_self]
      exact hc
    · rintro ⟨l, ⟨hl, hc⟩, rfl⟩
      exact ⟨(F.act_mem_iff hO' g l).2 hl, (F.supp_act F.antiAC g j l).2 hc⟩
  rw [this, card_image_of_injective _ (F.act g).injective]

lemma cnt_eq_of_mem {O O' : Finset ι} (hO : O ∈ F.Orbs) (hO' : O' ∈ F.Orbs) {j j' : ι}
    (hj : j ∈ O) (hj' : j' ∈ O) : F.cnt j' O' = F.cnt j O' := by
  obtain ⟨g, rfl⟩ := F.mem_orb.1 (F.same_orbit hO hj hj')
  exact F.cnt_act hO' g j

lemma D_eq {O O' : Finset ι} (hO : O ∈ F.Orbs) (hO' : O' ∈ F.Orbs) {j : ι} (hj : j ∈ O) :
    F.D O O' = O.card * F.cnt j O' := by
  unfold D
  exact sum_const_nat fun j' hj' => F.cnt_eq_of_mem hO hO' hj hj'

lemma cO_eq {O O' : Finset ι} (hO : O ∈ F.Orbs) (hO' : O' ∈ F.Orbs) {j : ι} (hj : j ∈ O) :
    F.cO O O' = F.cnt j O' := by
  unfold cO
  rw [F.D_eq hO hO' hj]
  exact Nat.mul_div_cancel_left _ (card_pos.2 ⟨j, hj⟩)

lemma D_eq_cO {O O' : Finset ι} (hO : O ∈ F.Orbs) (hO' : O' ∈ F.Orbs) :
    F.D O O' = O.card * F.cO O O' := by
  obtain ⟨j, hj⟩ := F.exists_mem_Orbs hO
  rw [F.D_eq hO hO' hj, F.cO_eq hO hO' hj]

lemma cnt_eq_sum (j : ι) (S : Finset ι) :
    F.cnt j S = ∑ l ∈ S, if F.C j l ≠ 0 then 1 else 0 := by
  unfold cnt; rw [card_filter]

lemma D_symm (O O' : Finset ι) : F.D O O' = F.D O' O := by
  unfold D
  simp only [cnt_eq_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
  by_cases h : F.C j l = 0
  · have : F.C l j = 0 := by rw [skew_apply F.skewC j l, h, neg_zero]
    simp [h, this]
  · have : F.C l j ≠ 0 := (skew_ne_zero F.skewC).2 h
    simp [h, this]

/-- H1: `c(O,O') |O| = c(O',O) |O'|` -/
lemma H1 {O O' : Finset ι} (hO : O ∈ F.Orbs) (hO' : O' ∈ F.Orbs) :
    O.card * F.cO O O' = O'.card * F.cO O' O := by
  rw [← F.D_eq_cO hO hO', ← F.D_eq_cO hO' hO, F.D_symm]

/-- H2: the numbers `c(O,O')` of a row add up to `t` -/
lemma H2 {O : Finset ι} (hO : O ∈ F.Orbs) : ∑ O' ∈ F.Orbs, F.cO O O' = t := by
  obtain ⟨j, hj⟩ := F.exists_mem_Orbs hO
  rw [sum_congr rfl fun O' hO' => F.cO_eq hO hO' hj]
  simp only [cnt_eq_sum]
  rw [← F.sum_Orbs (fun l => if F.C j l ≠ 0 then 1 else 0), ← card_filter]
  exact F.card_row_C j

/-! ## The orbit lemma, part (c) and the analogous bound used in the pairing lemma -/

lemma cnt_add_le {j : ι} {S Z : Finset ι} (hZ : Z ⊆ S) (h0 : ∀ z ∈ Z, F.C j z = 0) :
    F.cnt j S + Z.card ≤ S.card := by
  have disj : Disjoint (S.filter fun l => F.C j l ≠ 0) Z :=
    disjoint_left.2 fun z hz hzZ => (mem_filter.1 hz).2 (h0 z hzZ)
  rw [cnt, ← card_union_of_disjoint disj]
  exact card_le_card (union_subset (filter_subset _ _) hZ)

/-- the positions of the nonzero entries of `I, A 0, ..., A 3` in the row `j` -/
noncomputable def Zset (j : ι) : Finset ι := insert j (univ.image fun i => F.pi i j)

lemma card_Zset (j : ι) : (F.Zset j).card = 5 := by
  unfold Zset
  rw [card_insert_of_notMem, card_image_of_injective]
  · simp
  · intro i l h
    by_contra hne
    exact F.pi_ne_pi hne j h
  · intro h
    obtain ⟨i, _, hi⟩ := mem_image.1 h
    exact F.pi_ne i j hi

lemma Zset_sub {O : Finset ι} (hO : O ∈ F.Orbs) {j : ι} (hj : j ∈ O) : F.Zset j ⊆ O := by
  intro z hz
  rw [Zset, mem_insert, mem_image] at hz
  rcases hz with rfl | ⟨i, _, rfl⟩
  · exact hj
  · rw [← (F.mem_of_Orbs hO).1 hj]; exact F.pi_mem_orb i j

lemma C_Zset {j z : ι} (hz : z ∈ F.Zset j) : F.C j z = 0 := by
  rw [Zset, mem_insert, mem_image] at hz
  rcases hz with rfl | ⟨i, _, rfl⟩
  · exact diag_zero_of_skew F.skewC z
  · rcases F.disjAC i j (F.pi i j) with h | h
    · exact absurd h (F.A_pi_ne i j)
    · exact h

/-- H4 (the orbit lemma, part (c)): `c(O,O) ≤ 3` if `|O| = 8` -/
lemma H4 {O : Finset ι} (hO : O ∈ F.Orbs) (h8 : O.card = 8) : F.cO O O ≤ 3 := by
  obtain ⟨j, hj⟩ := F.exists_mem_Orbs hO
  rw [F.cO_eq hO hO hj]
  have := F.cnt_add_le (F.Zset_sub hO hj) (fun z hz => F.C_Zset hz)
  rw [F.card_Zset, h8] at this
  omega

/-! ## The orbit lemma, part (a), second statement: the number of orbits with 8 elements is odd -/

lemma card_eq_sum_Orbs : Fintype.card ι = ∑ O ∈ F.Orbs, O.card := by
  rw [← card_univ, card_eq_sum_ones, F.sum_Orbs]
  simp

/-- H6 -/
lemma H6 (hn : Fintype.card ι % 16 = 8) : Odd (F.Orbs.filter fun O => O.card = 8).card := by
  have h1 := F.card_eq_sum_Orbs
  rw [← sum_filter_add_sum_filter_not F.Orbs (fun O => O.card = 8)] at h1
  have h2 : ∑ O ∈ F.Orbs.filter (fun O => O.card = 8), O.card =
      ∑ O ∈ F.Orbs.filter (fun O => O.card = 8), 8 :=
    sum_congr rfl fun O hO => (mem_filter.1 hO).2
  have h3 : ∑ O ∈ F.Orbs.filter (fun O => ¬ O.card = 8), O.card =
      ∑ O ∈ F.Orbs.filter (fun O => ¬ O.card = 8), 16 := by
    refine sum_congr rfl fun O hO => ?_
    obtain ⟨hO1, hO2⟩ := mem_filter.1 hO
    exact (F.card_Orbs_mem hO1).resolve_left hO2
  rw [h2, h3, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h1
  rw [Nat.odd_iff]
  omega

/-! ## H3: `C̄^2 = t I` read on the orbits -/

lemma castC (x y : ι) : ((F.C x y : ℤ) : ZMod 2) = if F.C x y ≠ 0 then 1 else 0 := by
  rcases F.entC x y with h | h | h <;> simp [h]

lemma H3z {O O'' : Finset ι} (hO : O ∈ F.Orbs) (hO'' : O'' ∈ F.Orbs) :
    ((∑ O' ∈ F.Orbs, F.cO O O' * F.cO O' O'' : ℕ) : ZMod 2) =
      ((if O = O'' then t else 0 : ℕ) : ZMod 2) := by
  obtain ⟨j, hj⟩ := F.exists_mem_Orbs hO
  -- the entries of C^2 = -t I modulo 2
  have hCC : ∀ l, ∑ m, ((F.C j m : ℤ) : ZMod 2) * ((F.C m l : ℤ) : ZMod 2) =
      if j = l then (t : ZMod 2) else 0 := by
    intro l
    have h := congrFun (congrFun F.sqC j) l
    rw [mul_apply, Matrix.smul_apply, one_apply] at h
    have h2 := congrArg (fun x : ℤ => (x : ZMod 2)) h
    simp only [Int.cast_sum, Int.cast_mul] at h2
    rw [h2]
    split_ifs <;> simp
  -- sum over the columns of O''
  have hsum : ∑ l ∈ O'', ∑ m, ((F.C j m : ℤ) : ZMod 2) * ((F.C m l : ℤ) : ZMod 2) =
      if O = O'' then (t : ZMod 2) else 0 := by
    rw [sum_congr rfl (fun l _ => hCC l), sum_ite_eq]
    by_cases h : O = O''
    · subst h; simp [hj]
    · have : j ∉ O'' := fun h' => h (F.Orbs_eq_of_mem hO hO'' hj h')
      simp [h, this]
  rw [sum_comm] at hsum
  simp_rw [← mul_sum] at hsum
  have hrow : ∀ m, ∑ l ∈ O'', ((F.C m l : ℤ) : ZMod 2) = (F.cnt m O'' : ZMod 2) := by
    intro m
    simp only [F.castC, cnt]
    rw [sum_boole]
  simp_rw [hrow] at hsum
  rw [F.sum_Orbs] at hsum
  have hblock : ∀ O' ∈ F.Orbs, ∑ m ∈ O', ((F.C j m : ℤ) : ZMod 2) * (F.cnt m O'' : ZMod 2) =
      ((F.cO O O' * F.cO O' O'' : ℕ) : ZMod 2) := by
    intro O' hO'
    rw [sum_congr rfl fun m hm => by rw [← F.cO_eq hO' hO'' hm], ← sum_mul, F.cO_eq hO hO' hj]
    simp only [F.castC]
    rw [sum_boole]
    push_cast
    rfl
  rw [sum_congr rfl hblock] at hsum
  push_cast at hsum ⊢
  exact hsum

/-- H3 in the integer form used by the abstract count -/
lemma H3 {O O'' : Finset ι} (hO : O ∈ F.Orbs) (hO'' : O'' ∈ F.Orbs) :
    (2 : ℤ) ∣ (∑ O' ∈ F.Orbs, (F.cO O O' : ℤ) * F.cO O' O'') -
      (if O = O'' then (t : ℤ) else 0) := by
  have h := F.H3z hO hO''
  have h2 : (((∑ O' ∈ F.Orbs, F.cO O O' * F.cO O' O'' : ℕ) : ℤ) : ZMod 2) =
      (((if O = O'' then t else 0 : ℕ) : ℤ) : ZMod 2) := by
    simpa using h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
  have := dvd_neg.mpr h2
  convert this using 1 <;> first | rfl | (push_cast; split_ifs <;> ring)

end Fam

end OD2
