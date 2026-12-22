import OD2.Pairs
import OD4.FiveQ.Part

/-!
# The family `A_1, ..., A_(8q+4), B, C`, its orbits and the numbers `c(O,O')`

`Fam5 ι q t` has `8q+4` matrices of weight 1, a matrix `B` of weight 2 and a matrix `C` of weight `t`.
With the first four of the `A i` only it is a family `OD2.Fam` (`fam4`), so everything about the
four-cycles of `B` (`Nb`, `star`, the identity `B C Bᵀ = -2 C`) and the numbers `cnt`, `D`, `cO` is taken
from there. Here these objects are combined with the group `G` of all `8q+4` involutions: `Nb` and
`star` are equivariant, and the numbers `c(O,O')` satisfy the hypotheses of the orbit count.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace OD4.FiveQ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Fam5 (ι : Type*) [Fintype ι] [DecidableEq ι] (q t : ℕ) extends AFam ι (8 * q + 4) where
  B : Matrix ι ι ℤ
  C : Matrix ι ι ℤ
  entB : ∀ j k, B j k = 0 ∨ B j k = 1 ∨ B j k = -1
  entC : ∀ j k, C j k = 0 ∨ C j k = 1 ∨ C j k = -1
  skewB : Bᵀ = -B
  skewC : Cᵀ = -C
  sqB : B * B = (-2 : ℤ) • (1 : Matrix ι ι ℤ)
  sqC : C * C = (-(t : ℤ)) • (1 : Matrix ι ι ℤ)
  antiAB : ∀ i, A i * B = -(B * A i)
  antiAC : ∀ i, A i * C = -(C * A i)
  antiBC : B * C = -(C * B)
  disjAA : ∀ i i', i ≠ i' → ∀ j k, A i j k = 0 ∨ A i' j k = 0
  disjAB : ∀ i j k, A i j k = 0 ∨ B j k = 0
  disjAC : ∀ i j k, A i j k = 0 ∨ C j k = 0
  disjBC : ∀ j k, B j k = 0 ∨ C j k = 0

namespace Fam5

variable {q t : ℕ} (F : Fam5 ι q t)

/-- the family with the first four of the matrices `A i` -/
def fam4 : OD2.Fam ι t where
  A i := F.A (Fin.castLE (by omega) i)
  B := F.B
  C := F.C
  entA i := F.entA _
  entB := F.entB
  entC := F.entC
  skewA i := F.skewA _
  skewB := F.skewB
  skewC := F.skewC
  sqA i := F.sqA _
  sqB := F.sqB
  sqC := F.sqC
  antiAA i i' h := F.antiAA _ _ (fun e => h (Fin.castLE_injective _ e))
  antiAB i := F.antiAB _
  antiAC i := F.antiAC _
  antiBC := F.antiBC
  disjAA i i' h := F.disjAA _ _ (fun e => h (Fin.castLE_injective _ e))
  disjAB i := F.disjAB _
  disjAC i := F.disjAC _
  disjBC := F.disjBC

/-! ## The four-cycles and the group -/

lemma mem_Nb {j k : ι} : k ∈ F.fam4.Nb j ↔ F.B j k ≠ 0 := F.fam4.mem_Nb

lemma Nb_act {g : Equiv.Perm ι} (hg : g ∈ F.G) (j : ι) :
    F.fam4.Nb (g j) = (F.fam4.Nb j).image g := by
  ext k
  rw [mem_image]
  constructor
  · intro hk
    refine ⟨g k, ?_, F.G_app_app hg k⟩
    rw [F.mem_Nb] at hk ⊢
    rw [← F.supp_act F.antiAB hg, F.G_app_app hg]
    exact hk
  · rintro ⟨k', hk', rfl⟩
    rw [F.mem_Nb] at hk' ⊢
    exact (F.supp_act F.antiAB hg j k').2 hk'

lemma star_act {g : Equiv.Perm ι} (hg : g ∈ F.G) (j : ι) :
    F.fam4.star (g j) = g (F.fam4.star j) := by
  symm
  apply F.fam4.eq_star
  · intro h
    exact F.fam4.star_ne j (g.injective h)
  · rw [F.Nb_act hg, F.Nb_act hg, F.fam4.Nb_star]

/-- The star lemma for the group `G`: if `l` lies in the orbit of `j`, then `C (star j) (star l) ≠ 0`
exactly when `C j l ≠ 0`. -/
theorem C_star_iff {j l : ι} (hl : l ∈ F.orb j) :
    F.C (F.fam4.star j) (F.fam4.star l) ≠ 0 ↔ F.C j l ≠ 0 := by
  obtain ⟨g, hg, rfl⟩ := F.mem_orb.1 hl
  obtain ⟨k1, k2, hk12, hN⟩ := card_eq_two.1 (F.fam4.card_Nb j)
  have hd12 : g k1 ≠ g k2 := fun h => hk12 (g.injective h)
  have hNl : F.fam4.Nb (g j) = {g k1, g k2} := by
    rw [F.Nb_act hg, hN, image_insert, image_singleton]
  have hNj' : F.fam4.Nb (F.fam4.star j) = {k1, k2} := by rw [F.fam4.Nb_star, hN]
  have hNl' : F.fam4.Nb (F.fam4.star (g j)) = {g k1, g k2} := by
    rw [F.fam4.Nb_star, hNl]
  have e1 := F.fam4.bcb j (g j)
  rw [hN, hNl, sum_pair hk12, sum_pair hd12, sum_pair hd12] at e1
  have e2 := F.fam4.bcb (F.fam4.star j) (F.fam4.star (g j))
  rw [hNj', hNl', sum_pair hk12, sum_pair hd12, sum_pair hd12] at e2
  have o1 := F.fam4.B_orth_pair hk12 hN
  have o2 := F.fam4.B_orth_pair hd12 hNl
  have hx : F.fam4.C k1 (g k2) = 0 ↔ F.fam4.C k2 (g k1) = 0 := by
    have h1 : F.C k2 (g k1) ≠ 0 ↔ F.C (g k1) k2 ≠ 0 := OD2.skew_ne_zero F.skewC
    have h2 := F.supp_act F.antiAC hg (g k1) k2
    rw [F.G_app_app hg] at h2
    rw [← not_iff_not]
    exact h2.trans h1.symm
  have s1 : F.fam4.B j k1 = 1 ∨ F.fam4.B j k1 = -1 := F.fam4.B_pm (by rw [hN]; simp)
  have s2 : F.fam4.B j k2 = 1 ∨ F.fam4.B j k2 = -1 := F.fam4.B_pm (by rw [hN]; simp)
  have s3 : F.fam4.B (F.fam4.star j) k1 = 1 ∨ F.fam4.B (F.fam4.star j) k1 = -1 :=
    F.fam4.B_pm (by rw [hNj']; simp)
  have s4 : F.fam4.B (F.fam4.star j) k2 = 1 ∨ F.fam4.B (F.fam4.star j) k2 = -1 :=
    F.fam4.B_pm (by rw [hNj']; simp)
  have s5 : F.fam4.B (g j) (g k1) = 1 ∨ F.fam4.B (g j) (g k1) = -1 :=
    F.fam4.B_pm (by rw [hNl]; simp)
  have s6 : F.fam4.B (g j) (g k2) = 1 ∨ F.fam4.B (g j) (g k2) = -1 :=
    F.fam4.B_pm (by rw [hNl]; simp)
  have s7 : F.fam4.B (F.fam4.star (g j)) (g k1) = 1 ∨ F.fam4.B (F.fam4.star (g j)) (g k1) = -1 :=
    F.fam4.B_pm (by rw [hNl']; simp)
  have s8 : F.fam4.B (F.fam4.star (g j)) (g k2) = 1 ∨ F.fam4.B (F.fam4.star (g j)) (g k2) = -1 :=
    F.fam4.B_pm (by rw [hNl']; simp)
  exact OD2.star_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ s1 s2 s3 s4 s5 s6 s7 s8
    (F.fam4.C_bound _ _) (F.fam4.C_bound _ _) (F.fam4.C_bound _ _) (F.fam4.C_bound _ _) o1 o2 hx
    e1 e2

/-! ## The orbits -/

/-- the set of the orbits -/
noncomputable def Orbs : Finset (Finset ι) := univ.image F.orb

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

/-- H0: every orbit has `8 * 16^q * 2^i` elements for some `i`. -/
lemma card_Orbs_mem {O : Finset ι} (hO : O ∈ F.Orbs) : ∃ i, O.card = 8 * 16 ^ q * 2 ^ i := by
  obtain ⟨x, rfl⟩ := F.mem_Orbs.1 hO
  obtain ⟨m, hm⟩ := F.dvd_card_orb x
  obtain ⟨a, ha⟩ := F.card_orb_pow x
  have hmd : m ∣ 2 ^ a := ⟨8 * 16 ^ q, by rw [← ha, hm]; ring⟩
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hmd
  exact ⟨i, by rw [hm, hi]⟩

lemma le_card_Orbs {O : Finset ι} (hO : O ∈ F.Orbs) : 8 * 16 ^ q ≤ O.card := by
  obtain ⟨x, rfl⟩ := F.mem_Orbs.1 hO
  exact F.le_card_orb x

lemma act_mem_iff {O : Finset ι} (hO : O ∈ F.Orbs) {g : Equiv.Perm ι} (hg : g ∈ F.G) (l : ι) :
    g l ∈ O ↔ l ∈ O := by
  obtain ⟨x, rfl⟩ := F.mem_Orbs.1 hO
  exact F.act_mem_orb_iff hg x l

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

lemma card_eq_sum_Orbs : Fintype.card ι = ∑ O ∈ F.Orbs, O.card := by
  rw [← card_univ, card_eq_sum_ones, F.sum_Orbs]
  simp

/-- H6: the number of the orbits of the smallest size is odd. -/
lemma H6 {k : ℕ} (hn : Fintype.card ι = 8 * 16 ^ q * k) (hk : Odd k) :
    Odd (F.Orbs.filter fun O => O.card = 8 * 16 ^ q).card := by
  have hD : 0 < 8 * 16 ^ q := by positivity
  have h1 := F.card_eq_sum_Orbs
  rw [← sum_filter_add_sum_filter_not F.Orbs (fun O => O.card = 8 * 16 ^ q)] at h1
  have h2 : ∑ O ∈ F.Orbs.filter (fun O => O.card = 8 * 16 ^ q), O.card =
      (F.Orbs.filter fun O => O.card = 8 * 16 ^ q).card * (8 * 16 ^ q) := by
    rw [sum_congr rfl fun O hO => (mem_filter.1 hO).2, sum_const, smul_eq_mul]
  have h3 : 2 * (8 * 16 ^ q) ∣ ∑ O ∈ F.Orbs.filter (fun O => ¬ O.card = 8 * 16 ^ q), O.card := by
    refine dvd_sum fun O hO => ?_
    obtain ⟨hO1, hO2⟩ := mem_filter.1 hO
    obtain ⟨i, hi⟩ := F.card_Orbs_mem hO1
    match i, hi with
    | 0, hi => exact absurd (by rw [hi]; ring) hO2
    | i + 1, hi => exact ⟨2 ^ i, by rw [hi]; ring⟩
  obtain ⟨m, hm⟩ := h3
  rw [hn, h2, hm] at h1
  have h4 : k = (F.Orbs.filter fun O => O.card = 8 * 16 ^ q).card + 2 * m :=
    Nat.eq_of_mul_eq_mul_left hD (by rw [h1]; ring)
  rw [Nat.odd_iff] at hk ⊢
  omega

/-! ## The numbers `c(O,O')` -/

lemma cnt_act {O' : Finset ι} (hO' : O' ∈ F.Orbs) {g : Equiv.Perm ι} (hg : g ∈ F.G) (j : ι) :
    F.fam4.cnt (g j) O' = F.fam4.cnt j O' := by
  unfold OD2.Fam.cnt
  have : (O'.filter fun l => F.fam4.C (g j) l ≠ 0) =
      (O'.filter fun l => F.fam4.C j l ≠ 0).image g := by
    ext m
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hm, hc⟩
      refine ⟨g m, ⟨(F.act_mem_iff hO' hg m).2 hm, ?_⟩, F.G_app_app hg m⟩
      have h := F.supp_act F.antiAC hg j (g m)
      rw [F.G_app_app hg] at h
      exact h.1 hc
    · rintro ⟨l, ⟨hl, hc⟩, rfl⟩
      exact ⟨(F.act_mem_iff hO' hg l).2 hl, (F.supp_act F.antiAC hg j l).2 hc⟩
  rw [this, card_image_of_injective _ g.injective]

lemma cnt_eq_of_mem {O O' : Finset ι} (hO : O ∈ F.Orbs) (hO' : O' ∈ F.Orbs) {j j' : ι}
    (hj : j ∈ O) (hj' : j' ∈ O) : F.fam4.cnt j' O' = F.fam4.cnt j O' := by
  obtain ⟨g, hg, rfl⟩ := F.mem_orb.1 (F.same_orbit hO hj hj')
  exact F.cnt_act hO' hg j

lemma D_eq {O O' : Finset ι} (hO : O ∈ F.Orbs) (hO' : O' ∈ F.Orbs) {j : ι} (hj : j ∈ O) :
    F.fam4.D O O' = O.card * F.fam4.cnt j O' := by
  unfold OD2.Fam.D
  exact sum_const_nat fun j' hj' => F.cnt_eq_of_mem hO hO' hj hj'

lemma cO_eq {O O' : Finset ι} (hO : O ∈ F.Orbs) (hO' : O' ∈ F.Orbs) {j : ι} (hj : j ∈ O) :
    F.fam4.cO O O' = F.fam4.cnt j O' := by
  unfold OD2.Fam.cO
  rw [F.D_eq hO hO' hj]
  exact Nat.mul_div_cancel_left _ (card_pos.2 ⟨j, hj⟩)

lemma D_eq_cO {O O' : Finset ι} (hO : O ∈ F.Orbs) (hO' : O' ∈ F.Orbs) :
    F.fam4.D O O' = O.card * F.fam4.cO O O' := by
  obtain ⟨j, hj⟩ := F.exists_mem_Orbs hO
  rw [F.D_eq hO hO' hj, F.cO_eq hO hO' hj]

/-- H1: `|O| c(O,O') = |O'| c(O',O)` -/
lemma H1 {O O' : Finset ι} (hO : O ∈ F.Orbs) (hO' : O' ∈ F.Orbs) :
    O.card * F.fam4.cO O O' = O'.card * F.fam4.cO O' O := by
  rw [← F.D_eq_cO hO hO', ← F.D_eq_cO hO' hO, F.fam4.D_symm]

/-- H2: the numbers `c(O,O')` of a row add up to `t` -/
lemma H2 {O : Finset ι} (hO : O ∈ F.Orbs) : ∑ O' ∈ F.Orbs, F.fam4.cO O O' = t := by
  obtain ⟨j, hj⟩ := F.exists_mem_Orbs hO
  rw [sum_congr rfl fun O' hO' => F.cO_eq hO hO' hj]
  simp only [OD2.Fam.cnt_eq_sum]
  rw [← F.sum_Orbs (fun l => if F.fam4.C j l ≠ 0 then 1 else 0), ← card_filter]
  exact F.fam4.card_row_C j

lemma H3z {O O'' : Finset ι} (hO : O ∈ F.Orbs) (hO'' : O'' ∈ F.Orbs) :
    ((∑ O' ∈ F.Orbs, F.fam4.cO O O' * F.fam4.cO O' O'' : ℕ) : ZMod 2) =
      ((if O = O'' then t else 0 : ℕ) : ZMod 2) := by
  obtain ⟨j, hj⟩ := F.exists_mem_Orbs hO
  -- the entries of C^2 = -t I modulo 2
  have hCC : ∀ l, ∑ m, ((F.fam4.C j m : ℤ) : ZMod 2) * ((F.fam4.C m l : ℤ) : ZMod 2) =
      if j = l then (t : ZMod 2) else 0 := by
    intro l
    have h := congrFun (congrFun F.fam4.sqC j) l
    rw [mul_apply, Matrix.smul_apply, one_apply] at h
    have h2 := congrArg (fun x : ℤ => (x : ZMod 2)) h
    simp only [Int.cast_sum, Int.cast_mul] at h2
    rw [h2]
    split_ifs <;> simp
  -- sum over the columns of O''
  have hsum : ∑ l ∈ O'', ∑ m, ((F.fam4.C j m : ℤ) : ZMod 2) * ((F.fam4.C m l : ℤ) : ZMod 2) =
      if O = O'' then (t : ZMod 2) else 0 := by
    rw [sum_congr rfl (fun l _ => hCC l), sum_ite_eq]
    by_cases h : O = O''
    · subst h; simp [hj]
    · have : j ∉ O'' := fun h' => h (F.Orbs_eq_of_mem hO hO'' hj h')
      simp [h, this]
  rw [sum_comm] at hsum
  simp_rw [← mul_sum] at hsum
  have hrow : ∀ m, ∑ l ∈ O'', ((F.fam4.C m l : ℤ) : ZMod 2) = (F.fam4.cnt m O'' : ZMod 2) := by
    intro m
    simp only [F.fam4.castC, OD2.Fam.cnt]
    rw [sum_boole]
  simp_rw [hrow] at hsum
  rw [F.sum_Orbs] at hsum
  have hblock : ∀ O' ∈ F.Orbs,
      ∑ m ∈ O', ((F.fam4.C j m : ℤ) : ZMod 2) * (F.fam4.cnt m O'' : ZMod 2) =
        ((F.fam4.cO O O' * F.fam4.cO O' O'' : ℕ) : ZMod 2) := by
    intro O' hO'
    rw [sum_congr rfl fun m hm => by rw [← F.cO_eq hO' hO'' hm], ← sum_mul, F.cO_eq hO hO' hj]
    simp only [F.fam4.castC]
    rw [sum_boole]
    push_cast
    rfl
  rw [sum_congr rfl hblock] at hsum
  push_cast at hsum ⊢
  exact hsum

/-- H3: `C^2 = -t I` modulo 2, read on the orbits -/
lemma H3 {O O'' : Finset ι} (hO : O ∈ F.Orbs) (hO'' : O'' ∈ F.Orbs) :
    (2 : ℤ) ∣ (∑ O' ∈ F.Orbs, (F.fam4.cO O O' : ℤ) * F.fam4.cO O' O'') -
      (if O = O'' then (t : ℤ) else 0) := by
  have h := F.H3z hO hO''
  have h2 : (((∑ O' ∈ F.Orbs, F.fam4.cO O O' * F.fam4.cO O' O'' : ℕ) : ℤ) : ZMod 2) =
      (((if O = O'' then t else 0 : ℕ) : ℤ) : ZMod 2) := by
    simpa using h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
  have := dvd_neg.mpr h2
  convert this using 1 <;> first | rfl | (push_cast; split_ifs <;> ring)

end Fam5

end OD4.FiveQ
