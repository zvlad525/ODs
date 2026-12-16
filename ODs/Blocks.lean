import ODs.Basic

/-!
# Blocks

The group `E` of the subsets of `{1,2,3}` is written as `Fin 3 → ZMod 2`; `act g` is the
permutation `j ↦ g(j)` with `A^g e_j = ± e_{g(j)}`.  The block of `j` is the union of the
four-cycles `g(Γ_j)`, `g ∈ E`.  We show that blocks are the classes of an equivalence relation, that
`I, A_i, B` have no entry between two different blocks, and that a block has `8`, `16` or `32`
coordinates (a double count gives `|block| * s = 32` for an integer `s ≥ 1`, and a block has at
least `6` coordinates).
-/

open Matrix Finset

namespace ODs
namespace Fam

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Fam ι)

/-- the group `E` (subsets of `{1,2,3}` as indicator vectors) -/
abbrev E := Fin 3 → ZMod 2

lemma zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · left; rfl
  · right; rfl

lemma zmod2_add_self (b : ZMod 2) : b + b = 0 := by
  rcases zmod2_cases b with rfl | rfl <;> decide

/-- `pi i` applied `b` times -/
def pw (i : Fin 3) (b : ZMod 2) (j : ι) : ι := if b = 1 then F.pi i j else j

lemma pw_zero (i : Fin 3) (j : ι) : F.pw i 0 j = j := by simp [pw]

lemma pw_one (i : Fin 3) (j : ι) : F.pw i 1 j = F.pi i j := by simp [pw]

lemma pw_add (i : Fin 3) (a b : ZMod 2) (j : ι) : F.pw i (a + b) j = F.pw i a (F.pw i b j) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp [pw_zero]
  · simp [pw_zero]
  · simp [pw_zero]
  · rw [zmod2_add_self, pw_zero, pw_one, pw_one, F.pi_pi]

lemma pw_comm (i l : Fin 3) (a b : ZMod 2) (j : ι) :
    F.pw i a (F.pw l b j) = F.pw l b (F.pw i a j) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp [pw_zero]
  · simp [pw_zero]
  · simp [pw_zero]
  · rw [pw_one, pw_one, pw_one, pw_one, F.pi_comm]

/-- the action of `g ∈ E` on the coordinates -/
def act (g : E) (j : ι) : ι := F.pw 0 (g 0) (F.pw 1 (g 1) (F.pw 2 (g 2) j))

lemma act_zero (j : ι) : F.act 0 j = j := by simp [act, pw_zero]

lemma act_add (g h : E) (j : ι) : F.act (g + h) j = F.act g (F.act h j) := by
  simp only [act, Pi.add_apply, pw_add]
  rw [F.pw_comm 2 0 (g 2) (h 0), F.pw_comm 1 0 (g 1) (h 0), F.pw_comm 2 1 (g 2) (h 1)]

lemma act_act (g : E) (j : ι) : F.act g (F.act g j) = j := by
  rw [← act_add]
  have : g + g = 0 := by ext i; exact zmod2_add_self (g i)
  rw [this, act_zero]

lemma act_injective (g : E) : Function.Injective (F.act g) := by
  intro a b h
  rw [← F.act_act g a, h, F.act_act g b]

lemma act_single (i : Fin 3) (j : ι) : F.act (Pi.single i 1) j = F.pi i j := by
  fin_cases i <;> simp [act, pw_zero, pw_one]

lemma pw_const {α : Type*} (f : ι → α) (hf : ∀ i j, f (F.pi i j) = f j) (i : Fin 3) (b : ZMod 2)
    (j : ι) : f (F.pw i b j) = f j := by
  rcases zmod2_cases b with rfl | rfl
  · rw [pw_zero]
  · rw [pw_one, hf]

lemma act_const {α : Type*} (f : ι → α) (hf : ∀ i j, f (F.pi i j) = f j) (g : E) (j : ι) :
    f (F.act g j) = f j := by
  simp only [act, F.pw_const f hf]

lemma cyc_pw (i : Fin 3) (b : ZMod 2) (j : ι) :
    F.cyc (F.pw i b j) = (F.cyc j).image (F.pw i b) := by
  rcases zmod2_cases b with rfl | rfl
  · have : F.pw i 0 = id := funext (F.pw_zero i)
    rw [this, Finset.image_id, id]
  · have : F.pw i 1 = F.pi i := funext (F.pw_one i)
    rw [this, F.cyc_pi]

lemma cyc_act (g : E) (j : ι) : F.cyc (F.act g j) = (F.cyc j).image (F.act g) := by
  simp only [act]
  rw [F.cyc_pw, F.cyc_pw, F.cyc_pw, Finset.image_image, Finset.image_image]
  rfl

/-! ### Blocks -/

/-- the block of `j` -/
def blk (j : ι) : Finset ι := univ.filter (fun k => ∃ g : E, k ∈ F.cyc (F.act g j))

lemma mem_blk {j k : ι} : k ∈ F.blk j ↔ ∃ g : E, k ∈ F.cyc (F.act g j) := by
  simp [blk]

lemma self_mem_blk (j : ι) : j ∈ F.blk j :=
  F.mem_blk.mpr ⟨0, by rw [act_zero]; exact F.self_mem_cyc j⟩

lemma cyc_sub_blk (j : ι) : F.cyc j ⊆ F.blk j := by
  intro k hk; exact F.mem_blk.mpr ⟨0, by rw [act_zero]; exact hk⟩

lemma N_sub_blk (j : ι) : F.N j ⊆ F.blk j := by
  intro k hk; apply F.cyc_sub_blk; rw [mem_cyc]; tauto

lemma blk_symm {j k : ι} (h : k ∈ F.blk j) : j ∈ F.blk k := by
  obtain ⟨g, hg⟩ := F.mem_blk.mp h
  refine F.mem_blk.mpr ⟨g, ?_⟩
  rw [F.cyc_act, F.cyc_eq_of_mem hg, ← F.cyc_act, F.act_act]
  exact F.self_mem_cyc j

lemma blk_trans {j k m : ι} (h1 : k ∈ F.blk j) (h2 : m ∈ F.blk k) : m ∈ F.blk j := by
  obtain ⟨g, hg⟩ := F.mem_blk.mp h1
  obtain ⟨h, hh⟩ := F.mem_blk.mp h2
  refine F.mem_blk.mpr ⟨h + g, ?_⟩
  rw [F.cyc_act, F.cyc_eq_of_mem hg, ← F.cyc_act, ← F.act_add] at hh
  exact hh

lemma blk_eq_of_mem {j k : ι} (h : k ∈ F.blk j) : F.blk k = F.blk j := by
  ext m
  exact ⟨fun hm => F.blk_trans h hm, fun hm => F.blk_trans (F.blk_symm h) hm⟩

lemma mem_blk_iff {j k : ι} : k ∈ F.blk j ↔ F.blk k = F.blk j :=
  ⟨F.blk_eq_of_mem, fun h => h ▸ F.self_mem_blk k⟩

lemma pi_mem_blk (i : Fin 3) (j : ι) : F.pi i j ∈ F.blk j := by
  refine F.mem_blk.mpr ⟨Pi.single i 1, ?_⟩
  rw [F.act_single]; exact F.self_mem_cyc _

lemma act_mem_blk (g : E) (j : ι) : F.act g j ∈ F.blk j :=
  F.mem_blk.mpr ⟨g, F.self_mem_cyc _⟩

lemma blk_pi (i : Fin 3) (j : ι) : F.blk (F.pi i j) = F.blk j := F.blk_eq_of_mem (F.pi_mem_blk i j)

lemma blk_of_B {j k : ι} (h : F.B j k ≠ 0) : F.blk k = F.blk j :=
  F.blk_eq_of_mem (F.N_sub_blk j (F.mem_N.mpr h))

lemma blk_of_A {i : Fin 3} {j k : ι} (h : F.A i j k ≠ 0) : F.blk k = F.blk j := by
  rw [(F.A_ne_zero_iff i j k).mp h]; exact F.blk_pi i j

lemma star_mem_blk (j : ι) : F.star j ∈ F.blk j := by
  apply F.cyc_sub_blk; rw [mem_cyc]; tauto

lemma blk_star (j : ι) : F.blk (F.star j) = F.blk j := F.blk_eq_of_mem (F.star_mem_blk j)

/-- a function that is invariant under the `pi i` and along the edges of the support graph of
`B` is constant on blocks -/
lemma const_on_blk {α : Type*} (f : ι → α) (hpi : ∀ i j, f (F.pi i j) = f j)
    (hB : ∀ j k, F.B j k ≠ 0 → f k = f j) {j k : ι} (h : k ∈ F.blk j) : f k = f j := by
  obtain ⟨g, hg⟩ := F.mem_blk.mp h
  rw [F.const_on_cyc f hB hg, F.act_const f hpi]

/-! ### The size of a block -/

lemma card_E : Fintype.card E = 8 := by
  simp [E, ZMod.card]

/-- the number `s` of the double count (the order of the stabilizer of a four-cycle) -/
def stab (j : ι) : ℕ := ∑ g : E, if j ∈ F.cyc (F.act g j) then 1 else 0

lemma cyc_eq_iff (h g : E) (j : ι) :
    F.cyc (F.act h j) = F.cyc (F.act g j) ↔ j ∈ F.cyc (F.act (h + g) j) := by
  rw [F.mem_cyc_iff]
  have e1 : F.cyc j = (F.cyc (F.act h j)).image (F.act h) := by
    rw [← F.cyc_act, F.act_act]
  have e2 : F.cyc (F.act (h + g) j) = (F.cyc (F.act g j)).image (F.act h) := by
    rw [← F.cyc_act, F.act_add]
  rw [e1, e2]
  exact (Finset.image_injective (F.act_injective h)).eq_iff.symm

lemma count_fiber {j k : ι} (hk : k ∈ F.blk j) :
    (∑ g : E, if k ∈ F.cyc (F.act g j) then 1 else 0) = F.stab j := by
  obtain ⟨h, hh⟩ := F.mem_blk.mp hk
  have hk' := F.cyc_eq_of_mem hh
  have : ∀ g : E, (k ∈ F.cyc (F.act g j)) ↔ j ∈ F.cyc (F.act (h + g) j) := by
    intro g
    rw [F.mem_cyc_iff, hk', F.cyc_eq_iff]
  simp only [this]
  unfold stab
  exact Equiv.sum_comp (Equiv.addLeft h) (fun g => if j ∈ F.cyc (F.act g j) then 1 else 0)

lemma card_blk_mul (j : ι) : (F.blk j).card * F.stab j = 32 := by
  have h1 : ∑ g : E, (F.cyc (F.act g j)).card = 32 := by
    simp [F.card_cyc]
  have h2 : ∀ g : E, (F.cyc (F.act g j)).card
      = ∑ k ∈ F.blk j, if k ∈ F.cyc (F.act g j) then 1 else 0 := by
    intro g
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext k
    simp only [Finset.mem_filter]
    constructor
    · intro hk; exact ⟨F.mem_blk.mpr ⟨g, hk⟩, hk⟩
    · intro hk; exact hk.2
  rw [Finset.sum_congr rfl (fun g _ => h2 g), Finset.sum_comm] at h1
  rw [Finset.sum_congr rfl (fun k hk => F.count_fiber hk), Finset.sum_const, smul_eq_mul] at h1
  exact h1

/-- the six coordinates `j, pi 0 j, pi 1 j, pi 2 j` and the two neighbours of `j`: the columns
of the nonzero entries of row `j` of `I, A_1, A_2, A_3, B` -/
def six (j : ι) : Finset ι := {j, F.pi 0 j, F.pi 1 j, F.pi 2 j} ∪ F.N j

lemma mem_six {j k : ι} :
    k ∈ F.six j ↔ k = j ∨ k = F.pi 0 j ∨ k = F.pi 1 j ∨ k = F.pi 2 j ∨ k ∈ F.N j := by
  simp [six]

lemma card_six (j : ι) : (F.six j).card = 6 := by
  set S : Finset ι := {j, F.pi 0 j, F.pi 1 j, F.pi 2 j} with hS
  have d0 : j ≠ F.pi 0 j := (F.pi_ne 0 j).symm
  have d1 : j ≠ F.pi 1 j := (F.pi_ne 1 j).symm
  have d2 : j ≠ F.pi 2 j := (F.pi_ne 2 j).symm
  have d01 : F.pi 0 j ≠ F.pi 1 j := F.pi_ne_pi (by decide) j
  have d02 : F.pi 0 j ≠ F.pi 2 j := F.pi_ne_pi (by decide) j
  have d12 : F.pi 1 j ≠ F.pi 2 j := F.pi_ne_pi (by decide) j
  have hS4 : S.card = 4 := by
    rw [hS, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair d12]
    all_goals simp [d0, d1, d2, d01, d02]
  have hdisj : Disjoint S (F.N j) := by
    rw [Finset.disjoint_left]
    intro k hk hkN
    rw [mem_N] at hkN
    simp only [hS, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact hkN (skew_diag F.skB k)
    · rcases F.dAB 0 j (F.pi 0 j) with h | h
      · exact F.A_pi_ne_zero 0 j h
      · exact hkN h
    · rcases F.dAB 1 j (F.pi 1 j) with h | h
      · exact F.A_pi_ne_zero 1 j h
      · exact hkN h
    · rcases F.dAB 2 j (F.pi 2 j) with h | h
      · exact F.A_pi_ne_zero 2 j h
      · exact hkN h
  unfold six
  rw [← hS, Finset.card_union_of_disjoint hdisj, hS4, F.card_N]

lemma six_sub_blk (j : ι) : F.six j ⊆ F.blk j := by
  intro k hk
  rcases F.mem_six.mp hk with rfl | rfl | rfl | rfl | hk
  · exact F.self_mem_blk k
  · exact F.pi_mem_blk 0 j
  · exact F.pi_mem_blk 1 j
  · exact F.pi_mem_blk 2 j
  · exact F.N_sub_blk j hk

lemma C_six {j k : ι} (hk : k ∈ F.six j) : F.C j k = 0 := by
  rcases F.mem_six.mp hk with rfl | rfl | rfl | rfl | hk
  · exact skew_diag F.skC k
  · exact (F.dAC 0 j _).resolve_left (F.A_pi_ne_zero 0 j)
  · exact (F.dAC 1 j _).resolve_left (F.A_pi_ne_zero 1 j)
  · exact (F.dAC 2 j _).resolve_left (F.A_pi_ne_zero 2 j)
  · exact (F.dBC j k).resolve_left ((F.mem_N).mp hk)

lemma six_le_card_blk (j : ι) : 6 ≤ (F.blk j).card := by
  rw [← F.card_six j]; exact Finset.card_le_card (F.six_sub_blk j)

lemma card_blk (j : ι) : (F.blk j).card = 8 ∨ (F.blk j).card = 16 ∨ (F.blk j).card = 32 := by
  have h1 := F.card_blk_mul j
  have h6 := F.six_le_card_blk j
  have hdvd : (F.blk j).card ∣ 32 := ⟨F.stab j, h1.symm⟩
  have hle : (F.blk j).card ≤ 32 := Nat.le_of_dvd (by norm_num) hdvd
  generalize (F.blk j).card = m at h6 hdvd hle ⊢
  interval_cases m <;> omega

lemma card_blk_dvd (j : ι) : 8 ∣ (F.blk j).card := by
  rcases F.card_blk j with h | h | h <;> rw [h] <;> norm_num

/-! ### Unions of blocks -/

/-- `S` is a union of blocks -/
def IsUnion (S : Finset ι) : Prop := ∀ j ∈ S, F.blk j ⊆ S

lemma isUnion_blk (j : ι) : F.IsUnion (F.blk j) := by
  intro k hk
  rw [F.blk_eq_of_mem hk]

lemma mem_of_blk_eq {S : Finset ι} (hS : F.IsUnion S) {j k : ι} (hj : j ∈ S)
    (h : F.blk k = F.blk j) : k ∈ S :=
  hS j hj (h ▸ F.self_mem_blk k)

lemma isUnion_compl {S : Finset ι} (hS : F.IsUnion S) : F.IsUnion Sᶜ := by
  intro j hj k hk
  rw [Finset.mem_compl] at hj ⊢
  intro hkS
  exact hj (F.mem_of_blk_eq hS hkS ((F.blk_eq_of_mem hk).symm))

lemma isUnion_union {S S' : Finset ι} (hS : F.IsUnion S) (hS' : F.IsUnion S') :
    F.IsUnion (S ∪ S') := by
  intro j hj
  rcases Finset.mem_union.mp hj with h | h
  · exact (hS j h).trans Finset.subset_union_left
  · exact (hS' j h).trans Finset.subset_union_right

lemma A_zero_cross {S : Finset ι} (hS : F.IsUnion S) (i : Fin 3) {j k : ι} (hj : j ∈ S)
    (hk : k ∉ S) : F.A i j k = 0 := by
  by_contra h
  exact hk (F.mem_of_blk_eq hS hj (F.blk_of_A h))

lemma A_zero_cross' {S : Finset ι} (hS : F.IsUnion S) (i : Fin 3) {j k : ι} (hj : j ∉ S)
    (hk : k ∈ S) : F.A i j k = 0 := by
  by_contra h
  exact hj (F.mem_of_blk_eq hS hk (F.blk_of_A h).symm)

lemma B_zero_cross {S : Finset ι} (hS : F.IsUnion S) {j k : ι} (hj : j ∈ S)
    (hk : k ∉ S) : F.B j k = 0 := by
  by_contra h
  exact hk (F.mem_of_blk_eq hS hj (F.blk_of_B h))

lemma B_zero_cross' {S : Finset ι} (hS : F.IsUnion S) {j k : ι} (hj : j ∉ S)
    (hk : k ∈ S) : F.B j k = 0 := by
  by_contra h
  exact hj (F.mem_of_blk_eq hS hk (F.blk_of_B h).symm)

lemma pi_mem_iff {S : Finset ι} (hS : F.IsUnion S) (i : Fin 3) (j : ι) :
    F.pi i j ∈ S ↔ j ∈ S := by
  constructor
  · intro h; exact F.mem_of_blk_eq hS h (F.blk_pi i j).symm
  · intro h; exact F.mem_of_blk_eq hS h (F.blk_pi i j)

lemma star_mem_iff {S : Finset ι} (hS : F.IsUnion S) (j : ι) : F.star j ∈ S ↔ j ∈ S := by
  constructor
  · intro h; exact F.mem_of_blk_eq hS h (F.blk_star j).symm
  · intro h; exact F.mem_of_blk_eq hS h (F.blk_star j)

/-! ### The set of the blocks -/

/-- the blocks, as a finset of finsets -/
def blocks : Finset (Finset ι) := univ.image F.blk

lemma blk_mem_blocks (j : ι) : F.blk j ∈ F.blocks := Finset.mem_image_of_mem _ (Finset.mem_univ j)

lemma mem_blocks {P : Finset ι} : P ∈ F.blocks ↔ ∃ j, F.blk j = P := by
  simp [blocks]

lemma filter_blk_eq (j : ι) : univ.filter (fun k => F.blk k = F.blk j) = F.blk j := by
  ext k; simp [F.mem_blk_iff]

lemma card_eq_sum_blocks : Fintype.card ι = ∑ P ∈ F.blocks, P.card := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_image F.blk univ]
  apply Finset.sum_congr rfl
  intro P hP
  obtain ⟨j, rfl⟩ := F.mem_blocks.mp hP
  rw [F.filter_blk_eq]

end

end Fam
end ODs
