import ODs.Six.FamR

/-!
# Blocks for `r = 5` (port of `ODs/Blocks.lean`)

The group `E` is `Fin 5 → ZMod 2` (32 elements).  A block has `8`, `16`, `32`, `64`
or `128` coordinates: the double count gives `|block| * s = 128`, and a block has at least the
`8` coordinates `j, pi 0 j, ..., pi 4 j` and the two neighbours of `j`.
-/
open Matrix Finset

namespace ODs
namespace FamR

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Fam5 ι)

/-- the group `E` (subsets of `{1,...,5}` as indicator vectors) -/
abbrev E5 := Fin 5 → ZMod 2

lemma zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · left; rfl
  · right; rfl

lemma zmod2_add_self (b : ZMod 2) : b + b = 0 := by
  rcases zmod2_cases b with rfl | rfl <;> decide

/-- `pi i` applied `b` times -/
def pw (i : Fin 5) (b : ZMod 2) (j : ι) : ι := if b = 1 then F.pi i j else j

lemma pw_zero (i : Fin 5) (j : ι) : F.pw i 0 j = j := by simp [pw]

lemma pw_one (i : Fin 5) (j : ι) : F.pw i 1 j = F.pi i j := by simp [pw]

lemma pw_add (i : Fin 5) (a b : ZMod 2) (j : ι) : F.pw i (a + b) j = F.pw i a (F.pw i b j) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp [pw_zero]
  · simp [pw_zero]
  · simp [pw_zero]
  · rw [zmod2_add_self, pw_zero, pw_one, pw_one, F.pi_pi]

lemma pw_comm (i l : Fin 5) (a b : ZMod 2) (j : ι) :
    F.pw i a (F.pw l b j) = F.pw l b (F.pw i a j) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp [pw_zero]
  · simp [pw_zero]
  · simp [pw_zero]
  · rw [pw_one, pw_one, pw_one, pw_one, F.pi_comm]

/-- the action of `g ∈ E` on the coordinates -/
def act (g : E5) (j : ι) : ι :=
  F.pw 0 (g 0) (F.pw 1 (g 1) (F.pw 2 (g 2) (F.pw 3 (g 3) (F.pw 4 (g 4) j))))

lemma act_zero (j : ι) : F.act 0 j = j := by simp [act, pw_zero]

lemma act_add (g h : E5) (j : ι) : F.act (g + h) j = F.act g (F.act h j) := by
  simp only [act, Pi.add_apply, pw_add]
  rw [F.pw_comm 4 0 (g 4) (h 0), F.pw_comm 3 0 (g 3) (h 0), F.pw_comm 2 0 (g 2) (h 0),
    F.pw_comm 1 0 (g 1) (h 0), F.pw_comm 4 1 (g 4) (h 1), F.pw_comm 3 1 (g 3) (h 1),
    F.pw_comm 2 1 (g 2) (h 1), F.pw_comm 4 2 (g 4) (h 2), F.pw_comm 3 2 (g 3) (h 2),
    F.pw_comm 4 3 (g 4) (h 3)]

lemma act_act (g : E5) (j : ι) : F.act g (F.act g j) = j := by
  rw [← act_add]
  have : g + g = 0 := by ext i; exact zmod2_add_self (g i)
  rw [this, act_zero]

lemma act_injective (g : E5) : Function.Injective (F.act g) := by
  intro a b h
  rw [← F.act_act g a, h, F.act_act g b]

lemma act_single (i : Fin 5) (j : ι) : F.act (Pi.single i 1) j = F.pi i j := by
  fin_cases i <;> simp [act, pw_zero, pw_one]

lemma pw_const {α : Type*} (f : ι → α) (hf : ∀ i j, f (F.pi i j) = f j) (i : Fin 5) (b : ZMod 2)
    (j : ι) : f (F.pw i b j) = f j := by
  rcases zmod2_cases b with rfl | rfl
  · rw [pw_zero]
  · rw [pw_one, hf]

lemma act_const {α : Type*} (f : ι → α) (hf : ∀ i j, f (F.pi i j) = f j) (g : E5) (j : ι) :
    f (F.act g j) = f j := by
  simp only [act, F.pw_const f hf]

lemma cyc_pw (i : Fin 5) (b : ZMod 2) (j : ι) :
    F.cyc (F.pw i b j) = (F.cyc j).image (F.pw i b) := by
  rcases zmod2_cases b with rfl | rfl
  · have : F.pw i 0 = id := funext (F.pw_zero i)
    rw [this, Finset.image_id, id]
  · have : F.pw i 1 = F.pi i := funext (F.pw_one i)
    rw [this, F.cyc_pi]

lemma cyc_act (g : E5) (j : ι) : F.cyc (F.act g j) = (F.cyc j).image (F.act g) := by
  simp only [act]
  rw [F.cyc_pw, F.cyc_pw, F.cyc_pw, F.cyc_pw, F.cyc_pw, Finset.image_image, Finset.image_image,
    Finset.image_image, Finset.image_image]
  rfl

/-! ### Blocks -/

/-- the block of `j` -/
def blk (j : ι) : Finset ι := univ.filter (fun k => ∃ g : E5, k ∈ F.cyc (F.act g j))

lemma mem_blk {j k : ι} : k ∈ F.blk j ↔ ∃ g : E5, k ∈ F.cyc (F.act g j) := by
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

lemma pi_mem_blk (i : Fin 5) (j : ι) : F.pi i j ∈ F.blk j := by
  refine F.mem_blk.mpr ⟨Pi.single i 1, ?_⟩
  rw [F.act_single]; exact F.self_mem_cyc _

lemma act_mem_blk (g : E5) (j : ι) : F.act g j ∈ F.blk j :=
  F.mem_blk.mpr ⟨g, F.self_mem_cyc _⟩

lemma blk_pi (i : Fin 5) (j : ι) : F.blk (F.pi i j) = F.blk j := F.blk_eq_of_mem (F.pi_mem_blk i j)

lemma blk_of_B {j k : ι} (h : F.B j k ≠ 0) : F.blk k = F.blk j :=
  F.blk_eq_of_mem (F.N_sub_blk j (F.mem_N.mpr h))

lemma blk_of_A {i : Fin 5} {j k : ι} (h : F.A i j k ≠ 0) : F.blk k = F.blk j := by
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

lemma card_E5 : Fintype.card E5 = 32 := by
  simp [E5, ZMod.card]

/-- the summand of the double count: `1` if `k` lies in the four-cycle of `g(j)` -/
def mcount (j k : ι) (g : E5) : ℕ := if k ∈ F.cyc (F.act g j) then 1 else 0

/-- the number `s` of the double count (the order of the stabilizer of a four-cycle) -/
def stab (j : ι) : ℕ := ∑ g : E5, F.mcount j j g

lemma cyc_eq_iff (h g : E5) (j : ι) :
    F.cyc (F.act h j) = F.cyc (F.act g j) ↔ j ∈ F.cyc (F.act (h + g) j) := by
  rw [F.mem_cyc_iff]
  have e1 : F.cyc j = (F.cyc (F.act h j)).image (F.act h) := by
    rw [← F.cyc_act, F.act_act]
  have e2 : F.cyc (F.act (h + g) j) = (F.cyc (F.act g j)).image (F.act h) := by
    rw [← F.cyc_act, F.act_add]
  rw [e1, e2]
  exact (Finset.image_injective (F.act_injective h)).eq_iff.symm

lemma count_fiber {j k : ι} (hk : k ∈ F.blk j) : (∑ g : E5, F.mcount j k g) = F.stab j := by
  obtain ⟨h, hh⟩ := F.mem_blk.mp hk
  have hk' := F.cyc_eq_of_mem hh
  have : ∀ g : E5, F.mcount j k g = F.mcount j j (h + g) := by
    intro g
    unfold mcount
    exact if_congr (by rw [F.mem_cyc_iff, hk', F.cyc_eq_iff]) rfl rfl
  rw [Finset.sum_congr rfl (fun g _ => this g)]
  unfold stab
  exact Equiv.sum_comp (Equiv.addLeft h) (fun g => F.mcount j j g)

lemma card_mcount (j : ι) (g : E5) :
    (F.cyc (F.act g j)).card = ∑ k ∈ F.blk j, F.mcount j k g := by
  have hsub : F.cyc (F.act g j) ⊆ F.blk j := fun k hk => F.mem_blk.mpr ⟨g, hk⟩
  unfold mcount
  generalize F.cyc (F.act g j) = c at hsub ⊢
  rw [Finset.sum_boole, Nat.cast_id]
  have : (F.blk j).filter (fun k => k ∈ c) = c :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hsub)
  rw [this]

lemma card_blk_mul (j : ι) : (F.blk j).card * F.stab j = 128 := by
  have h1 : ∑ g : E5, (F.cyc (F.act g j)).card = 128 := by
    rw [Finset.sum_congr rfl (fun g _ => F.card_cyc _), Finset.sum_const, Finset.card_univ,
      card_E5]
    norm_num
  rw [Finset.sum_congr rfl (fun g _ => F.card_mcount j g), Finset.sum_comm,
    Finset.sum_congr rfl (fun k hk => F.count_fiber hk), Finset.sum_const, smul_eq_mul] at h1
  exact h1

/-- the eight coordinates `j, pi 0 j, ..., pi 4 j` and the two neighbours of `j`: the columns
of the nonzero entries of row `j` of `I, A_1, ..., A_5, B` -/
def eight (j : ι) : Finset ι := {j, F.pi 0 j, F.pi 1 j, F.pi 2 j, F.pi 3 j, F.pi 4 j} ∪ F.N j

lemma mem_eight {j k : ι} :
    k ∈ F.eight j ↔ k = j ∨ k = F.pi 0 j ∨ k = F.pi 1 j ∨ k = F.pi 2 j ∨ k = F.pi 3 j ∨
      k = F.pi 4 j ∨ k ∈ F.N j := by
  simp [eight]

lemma card_eight (j : ι) : (F.eight j).card = 8 := by
  set S : Finset ι := {j, F.pi 0 j, F.pi 1 j, F.pi 2 j, F.pi 3 j, F.pi 4 j} with hS
  have d : ∀ i : Fin 5, j ≠ F.pi i j := fun i => (F.pi_ne i j).symm
  have dd : ∀ i l : Fin 5, i ≠ l → F.pi i j ≠ F.pi l j := fun i l h => F.pi_ne_pi h j
  have hS6 : S.card = 6 := by
    rw [hS, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair (dd 3 4 (by decide))]
    all_goals simp [d 0, d 1, d 2, d 3, d 4, dd 0 1 (by decide), dd 0 2 (by decide),
      dd 0 3 (by decide), dd 0 4 (by decide), dd 1 2 (by decide), dd 1 3 (by decide),
      dd 1 4 (by decide), dd 2 3 (by decide), dd 2 4 (by decide)]
  have hAB : ∀ i : Fin 5, F.pi i j ∉ F.N j := by
    intro i h
    rw [mem_N] at h
    rcases F.dAB i j (F.pi i j) with h' | h'
    · exact F.A_pi_ne_zero i j h'
    · exact h h'
  have hdisj : Disjoint S (F.N j) := by
    rw [Finset.disjoint_left]
    intro k hk hkN
    simp only [hS, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact F.not_mem_N_self k hkN
    · exact hAB 0 hkN
    · exact hAB 1 hkN
    · exact hAB 2 hkN
    · exact hAB 3 hkN
    · exact hAB 4 hkN
  unfold eight
  rw [← hS, Finset.card_union_of_disjoint hdisj, hS6, F.card_N]

lemma eight_sub_blk (j : ι) : F.eight j ⊆ F.blk j := by
  intro k hk
  rcases F.mem_eight.mp hk with rfl | rfl | rfl | rfl | rfl | rfl | hk
  · exact F.self_mem_blk k
  · exact F.pi_mem_blk 0 j
  · exact F.pi_mem_blk 1 j
  · exact F.pi_mem_blk 2 j
  · exact F.pi_mem_blk 3 j
  · exact F.pi_mem_blk 4 j
  · exact F.N_sub_blk j hk

lemma C_eight {j k : ι} (hk : k ∈ F.eight j) : F.C j k = 0 := by
  rcases F.mem_eight.mp hk with rfl | rfl | rfl | rfl | rfl | rfl | hk
  · exact skew_diag F.skC k
  · exact (F.dAC 0 j _).resolve_left (F.A_pi_ne_zero 0 j)
  · exact (F.dAC 1 j _).resolve_left (F.A_pi_ne_zero 1 j)
  · exact (F.dAC 2 j _).resolve_left (F.A_pi_ne_zero 2 j)
  · exact (F.dAC 3 j _).resolve_left (F.A_pi_ne_zero 3 j)
  · exact (F.dAC 4 j _).resolve_left (F.A_pi_ne_zero 4 j)
  · exact (F.dBC j k).resolve_left ((F.mem_N).mp hk)

lemma eight_le_card_blk (j : ι) : 8 ≤ (F.blk j).card := by
  rw [← F.card_eight j]; exact Finset.card_le_card (F.eight_sub_blk j)

lemma card_blk (j : ι) : (F.blk j).card = 8 ∨ (F.blk j).card = 16 ∨ (F.blk j).card = 32 ∨
    (F.blk j).card = 64 ∨ (F.blk j).card = 128 := by
  have h1 := F.card_blk_mul j
  have h8 := F.eight_le_card_blk j
  have hdvd : (F.blk j).card ∣ 128 := ⟨F.stab j, h1.symm⟩
  have hle : (F.blk j).card ≤ 128 := Nat.le_of_dvd (by norm_num) hdvd
  generalize (F.blk j).card = m at h8 hdvd hle ⊢
  interval_cases m <;> omega

lemma card_blk_dvd (j : ι) : 8 ∣ (F.blk j).card := by
  rcases F.card_blk j with h | h | h | h | h <;> rw [h] <;> norm_num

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

lemma A_zero_cross {S : Finset ι} (hS : F.IsUnion S) (i : Fin 5) {j k : ι} (hj : j ∈ S)
    (hk : k ∉ S) : F.A i j k = 0 := by
  by_contra h
  exact hk (F.mem_of_blk_eq hS hj (F.blk_of_A h))

lemma A_zero_cross' {S : Finset ι} (hS : F.IsUnion S) (i : Fin 5) {j k : ι} (hj : j ∉ S)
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

lemma pi_mem_iff {S : Finset ι} (hS : F.IsUnion S) (i : Fin 5) (j : ι) :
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

end FamR
end ODs
