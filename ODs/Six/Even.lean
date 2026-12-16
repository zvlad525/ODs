import ODs.Six.Eight

/-!
# The even block lemma

(a) An equivariant skew `Υ` in `P × P` with `Υ^2 = -I_P` makes every `Υ`-invariant subspace of
`F_P` have a square Gram determinant (part (b) of the orthogonal planes lemma, with `d = 1`);
so `P` is even.

(b), (c) For `η = {a, b}` with `g a = g b` for all
`g ∈ E_Γ`, the matrix of (b) is `Υ = A_a A_b D`, where `D` is the diagonal sign matrix on
`P` with the entry `χ(g) = (-1)^(g a + g b)` on the four-cycle `g(Γ)` (well defined because `χ` is
trivial on `E_Γ`).  The existence of `a ≠ b` is a pigeonhole argument: the five maps
`g ↦ g i` on a group `E_Γ` of order at most `4` take at most `4` values; for `|E_Γ| = 8` with `g_0 ∈ E_Γ` the same is applied to `{g ∈ E_Γ : g 0 = 0}`.
The commuting statement of (b) is stated for equivariant `X` whose nonzero entries lie in
positions `(l, m)` with `l` in the four-cycle of `m` (the form used in the lemma on `ξ_YY`).
-/

open Matrix Finset

namespace ODs

/-! ### Pigeonhole in the group `E` -/

lemma E5_add_self (g : FamR.E5) : g + g = 0 := by
  ext i; exact FamR.zmod2_add_self (g i)

lemma E5_pair_of_le4 (G : Finset FamR.E5) (h0 : (0 : FamR.E5) ∈ G)
    (hadd : ∀ g ∈ G, ∀ h ∈ G, g + h ∈ G) (hc : G.card ≤ 4) :
    ∃ a b : Fin 5, a ≠ b ∧ ∀ g ∈ G, g a = g b := by
  have key : ∃ g1 g2 : FamR.E5, ∀ g ∈ G, g = 0 ∨ g = g1 ∨ g = g2 ∨ g = g1 + g2 := by
    by_cases h1 : ∀ g ∈ G, g = 0
    · exact ⟨0, 0, fun g hg => Or.inl (h1 g hg)⟩
    push_neg at h1
    obtain ⟨g1, hg1, hg1'⟩ := h1
    by_cases h2 : ∀ g ∈ G, g = 0 ∨ g = g1
    · exact ⟨g1, 0, fun g hg => by rcases h2 g hg with h | h <;> simp [h]⟩
    push_neg at h2
    obtain ⟨g2, hg2, hg2a, hg2b⟩ := h2
    refine ⟨g1, g2, fun g hg => ?_⟩
    by_contra hne
    push_neg at hne
    have h12 : g1 + g2 ≠ 0 := by
      intro h
      apply hg2b
      have : g2 = g1 + (g1 + g2) := by rw [← add_assoc, E5_add_self, zero_add]
      rw [this, h, add_zero]
    have h12a : g1 + g2 ≠ g1 := by
      intro h; apply hg2a
      exact add_left_cancel (h.trans (add_zero g1).symm)
    have h12b : g1 + g2 ≠ g2 := by
      intro h; apply hg1'
      exact add_right_cancel (h.trans (zero_add g2).symm)
    have hsub : ({0, g1, g2, g1 + g2, g} : Finset FamR.E5) ⊆ G := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hg1
      · exact hg2
      · exact hadd _ hg1 _ hg2
      · exact hg
    have n3 : g2 ∉ ({g1 + g2, g} : Finset FamR.E5) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h12b.symm, hne.2.2.1.symm⟩
    have n2 : g1 ∉ ({g2, g1 + g2, g} : Finset FamR.E5) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hg2b.symm, h12a.symm, hne.2.1.symm⟩
    have n1 : (0 : FamR.E5) ∉ ({g1, g2, g1 + g2, g} : Finset FamR.E5) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hg1'.symm, hg2a.symm, h12.symm, hne.1.symm⟩
    have hcard : ({0, g1, g2, g1 + g2, g} : Finset FamR.E5).card = 5 := by
      rw [Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2,
        Finset.card_insert_of_notMem n3, Finset.card_pair hne.2.2.2.symm]
    have := Finset.card_le_card hsub
    omega
  obtain ⟨g1, g2, hG⟩ := key
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin 5 => (g1 i, g2 i)) (by simp [ZMod.card])
  refine ⟨a, b, hab, fun g hg => ?_⟩
  simp only [Prod.mk.injEq] at he
  rcases hG g hg with rfl | rfl | rfl | rfl
  · rfl
  · exact he.1
  · exact he.2
  · simp only [Pi.add_apply]; rw [he.1, he.2]

lemma E5_pair_of_le8 (G : Finset FamR.E5) (h0 : (0 : FamR.E5) ∈ G)
    (hadd : ∀ g ∈ G, ∀ h ∈ G, g + h ∈ G) (hc : G.card ≤ 8)
    (hg0 : (fun _ => 1 : FamR.E5) ∈ G) :
    ∃ a b : Fin 5, a ≠ b ∧ ∀ g ∈ G, g a = g b := by
  set g0 : FamR.E5 := fun _ => 1 with hg0def
  set G' := G.filter (fun g => g 0 = 0) with hG'
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hG'c : G'.card ≤ 4 := by
    have hdisj : Disjoint G' (G'.image (· + g0)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
      have h1 := (Finset.mem_filter.mp hx).2
      have h2 := (Finset.mem_filter.mp hy).2
      simp only [Pi.add_apply, hg0def] at h1
      rw [h2, zero_add] at h1
      exact one_ne_zero h1
    have hsub : G' ∪ G'.image (· + g0) ⊆ G := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact (Finset.mem_filter.mp h).1
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
        exact hadd _ (Finset.mem_filter.mp hy).1 _ hg0
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (add_left_injective g0)] at this
    omega
  obtain ⟨a, b, hab, h⟩ := E5_pair_of_le4 G' (Finset.mem_filter.mpr ⟨h0, rfl⟩)
    (fun g hg k hk => Finset.mem_filter.mpr ⟨hadd _ (Finset.mem_filter.mp hg).1 _
      (Finset.mem_filter.mp hk).1, by
        simp only [Pi.add_apply]
        rw [(Finset.mem_filter.mp hg).2, (Finset.mem_filter.mp hk).2, add_zero]⟩) hG'c
  refine ⟨a, b, hab, fun g hg => ?_⟩
  rcases FamR.zmod2_cases (g 0) with h1 | h1
  · exact h g (Finset.mem_filter.mpr ⟨hg, h1⟩)
  · have := h (g + g0) (Finset.mem_filter.mpr ⟨hadd _ hg _ hg0, by
      simp only [Pi.add_apply, hg0def]; rw [h1, h11]⟩)
    simp only [Pi.add_apply] at this
    exact add_right_cancel this

/-- the sign `+1` or `-1` of an element of `ℤ/2` -/
def sz (x : ZMod 2) : ℚ := if x = 0 then 1 else -1

lemma sz_add (x y : ZMod 2) : sz (x + y) = sz x * sz y := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases FamR.zmod2_cases x with rfl | rfl <;> rcases FamR.zmod2_cases y with rfl | rfl
  · simp [sz]
  · simp [sz]
  · simp [sz]
  · rw [h11]; simp [sz]

lemma sz_sq (x : ZMod 2) : sz x * sz x = 1 := by
  unfold sz; split_ifs <;> norm_num

/-- the sign of `i` for `η = {a, b}`: `-1` if `i ∈ η` -/
def csg (a b i : Fin 5) : ℤ := if i = a ∨ i = b then -1 else 1

lemma csg_sq (a b i : Fin 5) : csg a b i * csg a b i = 1 := by
  unfold csg; split_ifs <;> norm_num

lemma sz_single {a b : Fin 5} (hab : a ≠ b) (i : Fin 5) :
    sz ((Pi.single i 1 : FamR.E5) a + (Pi.single i 1 : FamR.E5) b) = (csg a b i : ℚ) := by
  by_cases hia : i = a
  · subst hia
    simp [Pi.single_apply, Ne.symm hab, csg, sz]
  · by_cases hib : i = b
    · subst hib
      simp [Pi.single_apply, Ne.symm hia, hia, csg, sz]
    · simp [Pi.single_apply, Ne.symm hia, Ne.symm hib, hia, hib, csg, sz]

namespace Set53

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

/-- the element `g_0 = {1, ..., 5}` of `E` -/
def g0 : FamR.E5 := fun _ => 1

/-- the group `E_Γ` of the four-cycle `Γ` of `γ` -/
def stabG (γ : ι) : Finset FamR.E5 := univ.filter (fun g => S.cyc (S.act g γ) = S.cyc γ)

lemma mem_stabG {γ : ι} {g : FamR.E5} : g ∈ S.stabG γ ↔ S.cyc (S.act g γ) = S.cyc γ := by
  simp [stabG]

lemma stabG_zero (γ : ι) : (0 : FamR.E5) ∈ S.stabG γ := by
  rw [mem_stabG, S.act_zero]

lemma stabG_add {γ : ι} {g h : FamR.E5} (hg : g ∈ S.stabG γ) (hh : h ∈ S.stabG γ) :
    g + h ∈ S.stabG γ := by
  rw [mem_stabG] at *
  rw [S.act_add, S.cyc_act, hh, ← S.cyc_act, hg]

lemma card_stabG (γ : ι) : (S.stabG γ).card = S.stab γ := by
  unfold FamR.stab FamR.mcount stabG
  rw [Finset.sum_boole, Nat.cast_id]
  have : (univ.filter (fun g : FamR.E5 => γ ∈ S.cyc (S.act g γ))) =
      univ.filter (fun g => S.cyc (S.act g γ) = S.cyc γ) :=
    Finset.filter_congr (fun g _ => by rw [S.mem_cyc_iff]; exact eq_comm)
  rw [this]

lemma card_blk_stabG (γ : ι) : (S.blk γ).card * (S.stabG γ).card = 128 := by
  rw [card_stabG]; exact S.card_blk_mul γ

/-- the pair `η = {a, b}` of part (c) of the even block lemma -/
theorem exists_eta {γ : ι}
    (hdim : 32 ≤ (S.blk γ).card ∨ ((S.blk γ).card = 16 ∧ S.cyc (S.act g0 γ) = S.cyc γ)) :
    ∃ a b : Fin 5, a ≠ b ∧ ∀ g ∈ S.stabG γ, g a + g b = 0 := by
  have hm := S.card_blk_stabG γ
  have hpair : ∃ a b : Fin 5, a ≠ b ∧ ∀ g ∈ S.stabG γ, g a = g b := by
    rcases hdim with h | ⟨h, hg0⟩
    · apply E5_pair_of_le4 _ (S.stabG_zero γ) (fun g hg k hk => S.stabG_add hg hk)
      by_contra hc
      have : 32 * 5 ≤ (S.blk γ).card * (S.stabG γ).card := Nat.mul_le_mul h (by omega)
      omega
    · apply E5_pair_of_le8 _ (S.stabG_zero γ) (fun g hg k hk => S.stabG_add hg hk)
      · rw [h] at hm; omega
      · rw [mem_stabG]; exact hg0
  obtain ⟨a, b, hab, h⟩ := hpair
  exact ⟨a, b, hab, fun g hg => by rw [h g hg]; exact FamR.zmod2_add_self _⟩

/-! ### The sign matrix `D` and the matrix `Υ = A_a A_b D` -/

section Ups

variable (γ : ι) (a b : Fin 5)

/-- the sign of a coordinate: `χ(g)` on the four-cycle `g(Γ)` -/
def sgn (l : ι) : ℚ :=
  if ∃ g : FamR.E5, l ∈ S.cyc (S.act g γ) ∧ g a + g b = 0 then 1 else -1

/-- the diagonal sign matrix on the block of `γ` -/
def Dm : Matrix ι ι ℚ := diagonal (fun l => if l ∈ S.blk γ then S.sgn γ a b l else 0)

/-- the matrix `Υ` of part (b) of the even block lemma -/
def Ups : Matrix ι ι ℚ := S.QA a * S.QA b * S.Dm γ a b

variable {γ a b}

lemma sgn_eq (hG : ∀ g ∈ S.stabG γ, g a + g b = 0) {g : FamR.E5} {l : ι}
    (hl : l ∈ S.cyc (S.act g γ)) : S.sgn γ a b l = sz (g a + g b) := by
  unfold sgn sz
  rcases FamR.zmod2_cases (g a + g b) with h | h
  · rw [if_pos ⟨g, hl, h⟩, if_pos h]
  · have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
    rw [h, if_neg h10, if_neg]
    intro hex
    obtain ⟨g', hl', h'⟩ := hex
    have hc : S.cyc (S.act g γ) = S.cyc (S.act g' γ) := by
      rw [← S.mem_cyc_iff.mp hl, S.mem_cyc_iff.mp hl']
    have hs : g + g' ∈ S.stabG γ := by
      rw [mem_stabG, S.act_add, S.cyc_act, ← hc, ← S.cyc_act, S.act_act]
    have := hG _ hs
    simp only [Pi.add_apply] at this
    have e : g a + g' a + (g b + g' b) = (g a + g b) + (g' a + g' b) := by ring
    rw [e, h, h', add_zero] at this
    exact h10 this

/-- the diagonal entry of `D` -/
def dval (l : ι) : ℚ := if l ∈ S.blk γ then S.sgn γ a b l else 0

lemma dval_cyc (hG : ∀ g ∈ S.stabG γ, g a + g b = 0) {l m : ι} (h : l ∈ S.cyc m) :
    S.dval (γ := γ) (a := a) (b := b) l = S.dval (γ := γ) (a := a) (b := b) m := by
  have hcm : S.cyc l = S.cyc m := S.mem_cyc_iff.mp h
  have hiff : l ∈ S.blk γ ↔ m ∈ S.blk γ := by
    have hl : S.blk l = S.blk m := by
      have := S.cyc_sub_blk m h
      exact S.blk_eq_of_mem this
    rw [S.mem_blk_iff, S.mem_blk_iff, hl]
  unfold dval
  by_cases hm : m ∈ S.blk γ
  · rw [if_pos (hiff.mpr hm), if_pos hm]
    obtain ⟨g, hg⟩ := S.mem_blk.mp hm
    have hl' : l ∈ S.cyc (S.act g γ) := by
      rw [← S.mem_cyc_iff.mp hg, ← hcm]; exact S.self_mem_cyc l
    rw [S.sgn_eq hG hg, S.sgn_eq hG hl']
  · rw [if_neg (mt hiff.mp hm), if_neg hm]

lemma dval_pi (hab : a ≠ b) (hG : ∀ g ∈ S.stabG γ, g a + g b = 0) (i : Fin 5) (l : ι) :
    S.dval (γ := γ) (a := a) (b := b) (S.pi i l) =
      (csg a b i : ℚ) * S.dval (γ := γ) (a := a) (b := b) l := by
  have hP := S.isUnion_blk γ
  unfold dval
  by_cases hl : l ∈ S.blk γ
  · rw [if_pos ((S.pi_mem_iff hP i l).mpr hl), if_pos hl]
    obtain ⟨g, hg⟩ := S.mem_blk.mp hl
    have h2 : S.pi i l ∈ S.cyc (S.act (Pi.single i 1 + g) γ) := by
      rw [S.act_add, S.act_single, S.cyc_pi]
      exact Finset.mem_image_of_mem _ hg
    rw [S.sgn_eq hG h2, S.sgn_eq hG hg, ← sz_single hab i, ← sz_add]
    congr 1
    simp only [Pi.add_apply]
    ring
  · rw [if_neg (mt (S.pi_mem_iff hP i l).mp hl), if_neg hl, mul_zero]

lemma Dm_eq : S.Dm γ a b = diagonal (fun l => S.dval (γ := γ) (a := a) (b := b) l) := rfl

/-- `X D = D X` for `X` with nonzero entries only inside four-cycles -/
lemma Dm_comm (hG : ∀ g ∈ S.stabG γ, g a + g b = 0) (X : Matrix ι ι ℚ)
    (hX : ∀ l m, X l m ≠ 0 → l ∈ S.cyc m) : X * S.Dm γ a b = S.Dm γ a b * X := by
  rw [Dm_eq]
  ext l m
  rw [mul_diagonal, diagonal_mul]
  by_cases h : X l m = 0
  · rw [h, zero_mul, mul_zero]
  · rw [S.dval_cyc hG (hX l m h), mul_comm]

lemma SC_A_Dm (hab : a ≠ b) (hG : ∀ g ∈ S.stabG γ, g a + g b = 0) (i : Fin 5) :
    SC (csg a b i) (S.QA i) (S.Dm γ a b) := by
  unfold SC
  rw [Dm_eq]
  ext l m
  rw [Matrix.smul_apply, mul_diagonal, diagonal_mul, zsmul_eq_mul]
  by_cases h : S.A i l m = 0
  · have h0 : S.QA i l m = 0 := by
      show ((S.A i l m : ℤ) : ℚ) = 0
      rw [h]; simp
    rw [h0]; simp
  · have hm : m = S.pi i l := (S.A_ne_zero_iff i l m).mp h
    rw [hm, S.dval_pi hab hG]
    ring

lemma Dm_sq : S.Dm γ a b * S.Dm γ a b = ind (S.blk γ) := by
  unfold Dm ind
  rw [diagonal_mul_diagonal]
  congr 1
  funext l
  split_ifs with hl
  · unfold sgn; split_ifs <;> norm_num
  · norm_num

lemma Dm_symm : (S.Dm γ a b)ᵀ = S.Dm γ a b := by unfold Dm; exact diagonal_transpose _

lemma SC_Dm_AA (hab : a ≠ b) (hG : ∀ g ∈ S.stabG γ, g a + g b = 0) :
    SC 1 (S.Dm γ a b) (S.QA a * S.QA b) := by
  have h1 := SC_symm' (csg_sq a b a) (S.SC_A_Dm hab hG a)
  have h2 := SC_symm' (csg_sq a b b) (S.SC_A_Dm hab hG b)
  have := h1.mul h2
  have e : csg a b a * csg a b b = 1 := by unfold csg; simp
  rwa [e] at this

lemma SC_A_AA (hab : a ≠ b) (i : Fin 5) : SC (csg a b i) (S.QA i) (S.QA a * S.QA b) := by
  have := (S.SC_AA i a).qz.mul (S.SC_AA i b).qz
  have e : ((if i = a then (1 : ℤ) else -1) * if i = b then 1 else -1) = csg a b i := by
    unfold csg
    by_cases hia : i = a
    · subst hia; simp [hab]
    · by_cases hib : i = b
      · subst hib; simp [hia]
      · simp [hia, hib]
  rwa [e] at this

lemma AA_sq (hab : a ≠ b) : (S.QA a * S.QA b) * (S.QA a * S.QA b) = -1 := by
  have := sq_of_SC (S.SC_QAA (Ne.symm hab))
  rw [this, S.QA_sq, S.QA_sq]
  simp

lemma AA_transpose : (S.QA a * S.QA b)ᵀ = S.QA b * S.QA a := by
  rw [transpose_mul, S.QA_skew, S.QA_skew]
  simp

lemma AA_bd : S.BD (S.QA a * S.QA b) := S.bd_mul (S.bd_A a) (S.bd_A b)

theorem Ups_props (hab : a ≠ b) (hG : ∀ g ∈ S.stabG γ, g a + g b = 0) :
    S.IsEquiv (S.Ups γ a b) ∧ LiesIn (S.Ups γ a b) (S.blk γ) (S.blk γ) ∧
      (S.Ups γ a b)ᵀ = -S.Ups γ a b ∧ S.Ups γ a b * S.Ups γ a b = -ind (S.blk γ) ∧
      ∀ X : Matrix ι ι ℚ, S.IsEquiv X → (∀ l m, X l m ≠ 0 → l ∈ S.cyc m) →
        S.Ups γ a b * X = X * S.Ups γ a b := by
  have hDA := S.SC_Dm_AA hab hG
  have hDAc : S.Dm γ a b * (S.QA a * S.QA b) = (S.QA a * S.QA b) * S.Dm γ a b :=
    comm_of_SC1 hDA
  refine ⟨⟨fun i => ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- commutes with `A_i`
    have := (S.SC_A_AA hab i).mul (S.SC_A_Dm hab hG i)
    rw [csg_sq] at this
    exact comm_of_SC1 this
  · -- commutes with `B`
    have hBD : SC 1 (qz S.B) (S.Dm γ a b) := by
      unfold SC; rw [one_smul]
      refine S.Dm_comm hG _ (fun l m h => ?_)
      rw [qz_apply, Int.cast_ne_zero] at h
      have hm : m ∈ S.N l := S.mem_N.mpr h
      have : m ∈ S.cyc l := S.mem_cyc.mpr (Or.inr (Or.inr hm))
      rw [S.mem_cyc_iff.mp this]
      exact S.self_mem_cyc l
    have hBAA : SC 1 (qz S.B) (S.QA a * S.QA b) := by
      have := (S.SC_BA a).qz.mul (S.SC_BA b).qz
      rwa [show ((-1 : ℤ) * -1) = 1 by norm_num] at this
    have := hBAA.mul hBD
    rw [one_mul] at this
    exact comm_of_SC1 this
  · -- lies in `P × P`
    intro l m h
    unfold Ups at h
    rw [Dm_eq, mul_diagonal] at h
    have h1 : (S.QA a * S.QA b) l m ≠ 0 := left_ne_zero_of_mul h
    have h2 : S.dval (γ := γ) (a := a) (b := b) m ≠ 0 := right_ne_zero_of_mul h
    have hm : m ∈ S.blk γ := by
      by_contra hm; apply h2; unfold dval; rw [if_neg hm]
    have hb := S.AA_bd l m h1
    refine ⟨?_, hm⟩
    rw [← S.blk_eq_of_mem hm, hb]
    exact S.self_mem_blk l
  · -- skew
    unfold Ups
    rw [transpose_mul, S.AA_transpose, Dm_symm]
    have e : S.QA b * S.QA a = -(S.QA a * S.QA b) := by
      have := S.SC_QAA (Ne.symm hab)
      unfold SC at this; rw [this]; simp
    rw [e, Matrix.mul_neg, hDAc]
  · -- square
    unfold Ups
    calc S.QA a * S.QA b * S.Dm γ a b * (S.QA a * S.QA b * S.Dm γ a b)
        = S.QA a * S.QA b * (S.Dm γ a b * (S.QA a * S.QA b)) * S.Dm γ a b := by
          simp only [Matrix.mul_assoc]
      _ = S.QA a * S.QA b * ((S.QA a * S.QA b) * S.Dm γ a b) * S.Dm γ a b := by rw [hDAc]
      _ = ((S.QA a * S.QA b) * (S.QA a * S.QA b)) * (S.Dm γ a b * S.Dm γ a b) := by
          simp only [Matrix.mul_assoc]
      _ = -ind (S.blk γ) := by rw [S.AA_sq hab, S.Dm_sq]; simp
  · -- commutes with `X`
    intro X hX hXc
    unfold Ups
    have hXa := hX.1 a
    have hXb := hX.1 b
    calc S.QA a * S.QA b * S.Dm γ a b * X = S.QA a * (S.QA b * (S.Dm γ a b * X)) := by
          simp only [Matrix.mul_assoc]
      _ = S.QA a * ((S.QA b * X) * S.Dm γ a b) := by
          rw [← S.Dm_comm hG X hXc, Matrix.mul_assoc]
      _ = (S.QA a * X) * S.QA b * S.Dm γ a b := by
          rw [hXb]; simp only [Matrix.mul_assoc]
      _ = X * (S.QA a * S.QA b * S.Dm γ a b) := by
          rw [hXa]; simp only [Matrix.mul_assoc]

end Ups

/-- part (a) of the even block lemma -/
theorem even_a {P : Finset ι} (Υ : Matrix ι ι ℚ) (hs : Υᵀ = -Υ) (hsq : Υ * Υ = -ind P)
    (V : Submodule ℚ (ι → ℚ)) (hV : V ≤ S.Fsp P) (hmap : ∀ v ∈ V, Υ *ᵥ v ∈ V) {d : ℕ}
    (b : Fin d → ι → ℚ) (hb : IsQBasis V b) : IsSquare (gram b).det := by
  refine Lat.planes2b_one V Υ hs hmap (fun v hv => ?_) b hb
  rw [mulVec_mulVec, hsq, neg_mulVec, ind_mulVec_of_supp (hV hv).2]

lemma not_odd_of_square {d : ℕ} {b : Fin d → ι → ℚ} (hli : LinearIndependent ℚ b)
    (h : IsSquare (gram b).det) : ¬ Odd (padicValRat 2 (gram b).det) := by
  obtain ⟨r, hr⟩ := h
  have h0 := gram_det_ne_zero hli
  rw [hr] at h0 ⊢
  have hr0 : r ≠ 0 := fun h => h0 (by rw [h, mul_zero])
  rw [padicValRat.mul hr0 hr0, Int.not_odd_iff_even]
  exact ⟨_, rfl⟩

/-- part (a) of the even block lemma: `P` is even -/
theorem even_a' {P : Finset ι} (Υ : Matrix ι ι ℚ) (hE : S.IsEquiv Υ)
    (hL : LiesIn Υ P P) (hs : Υᵀ = -Υ) (hsq : Υ * Υ = -ind P) : ¬ S.IsOdd P := by
  rintro ⟨d, b, hb, hodd⟩
  exact not_odd_of_square hb.1
    (S.even_a Υ hs hsq (S.Fsp P) le_rfl (fun v hv => S.mulVec_Fsp hE hL hv) b hb) hodd

/-- parts (b) and (c) of the even block lemma: the matrix `Υ` for a block of dimension at least
`32`, or of dimension `16` with `g_0 ∈ E_Γ` -/
theorem even_bc {γ : ι}
    (hdim : 32 ≤ (S.blk γ).card ∨
      ((S.blk γ).card = 16 ∧ S.cyc (S.act g0 γ) = S.cyc γ)) :
    ∃ Υ : Matrix ι ι ℚ, S.IsEquiv Υ ∧ LiesIn Υ (S.blk γ) (S.blk γ) ∧ Υᵀ = -Υ ∧
      Υ * Υ = -ind (S.blk γ) ∧
      ∀ X : Matrix ι ι ℚ, S.IsEquiv X → (∀ l m, X l m ≠ 0 → l ∈ S.cyc m) →
        Υ * X = X * Υ := by
  obtain ⟨a, b, hab, hG⟩ := S.exists_eta hdim
  exact ⟨S.Ups γ a b, S.Ups_props hab hG⟩

/-- part (c) of the even block lemma: blocks of dimension at least `32` are even -/
theorem even_c {p : ι} (hdim : 32 ≤ (S.blk p).card) : ¬ S.IsOdd (S.blk p) := by
  obtain ⟨Υ, hE, hL, hs, hsq, -⟩ := S.even_bc (Or.inl hdim)
  exact S.even_a' Υ hE hL hs hsq

/-- part (c) of the even block lemma: a block of dimension `16` with `g_0 ∈ E_Γ` is even -/
theorem even_c16 {p : ι} (hdim : (S.blk p).card = 16) (hg0 : S.cyc (S.act g0 p) = S.cyc p) :
    ¬ S.IsOdd (S.blk p) := by
  obtain ⟨Υ, hE, hL, hs, hsq, -⟩ := S.even_bc (Or.inr ⟨hdim, hg0⟩)
  exact S.even_a' Υ hE hL hs hsq

end

end Set53
end ODs
