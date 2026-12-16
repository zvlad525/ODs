import ODs.Six.Frame

/-!
# The end of the proof of the theorem that `OD(n; 1, 1, 1, 1, 1, 1, 2, 3)` forces `32 ∣ n`

The odd blocks are the blocks `T` with `ν_T = 2`, the odd blocks of `𝒩` and the blocks of `𝒰`
(blocks of dimension at least `32` are even).  The odd blocks of `𝒩` come in pairs (the chain lemma
for dimensions `16` and `32` and the pair lemma for blocks of dimension `16`), and so do the
attached blocks `T` with `ν_T = 2` (the link lemma for dimensions `16` and `8`).  The counting lemma
for the matrix `φ` of `Frame.lean` shows that the number of the blocks `T` with `ν_T = 2` that are
not attached plus the number of the blocks of `𝒰` is even.  So the number of the odd blocks is even,
against the parity rule for unions of blocks and part (e) of the lemma on the maps `ζ_PQ` and
`ξ_PQ`.
-/

open Matrix Finset

namespace ODs
namespace Set53

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

/-- the partner of an attached block -/
def IsPartner (P Q : Finset ι) : Prop :=
  S.IsAtt P ∧ S.IsT Q ∧ Q ≠ P ∧ ∃ u, (S.blk u).card = 16 ∧ S.Linked P (S.blk u) ∧
    S.Linked Q (S.blk u) ∧ ¬ S.InU (S.blk u)

lemma partner_exists {P : Finset ι} (h : S.IsAtt P) : ∃ Q, S.IsPartner P Q := by
  obtain ⟨hT, u, h16, hlu, hnU⟩ := h
  obtain ⟨t, rfl, h8⟩ := S.IsT_blk hT
  obtain ⟨t', h8', ht't, hlut', -, -, -⟩ := S.att_facts h8 h16 hlu hnU
  exact ⟨S.blk t', ⟨hT, u, h16, hlu, hnU⟩, ⟨S.blk_mem_blocks t', h8'⟩, ht't, u, h16, hlu,
    S.linked_symm hlut', hnU⟩

lemma partner_facts {P Q : Finset ι} (h : S.IsPartner P Q) :
    S.IsAtt Q ∧ S.IsPartner Q P ∧ S.nu Q = S.nu P := by
  obtain ⟨hP, hQ, hQP, u, h16, hlP, hlQ, hnU⟩ := h
  obtain ⟨t, rfl, h8⟩ := S.IsT_blk hP.1
  obtain ⟨q, rfl, h8q⟩ := S.IsT_blk hQ
  obtain ⟨t', h8', ht't, hlut', hnu, -, hfr⟩ := S.att_facts h8 h16 hlP hnU
  have hq : S.blk q = S.blk t' := by
    rcases hfr _ (Or.inl hQ) hlQ with h | h
    · exact absurd h hQP
    · exact h
  refine ⟨⟨hQ, u, h16, hlQ, hnU⟩, ⟨⟨hQ, u, h16, hlQ, hnU⟩, hP.1, hQP.symm, u, h16, hlQ, hlP, hnU⟩,
    by rw [hq]; exact hnu.symm⟩

lemma partner_unique {P Q Q' : Finset ι} (h : S.IsPartner P Q) (h' : S.IsPartner P Q') :
    Q = Q' := by
  obtain ⟨hP, hQ, hQP, u, h16, hlP, hlQ, hnU⟩ := h
  obtain ⟨-, hQ', hQ'P, u', h16', hlP', hlQ', -⟩ := h'
  obtain ⟨t, rfl, h8⟩ := S.IsT_blk hP.1
  have huu : S.blk u = S.blk u' := S.eight_one16 h8 h16 h16' hlP hlP'
  rw [← huu] at hlQ'
  obtain ⟨t', -, -, -, -, -, hfr⟩ := S.att_facts h8 h16 hlP hnU
  rcases hfr _ (Or.inl hQ) hlQ with h1 | h1
  · exact absurd h1 hQP
  · rcases hfr _ (Or.inl hQ') hlQ' with h2 | h2
    · exact absurd h2 hQ'P
    · rw [h1, h2]

/-- the partner of a block of `𝒩` -/
def IsNPartner (P Q : Finset ι) : Prop :=
  S.InN P ∧ Q ∈ S.blocks ∧ Q.card = 16 ∧ S.Linked P Q

lemma npartner_exists {P : Finset ι} (hPb : P ∈ S.blocks) (h : S.InN P) :
    ∃ Q, S.IsNPartner P Q := by
  obtain ⟨h16, y, h32, hly⟩ := h
  obtain ⟨u, rfl⟩ := S.mem_blocks.mp hPb
  obtain ⟨-, u', h16', hlu', -, -⟩ := S.a6_nine_a h16 h32 hly
  exact ⟨S.blk u', ⟨h16, y, h32, hly⟩, S.blk_mem_blocks u', h16', hlu'⟩

lemma npartner_facts {P Q : Finset ι} (hPb : P ∈ S.blocks) (h : S.IsNPartner P Q) :
    S.InN Q ∧ S.IsNPartner Q P ∧ (S.IsOdd P ↔ S.IsOdd Q) := by
  obtain ⟨⟨h16, y, h32, hly⟩, hQb, h16q, hl⟩ := h
  obtain ⟨u, rfl⟩ := S.mem_blocks.mp hPb
  obtain ⟨q, rfl⟩ := S.mem_blocks.mp hQb
  obtain ⟨y', h32', hly'⟩ := S.a6_nine_b h16 h32 hly h16q hl
  obtain ⟨-, -, -, -, -, hodd⟩ := S.a6_pair h16 h16q hl
  exact ⟨⟨h16q, y', h32', hly'⟩, ⟨⟨h16q, y', h32', hly'⟩, S.blk_mem_blocks u, h16,
    S.linked_symm hl⟩, hodd⟩

lemma npartner_unique {P Q Q' : Finset ι} (hPb : P ∈ S.blocks) (h : S.IsNPartner P Q)
    (h' : S.IsNPartner P Q') : Q = Q' := by
  obtain ⟨⟨h16, y, h32, hly⟩, hQb, h16q, hl⟩ := h
  obtain ⟨-, hQb', h16q', hl'⟩ := h'
  obtain ⟨u, rfl⟩ := S.mem_blocks.mp hPb
  obtain ⟨q, rfl⟩ := S.mem_blocks.mp hQb
  obtain ⟨q', rfl⟩ := S.mem_blocks.mp hQb'
  obtain ⟨-, u', -, -, -, hlinks⟩ := S.a6_nine_a h16 h32 hly
  have e1 : S.blk q = S.blk u' := by
    rcases hlinks q hl with h | h
    · rw [h] at h16q; omega
    · exact h
  have e2 : S.blk q' = S.blk u' := by
    rcases hlinks q' hl' with h | h
    · rw [h] at h16q'; omega
    · exact h
  rw [e1, e2]

/-- a set with a fixed-point-free involution given by a functional relation has an even number
of elements -/
lemma even_of_rel {α : Type*} [DecidableEq α] (s : Finset α) (R : α → α → Prop)
    (hex : ∀ x ∈ s, ∃ y, R x y) (hmem : ∀ x ∈ s, ∀ y, R x y → y ∈ s)
    (hsymm : ∀ x ∈ s, ∀ y, R x y → R y x) (huniq : ∀ x ∈ s, ∀ y y', R x y → R x y' → y = y')
    (hne : ∀ x ∈ s, ∀ y, R x y → y ≠ x) : Even s.card := by
  classical
  let f : α → α := fun x => if h : ∃ y, R x y then h.choose else x
  have hf : ∀ x ∈ s, R x (f x) := fun x hx => by
    simp only [f, dif_pos (hex x hx)]; exact (hex x hx).choose_spec
  refine CountAux.even_card_of_invol f _ s rfl (fun x hx => hmem x hx _ (hf x hx))
    (fun x hx => ?_) (fun x hx => hne x hx _ (hf x hx))
  have h1 := hf x hx
  have hy : f x ∈ s := hmem x hx _ h1
  exact huniq _ hy _ _ (hf _ hy) (hsymm x hx _ h1)

lemma card_filter_subtype {α : Type*} [DecidableEq α] (s : Finset α) (q : α → Prop)
    [DecidablePred q] :
    (Finset.univ.filter (fun i : s => q i.1)).card = (s.filter q).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
  · rintro ⟨hx, hq⟩; exact ⟨⟨x, hx⟩, hq, rfl⟩

open Classical in
/-- the conclusion of the counting lemma for the frame vectors -/
lemma frame_count :
    Even ((S.blocks.filter (fun P => S.IsT P ∧ S.nu P = 2 ∧ ¬ S.IsAtt P)).card +
      (S.blocks.filter (fun P => S.InU P)).card) := by
  have hcount := a6_count (I := S.Ind) (fun i => S.bv i.1 ⬝ᵥ S.bv i.1)
    (fun i => (S.bv_facts i.2).2) (Matrix.of fun k i => S.phi k.1 i.1)
    (fun i => if S.IsAtt i.1.1 then (2 : ℚ) else 0) (fun i => by split_ifs <;> simp)
    (fun i k => S.phi_symm i.2 k.2) (fun i => S.phi_diag i.2)
    (fun i k _ => S.phi_prod i.2 k.2) (by
      ext k i
      rw [mul_apply, diagonal_apply]
      simp only [of_apply]
      rw [Finset.sum_coe_sort S.Ind (fun l => S.phi k.1 l * S.phi l i.1), S.phi_sq i.2 k.2]
      by_cases hki : k = i
      · rw [if_pos hki, if_pos (by rw [hki])]; subst hki; rfl
      · rw [if_neg hki, if_neg (fun h => hki (Subtype.ext h))])
  rw [card_filter_subtype S.Ind (fun p => S.bv p ⬝ᵥ S.bv p = 2 ∧
    (if S.IsAtt p.1 then (2 : ℚ) else 0) = 0)] at hcount
  have hset : S.Ind.filter (fun p => S.bv p ⬝ᵥ S.bv p = 2 ∧
      (if S.IsAtt p.1 then (2 : ℚ) else 0) = 0) =
      (S.blocks.filter (fun P => S.IsT P ∧ S.nu P = 2 ∧ ¬ S.IsAtt P)).image (fun P => (P, 0)) ∪
      (S.blocks.filter (fun P => S.InU P)).image (fun P => (P, 1)) := by
    ext ⟨P, j⟩
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hp, hn, hl⟩
      rcases (S.mem_Ind).mp hp with ⟨hT, hj⟩ | hU
      · left
        refine ⟨P, ⟨hT.1, hT, ?_, ?_⟩, rfl, hj.symm⟩
        · rw [S.bv_T hT] at hn; exact hn
        · intro ha; rw [if_pos ha] at hl; norm_num at hl
      · right
        refine ⟨P, ⟨hU.1, hU⟩, rfl, ?_⟩
        obtain ⟨-, -, h11, -⟩ := S.fU_spec hU
        fin_cases j
        · simp only [Fin.zero_eta] at hn
          rw [S.bv_U hU, h11] at hn; norm_num at hn
        · rfl
    · rintro (⟨Q, ⟨hQb, hT, hn, ha⟩, rfl, rfl⟩ | ⟨Q, ⟨hQb, hU⟩, rfl, rfl⟩)
      · refine ⟨(S.mem_Ind).mpr (Or.inl ⟨hT, rfl⟩), by rw [S.bv_T hT]; exact hn, by
          rw [if_neg ha]⟩
      · obtain ⟨-, -, -, h22⟩ := S.fU_spec hU
        refine ⟨(S.mem_Ind).mpr (Or.inr hU), by rw [S.bv_U hU]; exact h22, ?_⟩
        rw [if_neg (fun ha => by have := ha.1.2; rw [hU.2.1] at this; norm_num at this)]
  rw [hset, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun a b h => by
    simpa using h), Finset.card_image_of_injective _ (fun a b h => by simpa using h)] at hcount
  · exact hcount
  · rw [Finset.disjoint_left]
    rintro ⟨P, j⟩ h1 h2
    obtain ⟨_, -, h1'⟩ := Finset.mem_image.mp h1
    obtain ⟨_, -, h2'⟩ := Finset.mem_image.mp h2
    rw [← h1'] at h2'
    simp at h2'

include S in
/-- the end of the proof: the setting of the proof of `32 ∣ n` is contradictory -/
theorem core : False := by
  classical
  have hodd : Odd (S.blocks.filter S.IsOdd).card := (S.odd_univ_iff).mp S.univ_odd
  -- the odd blocks
  have hsplit : S.blocks.filter S.IsOdd =
      (S.blocks.filter (fun P => S.IsT P ∧ S.nu P = 2 ∧ S.IsAtt P) ∪
        S.blocks.filter (fun P => S.IsT P ∧ S.nu P = 2 ∧ ¬ S.IsAtt P)) ∪
      (S.blocks.filter (fun P => S.InN P ∧ S.IsOdd P) ∪
        S.blocks.filter (fun P => S.InU P)) := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hPb, ho⟩
      obtain ⟨p, rfl⟩ := S.mem_blocks.mp hPb
      rcases S.card_blk p with h | h | h | h | h
      · have hn : S.nu (S.blk p) = 2 := (S.odd_T_iff h).mp ho
        by_cases ha : S.IsAtt (S.blk p)
        · exact Or.inl (Or.inl ⟨hPb, ⟨hPb, h⟩, hn, ha⟩)
        · exact Or.inl (Or.inr ⟨hPb, ⟨hPb, h⟩, hn, ha⟩)
      · by_cases hN : S.InN (S.blk p)
        · exact Or.inr (Or.inl ⟨hPb, hN, ho⟩)
        · exact Or.inr (Or.inr ⟨hPb, hPb, h, ho, hN⟩)
      · exact absurd ho (S.even_c (by omega))
      · exact absurd ho (S.even_c (by omega))
      · exact absurd ho (S.even_c (by omega))
    · rintro (((⟨hPb, hT, hn, -⟩ | ⟨hPb, hT, hn, -⟩)) | (⟨hPb, -, ho⟩ | ⟨hPb, hU⟩))
      · obtain ⟨t, rfl, h8⟩ := S.IsT_blk hT
        exact ⟨hPb, (S.odd_T_iff h8).mpr hn⟩
      · obtain ⟨t, rfl, h8⟩ := S.IsT_blk hT
        exact ⟨hPb, (S.odd_T_iff h8).mpr hn⟩
      · exact ⟨hPb, ho⟩
      · exact ⟨hPb, hU.2.2.1⟩
  have hd1 : Disjoint (S.blocks.filter (fun P => S.IsT P ∧ S.nu P = 2 ∧ S.IsAtt P))
      (S.blocks.filter (fun P => S.IsT P ∧ S.nu P = 2 ∧ ¬ S.IsAtt P)) := by
    rw [Finset.disjoint_filter]; intro P _ h1 h2; exact h2.2.2 h1.2.2
  have hd2 : Disjoint (S.blocks.filter (fun P => S.InN P ∧ S.IsOdd P))
      (S.blocks.filter (fun P => S.InU P)) := by
    rw [Finset.disjoint_filter]; intro P _ h1 h2; exact h2.2.2.2 h1.1
  have hd3 : Disjoint (S.blocks.filter (fun P => S.IsT P ∧ S.nu P = 2 ∧ S.IsAtt P) ∪
        S.blocks.filter (fun P => S.IsT P ∧ S.nu P = 2 ∧ ¬ S.IsAtt P))
      (S.blocks.filter (fun P => S.InN P ∧ S.IsOdd P) ∪
        S.blocks.filter (fun P => S.InU P)) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [Finset.disjoint_filter] <;> intro P _ h1 h2
    · have := h2.1.1; rw [h1.1.2] at this; norm_num at this
    · have := h2.2.1; rw [h1.1.2] at this; norm_num at this
    · have := h2.1.1; rw [h1.1.2] at this; norm_num at this
    · have := h2.2.1; rw [h1.1.2] at this; norm_num at this
  rw [hsplit, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd1,
    Finset.card_union_of_disjoint hd2] at hodd
  -- the attached blocks with `ν = 2` come in pairs
  have hA : Even (S.blocks.filter (fun P => S.IsT P ∧ S.nu P = 2 ∧ S.IsAtt P)).card := by
    refine even_of_rel _ S.IsPartner (fun P hP => S.partner_exists (Finset.mem_filter.mp hP).2.2.2)
      (fun P hP Q hQ => ?_) (fun P _ Q hQ => (S.partner_facts hQ).2.1)
      (fun P _ Q Q' h h' => S.partner_unique h h') (fun P _ Q hQ => hQ.2.2.1)
    obtain ⟨hatt, hpart, hnu⟩ := S.partner_facts hQ
    exact Finset.mem_filter.mpr ⟨hatt.1.1, hatt.1, by rw [hnu]; exact (Finset.mem_filter.mp hP).2.2.1,
      hatt⟩
  -- the odd blocks of `𝒩` come in pairs
  have hN : Even (S.blocks.filter (fun P => S.InN P ∧ S.IsOdd P)).card := by
    refine even_of_rel _ S.IsNPartner
      (fun P hP => S.npartner_exists (Finset.mem_filter.mp hP).1 (Finset.mem_filter.mp hP).2.1)
      (fun P hP Q hQ => ?_)
      (fun P hP Q hQ => (S.npartner_facts (Finset.mem_filter.mp hP).1 hQ).2.1)
      (fun P hP Q Q' h h' => S.npartner_unique (Finset.mem_filter.mp hP).1 h h')
      (fun P _ Q hQ => hQ.2.2.2.1.symm)
    obtain ⟨hPb, -, ho⟩ := Finset.mem_filter.mp hP
    obtain ⟨hNQ, -, hoddQ⟩ := S.npartner_facts hPb hQ
    exact Finset.mem_filter.mpr ⟨hQ.2.1, hNQ, hoddQ.mp ho⟩
  have hF := S.frame_count
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hN
  obtain ⟨c, hc⟩ := hF
  obtain ⟨d, hd⟩ := hodd
  omega


end

end Set53
end ODs
