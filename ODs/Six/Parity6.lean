import ODs.Six.Lat2

/-!
# Parity of subspaces and the parity rule for unions of blocks; part (e) of the lemma on the maps `ζ_PQ` and `ξ_PQ`

`QOdd V`: the Gram determinant of a basis of `V` has an odd `2`-adic valuation.  It does not
depend on the basis (two bases differ by an invertible matrix `T`, and the Gram determinants
differ by `det(T)^2`).  For an orthogonal sum the Gram determinant is the product, so the parity
of the set of all coordinates is the parity of the number of odd blocks (the parity rule for unions
of blocks).  The set of all blocks is odd by part (a) of the key lattice lemma, applied to `Z`
(part (e) of the lemma on the maps `ζ_PQ` and `ξ_PQ`).
-/

open Matrix Finset

namespace ODs

section ParityGen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma gram_det_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ] {b : κ → ι → ℚ}
    (hli : LinearIndependent ℚ b) : (gram b).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hA : (∑ i, c i • b i) ⬝ᵥ (∑ i, c i • b i) = ∑ i, ∑ j, c i * (c j * (b i ⬝ᵥ b j)) := by
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_dotProduct, dotProduct_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [dotProduct_smul, smul_eq_mul]
  have hB : c ⬝ᵥ (gram b *ᵥ c) = ∑ i, ∑ j, c i * (c j * (b i ⬝ᵥ b j)) := by
    show ∑ i, c i * (gram b *ᵥ c) i = _
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show c i * ∑ j, gram b i j * c j = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    show c i * ((b i ⬝ᵥ b j) * c j) = c i * (c j * (b i ⬝ᵥ b j))
    ring
  have h1 : (∑ i, c i • b i) ⬝ᵥ (∑ i, c i • b i) = c ⬝ᵥ (gram b *ᵥ c) := by rw [hA, hB]
  rw [hc, dotProduct_zero] at h1
  have h2 : ∑ i, c i • b i = 0 := dotProduct_self_eq_zero.mp h1
  exact hc0 (funext (Fintype.linearIndependent_iff.mp hli c h2))

lemma gram_change {κ κ' : Type*} [Fintype κ] [Fintype κ'] (b : κ → ι → ℚ) (b' : κ' → ι → ℚ)
    (T : Matrix κ κ' ℚ) (hT : ∀ j, b' j = ∑ i, T i j • b i) :
    gram b' = Tᵀ * gram b * T := by
  ext j k
  have hL : gram b' j k = ∑ i, ∑ l, T i j * T l k * (b i ⬝ᵥ b l) := by
    show b' j ⬝ᵥ b' k = _
    rw [hT j, hT k, sum_dotProduct]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_dotProduct, dotProduct_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [dotProduct_smul, smul_eq_mul]; ring
  have hR : (Tᵀ * gram b * T) j k = ∑ i, ∑ l, T i j * T l k * (b i ⬝ᵥ b l) := by
    simp only [mul_apply, transpose_apply, gram, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => ?_))
    ring
  rw [hL, hR]

lemma qbasis_card' {κ : Type*} [Fintype κ] {V : Submodule ℚ (ι → ℚ)} {b : κ → ι → ℚ}
    (hb : IsQBasis V b) : Fintype.card κ = Module.finrank ℚ V := by
  rw [← hb.2, finrank_span_eq_card hb.1]

/-- two bases indexed by the same type give the same parity -/
lemma parity_same {κ : Type*} [Fintype κ] [DecidableEq κ] {V : Submodule ℚ (ι → ℚ)}
    {b b' : κ → ι → ℚ} (hb : IsQBasis V b) (hb' : IsQBasis V b') :
    Odd (padicValRat 2 (gram b).det) ↔ Odd (padicValRat 2 (gram b').det) := by
  have hT : ∀ j, ∃ c : κ → ℚ, ∑ i, c i • b i = b' j := by
    intro j
    have : b' j ∈ V := by rw [← hb'.2]; exact Submodule.subset_span ⟨j, rfl⟩
    rw [← hb.2] at this
    exact (Submodule.mem_span_range_iff_exists_fun ℚ).mp this
  choose c hc using hT
  set T : Matrix κ κ ℚ := Matrix.of fun i j => c j i
  have hg := gram_change b b' T (fun j => (hc j).symm)
  have hdet : (gram b').det = T.det ^ 2 * (gram b).det := by
    rw [hg, det_mul, det_mul, det_transpose]; ring
  have h1 := gram_det_ne_zero hb.1
  have h2 := gram_det_ne_zero hb'.1
  have hT0 : T.det ≠ 0 := by
    intro h0; rw [hdet, h0] at h2; simp at h2
  rw [hdet, padicValRat.mul (pow_ne_zero 2 hT0) h1, padicValRat.pow]
  constructor
  · rintro ⟨r, hr⟩; exact ⟨r + padicValRat 2 T.det, by rw [hr]; push_cast; ring⟩
  · rintro ⟨r, hr⟩; exact ⟨r - padicValRat 2 T.det, by push_cast at hr ⊢; linarith⟩

/-- the parity of a basis does not change under a change of the index type -/
lemma parity_equiv {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    (σ : κ' ≃ κ) (b : κ → ι → ℚ) : (gram (b ∘ σ)).det = (gram b).det := by
  have : gram (b ∘ σ) = (gram b).submatrix σ σ := by ext i j; rfl
  rw [this, det_submatrix_equiv_self]

lemma isQBasis_comp_equiv {κ κ' : Type*} {V : Submodule ℚ (ι → ℚ)} {b : κ → ι → ℚ}
    (hb : IsQBasis V b) (σ : κ' ≃ κ) : IsQBasis V (b ∘ σ) := by
  refine ⟨(linearIndependent_equiv σ).mpr hb.1, ?_⟩
  rw [Set.range_comp, σ.range_eq_univ, Set.image_univ, hb.2]

/-- the parity of `V` is the parity of any basis -/
theorem qodd_iff' {κ : Type*} [Fintype κ] [DecidableEq κ] {V : Submodule ℚ (ι → ℚ)}
    {b : κ → ι → ℚ} (hb : IsQBasis V b) : QOdd V ↔ Odd (padicValRat 2 (gram b).det) := by
  constructor
  · rintro ⟨d, b', hb', hodd⟩
    have hcard : Fintype.card κ = d := by rw [qbasis_card' hb, ← qbasis_card' hb', Fintype.card_fin]
    let σ : Fin d ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
    have := parity_same (isQBasis_comp_equiv hb σ) hb'
    rw [parity_equiv] at this
    exact this.mpr hodd
  · intro h
    let σ : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
    exact ⟨_, b ∘ σ, isQBasis_comp_equiv hb σ, by rw [parity_equiv]; exact h⟩

theorem qodd_iff {V : Submodule ℚ (ι → ℚ)} {d : ℕ} {b : Fin d → ι → ℚ} (hb : IsQBasis V b) :
    QOdd V ↔ Odd (padicValRat 2 (gram b).det) := qodd_iff' hb

/-- a basis of a subspace from `Module.finBasis` -/
lemma exists_qbasis (V : Submodule ℚ (ι → ℚ)) :
    ∃ (d : ℕ) (b : Fin d → ι → ℚ), IsQBasis V b := by
  let bas := Module.finBasis ℚ V
  refine ⟨_, fun i => (bas i : ι → ℚ), ?_, ?_⟩
  · exact bas.linearIndependent.map' V.subtype (by simp)
  · have : Set.range (fun i => (bas i : ι → ℚ)) = V.subtype '' Set.range bas := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, bas.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- the parity of an orthogonal sum -/
theorem qodd_sup {V W : Submodule ℚ (ι → ℚ)} (horth : ∀ v ∈ V, ∀ w ∈ W, v ⬝ᵥ w = 0) :
    QOdd (V ⊔ W) ↔ ¬ (QOdd V ↔ QOdd W) := by
  obtain ⟨d1, b1, hb1⟩ := exists_qbasis V
  obtain ⟨d2, b2, hb2⟩ := exists_qbasis W
  set b : Fin d1 ⊕ Fin d2 → ι → ℚ := Sum.elim b1 b2 with hbdef
  have hspan : Submodule.span ℚ (Set.range b) = V ⊔ W := by
    rw [hbdef, Set.Sum.elim_range, Submodule.span_union, hb1.2, hb2.2]
  have hli : LinearIndependent ℚ b := by
    rw [hbdef, linearIndependent_sum]
    refine ⟨hb1.1, hb2.1, ?_⟩
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    have hxV : x ∈ V := by rw [← hb1.2]; exact hx1
    have hxW : x ∈ W := by rw [← hb2.2]; exact hx2
    exact dotProduct_self_eq_zero.mp (horth x hxV x hxW)
  have hb : IsQBasis (V ⊔ W) b := ⟨hli, hspan⟩
  have hgram : gram b = Matrix.fromBlocks (gram b1) 0 0 (gram b2) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · exact horth _ (by rw [← hb1.2]; exact Submodule.subset_span ⟨i, rfl⟩) _
        (by rw [← hb2.2]; exact Submodule.subset_span ⟨j, rfl⟩)
    · show b2 i ⬝ᵥ b1 j = 0
      rw [dotProduct_comm]
      exact horth _ (by rw [← hb1.2]; exact Submodule.subset_span ⟨j, rfl⟩) _
        (by rw [← hb2.2]; exact Submodule.subset_span ⟨i, rfl⟩)
    · rfl
  rw [qodd_iff' hb, qodd_iff hb1, qodd_iff hb2, hgram, det_fromBlocks_zero₂₁,
    padicValRat.mul (gram_det_ne_zero hb1.1) (gram_det_ne_zero hb2.1), Int.odd_add,
    ← Int.not_odd_iff_even]
  tauto

lemma padicValRat_two_zpow (j : ℤ) : padicValRat 2 ((2 : ℚ) ^ j) = j := by
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    have := padicValRat.self (p := 2) (by norm_num)
    simpa using this
  rcases j with m | m
  · rw [Int.ofNat_eq_natCast, zpow_natCast, padicValRat.pow, h2, mul_one]
  · rw [zpow_negSucc, padicValRat.inv, padicValRat.pow, h2, mul_one,
      Int.negSucc_eq]
    push_cast; ring

lemma qodd_bot : ¬ QOdd (⊥ : Submodule ℚ (ι → ℚ)) := by
  have hb : IsQBasis (⊥ : Submodule ℚ (ι → ℚ)) (fun i : Fin 0 => (0 : ι → ℚ)) :=
    ⟨linearIndependent_empty_type, by simp⟩
  rw [qodd_iff hb]
  simp

end ParityGen

namespace Set53

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

lemma Fsp_union {P Q : Finset ι} (hP : S.IsUnion P) (hQ : S.IsUnion Q) (hd : Disjoint P Q) :
    S.Fsp (P ∪ Q) = S.Fsp P ⊔ S.Fsp Q := by
  apply le_antisymm
  · intro v hv
    have hvP : ind P *ᵥ v ∈ S.Fsp P := by
      refine ⟨?_, fun j hj => mulVec_ind_supp v hj⟩
      rw [mulVec_mulVec, S.e_ind_comm hP, ← mulVec_mulVec, hv.1]
    have hvQ : ind Q *ᵥ v ∈ S.Fsp Q := by
      refine ⟨?_, fun j hj => mulVec_ind_supp v hj⟩
      rw [mulVec_mulVec, S.e_ind_comm hQ, ← mulVec_mulVec, hv.1]
    have hsum : v = ind P *ᵥ v + ind Q *ᵥ v := by
      funext j
      simp only [Pi.add_apply, ind, mulVec_diagonal]
      by_cases hjP : j ∈ P
      · have hjQ : j ∉ Q := Finset.disjoint_left.mp hd hjP
        simp [hjP, hjQ]
      · by_cases hjQ : j ∈ Q
        · simp [hjP, hjQ]
        · simp [hjP, hjQ, hv.2 j (by simp [hjP, hjQ])]
    rw [hsum]
    exact Submodule.add_mem_sup hvP hvQ
  · rw [sup_le_iff]
    constructor
    · intro v hv; exact ⟨hv.1, fun j hj => hv.2 j (fun h => hj (Finset.mem_union_left _ h))⟩
    · intro v hv; exact ⟨hv.1, fun j hj => hv.2 j (fun h => hj (Finset.mem_union_right _ h))⟩

lemma Fsp_orth {P Q : Finset ι} (hd : Disjoint P Q) :
    ∀ v ∈ S.Fsp P, ∀ w ∈ S.Fsp Q, v ⬝ᵥ w = 0 := by
  intro v hv w hw
  refine Finset.sum_eq_zero (fun j _ => ?_)
  by_cases hj : j ∈ P
  · rw [hw.2 j (Finset.disjoint_left.mp hd hj), mul_zero]
  · rw [hv.2 j hj, zero_mul]

lemma Fsp_empty : S.Fsp ∅ = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  funext j
  exact hv.2 j (Finset.notMem_empty j)

open Classical in
/-- the parity rule for unions of blocks, for a finset of blocks -/
lemma odd_sup_iff (𝓑 : Finset (Finset ι)) (h𝓑 : 𝓑 ⊆ S.blocks) :
    QOdd (S.Fsp (𝓑.sup id)) ↔ Odd (𝓑.filter S.IsOdd).card := by
  induction 𝓑 using Finset.induction_on with
  | empty => simp [S.Fsp_empty, qodd_bot]
  | insert P 𝓑 hP ih =>
    have hPb : P ∈ S.blocks := h𝓑 (Finset.mem_insert_self P 𝓑)
    have h𝓑' : 𝓑 ⊆ S.blocks := fun x hx => h𝓑 (Finset.mem_insert_of_mem hx)
    have hPU : S.IsUnion P := S.isUnion_of_mem_blocks hPb
    have hUU : S.IsUnion (𝓑.sup id) := by
      intro j hj k hk
      obtain ⟨Q, hQ, hjQ⟩ := Finset.mem_sup.mp hj
      exact Finset.mem_sup.mpr ⟨Q, hQ, S.isUnion_of_mem_blocks (h𝓑' hQ) j hjQ hk⟩
    have hd : Disjoint P (𝓑.sup id) := by
      rw [Finset.disjoint_sup_right]
      intro Q hQ
      obtain ⟨p, rfl⟩ := S.mem_blocks.mp hPb
      obtain ⟨q, rfl⟩ := S.mem_blocks.mp (h𝓑' hQ)
      refine (S.blk_eq_or_disjoint p q).resolve_left (fun h => hP ?_)
      rw [h]; exact hQ
    rw [Finset.sup_insert, id_eq, Finset.sup_eq_union, S.Fsp_union hPU hUU hd,
      qodd_sup (S.Fsp_orth hd), ih h𝓑', Finset.filter_insert]
    unfold IsOdd
    split_ifs with hodd
    · rw [Finset.card_insert_of_notMem (fun h => hP (Finset.mem_filter.mp h).1),
        Nat.odd_add_one]
      tauto
    · tauto

open Classical in
/-- the parity rule for unions of blocks, for the set of all blocks -/
theorem odd_univ_iff : S.IsOdd Finset.univ ↔ Odd (S.blocks.filter S.IsOdd).card := by
  have hU : S.blocks.sup id = Finset.univ := by
    ext j
    simp only [Finset.mem_univ, iff_true, Finset.mem_sup, id]
    exact ⟨S.blk j, S.blk_mem_blocks j, S.self_mem_blk j⟩
  rw [← S.odd_sup_iff S.blocks subset_rfl, hU]
  rfl

/-- part (e) of the lemma on the maps `ζ_PQ` and `ξ_PQ`: the set of all blocks is odd -/
theorem univ_odd : S.IsOdd Finset.univ := by
  have hUU : S.IsUnion Finset.univ := fun j _ k _ => Finset.mem_univ k
  obtain ⟨d, b, hb, j, hj⟩ := S.lat_basis hUU
  have hq := S.dbasis_qbasis hb
  have hind : ind (Finset.univ : Finset ι) = 1 := by
    ext a c; rw [ind_apply, one_apply]; simp
  have hrange : S.Fsp Finset.univ = LinearMap.range (Matrix.toLin' S.e) := by
    rw [S.Fsp_eq_range hUU, hind, Matrix.mul_one]
  have hZ : (qz S.Z)ᵀ = qz S.Z := by rw [← qz_transpose, S.Z_symm]
  have hZe : qz S.Z * S.e = S.e * qz S.Z :=
    (S.e_comm (S.qz_equiv_of S.Z_comm_A S.Z_comm_B)).symm
  have htr : S.e.trace = 2 * (Fintype.card ι / 16 : ℕ) := by
    have := S.trace_mul_e S.one_equiv
    rw [Matrix.one_mul, trace_one] at this
    rw [this]
    have h16 := S.h16
    have : Fintype.card ι = 16 * (Fintype.card ι / 16) := by omega
    rw [this]
    push_cast
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    ring
  have hk : Odd (Fintype.card ι / 16) := by
    have h16 := S.h16
    rw [Nat.odd_iff]; omega
  rw [hrange] at hq
  have hj' := Lat.key_six S.e S.e_symm S.e_idem S.e_dy (qz S.Z) hZ hZe S.ZZ6 _ hk htr b hq j hj
  unfold IsOdd
  rw [← hrange] at hq
  rw [qodd_iff hq, hj, padicValRat_two_zpow]
  exact hj'

end

end Set53
end ODs
