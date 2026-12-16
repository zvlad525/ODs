import ODs.Six.L32

/-!
# The link lemma for dimensions `16` and `8`

In the case of three blocks `T, T₂, T₃` of dimension `8`: from `ξ_UT + ξ_UT₂ + ξ_UT₃ = 3` and `2ξ_UT v = ν_T⁻¹⟨u_T, v⟩ u_T` the inner
products `g_ik = ⟨u_i, u_k⟩` satisfy `g₁₂²/(ν₁ν₂) + g₁₃²/(ν₁ν₃) = 8` and its two analogues, so
`g₁₂² = 4ν₁ν₂`, and `u₁, u₂` is a basis of `F_U` with the Gram determinant `12ν₁ν₂`, which is
not `2^j` times a square (the lattice basis lemma).
-/

open Matrix Finset

namespace ODs
namespace Set53

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

lemma unique_pos {α : Type*} [DecidableEq α] (F : Finset α) (f : α → ℕ) (m : ℕ) (hm : 0 < m)
    (hsum : ∑ R ∈ F, f R = m) (hval : ∀ R ∈ F, f R ≠ 0 → f R = m) :
    ∃ R ∈ F, f R = m ∧ ∀ R' ∈ F, R' ≠ R → f R' = 0 := by
  obtain ⟨R, hR, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ R ∈ F, f R ≠ 0)
  have hRm := hval R hR hpos
  refine ⟨R, hR, hRm, fun R' hR' hne => ?_⟩
  rw [← Finset.add_sum_erase _ _ hR, hRm] at hsum
  have h0 : ∑ x ∈ F.erase R, f x = 0 := by omega
  exact (Finset.sum_eq_zero_iff.mp h0) R' (Finset.mem_erase.mpr ⟨hne, hR'⟩)

lemma two_pos {α : Type*} [DecidableEq α] (F : Finset α) (f : α → ℕ) (m : ℕ) (hm : 0 < m)
    (hsum : ∑ R ∈ F, f R = 2 * m) (hval : ∀ R ∈ F, f R ≠ 0 → f R = m) :
    ∃ R1 ∈ F, ∃ R2 ∈ F, R1 ≠ R2 ∧ f R1 = m ∧ f R2 = m ∧
      ∀ R' ∈ F, R' ≠ R1 → R' ≠ R2 → f R' = 0 := by
  obtain ⟨R1, hR1, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ R ∈ F, f R ≠ 0)
  have h1 := hval R1 hR1 hpos
  rw [← Finset.add_sum_erase _ _ hR1, h1] at hsum
  obtain ⟨R2, hR2, h2, hrest⟩ := unique_pos (F.erase R1) f m hm (by omega)
    (fun R hR h => hval R (Finset.mem_of_mem_erase hR) h)
  exact ⟨R1, hR1, R2, Finset.mem_of_mem_erase hR2, (Finset.ne_of_mem_erase hR2).symm, h1, h2,
    fun R' hR' h1' h2' => hrest R' (Finset.mem_erase.mpr ⟨h1', hR'⟩) h2'⟩

/-- the vector `u_T` -/
lemma uT_facts {u t : ι} (h8 : (S.blk t).card = 8) (h16 : (S.blk u).card = 16)
    (hl : S.Linked (S.blk u) (S.blk t)) :
    S.uT (S.blk u) (S.blk t) ∈ S.Fsp (S.blk u) ∧ S.uT (S.blk u) (S.blk t) ≠ 0 ∧
      S.uT (S.blk u) (S.blk t) ⬝ᵥ S.uT (S.blk u) (S.blk t) = 4 * S.nu (S.blk t) ∧
      S.Xi (S.blk u) (S.blk t) *ᵥ S.uT (S.blk u) (S.blk t) = (2 : ℚ) • S.uT (S.blk u) (S.blk t) ∧
      ∀ v ∈ S.Fsp (S.blk u), (2 : ℚ) • (S.Xi (S.blk u) (S.blk t) *ᵥ v) =
        ((S.nu (S.blk t))⁻¹ * (S.uT (S.blk u) (S.blk t) ⬝ᵥ v)) • S.uT (S.blk u) (S.blk t) := by
  obtain ⟨hd, hn⟩ := S.eight_d h8 h16 hl
  have hm : S.uT (S.blk u) (S.blk t) ∈ S.Fsp (S.blk u) :=
    S.mulVec_Fsp (S.Zm_equiv (S.isUnion_blk u) (S.isUnion_blk t)) (S.Zm_lies _ _) (S.fT_mem h8)
  have hnu := S.nu_pos h8
  have h0 : S.uT (S.blk u) (S.blk t) ≠ 0 := by
    intro h; rw [h, zero_dotProduct] at hn; linarith
  refine ⟨hm, h0, hn, ?_, fun v hv => (hd v hv).2⟩
  have := (hd _ hm).2
  have e4 : (S.nu (S.blk t))⁻¹ * (4 * S.nu (S.blk t)) = 4 := by field_simp
  rw [hn, e4] at this
  have e : (4 : ℚ) • S.uT (S.blk u) (S.blk t) = (2 : ℚ) • ((2 : ℚ) • S.uT (S.blk u) (S.blk t)) := by
    rw [smul_smul]; norm_num
  rw [e] at this
  exact smul_right_injective _ (by norm_num : (2 : ℚ) ≠ 0) this

lemma nu_cases {t : ι} (h8 : (S.blk t).card = 8) : S.nu (S.blk t) = 1 ∨ S.nu (S.blk t) = 2 :=
  (S.fT_spec h8).2

/-- three blocks of dimension `8` linked to `U` with `ξ_UT₁ + ξ_UT₂ + ξ_UT₃ = 3` are impossible -/
lemma frame3 {u t1 t2 t3 : ι} (h16 : (S.blk u).card = 16) (h81 : (S.blk t1).card = 8)
    (h82 : (S.blk t2).card = 8) (h83 : (S.blk t3).card = 8)
    (hl1 : S.Linked (S.blk u) (S.blk t1)) (hl2 : S.Linked (S.blk u) (S.blk t2))
    (hl3 : S.Linked (S.blk u) (S.blk t3))
    (hsum : S.Xi (S.blk u) (S.blk t1) + S.Xi (S.blk u) (S.blk t2) + S.Xi (S.blk u) (S.blk t3) =
      (3 : ℚ) • ind (S.blk u)) : False := by
  have hU := S.isUnion_blk u
  obtain ⟨hm1, hz1, hn1, -, hd1⟩ := S.uT_facts h81 h16 hl1
  obtain ⟨hm2, hz2, hn2, -, hd2⟩ := S.uT_facts h82 h16 hl2
  obtain ⟨hm3, hz3, hn3, -, hd3⟩ := S.uT_facts h83 h16 hl3
  obtain ⟨u1, rfl⟩ : ∃ x, x = S.uT (S.blk u) (S.blk t1) := ⟨_, rfl⟩
  have hframe : ∀ v ∈ S.Fsp (S.blk u), (6 : ℚ) • v =
      ((S.nu (S.blk t1))⁻¹ * (S.uT (S.blk u) (S.blk t1) ⬝ᵥ v)) • S.uT (S.blk u) (S.blk t1) +
      ((S.nu (S.blk t2))⁻¹ * (S.uT (S.blk u) (S.blk t2) ⬝ᵥ v)) • S.uT (S.blk u) (S.blk t2) +
      ((S.nu (S.blk t3))⁻¹ * (S.uT (S.blk u) (S.blk t3) ⬝ᵥ v)) • S.uT (S.blk u) (S.blk t3) := by
    intro v hv
    have := congrArg (fun M => (2 : ℚ) • (M *ᵥ v)) hsum
    simp only [add_mulVec, smul_add, smul_mulVec, ind_mulVec_of_supp hv.2, smul_smul] at this
    rw [hd1 v hv, hd2 v hv, hd3 v hv] at this
    rw [show (6 : ℚ) = 2 * 3 by norm_num, ← this]
  set w1 := S.uT (S.blk u) (S.blk t1)
  set w2 := S.uT (S.blk u) (S.blk t2)
  set w3 := S.uT (S.blk u) (S.blk t3)
  have e1 := congrArg (fun w => w ⬝ᵥ w1) (hframe w1 hm1)
  have e2 := congrArg (fun w => w ⬝ᵥ w2) (hframe w2 hm2)
  have e3 := congrArg (fun w => w ⬝ᵥ w3) (hframe w3 hm3)
  have c12 : w2 ⬝ᵥ w1 = w1 ⬝ᵥ w2 := dotProduct_comm _ _
  have c13 : w3 ⬝ᵥ w1 = w1 ⬝ᵥ w3 := dotProduct_comm _ _
  have c23 : w3 ⬝ᵥ w2 = w2 ⬝ᵥ w3 := dotProduct_comm _ _
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hn1, hn2, hn3, c12, c13, c23] at e1 e2 e3
  have hg : (w1 ⬝ᵥ w2) ^ 2 = 4 * S.nu (S.blk t1) * S.nu (S.blk t2) := by
    rcases S.nu_cases h81 with h1 | h1 <;>
      rcases S.nu_cases h82 with h2 | h2 <;>
      rcases S.nu_cases h83 with h3 | h3 <;>
      · rw [h1, h2, h3] at e1 e2 e3
        rw [h1, h2]
        norm_num at e1 e2 e3 ⊢
        nlinarith
  have hG : (gram ![w1, w2]).det = 12 * (S.nu (S.blk t1) * S.nu (S.blk t2)) := by
    rw [gram_two, hn1, hn2, hg]; ring
  have hnu1 := S.nu_pos h81
  have hnu2 := S.nu_pos h82
  have hdet0 : (gram ![w1, w2]).det ≠ 0 := by
    rw [hG]; exact mul_ne_zero (by norm_num) (mul_pos hnu1 hnu2).ne'
  have hqb := qbasis_of_two (S.finrank16 hU h16) (fun i => by
    fin_cases i
    · exact hm1
    · exact hm2) (linInd_of_gram hdet0)
  obtain ⟨j, c, hc, hj⟩ := S.gram_form hU hqb
  rw [hG] at hj
  rcases S.nu_cases h81 with h1 | h1 <;>
    rcases S.nu_cases h82 with h2 | h2 <;>
    rw [h1, h2] at hj
  · exact twelve_ne_two_pow_sq _ _ (two_pow_cancel (a := 12) 0 j one_ne_zero
      (by rw [← hj]; norm_num))
  · exact twelve_ne_two_pow_sq _ _ (two_pow_cancel (a := 12) 1 j one_ne_zero
      (by rw [← hj]; norm_num))
  · exact twelve_ne_two_pow_sq _ _ (two_pow_cancel (a := 12) 1 j one_ne_zero
      (by rw [← hj]; norm_num))
  · exact twelve_ne_two_pow_sq _ _ (two_pow_cancel (a := 12) 2 j one_ne_zero
      (by rw [← hj]; norm_num))

lemma v2_pow (k : ℕ) : padicValRat 2 ((2 : ℚ) ^ k) = k := by
  have := padicValRat_two_zpow (k : ℤ)
  simpa using this

/-- the blocks of `Rest = blocks - {U, T}` -/
lemma eight_parity {t t' : ι} (h8 : (S.blk t).card = 8) (h8' : (S.blk t').card = 8) :
    Odd (padicValRat 2 ((4 * S.nu (S.blk t)) * (4 * S.nu (S.blk t')))) ↔
      S.nu (S.blk t) ≠ S.nu (S.blk t') := by
  rcases S.nu_cases h8 with h1 | h1 <;> rcases S.nu_cases h8' with h2 | h2 <;> rw [h1, h2]
  · rw [show (4 * 1 * (4 * 1) : ℚ) = 2 ^ 4 by norm_num, v2_pow]; norm_num
  · rw [show (4 * 1 * (4 * 2) : ℚ) = 2 ^ 5 by norm_num, v2_pow]; norm_num
  · rw [show (4 * 2 * (4 * 1) : ℚ) = 2 ^ 5 by norm_num, v2_pow]; norm_num
  · rw [show (4 * 2 * (4 * 2) : ℚ) = 2 ^ 6 by norm_num, v2_pow]; norm_num

/-- the link lemma for dimensions `16` and `8` -/
theorem a6_l8 {u t : ι} (h16 : (S.blk u).card = 16) (h8 : (S.blk t).card = 8)
    (hl : S.Linked (S.blk u) (S.blk t)) :
    S.kap (S.blk u) (S.blk u) = 0 ∧
      ∃ t' u' : ι, (S.blk t').card = 8 ∧ S.blk t' ≠ S.blk t ∧ (S.blk u').card = 16 ∧
        S.Linked (S.blk u) (S.blk t') ∧ S.Linked (S.blk u) (S.blk u') ∧
        S.kap (S.blk u) (S.blk u') = 16 ∧
        (∀ r : ι, S.Linked (S.blk u) (S.blk r) →
          S.blk r = S.blk t ∨ S.blk r = S.blk t' ∨ S.blk r = S.blk u') ∧
        S.uT (S.blk u) (S.blk t) ⬝ᵥ S.uT (S.blk u) (S.blk t') = 0 ∧
        (S.IsOdd (S.blk u) ↔ S.nu (S.blk t) ≠ S.nu (S.blk t')) := by
  have hU := S.isUnion_blk u
  have hUT : S.blk u ≠ S.blk t := hl.1
  have hlinked : ∀ r, S.Linked (S.blk u) (S.blk r) →
      ((S.blk r).card = 8 ∧ S.kap (S.blk u) (S.blk r) = 16) ∨ (S.blk r).card = 16 := by
    intro r hr
    rcases S.om_U h16 hr with h | ⟨h, -⟩ | ⟨h32, -⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hl ((S.a6_l32 h16 h32 hr).1 t h8)
  have hkT : S.kap (S.blk u) (S.blk t) = 16 := by
    rcases hlinked t hl with h | h
    · exact h.2
    · omega
  obtain ⟨-, hXU, hZU⟩ := S.a6_self h16
  obtain ⟨hum, hu0, hun, hξu, -⟩ := S.uT_facts h8 h16 hl
  have huu := dot_self_pos hu0
  have hTmem : S.blk t ∈ S.blocks.erase (S.blk u) :=
    Finset.mem_erase.mpr ⟨hUT.symm, S.blk_mem_blocks t⟩
  have hRsub : (S.blocks.erase (S.blk u)).erase (S.blk t) ⊆ S.blocks :=
    (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hdot := S.Xi_dot_sum hU hum
  rw [← Finset.add_sum_erase _ _ (S.blk_mem_blocks u), ← Finset.add_sum_erase _ _ hTmem, hXU, hξu,
    smul_mulVec, ind_mulVec_of_supp hum.2, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul] at hdot
  have hks := S.kap_sum hU
  rw [← Finset.add_sum_erase _ _ (S.blk_mem_blocks u), ← Finset.add_sum_erase _ _ hTmem, hkT,
    h16] at hks
  have memRest : ∀ r, S.Linked (S.blk u) (S.blk r) → S.blk r ≠ S.blk t →
      S.blk r ∈ (S.blocks.erase (S.blk u)).erase (S.blk t) := fun r hr hrt =>
    Finset.mem_erase.mpr ⟨hrt, Finset.mem_erase.mpr ⟨hr.1.symm, S.blk_mem_blocks r⟩⟩
  have linkedOf : ∀ R ∈ (S.blocks.erase (S.blk u)).erase (S.blk t), S.kap (S.blk u) R ≠ 0 →
      ∃ r, S.blk r = R ∧ S.Linked (S.blk u) (S.blk r) := by
    intro R hR hpos
    obtain ⟨r, rfl⟩ := S.mem_blocks.mp (hRsub hR)
    exact ⟨r, rfl, (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hR)).symm,
      Nat.pos_of_ne_zero hpos⟩
  have killer : ∀ r, (S.blk r).card = 16 → S.Linked (S.blk u) (S.blk r) →
      S.Xi (S.blk u) (S.blk r) *ᵥ S.uT (S.blk u) (S.blk t) ≠ 0 := by
    intro r h h' h0
    obtain ⟨c, hc, -, hX, -⟩ := S.a6_pair h16 h h'
    rw [hX, smul_mulVec, ind_mulVec_of_supp hum.2] at h0
    have hc0 : (c : ℚ) ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
    exact hu0 ((smul_eq_zero.mp h0).resolve_left hc0)
  rcases S.kap_self_le h16 with hk0 | hk16
  swap
  · -- `w_U = 1`
    exfalso
    have hw1 : S.wU (S.blk u) = 1 := by unfold wU; rw [hk16]
    rw [hw1] at hdot hZU
    push_cast at hdot hZU
    have hkill := S.Xi_ker_of_sum hU _ hRsub hum (by linarith)
    have hval : ∀ R ∈ (S.blocks.erase (S.blk u)).erase (S.blk t), S.kap (S.blk u) R ≠ 0 →
        S.kap (S.blk u) R = 16 := by
      intro R hR hpos
      obtain ⟨r, rfl, hr⟩ := linkedOf R hR hpos
      rcases hlinked r hr with ⟨-, h⟩ | h
      · exact h
      · exact absurd (hkill _ hR) (killer r h hr)
    rw [hk16] at hks
    obtain ⟨T', hT', hkT', hrest⟩ := unique_pos _ _ 16 (by norm_num) (by omega) hval
    obtain ⟨t', rfl, hlt'⟩ := linkedOf T' hT' (by omega)
    have hT'ne : S.blk t' ≠ S.blk t := Finset.ne_of_mem_erase hT'
    have h8' : (S.blk t').card = 8 := by
      rcases hlinked t' hlt' with ⟨h, -⟩ | h
      · exact h
      · exact absurd (hkill _ hT') (killer t' h hlt')
    have hT := S.isUnion_blk t
    have hT' := S.isUnion_blk t'
    -- `ζ_TU z_U + ζ_TT' ζ_T'U = 0`
    have hTT : S.kap (S.blk t) (S.blk t) = 0 := by
      unfold kap
      exact Finset.sum_eq_zero (fun j hj => (S.wt_eq_zero_iff j _).mpr
        (fun k hk => S.eight_CTT h8 j hj k hk))
    have hT'T' : S.kap (S.blk t') (S.blk t') = 0 := by
      unfold kap
      exact Finset.sum_eq_zero (fun j hj => (S.wt_eq_zero_iff j _).mpr
        (fun k hk => S.eight_CTT h8' j hj k hk))
    have hsum := S.Zm_sum (p := t) (q := u) hUT.symm
    rw [Finset.sum_eq_add (S.blk u) (S.blk t') hlt'.1 (fun R hR hR' => by
        by_cases hRT : R = S.blk t
        · rw [hRT, S.Zm_zero_of_kap hT hTT, Matrix.zero_mul]
        · have hRrest : R ∈ (S.blocks.erase (S.blk u)).erase (S.blk t) :=
            Finset.mem_erase.mpr ⟨hRT, Finset.mem_erase.mpr ⟨hR'.1, hR⟩⟩
          obtain ⟨r, rfl⟩ := S.mem_blocks.mp hR
          rw [S.Zm_zero_of_kap' (S.isUnion_blk r) (hrest _ hRrest hR'.2), Matrix.mul_zero])
      (fun h => absurd (S.blk_mem_blocks u) h) (fun h => absurd (S.blk_mem_blocks t') h)] at hsum
    have hZTT' : S.Zm (S.blk t) (S.blk t') ≠ 0 := by
      intro hz
      rw [hz, Matrix.zero_mul, add_zero] at hsum
      have h2 := congrArg (fun M => M * S.Zm (S.blk u) (S.blk u)) hsum
      simp only [Matrix.mul_assoc, hZU, Matrix.zero_mul, Matrix.mul_smul,
        mul_ind_of_lies (S.Zm_lies (S.blk t) (S.blk u))] at h2
      have h3 : S.Zm (S.blk t) (S.blk u) = 0 := by
        have := congrArg (fun M => (1 / 2 : ℚ) • M) h2
        simpa [smul_smul] using this
      have := (S.Zm_ne_zero_iff t u).mpr (by rw [S.kap_symm]; omega)
      exact this h3
    have hkTT'pos := (S.Zm_ne_zero_iff t t').mp hZTT'
    have hdvd : 8 ∣ S.kap (S.blk t) (S.blk t') := by
      have := S.card_dvd_kap t t'; rwa [h8'] at this
    have hkTU : S.kap (S.blk t) (S.blk u) = 16 := by rw [S.kap_symm, hkT]
    have hkTT' : S.kap (S.blk t) (S.blk t') = 8 := by
      have h1 := S.kap_le (S.blk t) (S.blk u ∪ S.blk t')
      rw [S.kap_union_right _ (S.blk_disj hlt'.1), hkTU, h8] at h1
      omega
    have hkT'U : S.kap (S.blk t') (S.blk u) = 16 := by rw [S.kap_symm, hkT']
    have hkT'T : S.kap (S.blk t') (S.blk t) = 8 := by rw [S.kap_symm, hkTT']
    have dTT' : Disjoint (S.blk t) (S.blk t') := S.blk_disj hT'ne.symm
    have dU : Disjoint (S.blk t ∪ S.blk t') (S.blk u) :=
      Finset.disjoint_union_left.mpr ⟨S.blk_disj hUT.symm, S.blk_disj hlt'.1.symm⟩
    have hcl : S.Closed (S.blk t ∪ S.blk t' ∪ S.blk u) := by
      refine S.closed_of_kap (S.isUnion_union (S.isUnion_union hT hT') hU) (fun j hj => ?_)
      rcases Finset.mem_union.mp hj with hj | hj
      · rcases Finset.mem_union.mp hj with hj | hj
        · rw [S.mem_blk_eq hj, S.kap_union_right _ dU, S.kap_union_right _ dTT', hTT, hkTT',
            hkTU, h8]
        · rw [S.mem_blk_eq hj, S.kap_union_right _ dU, S.kap_union_right _ dTT', hkT'T, hT'T',
            hkT'U, h8']
      · rw [S.mem_blk_eq hj, S.kap_union_right _ dU, S.kap_union_right _ dTT', hkT, hkT', hk16,
          h16]
    exact S.closed_32 hcl ⟨u, Finset.mem_union_right _ (S.self_mem_blk u)⟩
      (by rw [Finset.card_union_of_disjoint dU, Finset.card_union_of_disjoint dTT', h8, h8', h16])
  · -- `w_U = 0`
    refine ⟨hk0, ?_⟩
    have hw0 : S.wU (S.blk u) = 0 := by unfold wU; rw [hk0]
    rw [hw0] at hdot
    push_cast at hdot
    rw [hk0] at hks
    by_cases hex : ∃ r, (S.blk r).card = 16 ∧ S.Linked (S.blk u) (S.blk r)
    · obtain ⟨u', h16', hlu'⟩ := hex
      obtain ⟨c, hc, hkc, hXc, -⟩ := S.a6_pair h16 h16' hlu'
      have hu'T : S.blk u' ≠ S.blk t := by intro h; rw [h] at h16'; omega
      have hU'mem := memRest u' hlu' hu'T
      rw [← Finset.add_sum_erase _ _ hU'mem, hXc, smul_mulVec, ind_mulVec_of_supp hum.2,
        dotProduct_smul, smul_eq_mul] at hdot
      have hnn : 0 ≤ ∑ R ∈ ((S.blocks.erase (S.blk u)).erase (S.blk t)).erase (S.blk u'),
          S.uT (S.blk u) (S.blk t) ⬝ᵥ S.Xi (S.blk u) R *ᵥ S.uT (S.blk u) (S.blk t) :=
        Finset.sum_nonneg (fun R _ => S.Xi_psd _ R _)
      have hc1 : c = 1 := by
        rcases hc with h | h
        · exact h
        · rw [h] at hdot; push_cast at hdot; nlinarith
      subst hc1
      push_cast at hdot hkc
      have hsub' : ((S.blocks.erase (S.blk u)).erase (S.blk t)).erase (S.blk u') ⊆ S.blocks :=
        (Finset.erase_subset _ _).trans hRsub
      have hkill := S.Xi_ker_of_sum hU _ hsub' hum (by linarith)
      rw [← Finset.add_sum_erase _ _ hU'mem, hkc] at hks
      have hval : ∀ R ∈ ((S.blocks.erase (S.blk u)).erase (S.blk t)).erase (S.blk u'),
          S.kap (S.blk u) R ≠ 0 → S.kap (S.blk u) R = 16 := by
        intro R hR hpos
        obtain ⟨r, rfl, hr⟩ := linkedOf R (Finset.mem_of_mem_erase hR) hpos
        rcases hlinked r hr with ⟨-, h⟩ | h
        · exact h
        · exact absurd (hkill _ hR) (killer r h hr)
      obtain ⟨T', hT', hkT', hrest⟩ := unique_pos _ _ 16 (by norm_num) (by omega) hval
      obtain ⟨t', rfl, hlt'⟩ := linkedOf T' (Finset.mem_of_mem_erase hT') (by omega)
      have hT'ne : S.blk t' ≠ S.blk t := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hT')
      have h8' : (S.blk t').card = 8 := by
        rcases hlinked t' hlt' with ⟨h, -⟩ | h
        · exact h
        · exact absurd (hkill _ hT') (killer t' h hlt')
      obtain ⟨hum', hu0', hun', -, hd'⟩ := S.uT_facts h8' h16 hlt'
      have horth : S.uT (S.blk u) (S.blk t) ⬝ᵥ S.uT (S.blk u) (S.blk t') = 0 := by
        have := hd' _ hum
        rw [hkill _ hT', smul_zero] at this
        have hnu' := S.nu_pos h8'
        have h0 := (smul_eq_zero.mp this.symm).resolve_right hu0'
        rw [dotProduct_comm]
        exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hnu'.ne')
      refine ⟨t', u', h8', hT'ne, h16', hlt', hlu', by omega, ?_, horth, ?_⟩
      · intro r hr
        by_cases hrt : S.blk r = S.blk t
        · exact Or.inl hrt
        · by_cases hru' : S.blk r = S.blk u'
          · exact Or.inr (Or.inr hru')
          · by_contra hno
            push_neg at hno
            have hmem : S.blk r ∈ ((S.blocks.erase (S.blk u)).erase (S.blk t)).erase (S.blk u') :=
              Finset.mem_erase.mpr ⟨hru', memRest r hr hrt⟩
            have := hrest _ hmem hno.2.1
            exact absurd hr.2 (by omega)
      · have hob : S.IsOB (S.blk u) (S.uT (S.blk u) (S.blk t)) (S.uT (S.blk u) (S.blk t')) :=
          ⟨hum, hum', hu0, hu0', horth⟩
        rw [S.odd_iff_ob hU h16 hob, hun, hun']
        exact S.eight_parity h8 h8'
    · -- only blocks of dimension `8`: three of them
      exfalso
      push_neg at hex
      have hval : ∀ R ∈ (S.blocks.erase (S.blk u)).erase (S.blk t), S.kap (S.blk u) R ≠ 0 →
          S.kap (S.blk u) R = 16 := by
        intro R hR hpos
        obtain ⟨r, rfl, hr⟩ := linkedOf R hR hpos
        rcases hlinked r hr with ⟨-, h⟩ | h
        · exact h
        · exact absurd hr (hex r h)
      obtain ⟨R2, hR2, R3, hR3, h23, hk2, hk3, hrest⟩ :=
        two_pos _ _ 16 (by norm_num) (by omega) hval
      obtain ⟨t2, rfl, hl2⟩ := linkedOf R2 hR2 (by omega)
      obtain ⟨t3, rfl, hl3⟩ := linkedOf R3 hR3 (by omega)
      have h82 : (S.blk t2).card = 8 := by
        rcases hlinked t2 hl2 with ⟨h, -⟩ | h
        · exact h
        · exact absurd hl2 (hex t2 h)
      have h83 : (S.blk t3).card = 8 := by
        rcases hlinked t3 hl3 with ⟨h, -⟩ | h
        · exact h
        · exact absurd hl3 (hex t3 h)
      have h2t : S.blk t2 ≠ S.blk t := Finset.ne_of_mem_erase hR2
      have h3t : S.blk t3 ≠ S.blk t := Finset.ne_of_mem_erase hR3
      have hF : ({S.blk t, S.blk t2, S.blk t3} : Finset (Finset ι)) ⊆ S.blocks := S.blocks_triple
      have hs := S.Xi_sum hU
      rw [S.sum_blocks_eq _ hF _ (fun R hR hRF => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hRF
        by_cases hRU : R = S.blk u
        · rw [hRU]; exact S.Xi_zero_of_kap hk0
        · exact S.Xi_zero_of_kap (hrest R (Finset.mem_erase.mpr ⟨hRF.1,
            Finset.mem_erase.mpr ⟨hRU, hR⟩⟩) hRF.2.1 hRF.2.2)),
        Finset.sum_insert (by simp [h2t.symm, h3t.symm]),
        Finset.sum_pair h23, ← add_assoc] at hs
      exact S.frame3 h16 h8 h82 h83 hl hl2 hl3 hs

end

end Set53
end ODs
