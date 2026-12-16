import ODs.Six.Nine
import ODs.Six.Count

/-!
# The frame blocks and their vectors (end of the proof of `32 ∣ n`)

`InN P`: `P` has dimension `16` and is linked to a block of dimension `32` (the set `𝒩`).
`InU P`: `P` is an odd block of dimension `16` not in `𝒩` (the set `𝒰`).
A frame block is a block of dimension `8` or a block of `𝒰`.  The vectors `b` are
indexed by pairs `(P, j)`: `(T, 0) ↦ f_T`, `(U, 0) ↦ f₁^U`, `(U, 1) ↦ f₂^U`.
-/

open Matrix Finset

namespace ODs

/-- `a² + 2b² = 2^N` has no solution in nonzero integers -/
lemma no_two_form : ∀ N : ℕ, ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → a ^ 2 + 2 * b ^ 2 ≠ 2 ^ N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a b ha hb h
    have ha1 : 1 ≤ a ^ 2 := by nlinarith [Int.one_le_abs ha, sq_abs a]
    have hb1 : 1 ≤ b ^ 2 := by nlinarith [Int.one_le_abs hb, sq_abs b]
    have h2N : 2 ≤ N := by
      by_contra hN
      push_neg at hN
      interval_cases N <;> norm_num at h <;> omega
    have hpow : (2 : ℤ) ^ N = 2 * 2 ^ (N - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hae : Even (a ^ 2) := ⟨2 ^ (N - 2) * 2 - b ^ 2, by
      have : (2 : ℤ) ^ (N - 1) = 2 * 2 ^ (N - 2) := by rw [← pow_succ']; congr 1; omega
      rw [hpow, this] at h; linarith⟩
    obtain ⟨a1, rfl⟩ := (Int.even_pow' two_ne_zero).mp hae
    have h' : b ^ 2 + 2 * a1 ^ 2 = 2 ^ (N - 1) := by rw [hpow] at h; nlinarith
    exact ih (N - 1) (by omega) b a1 hb (by rintro rfl; simp at ha) h'

/-- the same for numbers of `ℤ[1/2]` -/
lemma no_two_form_dy {α β : ℚ} (ha : IsDy α) (hb : IsDy β) (m : ℕ)
    (h : α ^ 2 + 2 * β ^ 2 = 2 ^ m) : α = 0 ∨ β = 0 := by
  obtain ⟨a, k1, rfl⟩ := ha
  obtain ⟨b, k2, rfl⟩ := hb
  by_contra hne
  push_neg at hne
  have ha0 : a ≠ 0 := by rintro rfl; simp at hne
  have hb0 : b ≠ 0 := by rintro rfl; simp at hne
  apply no_two_form (m + 2 * (k1 + k2)) (a * 2 ^ k2) (b * 2 ^ k1)
    (mul_ne_zero ha0 (pow_ne_zero _ two_ne_zero)) (mul_ne_zero hb0 (pow_ne_zero _ two_ne_zero))
  have h2 : ((a * 2 ^ k2) ^ 2 + 2 * (b * 2 ^ k1) ^ 2 : ℤ) = (2 : ℚ) ^ (m + 2 * (k1 + k2)) := by
    push_cast
    have e : (2 : ℚ) ^ (m + 2 * (k1 + k2)) = 2 ^ m * ((2 : ℚ) ^ k1) ^ 2 * ((2 : ℚ) ^ k2) ^ 2 := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; ring_nf
    rw [e, ← h]
    field_simp
  exact_mod_cast h2

namespace Set53

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

/-- the set `𝒩` -/
def InN (P : Finset ι) : Prop := P.card = 16 ∧ ∃ y, (S.blk y).card = 32 ∧ S.Linked P (S.blk y)

/-- the set `𝒰` -/
def InU (P : Finset ι) : Prop := P ∈ S.blocks ∧ P.card = 16 ∧ S.IsOdd P ∧ ¬ S.InN P

/-- a block of dimension `8` -/
def IsT (P : Finset ι) : Prop := P ∈ S.blocks ∧ P.card = 8

lemma S_basis' {P : Finset ι} (h : S.InU P) :
    ∃ f : Fin 2 → ι → ℚ, S.IsDBasis P f ∧ f 0 ⬝ᵥ f 1 = 0 ∧ f 0 ⬝ᵥ f 0 = 1 ∧ f 1 ⬝ᵥ f 1 = 2 := by
  obtain ⟨u, rfl⟩ := S.mem_blocks.mp h.1
  obtain ⟨f1, f2, hb, h12, h11, h22, -⟩ := S.S_b h.2.1 h.2.2.1
  exact ⟨![f1, f2], hb, h12, h11, h22⟩

open Classical in
/-- the basis `f₁^U, f₂^U` of `Λ_U` for `U ∈ 𝒰` -/
def fU (P : Finset ι) : Fin 2 → ι → ℚ :=
  if h : S.InU P then Classical.choose (S.S_basis' h) else fun _ => 0

lemma fU_spec {P : Finset ι} (h : S.InU P) :
    S.IsDBasis P (S.fU P) ∧ S.fU P 0 ⬝ᵥ S.fU P 1 = 0 ∧ S.fU P 0 ⬝ᵥ S.fU P 0 = 1 ∧
      S.fU P 1 ⬝ᵥ S.fU P 1 = 2 := by
  unfold fU; rw [dif_pos h]; exact Classical.choose_spec (S.S_basis' h)

/-- the vector `b` of an index `(P, j)` -/
def bv (p : Finset ι × Fin 2) : ι → ℚ := if p.1.card = 8 then S.fT p.1 else S.fU p.1 p.2

open Classical in
/-- the index set: `(T, 0)` for the blocks `T` of dimension `8`, `(U, j)` for `U ∈ 𝒰` -/
def Ind : Finset (Finset ι × Fin 2) :=
  (S.blocks.filter (fun P => P.card = 8)).image (fun P => (P, (0 : Fin 2))) ∪
    (S.blocks.filter (fun P => S.InU P)) ×ˢ Finset.univ

lemma mem_Ind {p : Finset ι × Fin 2} :
    p ∈ S.Ind ↔ (S.IsT p.1 ∧ p.2 = 0) ∨ S.InU p.1 := by
  classical
  unfold Ind
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp h
      exact Or.inl ⟨⟨(Finset.mem_filter.mp hP).1, (Finset.mem_filter.mp hP).2⟩, rfl⟩
    · exact Or.inr (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2
  · rintro (⟨⟨h1, h2⟩, h3⟩ | h)
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr
        ⟨h1, h2⟩, ?_⟩)
      rw [← h3]
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨h.1, h⟩, Finset.mem_univ _⟩)

lemma IsT_blk {P : Finset ι} (h : S.IsT P) : ∃ t, S.blk t = P ∧ (S.blk t).card = 8 := by
  obtain ⟨t, rfl⟩ := S.mem_blocks.mp h.1; exact ⟨t, rfl, h.2⟩

lemma InU_blk {P : Finset ι} (h : S.InU P) : ∃ u, S.blk u = P ∧ (S.blk u).card = 16 := by
  obtain ⟨u, rfl⟩ := S.mem_blocks.mp h.1; exact ⟨u, rfl, h.2.1⟩

lemma frame_blocks {p : Finset ι × Fin 2} (hp : p ∈ S.Ind) : p.1 ∈ S.blocks := by
  rcases (S.mem_Ind).mp hp with h | h
  · exact h.1.1
  · exact h.1

/-- the vectors `b` lie in `Λ_P` and have the norms `1` or `2` -/
lemma bv_facts {p : Finset ι × Fin 2} (hp : p ∈ S.Ind) :
    S.bv p ∈ S.Lam p.1 ∧ (S.bv p ⬝ᵥ S.bv p = 1 ∨ S.bv p ⬝ᵥ S.bv p = 2) := by
  obtain ⟨P, j⟩ := p
  rcases (S.mem_Ind).mp hp with ⟨h, -⟩ | h
  · obtain ⟨t, ht, h8⟩ := S.IsT_blk h
    unfold bv; rw [if_pos h.2, ← ht]
    obtain ⟨hb, hn⟩ := S.fT_spec h8
    exact ⟨by simpa using hb.1 0, hn⟩
  · obtain ⟨hb, -, h11, h22⟩ := S.fU_spec h
    unfold bv; rw [if_neg (by rw [h.2.1]; norm_num)]
    refine ⟨hb.1 j, ?_⟩
    fin_cases j
    · exact Or.inl h11
    · exact Or.inr h22

/-- the indices of a frame block -/
lemma Ind_filter_T {P : Finset ι} (h : S.IsT P) :
    S.Ind.filter (fun q => q.1 = P) = {(P, 0)} := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_singleton, S.mem_Ind]
  constructor
  · rintro ⟨(⟨-, h2⟩ | h1), h3⟩
    · ext <;> simp [h3, h2]
    · exfalso; rw [h3] at h1; have := h1.2.1; rw [h.2] at this; norm_num at this
  · rintro rfl; exact ⟨Or.inl ⟨h, rfl⟩, rfl⟩

lemma Ind_filter_U {P : Finset ι} (h : S.InU P) :
    S.Ind.filter (fun q => q.1 = P) = {(P, 0), (P, 1)} := by
  ext ⟨Q, j⟩
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, S.mem_Ind,
    Prod.mk.injEq]
  constructor
  · rintro ⟨(⟨h1, -⟩ | -), rfl⟩
    · exfalso; have := h1.2; rw [h.2.1] at this; norm_num at this
    · fin_cases j <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨Or.inr h, rfl⟩

lemma bv_T {P : Finset ι} (h : S.IsT P) (j : Fin 2) : S.bv (P, j) = S.fT P := by
  unfold bv; rw [if_pos h.2]

lemma bv_U {P : Finset ι} (h : S.InU P) (j : Fin 2) : S.bv (P, j) = S.fU P j := by
  unfold bv; rw [if_neg (by rw [h.2.1]; norm_num)]

/-- the vectors of one frame block are orthogonal -/
lemma bv_orth {p q : Finset ι × Fin 2} (hp : p ∈ S.Ind) (hq : q ∈ S.Ind) (hpq : p ≠ q)
    (h1 : p.1 = q.1) : S.bv p ⬝ᵥ S.bv q = 0 := by
  obtain ⟨P, j⟩ := p
  obtain ⟨Q, j'⟩ := q
  simp only at h1
  subst h1
  rcases (S.mem_Ind).mp hp with ⟨h, hj⟩ | h
  · rcases (S.mem_Ind).mp hq with ⟨-, hj'⟩ | h'
    · exact absurd (by simp only at hj hj'; rw [hj, hj']) hpq
    · exfalso; have := h'.2.1; rw [h.2] at this; norm_num at this
  · obtain ⟨-, h01, -, -⟩ := S.fU_spec h
    rw [S.bv_U h, S.bv_U h]
    have hjj : j ≠ j' := fun e => hpq (by rw [e])
    fin_cases j <;> fin_cases j' <;> simp at hjj ⊢
    · exact h01
    · rw [dotProduct_comm]; exact h01

/-- the expansion of a vector of `F_P` (`P` a frame block) in the vectors `b` of `P` -/
lemma frame_expand {P : Finset ι} (hP : S.IsT P ∨ S.InU P) {v : ι → ℚ} (hv : v ∈ S.Fsp P) :
    v = ∑ q ∈ S.Ind.filter (fun q => q.1 = P), (v ⬝ᵥ S.bv q / (S.bv q ⬝ᵥ S.bv q)) • S.bv q := by
  rcases hP with h | h
  · rw [S.Ind_filter_T h, Finset.sum_singleton, S.bv_T h]
    obtain ⟨t, ht, h8⟩ := S.IsT_blk h
    rw [← ht] at hv ⊢
    obtain ⟨c, rfl⟩ := S.line_T h8 hv
    have hnu := S.nu_pos h8
    unfold nu at hnu
    rw [smul_dotProduct, smul_eq_mul, mul_div_assoc, div_self hnu.ne', mul_one]
  · rw [S.Ind_filter_U h, Finset.sum_pair (by simp), S.bv_U h, S.bv_U h]
    obtain ⟨u, hu, h16⟩ := S.InU_blk h
    obtain ⟨hb, h01, h11, h22⟩ := S.fU_spec h
    have hob : S.IsOB P (S.fU P 0) (S.fU P 1) := ⟨(hb.1 0).1, (hb.1 1).1,
      fun h0 => by rw [h0, zero_dotProduct] at h11; norm_num at h11,
      fun h0 => by rw [h0, zero_dotProduct] at h22; norm_num at h22, h01⟩
    have hU : S.IsUnion P := hu ▸ S.isUnion_blk u
    exact hob.expand hU (hu ▸ h16) hv

lemma frame_union {P : Finset ι} (hP : S.IsT P ∨ S.InU P) : S.IsUnion P := by
  rcases hP with h | h
  · obtain ⟨t, rfl, -⟩ := S.IsT_blk h; exact S.isUnion_blk t
  · obtain ⟨u, rfl, -⟩ := S.InU_blk h; exact S.isUnion_blk u

lemma Ind_frame {p : Finset ι × Fin 2} (hp : p ∈ S.Ind) : S.IsT p.1 ∨ S.InU p.1 := by
  rcases (S.mem_Ind).mp hp with h | h
  · exact Or.inl h.1
  · exact Or.inr h

lemma nuI_ne {p : Finset ι × Fin 2} (hp : p ∈ S.Ind) : S.bv p ⬝ᵥ S.bv p ≠ 0 := by
  rcases (S.bv_facts hp).2 with h | h <;> rw [h] <;> norm_num

/-- a vector of `Λ_P` (`P` a frame block) whose norm is a power of `2` is a multiple of one
vector `b` of `P` -/
lemma frame_single {P : Finset ι} (hP : S.IsT P ∨ S.InU P) {v : ι → ℚ} (hv : v ∈ S.Lam P)
    (m : ℕ) (hn : v ⬝ᵥ v = 2 ^ m) :
    ∃ q ∈ S.Ind, q.1 = P ∧ ∃ γ : ℚ, v = γ • S.bv q ∧
      ∀ q' ∈ S.Ind, q'.1 = P → q' ≠ q → v ⬝ᵥ S.bv q' = 0 := by
  rcases hP with h | h
  · obtain ⟨t, ht, h8⟩ := S.IsT_blk h
    have hq : (P, (0 : Fin 2)) ∈ S.Ind := (S.mem_Ind).mpr (Or.inl ⟨h, rfl⟩)
    refine ⟨(P, 0), hq, rfl, ?_⟩
    have hv' := hv.1
    rw [← ht] at hv'
    obtain ⟨c, hc⟩ := S.line_T h8 hv'
    refine ⟨c, by rw [S.bv_T h, hc, ht], fun q' hq' h1 h2 => ?_⟩
    have : q' ∈ S.Ind.filter (fun q => q.1 = P) := by rw [Finset.mem_filter]; exact ⟨hq', h1⟩
    rw [S.Ind_filter_T h, Finset.mem_singleton] at this
    exact absurd this h2
  · obtain ⟨hb, h01, h11, h22⟩ := S.fU_spec h
    obtain ⟨c, hcd, hcv⟩ := hb.2.2 v hv
    rw [Fin.sum_univ_two] at hcv
    have hn' : c 0 ^ 2 + 2 * c 1 ^ 2 = 2 ^ m := by
      rw [← hn, hcv]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        h11, h22, h01, dotProduct_comm (S.fU P 1) (S.fU P 0)]
      ring
    have h10 : S.fU P 1 ⬝ᵥ S.fU P 0 = 0 := by rw [dotProduct_comm]; exact h01
    rcases no_two_form_dy (hcd 0) (hcd 1) m hn' with h0 | h0
    · refine ⟨(P, 1), (S.mem_Ind).mpr (Or.inr h), rfl, c 1, ?_, fun q' hq' h1 h2 => ?_⟩
      · rw [S.bv_U h, hcv, h0, zero_smul, zero_add]
      · have : q' ∈ S.Ind.filter (fun q => q.1 = P) := by
          rw [Finset.mem_filter]; exact ⟨hq', h1⟩
        rw [S.Ind_filter_U h, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · rw [S.bv_U h, hcv, h0, zero_smul, zero_add, smul_dotProduct, h10, smul_zero]
        · exact absurd rfl h2
    · refine ⟨(P, 0), (S.mem_Ind).mpr (Or.inr h), rfl, c 0, ?_, fun q' hq' h1 h2 => ?_⟩
      · rw [S.bv_U h, hcv, h0, zero_smul, add_zero]
      · have : q' ∈ S.Ind.filter (fun q => q.1 = P) := by
          rw [Finset.mem_filter]; exact ⟨hq', h1⟩
        rw [S.Ind_filter_U h, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact absurd rfl h2
        · rw [S.bv_U h, hcv, h0, zero_smul, add_zero, smul_dotProduct, h01, smul_zero]

/-- the matrix `φ` to which the counting lemma is applied -/
def phi (k i : Finset ι × Fin 2) : ℚ :=
  (S.bv k ⬝ᵥ S.bv k)⁻¹ * (S.bv k ⬝ᵥ S.Zm k.1 i.1 *ᵥ S.bv i)

lemma dot_transpose (M : Matrix ι ι ℚ) (v w : ι → ℚ) : v ⬝ᵥ Mᵀ *ᵥ w = w ⬝ᵥ M *ᵥ v := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

/-- condition (1) of the counting lemma -/
lemma phi_symm {i k : Finset ι × Fin 2} (hi : i ∈ S.Ind) (hk : k ∈ S.Ind) :
    (S.bv k ⬝ᵥ S.bv k) * S.phi k i = (S.bv i ⬝ᵥ S.bv i) * S.phi i k := by
  unfold phi
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (S.nuI_ne hk), mul_inv_cancel₀ (S.nuI_ne hi),
    one_mul, one_mul, S.Zm_symm, dot_transpose]

/-- the analysis of `ζ_{P P'} b_i` when `ξ_{P' P} = c` -/
lemma scalar_pair {i : Finset ι × Fin 2} (hi : i ∈ S.Ind) {P : Finset ι}
    (hP : S.IsT P ∨ S.InU P) {c : ℕ} (hc : c ≤ 2) (hXi : S.Xi i.1 P = (c : ℚ) • ind i.1) :
    (c = 0 → ∀ k ∈ S.Ind, k.1 = P → S.phi k i = 0) ∧
    (c ≠ 0 → ∃ k0 ∈ S.Ind, k0.1 = P ∧ S.phi k0 i * S.phi i k0 = 2 * c ∧
      S.phi k0 i ^ 2 * (S.bv k0 ⬝ᵥ S.bv k0) = 2 * c * (S.bv i ⬝ᵥ S.bv i) ∧
      ∀ k ∈ S.Ind, k.1 = P → k ≠ k0 → S.phi k i = 0) := by
  have hUi := S.frame_union (S.Ind_frame hi)
  have hUP := S.frame_union hP
  obtain ⟨hbi, hni⟩ := S.bv_facts hi
  have hnorm : (S.Zm P i.1 *ᵥ S.bv i) ⬝ᵥ (S.Zm P i.1 *ᵥ S.bv i) =
      2 * c * (S.bv i ⬝ᵥ S.bv i) := by
    rw [S.dot_Zm hUi hUP, hXi, smul_mulVec, ind_mulVec_of_supp hbi.1.2, dotProduct_smul,
      smul_eq_mul]
    ring
  have hphi : ∀ k ∈ S.Ind, k.1 = P →
      S.phi k i = (S.bv k ⬝ᵥ S.bv k)⁻¹ * (S.bv k ⬝ᵥ S.Zm P i.1 *ᵥ S.bv i) := by
    intro k _ hk; unfold phi; rw [hk]
  constructor
  · intro hc0 k hk hkP
    rw [hc0] at hnorm
    simp only [Nat.cast_zero, mul_zero, zero_mul] at hnorm
    rw [hphi k hk hkP, dotProduct_self_eq_zero.mp hnorm, dotProduct_zero, mul_zero]
  · intro hc0
    have hvL : S.Zm P i.1 *ᵥ S.bv i ∈ S.Lam P := S.Zm_lam hUP hUi hbi
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * (c : ℚ) * (S.bv i ⬝ᵥ S.bv i) = 2 ^ m := by
      have hc' : c = 1 ∨ c = 2 := by omega
      rcases hc' with rfl | rfl <;> rcases hni with h | h <;> rw [h]
      · exact ⟨1, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨3, by norm_num⟩
    obtain ⟨k0, hk0, hk0P, γ, hγ, hother⟩ := S.frame_single hP hvL m (by rw [hnorm, hm])
    have hn0 := S.nuI_ne hk0
    have hphik0 : S.phi k0 i = γ := by
      rw [hphi k0 hk0 hk0P, hγ, dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_comm _ γ,
        mul_assoc, inv_mul_cancel₀ hn0, mul_one]
    have hsq : γ ^ 2 * (S.bv k0 ⬝ᵥ S.bv k0) = 2 * c * (S.bv i ⬝ᵥ S.bv i) := by
      rw [← hnorm, hγ, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    have hs := S.phi_symm hi hk0
    have hni0 := S.nuI_ne hi
    refine ⟨k0, hk0, hk0P, ?_, by rw [hphik0]; exact hsq, fun k hk hkP hkk => ?_⟩
    · rw [hphik0]
      have : S.phi i k0 = (S.bv k0 ⬝ᵥ S.bv k0) * γ / (S.bv i ⬝ᵥ S.bv i) := by
        rw [eq_div_iff hni0, mul_comm _ (S.bv i ⬝ᵥ S.bv i), ← hs, hphik0]
      rw [this]
      field_simp
      linear_combination hsq
    · rw [hphi k hk hkP, dotProduct_comm (S.bv k) (S.Zm P i.1 *ᵥ S.bv i),
        hother k hk hkP hkk, mul_zero]

/-- `ξ_{P' P}` is a number `c ≤ 2` when `P'` has dimension `8`, or both lie in `𝒰` -/
lemma scalar_type {P' P : Finset ι} (hP : S.IsT P ∨ S.InU P)
    (h : S.IsT P' ∨ (S.InU P' ∧ S.InU P)) :
    ∃ c : ℕ, c ≤ 2 ∧ S.Xi P' P = (c : ℚ) • ind P' ∧ (P' = P → c ≤ 1) := by
  have hUP := S.frame_union hP
  rcases h with h | ⟨h, h'⟩
  · obtain ⟨t, rfl, h8⟩ := S.IsT_blk h
    have hPb : P ∈ S.blocks := by
      rcases hP with hP | hP
      · exact hP.1
      · exact hP.1
    obtain ⟨q, rfl⟩ := S.mem_blocks.mp hPb
    refine ⟨S.wt t (S.blk q), ?_, S.Xi_eight h8 hUP, fun he => ?_⟩
    · by_cases he : S.blk t = S.blk q
      · rw [← he, (S.wt_eq_zero_iff t _).mpr (fun k hk => S.eight_CTT h8 t (S.self_mem_blk t) k hk)]
        norm_num
      · by_contra h3
        have hw : S.wt t (S.blk q) = 3 := by have := S.wt_le_three t (S.blk q); omega
        have hk : S.kap (S.blk t) (S.blk q) = 24 := by rw [S.kap_eight h8 q, hw]
        have hl : S.Linked (S.blk t) (S.blk q) := ⟨he, by rw [hk]; norm_num⟩
        rcases S.om_T h8 hl with h8' | ⟨-, h16⟩
        · obtain ⟨-, -, -, -, -, -, h12⟩ := S.eight_c h8 h8' hl
          rcases h12 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
        · omega
    · rw [← he, (S.wt_eq_zero_iff t _).mpr (fun k hk => S.eight_CTT h8 t (S.self_mem_blk t) k hk)]
      norm_num
  · obtain ⟨u, rfl, h16⟩ := S.InU_blk h
    obtain ⟨u', rfl, h16'⟩ := S.InU_blk h'
    by_cases he : S.blk u = S.blk u'
    · rw [← he]
      obtain ⟨hw, hX, -⟩ := S.a6_self h16
      exact ⟨S.wU (S.blk u), by omega, hX, fun _ => hw⟩
    · by_cases hl : 0 < S.kap (S.blk u) (S.blk u')
      · obtain ⟨c, hc, -, hXc, -⟩ := S.a6_pair h16 h16' ⟨he, hl⟩
        exact ⟨c, by omega, hXc, fun h => absurd h he⟩
      · exact ⟨0, by norm_num, by rw [S.Xi_zero_of_kap (by omega)]; simp,
          fun h => absurd h he⟩

/-- condition (2) of the counting lemma, in one order -/
lemma phi_prod_ord {i k : Finset ι × Fin 2} (hi : i ∈ S.Ind) (hk : k ∈ S.Ind)
    (h : S.IsT i.1 ∨ (S.InU i.1 ∧ S.InU k.1)) :
    S.phi i k * S.phi k i = 0 ∨ S.phi i k * S.phi k i = 2 ∨ S.phi i k * S.phi k i = 4 := by
  obtain ⟨c, hc, hXc, -⟩ := S.scalar_type (S.Ind_frame hk) h
  obtain ⟨h0, h1⟩ := S.scalar_pair hi (S.Ind_frame hk) hc hXc
  by_cases hc0 : c = 0
  · left; rw [h0 hc0 k hk rfl, mul_zero]
  · obtain ⟨k0, hk0, hk0P, hprod, -, hother⟩ := h1 hc0
    by_cases hkk : k = k0
    · subst hkk
      rw [mul_comm, hprod]
      have : c = 1 ∨ c = 2 := by omega
      rcases this with rfl | rfl <;> norm_num
    · left; rw [hother k hk rfl hkk, mul_zero]

/-- condition (2) of the counting lemma -/
lemma phi_prod {i k : Finset ι × Fin 2} (hi : i ∈ S.Ind) (hk : k ∈ S.Ind) :
    S.phi i k * S.phi k i = 0 ∨ S.phi i k * S.phi k i = 2 ∨ S.phi i k * S.phi k i = 4 := by
  rcases S.Ind_frame hi with h | h
  · exact S.phi_prod_ord hi hk (Or.inl h)
  · rcases S.Ind_frame hk with h' | h'
    · rw [mul_comm]; exact S.phi_prod_ord hk hi (Or.inl h')
    · exact S.phi_prod_ord hi hk (Or.inr ⟨h, h'⟩)

/-- condition (1) of the counting lemma: the diagonal of `φ` -/
lemma phi_diag {i : Finset ι × Fin 2} (hi : i ∈ S.Ind) : S.phi i i = 0 := by
  have hfr := S.Ind_frame hi
  obtain ⟨c, hc, hXc, hc1⟩ := S.scalar_type hfr (by
    rcases hfr with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, h⟩)
  have hc1 := hc1 rfl
  obtain ⟨h0, h1⟩ := S.scalar_pair hi hfr hc hXc
  by_cases hc0 : c = 0
  · exact h0 hc0 i hi rfl
  · obtain ⟨k0, hk0, hk0P, -, hsq, hother⟩ := h1 hc0
    by_cases hik : i = k0
    · subst hik
      exfalso
      have hc' : c = 1 := by omega
      rw [hc'] at hsq
      have hn := S.nuI_ne hi
      have : S.phi i i * S.phi i i = ((2 : ℕ) : ℚ) := by
        have := mul_right_cancel₀ hn (show S.phi i i ^ 2 * (S.bv i ⬝ᵥ S.bv i) =
          2 * (S.bv i ⬝ᵥ S.bv i) by rw [hsq]; push_cast; ring)
        rw [← sq, this]; norm_num
      exact rat_sq_ne (n := 2) (by decide) _ this
    · exact hother i hi rfl hik

/-- a block linked to a block of `𝒰` is a frame block -/
lemma linked_U_frame {P R : Finset ι} (hP : S.InU P) (hR : R ∈ S.blocks)
    (hl : S.Linked P R) : S.IsT R ∨ S.InU R := by
  obtain ⟨u, rfl, h16⟩ := S.InU_blk hP
  obtain ⟨r, rfl⟩ := S.mem_blocks.mp hR
  rcases S.om_U h16 hl with ⟨h8, -⟩ | ⟨h16r, -⟩ | ⟨h32, -⟩
  · exact Or.inl ⟨hR, h8⟩
  · right
    obtain ⟨c, -, -, -, -, hodd⟩ := S.a6_pair h16 h16r hl
    refine ⟨hR, h16r, hodd.mp hP.2.2.1, fun hN => ?_⟩
    obtain ⟨-, y', h32', hly'⟩ := hN
    obtain ⟨-, u'', -, -, -, hlinks⟩ := S.a6_nine_a h16r h32' hly'
    have hu'' : S.blk u = S.blk u'' := by
      rcases hlinks u (S.linked_symm hl) with h | h
      · rw [h] at h16; omega
      · exact h
    rw [← hu''] at hlinks
    obtain ⟨y, h32y, hly⟩ := S.a6_nine_b h16r h32' hly' h16 (S.linked_symm hl)
    exact hP.2.2.2 ⟨h16, y, h32y, hly⟩
  · exact absurd ⟨h16, _, h32, hl⟩ hP.2.2.2

/-- `T` is attached: linked to a block of dimension `16` outside `𝒰` -/
def IsAtt (P : Finset ι) : Prop :=
  S.IsT P ∧ ∃ u, (S.blk u).card = 16 ∧ S.Linked P (S.blk u) ∧ ¬ S.InU (S.blk u)

/-- the facts about an attached block `T` and its block `U` -/
lemma att_facts {t u : ι} (h8 : (S.blk t).card = 8) (h16 : (S.blk u).card = 16)
    (hl : S.Linked (S.blk t) (S.blk u)) (hnU : ¬ S.InU (S.blk u)) :
    ∃ t', (S.blk t').card = 8 ∧ S.blk t' ≠ S.blk t ∧ S.Linked (S.blk u) (S.blk t') ∧
      S.nu (S.blk t) = S.nu (S.blk t') ∧
      S.uT (S.blk u) (S.blk t) ⬝ᵥ S.uT (S.blk u) (S.blk t') = 0 ∧
      ∀ P, S.IsT P ∨ S.InU P → S.Linked P (S.blk u) → P = S.blk t ∨ P = S.blk t' := by
  have hlu := S.linked_symm hl
  obtain ⟨-, t', u', h8', ht't, h16', hlt', hlu', -, hlinks, horth, hodd⟩ := S.a6_l8 h16 h8 hlu
  have hnN : ¬ S.InN (S.blk u) := by
    rintro ⟨-, y, h32, hly⟩
    exact (S.a6_l32 h16 h32 hly).1 t h8 hlu
  have hev : ¬ S.IsOdd (S.blk u) := fun ho => hnU ⟨S.blk_mem_blocks u, h16, ho, hnN⟩
  have hnu : S.nu (S.blk t) = S.nu (S.blk t') := by
    by_contra hne; exact hev (hodd.mpr hne)
  refine ⟨t', h8', ht't, hlt', hnu, horth, fun P hP hlP => ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p, S.blk p = P := by
    rcases hP with h | h
    · exact (S.mem_blocks.mp h.1)
    · exact (S.mem_blocks.mp h.1)
  rcases hlinks p (S.linked_symm hlP) with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    obtain ⟨c, -, -, -, -, hodd'⟩ := S.a6_pair h16 h16' hlu'
    rcases hP with hP | hP
    · have := hP.2; rw [h, h16'] at this; norm_num at this
    · rw [h] at hP; exact hev (hodd'.mpr hP.2.2.1)

lemma mem_FB {Q : Finset ι} : Q ∈ S.Ind.image Prod.fst ↔ S.IsT Q ∨ S.InU Q := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
    exact S.Ind_frame hq
  · intro h
    refine Finset.mem_image.mpr ⟨(Q, 0), (S.mem_Ind).mpr ?_, rfl⟩
    rcases h with h | h
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr h

lemma FB_sub : S.Ind.image Prod.fst ⊆ S.blocks := by
  intro Q hQ
  rcases (S.mem_FB).mp hQ with h | h
  · exact h.1
  · exact h.1

/-- the coefficients of `ζ_{Q P_i} b_i` are the numbers `φ_{li}` -/
lemma block_coef {i k : Finset ι × Fin 2} (hi : i ∈ S.Ind) (hk : k ∈ S.Ind) {Q : Finset ι}
    (hQ : S.IsT Q ∨ S.InU Q) :
    ∑ l ∈ S.Ind.filter (fun l => l.1 = Q), S.phi k l * S.phi l i =
      (S.bv k ⬝ᵥ S.bv k)⁻¹ * (S.bv k ⬝ᵥ (S.Zm k.1 Q * S.Zm Q i.1) *ᵥ S.bv i) := by
  have hUQ := S.frame_union hQ
  have hUi := S.frame_union (S.Ind_frame hi)
  have hv : S.Zm Q i.1 *ᵥ S.bv i ∈ S.Fsp Q :=
    S.mulVec_Fsp (S.Zm_equiv hUQ hUi) (S.Zm_lies _ _) (S.bv_facts hi).1.1
  rw [← mulVec_mulVec, S.frame_expand hQ hv, mulVec_sum, dotProduct_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l hl => ?_)
  obtain ⟨hlI, hlQ⟩ := Finset.mem_filter.mp hl
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
  unfold phi
  rw [hlQ, dotProduct_comm (S.Zm Q i.1 *ᵥ S.bv i) (S.bv l)]
  ring

open Classical in
/-- condition (3) of the counting lemma -/
lemma phi_sq {i k : Finset ι × Fin 2} (hi : i ∈ S.Ind) (hk : k ∈ S.Ind) :
    ∑ l ∈ S.Ind, S.phi k l * S.phi l i =
      if k = i then 6 - 2 * (if S.IsAtt i.1 then (2 : ℚ) else 0) else 0 := by
  classical
  have hUi := S.frame_union (S.Ind_frame hi)
  have hUk := S.frame_union (S.Ind_frame hk)
  have hnk := S.nuI_ne hk
  -- regroup by blocks
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := S.Ind.image Prod.fst)
    (fun l hl => Finset.mem_image_of_mem _ hl)]
  rw [Finset.sum_congr rfl (fun Q hQ => S.block_coef hi hk ((S.mem_FB).mp hQ)),
    ← Finset.mul_sum, ← dotProduct_sum, ← Matrix.sum_mulVec]
  -- the sum over all blocks
  obtain ⟨pk, hpk⟩ := S.mem_blocks.mp (S.frame_blocks hk)
  obtain ⟨pi, hpi⟩ := S.mem_blocks.mp (S.frame_blocks hi)
  have hall : ∑ Q ∈ S.blocks, S.Zm k.1 Q * S.Zm Q i.1 =
      if k.1 = i.1 then (6 : ℚ) • ind k.1 else 0 := by
    split_ifs with he
    · rw [he, ← hpi]; exact S.Zm_sum_self pi
    · rw [← hpk, ← hpi]; exact S.Zm_sum (by rw [hpk, hpi]; exact he)
  rw [← Finset.sum_sdiff S.FB_sub] at hall
  have hsplit : ∑ Q ∈ S.Ind.image Prod.fst, S.Zm k.1 Q * S.Zm Q i.1 =
      (if k.1 = i.1 then (6 : ℚ) • ind k.1 else 0) -
        ∑ Q ∈ S.blocks \ S.Ind.image Prod.fst, S.Zm k.1 Q * S.Zm Q i.1 := by
    rw [← hall]; abel
  rw [hsplit, sub_mulVec, dotProduct_sub, mul_sub]
  -- the first part
  have hfirst : (S.bv k ⬝ᵥ S.bv k)⁻¹ *
      (S.bv k ⬝ᵥ (if k.1 = i.1 then (6 : ℚ) • ind k.1 else 0) *ᵥ S.bv i) =
      if k = i then 6 else 0 := by
    split_ifs with h1 h2 h2
    · subst h2
      rw [smul_mulVec, ind_mulVec_of_supp (S.bv_facts hk).1.1.2, dotProduct_smul, smul_eq_mul,
        ← mul_assoc, mul_comm _ (6 : ℚ), mul_assoc, inv_mul_cancel₀ hnk, mul_one]
    · rw [smul_mulVec, h1, ind_mulVec_of_supp (S.bv_facts hi).1.1.2, dotProduct_smul,
        S.bv_orth hk hi h2 h1, smul_zero, mul_zero]
    · exact absurd (by rw [h2]) h1
    · rw [zero_mulVec, dotProduct_zero, mul_zero]
  rw [hfirst]
  -- the blocks outside the frame
  have hnf : ∀ Q ∈ S.blocks \ S.Ind.image Prod.fst, ¬ (S.IsT Q ∨ S.InU Q) := fun Q hQ h =>
    (Finset.mem_sdiff.mp hQ).2 ((S.mem_FB).mpr h)
  by_cases hatt : S.IsAtt i.1
  · obtain ⟨hT, u, h16, hlu, hnU⟩ := hatt
    obtain ⟨t, ht, h8⟩ := S.IsT_blk hT
    obtain ⟨t', h8', ht't, hlut', hnu, horth, hfr⟩ := S.att_facts h8 h16 (ht ▸ hlu) hnU
    have hUnf : S.blk u ∈ S.blocks \ S.Ind.image Prod.fst := by
      refine Finset.mem_sdiff.mpr ⟨S.blk_mem_blocks u, fun h => ?_⟩
      rcases (S.mem_FB).mp h with h | h
      · have := h.2; rw [h16] at this; norm_num at this
      · exact hnU h
    rw [Finset.sum_eq_single (S.blk u) (fun Q hQ hQu => by
        obtain ⟨q, rfl⟩ := S.mem_blocks.mp (Finset.mem_sdiff.mp hQ).1
        have hk0 : S.kap (S.blk q) i.1 = 0 := by
          by_contra hne
          have hqT : S.blk q ≠ i.1 := fun h => hnf _ hQ (Or.inl (h ▸ hT))
          have hl : S.Linked (S.blk t) (S.blk q) :=
            S.linked_symm ⟨by rw [ht]; exact hqT, by rw [ht]; omega⟩
          rcases S.om_T h8 hl with h8q | ⟨h16q, -⟩
          · exact hnf _ hQ (Or.inl ⟨S.blk_mem_blocks q, h8q⟩)
          · exact hQu (S.eight_one16 h8 h16q h16 hl (ht ▸ hlu))
        rw [S.Zm_zero_of_kap (S.isUnion_blk q) hk0, Matrix.mul_zero])
      (fun h => absurd hUnf h)]
    rw [← mulVec_mulVec]
    have huT : S.Zm (S.blk u) i.1 *ᵥ S.bv i = S.uT (S.blk u) (S.blk t) := by
      unfold uT; rw [ht, S.bv_T hT]
    rw [huT]
    obtain ⟨hdT, hnT⟩ := S.eight_d h8 h16 (S.linked_symm (ht ▸ hlu))
    have hum : S.uT (S.blk u) (S.blk t) ∈ S.Fsp (S.blk u) := (S.uT_facts h8 h16
      (S.linked_symm (ht ▸ hlu))).1
    by_cases hkl : 0 < S.kap k.1 (S.blk u)
    · have hku : S.Linked k.1 (S.blk u) := ⟨fun h => hnU (h ▸ (S.Ind_frame hk).resolve_left
        (fun hT' => by have := hT'.2; rw [h, h16] at this; norm_num at this)), hkl⟩
      rcases hfr k.1 (S.Ind_frame hk) hku with hkT | hkT'
      · -- `k = i`
        have hki : k = i := by
          have h1 : k ∈ S.Ind.filter (fun q => q.1 = i.1) := by
            rw [Finset.mem_filter]; exact ⟨hk, by rw [hkT, ht]⟩
          have h2 : i ∈ S.Ind.filter (fun q => q.1 = i.1) := by
            rw [Finset.mem_filter]; exact ⟨hi, rfl⟩
          rw [S.Ind_filter_T hT, Finset.mem_singleton] at h1 h2
          rw [h1, h2]
        subst hki
        have hatt' : S.IsAtt k.1 := ⟨hT, u, h16, hlu, hnU⟩
        have hbi : S.bv k = S.fT k.1 := by unfold bv; rw [if_pos hT.2]
        have hval : (S.bv k ⬝ᵥ S.bv k)⁻¹ *
            (S.bv k ⬝ᵥ S.Zm k.1 (S.blk u) *ᵥ S.uT (S.blk u) (S.blk t)) = 4 := by
          rw [← ht, (hdT _ hum).1, hnT, hbi, ← ht, dotProduct_smul, smul_eq_mul]
          have hnu0 := S.nu_pos h8
          have e : S.fT (S.blk t) ⬝ᵥ S.fT (S.blk t) = S.nu (S.blk t) := rfl
          rw [e]
          field_simp
        rw [hval, if_pos rfl, if_pos rfl, if_pos hatt']
        norm_num
      · -- `k = T'`
        have hki : k ≠ i := fun h => ht't (by rw [← hkT', h, ht])
        have hZ := ((S.eight_d h8' h16 hlut').1 _ hum).1
        rw [hkT', hZ, dotProduct_comm (S.uT (S.blk u) (S.blk t')), horth, mul_zero, zero_smul,
          dotProduct_zero, mul_zero, if_neg hki, if_neg hki, sub_zero]
    · have hk0 : S.kap k.1 (S.blk u) = 0 := by omega
      have hki : k ≠ i := by
        intro h; rw [h] at hk0; have := hlu.2; omega
      rw [S.Zm_zero_of_kap hUk hk0, zero_mulVec, dotProduct_zero, mul_zero, if_neg hki,
        if_neg hki, sub_zero]
  · rw [Finset.sum_eq_zero (fun Q hQ => ?_), zero_mulVec, dotProduct_zero, mul_zero, sub_zero,
      if_neg hatt]
    · split_ifs <;> norm_num
    · obtain ⟨q, rfl⟩ := S.mem_blocks.mp (Finset.mem_sdiff.mp hQ).1
      have hk0 : S.kap i.1 (S.blk q) = 0 := by
        by_contra hne
        have hqi : i.1 ≠ S.blk q := fun h => hnf _ hQ (h ▸ S.Ind_frame hi)
        have hl : S.Linked i.1 (S.blk q) := ⟨hqi, Nat.pos_of_ne_zero hne⟩
        rcases S.Ind_frame hi with hT | hU
        · obtain ⟨t, ht, h8⟩ := S.IsT_blk hT
          rw [← ht] at hl
          rcases S.om_T h8 hl with h8q | ⟨h16q, -⟩
          · exact hnf _ hQ (Or.inl ⟨S.blk_mem_blocks q, h8q⟩)
          · exact hatt ⟨hT, q, h16q, ht ▸ hl, fun h => hnf _ hQ (Or.inr h)⟩
        · exact hnf _ hQ (S.linked_U_frame hU (S.blk_mem_blocks q) hl)
      rw [S.Zm_zero_of_kap (S.isUnion_blk q) (by rw [S.kap_symm]; exact hk0), Matrix.mul_zero]

end

end Set53
end ODs
