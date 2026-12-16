import OD3.Oct
import OD3.Good
import OD3.BlockDet
import OD3.ZeroBlocks

/-!
# The proposition on the types `(1_{8q+7}, t)` to `(1_{8q+9}, t)`, part (c)

Two lattices and elementary divisors. `E`, `E'` are symmetric idempotent matrices with entries in
`Zh`, and the matrix `N` (entries in `Zh`, skew, `N² = -t`) exchanges them: `N E' = E N`,
`N E = E' N`. Then `N` maps `Λ' = lat E'` into `Λ = lat E` and back. The elementary divisor theorem
(Mathlib's `Submodule.exists_smith_normal_form_of_le` over the principal ideal domain `Zh`) gives
bases `f` of `Λ` and `g` of `Λ'` with `N g_i = γ_i f_i` (`octc_bases`). The comparison of the powers
of an odd prime `p` (`local_square`) shows that `-δ` is a square modulo `p`, and `rep_of_local`
gives `t = x² + δ y²` (`octc_local`, `b_oct_c_mat`).
-/

open Matrix

namespace OD3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma mulVec_mem_lat {N E E' : Matrix ι ι ℚ} (hNZ : ∀ a b, N a b ∈ Zh) (hNE : N * E' = E * N)
    {x : ι → ℚ} (hx : x ∈ lat E') : N *ᵥ x ∈ lat E := by
  obtain ⟨y, hy, hxy⟩ := mem_lat.1 hx
  refine mem_lat.2 ⟨N *ᵥ y, fun i => ?_, ?_⟩
  · simp only [mulVec, dotProduct]
    exact Zh.sum_mem fun j _ => Zh.mul_mem (hNZ i j) (hy j)
  · rw [← hxy, mulVec_mulVec, mulVec_mulVec, hNE]

/-- The `Zh`-linear map `lat E' → lat E` given by `N`. -/
noncomputable def latMap (N E E' : Matrix ι ι ℚ) (hNZ : ∀ a b, N a b ∈ Zh)
    (hNE : N * E' = E * N) : lat E' →ₗ[Zh] lat E where
  toFun x := ⟨N *ᵥ (x : ι → ℚ), mulVec_mem_lat hNZ hNE x.2⟩
  map_add' x y := by
    apply Subtype.ext
    simp [mulVec_add]
  map_smul' r x := by
    apply Subtype.ext
    show N *ᵥ ((r : ℚ) • (x : ι → ℚ)) = (r : ℚ) • (N *ᵥ (x : ι → ℚ))
    rw [mulVec_smul]

lemma latMap_apply (N E E' : Matrix ι ι ℚ) (hNZ : ∀ a b, N a b ∈ Zh) (hNE : N * E' = E * N)
    (x : lat E') : ((latMap N E E' hNZ hNE x : lat E) : ι → ℚ) = N *ᵥ (x : ι → ℚ) := rfl

lemma trace_eq_of_conj {E E' N : Matrix ι ι ℚ} (t : ℚ) (ht : t ≠ 0)
    (hN2 : N * N = (-t) • (1 : Matrix ι ι ℚ)) (hNE' : N * E = E' * N) : E'.trace = E.trace := by
  have h1 : N * E * N = (-t) • E' := by
    rw [hNE', Matrix.mul_assoc, hN2, Matrix.mul_smul, Matrix.mul_one]
  have h2 : (N * E * N).trace = (-t) * E.trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hN2, Matrix.smul_mul, Matrix.one_mul, trace_smul,
      smul_eq_mul]
  rw [h1, trace_smul, smul_eq_mul] at h2
  exact mul_left_cancel₀ (neg_ne_zero.2 ht) h2

/-- The aligned bases of `Λ = lat E` and `Λ' = lat E'`. -/
theorem octc_bases (E E' N : Matrix ι ι ℚ) (t : ℕ) (ht : 0 < t)
    (hE : Eᵀ = E) (hE2 : E * E = E) (hEZ : ∀ a b, E a b ∈ Zh)
    (hE' : E'ᵀ = E') (hE'2 : E' * E' = E') (hE'Z : ∀ a b, E' a b ∈ Zh)
    (hNZ : ∀ a b, N a b ∈ Zh) (hN2 : N * N = (-(t : ℚ)) • (1 : Matrix ι ι ℚ))
    (hNE : N * E' = E * N) (hNE' : N * E = E' * N)
    (k : ℕ) (hk : Module.finrank ℚ (rng E) = 2 * k) :
    ∃ (bf : Module.Basis (Fin (2 * k)) Zh (lat E)) (bg : Module.Basis (Fin (2 * k)) Zh (lat E'))
      (a : Fin (2 * k) → ℚ), (∀ i, a i ∈ Zh) ∧
      (∀ i, N *ᵥ (bg i : ι → ℚ) = a i • (bf i : ι → ℚ)) ∧
      (∀ i, ∃ c : ℚ, c ∈ Zh ∧ a i * c = t) := by
  obtain ⟨hfreeE, hfinE, hrkE, -⟩ := latgen E hE hE2 hEZ
  obtain ⟨hfreeE', hfinE', hrkE', -⟩ := latgen E' hE' hE'2 hE'Z
  have ht0 : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  let φ := latMap N E E' hNZ hNE
  let ψ := latMap N E' E hNZ hNE'
  have hNN : ∀ v : ι → ℚ, N *ᵥ (N *ᵥ v) = (-(t : ℚ)) • v := by
    intro v; rw [mulVec_mulVec, hN2, smul_mulVec, one_mulVec]
  have hφinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : N *ᵥ (x : ι → ℚ) = 0 := congrArg Subtype.val hx
    have h2 := hNN (x : ι → ℚ)
    rw [h1, mulVec_zero] at h2
    apply Subtype.ext
    have := (smul_eq_zero.1 h2.symm).resolve_left (neg_ne_zero.2 ht0)
    exact this
  -- the ranks
  have hrk : Module.finrank Zh (lat E) = 2 * k := by rw [hrkE, hk]
  have hrk' : Module.finrank Zh (lat E') = 2 * k := by
    rw [hrkE', ← hk]
    have h1 := finrank_rng hE2
    have h2 := finrank_rng hE'2
    have h3 := trace_eq_of_conj (t : ℚ) ht0 hN2 hNE'
    exact_mod_cast (h2.trans (h3.trans h1.symm))
  obtain ⟨s, bΛ, -⟩ := latgen_exists_basis E hE hE2 hEZ
  obtain ⟨n', o, hno, bO, bN, a, hsnf⟩ :=
    Submodule.exists_smith_normal_form_of_le bΛ (LinearMap.range φ) ⊤ le_top
  have ho : o = 2 * k := by
    have := Module.finrank_eq_card_basis bO
    rw [finrank_top, hrk, Fintype.card_fin] at this
    exact this.symm
  have hn' : n' = 2 * k := by
    have := Module.finrank_eq_card_basis bN
    rw [LinearMap.finrank_range_of_inj hφinj, hrk', Fintype.card_fin] at this
    exact this.symm
  subst ho
  subst hn'
  let bf : Module.Basis (Fin (2 * k)) Zh (lat E) := bO.map (LinearEquiv.ofTop ⊤ rfl)
  let bg : Module.Basis (Fin (2 * k)) Zh (lat E') := bN.map (LinearEquiv.ofInjective φ hφinj).symm
  have hφg : ∀ i, φ (bg i) = (bN i : lat E) := by
    intro i
    simp only [bg, Module.Basis.map_apply]
    exact LinearEquiv.ofInjective_symm_apply (f := φ) (h := hφinj) (bN i)
  have hbf : ∀ i, (bf i : lat E) = (bO i : lat E) := fun i => rfl
  have hcast : ∀ i : Fin (2 * k), Fin.castLE hno i = i := fun i => Fin.ext rfl
  have hkey : ∀ i, N *ᵥ (bg i : ι → ℚ) = (a i : ℚ) • (bf i : ι → ℚ) := by
    intro i
    have h1 : ((φ (bg i) : lat E) : ι → ℚ) = ((bN i : lat E) : ι → ℚ) :=
      congrArg Subtype.val (hφg i)
    change N *ᵥ (bg i : ι → ℚ) = _ at h1
    rw [h1, hsnf i, hcast i]
    rfl
  refine ⟨bf, bg, fun i => (a i : ℚ), fun i => (a i).2, hkey, fun i => ?_⟩
  -- coordinates of N f_i in the basis g
  let c := bg.repr (ψ (bf i))
  have hsum : ψ (bf i) = ∑ l, c l • bg l := (bg.sum_repr _).symm
  have h1 : (φ (ψ (bf i)) : ι → ℚ) = (-(t : ℚ)) • (bf i : ι → ℚ) := by
    simp only [latMap_apply, φ, ψ]
    exact hNN _
  have h2 : φ (ψ (bf i)) = ∑ l, (c l * a l) • bf l := by
    rw [hsum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, hφg, mul_smul]
    congr 1
    apply Subtype.ext
    rw [hsnf l, hcast l]
    rfl
  have h3 : φ (ψ (bf i)) = (-(t : Zh)) • bf i := by
    apply Subtype.ext
    rw [h1]
    rfl
  have h4 := congrArg (fun x => bf.repr x i) (h2.symm.trans h3)
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h4
  refine ⟨-(c i : ℚ), Zh.neg_mem (c i).2, ?_⟩
  have h5 : ((c i * a i : Zh) : ℚ) = ((-(t : Zh)) : ℚ) := congrArg Subtype.val h4
  push_cast at h5
  linarith

/-! ## The comparison of the powers of `p` -/

/-- `-δ` is a square modulo `p`, where `δ = 1` or `2` according to the parity of `J`. -/
theorem local_square {k : ℕ} (hk : Odd k) (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (t : ℕ)
    (ht : 0 < t) (hβ : Odd (padicValNat p t)) (A : Fin (2 * k) → ℤ) (hA : ∀ i, A i ≠ 0)
    (hAt : ∀ i, ∃ m : ℕ, A i ∣ (t : ℤ) * 2 ^ m) (T T' : Matrix (Fin (2 * k)) (Fin (2 * k)) ℤ)
    (e : Fin (2 * k) → ℕ) (hrel : ∀ i l, A i * A l * T i l = t * 2 ^ (e i + e l) * T' i l)
    (hsym : Tᵀ = T) (J J' : ℕ) (hdet : T.det = 2 ^ J) (hdet' : T'.det = 2 ^ J') (δ : ℕ)
    (hδ : (Even J ∧ δ = 1) ∨ (¬ Even J ∧ δ = 2)) :
    IsSquare ((-(δ : ℤ) : ℤ) : ZMod p) := by
  classical
  obtain ⟨hz, hz'⟩ := zero_blocks p hp2 t ht hβ A hA hAt T T' e hrel
  set β := padicValNat p t
  let C : Finset (Fin (2 * k)) := Finset.univ.filter fun i => 2 * padicValInt p (A i) < β
  let C' : Finset (Fin (2 * k)) := Finset.univ.filter fun i => ¬ 2 * padicValInt p (A i) < β
  let f := Int.castRingHom (ZMod p)
  let Tb := f.mapMatrix T
  let Tb' := f.mapMatrix T'
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h')
  have hdetb : Tb.det = 2 ^ J := by
    show (f.mapMatrix T).det = 2 ^ J
    rw [← RingHom.map_det, hdet]; simp
  have hdetb' : Tb'.det = 2 ^ J' := by
    show (f.mapMatrix T').det = 2 ^ J'
    rw [← RingHom.map_det, hdet']; simp
  have hzero : ∀ i ∈ C, ∀ l ∈ C, Tb i l = 0 := by
    intro i hi l hl
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hi hl
    show ((T i l : ℤ) : ZMod p) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hz i l hi hl)
  have hzero' : ∀ i ∈ C', ∀ l ∈ C', Tb' i l = 0 := by
    intro i hi l hl
    simp only [C', Finset.mem_filter, Finset.mem_univ, true_and] at hi hl
    show ((T' i l : ℤ) : ZMod p) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hz' i l hi hl)
  have hc1 := card_le_of_zero_block Tb (by rw [hdetb]; exact pow_ne_zero _ h2p) C hzero
  have hc2 := card_le_of_zero_block Tb' (by rw [hdetb']; exact pow_ne_zero _ h2p) C' hzero'
  have hcc : C.card + C'.card = 2 * k := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  rw [Fintype.card_fin] at hc1 hc2
  have hCk : C.card = k := by omega
  have hsymb : Tbᵀ = Tb := by
    ext i l
    show ((T l i : ℤ) : ZMod p) = ((T i l : ℤ) : ZMod p)
    have h := congrFun (congrFun hsym i) l
    rw [transpose_apply] at h
    rw [h]
  obtain ⟨x, hx⟩ := det_zero_block Tb hsymb C hzero k hCk (by rw [Fintype.card_fin]; omega)
  rw [hdetb, hk.neg_one_pow] at hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, mul_zero] at hx
    exact pow_ne_zero _ h2p hx
  rcases hδ with ⟨⟨s, hs⟩, rfl⟩ | ⟨hJ, rfl⟩
  · have h2 : (2 : ZMod p) ^ s * 2 ^ s = -x ^ 2 := by
      rw [show (2 : ZMod p) ^ s * 2 ^ s = 2 ^ J by rw [hs]; ring, hx]; ring
    refine ⟨2 ^ s / x, ?_⟩
    push_cast
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hx0 hx0)]
    linear_combination (-1 : ZMod p) * h2
  · obtain ⟨s, hs⟩ := Nat.not_even_iff_odd.1 hJ
    have h2 : (2 : ZMod p) * (2 ^ s * 2 ^ s) = -x ^ 2 := by
      rw [show (2 : ZMod p) * (2 ^ s * 2 ^ s) = 2 ^ J by rw [hs]; ring, hx]; ring
    refine ⟨2 * 2 ^ s / x, ?_⟩
    push_cast
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hx0 hx0)]
    linear_combination (-2 : ZMod p) * h2

/-- A common denominator for finitely many elements of `Zh`. -/
lemma zh_common_denom {κ : Type*} [Fintype κ] (x : κ → ℚ) (hx : ∀ i, x i ∈ Zh) :
    ∃ M : ℕ, ∀ i, ∃ z : ℤ, (2 : ℚ) ^ M * x i = z := by
  choose k m hkm using fun i => mem_Zh.1 (hx i)
  refine ⟨∑ i, k i, fun i => ⟨m i * 2 ^ (∑ j, k j - k i), ?_⟩⟩
  have hle : k i ≤ ∑ j, k j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (Finset.mem_univ i)
  have hsplit : (2 : ℚ) ^ (∑ j, k j) = 2 ^ k i * 2 ^ (∑ j, k j - k i) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [hkm i, hsplit]
  push_cast
  field_simp

/-- An integer that is `2^N 2^j` with `N` even is `2^J` with `J ≡ j (mod 2)`. -/
lemma int_two_pow {z : ℤ} {N : ℕ} {j : ℤ} (h : (z : ℚ) = (2 : ℚ) ^ N * (2 : ℚ) ^ j)
    (hN : Even N) : ∃ J : ℕ, z = 2 ^ J ∧ (Even J ↔ Even j) := by
  have h2 : (z : ℚ) = (2 : ℚ) ^ ((N : ℤ) + j) := by
    rw [zpow_add₀ (by norm_num), zpow_natCast, h]
  have hJ0 : 0 ≤ (N : ℤ) + j := by
    rcases lt_or_ge ((N : ℤ) + j) 0 with hneg | hge
    · exfalso
      have hpos : (0 : ℚ) < 2 ^ ((N : ℤ) + j) := zpow_pos (by norm_num) _
      have hlt : (2 : ℚ) ^ ((N : ℤ) + j) < 1 := zpow_lt_one_of_neg₀ (by norm_num) hneg
      rw [← h2] at hpos hlt
      have h1 : 0 < z := by exact_mod_cast hpos
      have h1' : z < 1 := by exact_mod_cast hlt
      omega
    · exact hge
  have h3 : ((((N : ℤ) + j).toNat : ℕ) : ℤ) = (N : ℤ) + j := Int.toNat_of_nonneg hJ0
  refine ⟨((N : ℤ) + j).toNat, ?_, ?_⟩
  · have : (z : ℚ) = ((2 ^ ((N : ℤ) + j).toNat : ℤ) : ℚ) := by
      rw [h2]; push_cast; rw [← zpow_natCast, h3]
    exact_mod_cast this
  · obtain ⟨r, hr⟩ := hN
    rw [Nat.even_iff, Int.even_iff]
    omega

/-- `⟨N x, N y⟩ = t ⟨x, y⟩` for a skew `N` with `N² = -t`. -/
lemma dot_mulVec_skew {N : Matrix ι ι ℚ} {t : ℚ} (hs : Nᵀ = -N)
    (h2 : N * N = (-t) • (1 : Matrix ι ι ℚ)) (x y : ι → ℚ) :
    (N *ᵥ x) ⬝ᵥ (N *ᵥ y) = t * (x ⬝ᵥ y) := by
  have hNN : Nᵀ * N = t • (1 : Matrix ι ι ℚ) := by
    rw [hs, Matrix.neg_mul, h2, neg_smul, neg_neg]
  rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hNN, vecMul_smul, vecMul_one,
    smul_dotProduct, smul_eq_mul]

/-- `-δ` is a square modulo every odd prime dividing `t` to an odd power. -/
theorem octc_local (E E' N : Matrix ι ι ℚ) (t : ℕ) (ht : 0 < t)
    (hE : Eᵀ = E) (hE2 : E * E = E) (hEZ : ∀ a b, E a b ∈ Zh)
    (hE' : E'ᵀ = E') (hE'2 : E' * E' = E') (hE'Z : ∀ a b, E' a b ∈ Zh)
    (hNZ : ∀ a b, N a b ∈ Zh) (hNs : Nᵀ = -N) (hN2 : N * N = (-(t : ℚ)) • (1 : Matrix ι ι ℚ))
    (hNE : N * E' = E * N) (hNE' : N * E = E' * N)
    (k : ℕ) (hk : Module.finrank ℚ (rng E) = 2 * k) (hkodd : Odd k) :
    ∃ δ : ℕ, (δ = 1 ∨ δ = 2) ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → Odd (padicValNat p t) →
      IsSquare ((-(δ : ℤ) : ℤ) : ZMod p) := by
  obtain ⟨bf, bg, a, haZ, hNa, hat⟩ :=
    octc_bases E E' N t ht hE hE2 hEZ hE' hE'2 hE'Z hNZ hN2 hNE hNE' k hk
  obtain ⟨-, j1, hj1⟩ := (latgen E hE hE2 hEZ).2.2.2 bf
  obtain ⟨-, j2, hj2⟩ := (latgen E' hE' hE'2 hE'Z).2.2.2 bg
  refine ⟨if Even j1 then 1 else 2, by split_ifs <;> simp, fun p hp hp2 hβ => ?_⟩
  haveI := Fact.mk hp
  set f : Fin (2 * k) → ι → ℚ := fun i => (bf i : ι → ℚ) with hfdef
  set g : Fin (2 * k) → ι → ℚ := fun i => (bg i : ι → ℚ) with hgdef
  have hfZ : ∀ i a, f i a ∈ Zh := fun i a => vec_mem_Zh_of_mem_lat hEZ (bf i).2 a
  have hgZ : ∀ i a, g i a ∈ Zh := fun i a => vec_mem_Zh_of_mem_lat hE'Z (bg i).2 a
  have hdotZ : ∀ v w : ι → ℚ, (∀ a, v a ∈ Zh) → (∀ a, w a ∈ Zh) → v ⬝ᵥ w ∈ Zh :=
    fun v w hv hw => Zh.sum_mem fun a _ => Zh.mul_mem (hv a) (hw a)
  -- the relation of the Gram matrices
  have hrelQ : ∀ i l, a i * a l * gram f i l = t * gram g i l := by
    intro i l
    have h := dot_mulVec_skew hNs hN2 (g i) (g l)
    have hi : N *ᵥ g i = a i • f i := hNa i
    have hl : N *ᵥ g l = a l • f l := hNa l
    rw [hi, hl, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
    simp only [gram, of_apply]
    linear_combination h
  -- numerators of the `a i`
  choose u A hA using fun i => mem_Zh.1 (haZ i)
  have hAq : ∀ i, (A i : ℚ) = a i * 2 ^ u i := by
    intro i; rw [hA i]; field_simp
  have hA0 : ∀ i, A i ≠ 0 := by
    intro i h0
    obtain ⟨c, -, hc⟩ := hat i
    have : a i = 0 := by rw [hA i, h0]; simp
    rw [this, zero_mul] at hc
    exact (Nat.cast_ne_zero.2 ht.ne') hc.symm
  have hAt : ∀ i, ∃ m : ℕ, A i ∣ (t : ℤ) * 2 ^ m := by
    intro i
    obtain ⟨c, hcZ, hc⟩ := hat i
    obtain ⟨w, C, hC⟩ := mem_Zh.1 hcZ
    refine ⟨u i + w, C, ?_⟩
    have : (((t : ℤ) * 2 ^ (u i + w) : ℤ) : ℚ) = ((A i * C : ℤ) : ℚ) := by
      push_cast
      rw [hAq i, ← hc, hC, pow_add]
      field_simp
    exact_mod_cast this
  -- common denominators of the Gram matrices
  obtain ⟨M1, hM1⟩ := zh_common_denom (fun il : Fin (2 * k) × Fin (2 * k) => gram f il.1 il.2)
    (fun il => hdotZ _ _ (hfZ il.1) (hfZ il.2))
  obtain ⟨M2, hM2⟩ := zh_common_denom (fun il : Fin (2 * k) × Fin (2 * k) => gram g il.1 il.2)
    (fun il => hdotZ _ _ (hgZ il.1) (hgZ il.2))
  choose T0 hT0 using hM1
  choose T0' hT0' using hM2
  have hT0sym : ∀ i l, T0 (l, i) = T0 (i, l) := by
    intro i l
    have h1 := hT0 (l, i)
    have h2 := hT0 (i, l)
    dsimp only at h1 h2
    have hg : gram f l i = gram f i l := by simp only [gram, of_apply]; exact dotProduct_comm _ _
    have : (T0 (l, i) : ℚ) = T0 (i, l) := by rw [← h1, ← h2, hg]
    exact_mod_cast this
  let Tz : Matrix (Fin (2 * k)) (Fin (2 * k)) ℤ := of fun i l => 2 ^ (M1 + M2) * T0 (i, l)
  let Tz' : Matrix (Fin (2 * k)) (Fin (2 * k)) ℤ := of fun i l => T0' (i, l)
  have hrel : ∀ i l, A i * A l * Tz i l = t * 2 ^ ((u i + M1) + (u l + M1)) * Tz' i l := by
    intro i l
    show A i * A l * (2 ^ (M1 + M2) * T0 (i, l)) = t * 2 ^ ((u i + M1) + (u l + M1)) * T0' (i, l)
    have h1 := hT0 (i, l)
    have h2 := hT0' (i, l)
    have h3 := hrelQ i l
    dsimp only at h1 h2
    have : ((A i * A l * (2 ^ (M1 + M2) * T0 (i, l)) : ℤ) : ℚ) =
        (((t : ℤ) * 2 ^ ((u i + M1) + (u l + M1)) * T0' (i, l) : ℤ) : ℚ) := by
      push_cast
      rw [hAq i, hAq l, ← h1, ← h2]
      linear_combination (2 ^ u i * 2 ^ u l * 2 ^ (M1 + M2) * 2 ^ M1 : ℚ) * h3
    exact_mod_cast this
  have hsymTz : Tzᵀ = Tz := by
    ext i l
    simp only [transpose_apply, Tz, of_apply, hT0sym]
  have hdetTz : ((Tz.det : ℤ) : ℚ) = (2 : ℚ) ^ ((2 * M1 + M2) * (2 * k)) * (2 : ℚ) ^ j1 := by
    have h := RingHom.map_det (Int.castRingHom ℚ) Tz
    simp only [eq_intCast] at h
    have hmap : (Int.castRingHom ℚ).mapMatrix Tz = ((2 : ℚ) ^ (2 * M1 + M2)) • gram f := by
      ext i l
      have h1 := hT0 (i, l)
      dsimp only at h1
      simp only [RingHom.mapMatrix_apply, map_apply, Tz, of_apply, eq_intCast,
        Matrix.smul_apply, smul_eq_mul]
      push_cast
      rw [← h1]
      ring
    rw [h, hmap, det_smul, Fintype.card_fin, hj1, ← pow_mul]
  have hdetTz' : ((Tz'.det : ℤ) : ℚ) = (2 : ℚ) ^ (M2 * (2 * k)) * (2 : ℚ) ^ j2 := by
    have h := RingHom.map_det (Int.castRingHom ℚ) Tz'
    simp only [eq_intCast] at h
    have hmap : (Int.castRingHom ℚ).mapMatrix Tz' = ((2 : ℚ) ^ M2) • gram g := by
      ext i l
      have h1 := hT0' (i, l)
      dsimp only at h1
      simp only [RingHom.mapMatrix_apply, map_apply, Tz', of_apply, eq_intCast,
        Matrix.smul_apply, smul_eq_mul]
      rw [← h1]
    rw [h, hmap, det_smul, Fintype.card_fin, hj2, ← pow_mul]
  obtain ⟨J, hJ, hJpar⟩ := int_two_pow hdetTz ⟨(2 * M1 + M2) * k, by ring⟩
  obtain ⟨J', hJ', -⟩ := int_two_pow hdetTz' ⟨M2 * k, by ring⟩
  refine local_square hkodd p hp2 t ht hβ A hA0 hAt Tz Tz' (fun i => u i + M1) hrel hsymTz J J'
    hJ hJ' _ ?_
  by_cases h : Even j1
  · left; exact ⟨hJpar.2 h, by rw [if_pos h]⟩
  · right; exact ⟨fun h' => h (hJpar.1 h'), by rw [if_neg h]⟩

/-! ## The matrices `E` and `E'` -/

lemma CliffordFamily.neg {Q : ℕ → Matrix ι ι ℚ} {r : ℕ} (h : CliffordFamily Q r) :
    CliffordFamily (fun i => -Q i) r :=
  ⟨fun i h1 h2 => ⟨by rw [transpose_neg, (h.1 i h1 h2).1],
      by rw [neg_mul_neg]; exact (h.1 i h1 h2).2⟩,
    fun i j h1 h2 h3 h4 h5 => by
      simp only [neg_mul_neg]; exact h.2 i j h1 h2 h3 h4 h5⟩

lemma lprod_negL (Q Q' : ℕ → Matrix ι ι ℚ) (L : List ℕ) (h : ∀ i ∈ L, Q' i = -Q i) :
    lprod Q' L = (-1 : ℚ) ^ L.length • lprod Q L := by
  induction L with
  | nil => simp [lprod]
  | cons a L ih =>
    rw [lprod_cons, lprod_cons, ih (fun i hi => h i (List.mem_cons_of_mem a hi)),
      h a List.mem_cons_self, List.length_cons, pow_succ, Matrix.mul_smul, Matrix.neg_mul,
      smul_neg, mul_neg_one, neg_smul]

lemma factor_intertwine (Q Q' : ℕ → Matrix ι ι ℚ) (X : Matrix ι ι ℚ) (L : List ℕ)
    (hneg : ∀ i ∈ L, Q' i = -Q i) (hX : ∀ i ∈ L, X * Q i = -(Q i * X)) :
    X * (1 + lprod Q' L) = (1 + lprod Q L) * X := by
  rw [lprod_negL Q Q' L hneg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_smul, lprod_anti Q L X hX, smul_smul, ← pow_add, ← two_mul, pow_mul]
  norm_num

omit [DecidableEq ι] in
lemma intertwine_mul {X A B A' B' : Matrix ι ι ℚ} (hA : X * A = A' * X) (hB : X * B = B' * X) :
    X * (A * B) = (A' * B') * X := by
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc]

lemma e7_intertwine (Q Q' : ℕ → Matrix ι ι ℚ) (X : Matrix ι ι ℚ)
    (hneg : ∀ i, 1 ≤ i → i ≤ 7 → Q' i = -Q i)
    (hX : ∀ i, 1 ≤ i → i ≤ 7 → X * Q i = -(Q i * X)) :
    X * e7 Q' = e7 Q * X := by
  have f : ∀ L : List ℕ, (∀ i ∈ L, 1 ≤ i ∧ i ≤ 7) →
      X * (1 + lprod Q' L) = (1 + lprod Q L) * X :=
    fun L hL => factor_intertwine Q Q' X L (fun i hi => hneg i (hL i hi).1 (hL i hi).2)
      (fun i hi => hX i (hL i hi).1 (hL i hi).2)
  rw [e7, e7, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  exact intertwine_mul (intertwine_mul (intertwine_mul (f [1, 2, 3] (by decide))
    (f [1, 4, 5] (by decide))) (f [2, 4, 6] (by decide))) (f [1, 2, 4, 7] (by decide))

/-- The proposition on the types `(1_{8q+7}, t)` to `(1_{8q+9}, t)`, part (c), matrix form. -/
theorem b_oct_c_mat {n : ℕ} (q t : ℕ) (ht : 0 < t) (N : ℕ → Matrix (Fin n) (Fin n) ℚ)
    (hN : RatFam N (octW (8 * q + 7) t) (8 * q + 8))
    (hZ : ∀ i, 1 ≤ i → i ≤ 8 * q + 8 → ∀ a b, N i a b ∈ Zh)
    (hn : 2 * 16 ^ (q + 1) ∣ n) (hodd : Odd (n / (2 * 16 ^ (q + 1)))) :
    ∃ x y : ℤ, (t : ℤ) = x ^ 2 + y ^ 2 ∨ (t : ℤ) = x ^ 2 + 2 * y ^ 2 := by
  obtain ⟨N', hN', hZ', -⟩ := truncate hN hZ
  have hQ := octW_clifford hN'
  have ht0 : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  have hT2 : N' (8 * q + 8) * N' (8 * q + 8) = (-(t : ℚ)) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    have h := hN'.sq (8 * q + 8) (by omega) le_rfl
    rw [show octW (8 * q + 7) t (8 * q + 8) = t by simp only [octW]; rw [if_neg (by omega)]] at h
    exact h
  have hTs : (N' (8 * q + 8))ᵀ = -N' (8 * q + 8) := hN'.skew (8 * q + 8) (by omega) le_rfl
  have hTanti : ∀ i, 1 ≤ i → i ≤ 8 * q + 7 → N' (8 * q + 8) * N' i = -(N' i * N' (8 * q + 8)) :=
    fun i h1 h2 => hN'.anti (8 * q + 8) i (by omega) le_rfl h1 (by omega) (by omega)
  have hTunit : IsUnit (N' (8 * q + 8)) := ⟨⟨N' (8 * q + 8), (-(t : ℚ))⁻¹ • N' (8 * q + 8),
      by rw [Matrix.mul_smul, hT2, smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 ht0), one_smul],
      by rw [Matrix.smul_mul, hT2, smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 ht0), one_smul]⟩,
    rfl⟩
  obtain ⟨E1, E2, Etr⟩ := eidem_c_plus N' q hQ (N' (8 * q + 8)) hTunit hTanti
  have EZ := (eidem_Zh N' hZ').2.2.2 q
  let Q0 : ℕ → Matrix (Fin n) (Fin n) ℚ := fun i => N' (8 * q + i)
  let Q1 : ℕ → Matrix (Fin n) (Fin n) ℚ := fun i => -N' (8 * q + i)
  have hQ0 : CliffordFamily Q0 7 := hQ.shift (8 * q) 7 (by omega)
  have hQ1 : CliffordFamily Q1 7 := hQ0.neg
  obtain ⟨he1, he2, -, -⟩ := eidem_c N' (8 * q + 7) q hQ (by omega)
  have hQe : ∀ i, 1 ≤ i → i ≤ 7 → eQ N' q * Q1 i = Q1 i * eQ N' q := by
    intro i h1 h2
    simp only [Q1, Matrix.mul_neg, Matrix.neg_mul]
    rw [eQ_commute_Q N' (8 * q + 7) q hQ (8 * q + i) (by omega) (by omega)]
  have hc : eQ N' q * e7 Q1 = e7 Q1 * eQ N' q := (eidem_commute Q1 7 _ hQe).2.1 le_rfl
  have hE' := sym_idem_mul ⟨he1, he2⟩ (e7_sym_idem Q1 hQ1) hc
  have E'Z : ∀ a b, (eQ N' q * e7 Q1) a b ∈ Zh :=
    ZhMat.mul ((eidem_Zh N' hZ').2.2.1 q) (eidem_Zh Q1 (fun i a b => by
      simp only [Q1, Matrix.neg_apply]; exact Zh.neg_mem (hZ' _ a b))).2.1
  have hTeQ : N' (8 * q + 8) * eQ N' q = eQ N' q * N' (8 * q + 8) :=
    eQ_commute_anti N' q _ (fun i h1 h2 => hTanti i h1 (by omega))
  have h7a : N' (8 * q + 8) * e7 Q1 = e7 Q0 * N' (8 * q + 8) :=
    e7_intertwine Q0 Q1 _ (fun i _ _ => rfl)
      (fun i h1 h2 => hTanti (8 * q + i) (by omega) (by omega))
  have h7b : N' (8 * q + 8) * e7 Q0 = e7 Q1 * N' (8 * q + 8) :=
    e7_intertwine Q1 Q0 _ (fun i _ _ => by simp only [Q0, Q1, neg_neg])
      (fun i h1 h2 => by
        simp only [Q1, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
        rw [hTanti (8 * q + i) (by omega) (by omega), neg_neg])
  have hNE : N' (8 * q + 8) * (eQ N' q * e7 Q1) = eplus N' q * N' (8 * q + 8) := by
    show N' (8 * q + 8) * (eQ N' q * e7 Q1) = (eQ N' q * e7 Q0) * N' (8 * q + 8)
    rw [← Matrix.mul_assoc, hTeQ, Matrix.mul_assoc, h7a, ← Matrix.mul_assoc]
  have hNE' : N' (8 * q + 8) * eplus N' q = (eQ N' q * e7 Q1) * N' (8 * q + 8) := by
    show N' (8 * q + 8) * (eQ N' q * e7 Q0) = (eQ N' q * e7 Q1) * N' (8 * q + 8)
    rw [← Matrix.mul_assoc, hTeQ, Matrix.mul_assoc, h7b, ← Matrix.mul_assoc]
  obtain ⟨w, hw⟩ := hn
  have hw' : n / (2 * 16 ^ (q + 1)) = w := by
    rw [hw, Nat.mul_div_cancel_left _ (by positivity)]
  rw [hw'] at hodd
  have hnq : (n : ℚ) = 2 * 16 ^ (q + 1) * w := by exact_mod_cast hw
  have hk : Module.finrank ℚ (rng (eplus N' q)) = 2 * w := by
    have h := finrank_rng E2
    rw [Etr, Fintype.card_fin, hnq] at h
    have h' : (Module.finrank ℚ (rng (eplus N' q)) : ℚ) = 2 * (w : ℚ) := by
      rw [h, mul_comm (2 : ℚ), mul_assoc, mul_div_cancel_left₀ _ (by positivity)]
    exact_mod_cast h'
  obtain ⟨δ, hδ, hloc⟩ := octc_local (eplus N' q) (eQ N' q * e7 Q1) (N' (8 * q + 8)) t ht E1 E2
    EZ hE'.1 hE'.2 E'Z (hZ' _) hTs hT2 hNE hNE' w hk hodd
  obtain ⟨x, y, hxy⟩ := rep_of_local δ hδ t ht hloc
  refine ⟨x, y, ?_⟩
  rcases hδ with rfl | rfl
  · left; simpa using hxy
  · right; simpa using hxy

end OD3
