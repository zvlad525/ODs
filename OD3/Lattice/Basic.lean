import Mathlib

/-!
# Lattices of idempotent matrices: basic definitions

* `Zh`: the ring ℤ[1/2] of the rational numbers whose denominator is a power of 2, as a
  subring of ℚ (so `x ∈ Zh` is a property of a rational number `x`, and `↥Zh` is a ring).
* `gram v`: the Gram matrix of a family of vectors of ℚ^ι (standard inner product `⬝ᵥ`).
* `IsBasisOf F v`: the family `v` is a basis of the subspace `F` of ℚ^ι.
* `rng e`: the space `e ℚ^ι` (the range of the matrix `e`).
* `lat e`: the lattice `e Zh^ι`, the `Zh`-submodule of ℚ^ι spanned by the columns of `e`
  (`mem_lat`: it is the set of the vectors `e x` with `x ∈ Zh^ι`).
-/

open Matrix Finset

namespace OD3

/-- The ring ℤ[1/2] of the rational numbers whose denominator is a power of 2. -/
def Zh : Subring ℚ where
  carrier := {x | ∃ k : ℕ, ∃ m : ℤ, x = m / 2 ^ k}
  mul_mem' := by
    rintro _ _ ⟨k, m, rfl⟩ ⟨k', m', rfl⟩
    exact ⟨k + k', m * m', by rw [pow_add, Int.cast_mul, div_mul_div_comm]⟩
  one_mem' := ⟨0, 1, by norm_num⟩
  add_mem' := by
    rintro _ _ ⟨k, m, rfl⟩ ⟨k', m', rfl⟩
    exact ⟨k + k', m * 2 ^ k' + m' * 2 ^ k, by push_cast; rw [pow_add]; field_simp⟩
  zero_mem' := ⟨0, 0, by norm_num⟩
  neg_mem' := by
    rintro _ ⟨k, m, rfl⟩
    exact ⟨k, -m, by push_cast; ring⟩

lemma mem_Zh {x : ℚ} : x ∈ Zh ↔ ∃ k : ℕ, ∃ m : ℤ, x = m / 2 ^ k := Iff.rfl

lemma intCast_mem_Zh (m : ℤ) : (m : ℚ) ∈ Zh := ⟨0, m, by simp⟩

lemma two_zpow_mem_Zh (j : ℤ) : (2 : ℚ) ^ j ∈ Zh := by
  rcases Int.eq_nat_or_neg j with ⟨k, rfl | rfl⟩
  · exact ⟨0, 2 ^ k, by simp⟩
  · exact ⟨k, 1, by simp⟩

/-- ℤ[1/2] is a principal ideal domain. -/
instance : IsPrincipalIdealRing Zh where
  principal I := by
    classical
    let J : Ideal ℤ := I.comap (Int.castRingHom Zh)
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal J).principal
    refine ⟨⟨(a : Zh), ?_⟩⟩
    have haI : ((a : ℤ) : Zh) ∈ I := by
      have : a ∈ J := by rw [ha]; exact Submodule.mem_span_singleton_self a
      exact this
    ext x
    constructor
    · intro hx
      obtain ⟨k, m, hm⟩ := x.2
      have hmI : ((m : ℤ) : Zh) ∈ I := by
        have : ((m : ℤ) : Zh) = (2 : Zh) ^ k * x := by
          apply Subtype.ext
          have h2 : ((2 : Zh) : ℚ) = 2 := rfl
          simp only [Subring.coe_mul, Subring.coe_pow, Subring.coe_intCast, h2]
          rw [hm]; field_simp
        rw [this]; exact I.mul_mem_left _ hx
      have hmJ : m ∈ J := hmI
      rw [ha, Submodule.mem_span_singleton] at hmJ
      obtain ⟨c, hc⟩ := hmJ
      rw [Submodule.mem_span_singleton]
      refine ⟨⟨(c : ℚ) / 2 ^ k, k, c, rfl⟩, ?_⟩
      apply Subtype.ext
      show (c : ℚ) / 2 ^ k * (((a : ℤ) : Zh) : ℚ) = (x : ℚ)
      have e1 : (((a : ℤ) : Zh) : ℚ) = (a : ℚ) := by simp
      have e2 : (m : ℚ) = (c : ℚ) * a := by rw [← hc, smul_eq_mul]; push_cast; ring
      rw [e1, hm, e2]; ring
    · intro hx
      rw [Submodule.mem_span_singleton] at hx
      obtain ⟨r, rfl⟩ := hx
      exact I.smul_mem r haI

/-- A positive unit of ℤ[1/2] is a power of 2. -/
lemma eq_two_zpow_of_mul_eq_one {x y : ℚ} (hx : x ∈ Zh) (hy : y ∈ Zh) (hxy : x * y = 1)
    (hpos : 0 < x) : ∃ j : ℤ, x = 2 ^ j := by
  obtain ⟨k, m, rfl⟩ := hx
  obtain ⟨k', m', rfl⟩ := hy
  have h2k : (0 : ℚ) < 2 ^ k := by positivity
  have hm0 : 0 < m := by
    have : (0 : ℚ) < m := by
      have := (div_pos_iff.1 hpos)
      rcases this with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · linarith
    exact_mod_cast this
  have hmm : m * m' = 2 ^ (k + k') := by
    have : (m : ℚ) * m' = 2 ^ (k + k') := by
      field_simp at hxy
      rw [pow_add]; linarith
    exact_mod_cast this
  have hdvd : m.natAbs ∣ 2 ^ (k + k') := by
    have : (m.natAbs : ℤ) ∣ ((2 ^ (k + k') : ℕ) : ℤ) := by
      push_cast; rw [abs_dvd]; exact ⟨m', hmm.symm⟩
    exact_mod_cast this
  obtain ⟨c, _, hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  refine ⟨(c : ℤ) - k, ?_⟩
  have hmc : (m : ℚ) = 2 ^ c := by
    have : m = (m.natAbs : ℤ) := (Int.natAbs_of_nonneg hm0.le).symm
    rw [this, hc]; push_cast; ring
  rw [hmc, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)]
  simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gram matrix of a family of vectors of ℚ^ι. -/
def gram {κ : Type*} (v : κ → ι → ℚ) : Matrix κ κ ℚ := Matrix.of fun i l => v i ⬝ᵥ v l

/-- `v` is a basis of the subspace `F` of ℚ^ι. -/
def IsBasisOf {κ : Type*} (F : Submodule ℚ (ι → ℚ)) (v : κ → ι → ℚ) : Prop :=
  LinearIndependent ℚ v ∧ Submodule.span ℚ (Set.range v) = F

/-- The space `e ℚ^ι`. -/
def rng (e : Matrix ι ι ℚ) : Submodule ℚ (ι → ℚ) := LinearMap.range e.mulVecLin

/-- The lattice `e Zh^ι`: the `Zh`-span of the columns of `e`. -/
def lat (e : Matrix ι ι ℚ) : Submodule Zh (ι → ℚ) :=
  Submodule.span Zh (Set.range fun j i => e i j)

lemma mem_rng {e : Matrix ι ι ℚ} {v : ι → ℚ} : v ∈ rng e ↔ ∃ x, e *ᵥ x = v := by
  simp [rng]

/-- The lattice `lat e` is the set of the vectors `e x` with `x ∈ Zh^ι`. -/
lemma mem_lat {e : Matrix ι ι ℚ} {v : ι → ℚ} :
    v ∈ lat e ↔ ∃ x : ι → ℚ, (∀ i, x i ∈ Zh) ∧ e *ᵥ x = v := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      refine ⟨Pi.single j 1, fun i => ?_, ?_⟩
      · by_cases h : i = j
        · subst h; simp only [Pi.single_eq_same]; exact Zh.one_mem
        · rw [Pi.single_eq_of_ne h]; exact Zh.zero_mem
      · ext i; simp [mulVec_single]
    | zero => exact ⟨0, fun _ => Zh.zero_mem, by simp⟩
    | add w w' _ _ hw hw' =>
      obtain ⟨x, hx, rfl⟩ := hw
      obtain ⟨x', hx', rfl⟩ := hw'
      exact ⟨x + x', fun i => Zh.add_mem (hx i) (hx' i), by rw [mulVec_add]⟩
    | smul r w _ hw =>
      obtain ⟨x, hx, rfl⟩ := hw
      refine ⟨(r : ℚ) • x, fun i => ?_, ?_⟩
      · rw [Pi.smul_apply, smul_eq_mul]; exact Zh.mul_mem r.2 (hx i)
      · rw [mulVec_smul]; rfl
  · rintro ⟨x, hx, rfl⟩
    have : e *ᵥ x = ∑ j, (⟨x j, hx j⟩ : Zh) • (fun i => e i j) := by
      ext i
      simp only [mulVec, dotProduct, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      show e i j * x j = x j * e i j
      ring
    rw [this]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

lemma lat_le_rng (e : Matrix ι ι ℚ) {v : ι → ℚ} (hv : v ∈ lat e) : v ∈ rng e := by
  obtain ⟨x, _, rfl⟩ := mem_lat.1 hv
  exact mem_rng.2 ⟨x, rfl⟩

/-- For an idempotent matrix `e`, the dimension of `e ℚ^ι` is the trace of `e`. -/
lemma finrank_rng {e : Matrix ι ι ℚ} (hidem : e * e = e) :
    (Module.finrank ℚ (rng e) : ℚ) = e.trace := by
  have hproj : LinearMap.IsProj (rng e) e.mulVecLin :=
    ⟨fun x => mem_rng.2 ⟨x, rfl⟩, fun x hx => by
      obtain ⟨y, rfl⟩ := mem_rng.1 hx
      simp [mulVec_mulVec, hidem]⟩
  rw [← hproj.trace]
  have : e.mulVecLin = Matrix.toLin' e := rfl
  rw [this, Matrix.trace_toLin'_eq]

/-- The Gram determinants of two bases of the same subspace differ by the square of a
nonzero rational number. -/
lemma gram_det_basis_change {κ κ' : Type*} [Fintype κ] [Fintype κ'] [DecidableEq κ]
    [DecidableEq κ'] {F : Submodule ℚ (ι → ℚ)} {v : κ → ι → ℚ} {w : κ' → ι → ℚ}
    (hv : IsBasisOf F v) (hw : IsBasisOf F w) :
    ∃ c : ℚ, c ≠ 0 ∧ (gram w).det = c ^ 2 * (gram v).det := by
  classical
  have hwF : ∀ j, w j ∈ Submodule.span ℚ (Set.range v) := by
    intro j; rw [hv.2, ← hw.2]; exact Submodule.subset_span ⟨j, rfl⟩
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hwF j)
  have hcard : Fintype.card κ' = Fintype.card κ := by
    have h1 := finrank_span_eq_card hv.1
    have h2 := finrank_span_eq_card hw.1
    rw [hv.2] at h1; rw [hw.2] at h2; omega
  let σ : κ' ≃ κ := Fintype.equivOfCardEq hcard
  let T : Matrix κ κ ℚ := Matrix.of fun i a => c (σ.symm a) i
  have hgram : (gram w).submatrix σ.symm σ.symm = Tᵀ * gram v * T := by
    ext a b
    rw [submatrix_apply, Matrix.mul_apply]
    simp only [Matrix.mul_apply, transpose_apply, T, of_apply, gram]
    rw [← hc (σ.symm a), ← hc (σ.symm b)]
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hdet : (gram w).det = T.det ^ 2 * (gram v).det := by
    rw [← det_submatrix_equiv_self σ.symm (gram w), hgram, det_mul, det_mul, det_transpose]
    ring
  refine ⟨T.det, ?_, hdet⟩
  intro h0
  obtain ⟨x, hx0, hTx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hli : LinearIndependent ℚ (w ∘ σ.symm) := hw.1.comp σ.symm σ.symm.injective
  have hsum : ∑ a, x a • (w ∘ σ.symm) a = 0 := by
    have e1 : ∀ a, x a • (w ∘ σ.symm) a = ∑ i, (T i a * x a) • v i := by
      intro a
      simp only [Function.comp_apply, T]
      rw [← hc (σ.symm a), Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_comm]
      rfl
    rw [Finset.sum_congr rfl fun a _ => e1 a, Finset.sum_comm]
    have e2 : ∀ i, ∑ a, (T i a * x a) • v i = (T *ᵥ x) i • v i := by
      intro i
      rw [← Finset.sum_smul]
      rfl
    rw [Finset.sum_congr rfl fun i _ => e2 i, hTx]
    simp
  have := (Fintype.linearIndependent_iff.1 hli) x hsum
  exact hx0 (funext this)

end OD3
