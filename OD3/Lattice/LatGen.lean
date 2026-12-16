import OD3.Lattice.Basic

/-!
# The lattice basis lemma

`e` is a symmetric idempotent matrix with entries in `Zh`, `F = rng e = e ℚ^ι`,
`Λ = lat e = e Zh^ι`. Then `Λ` is a free `Zh`-module of rank `dim F`, every `Zh`-basis of `Λ`
is a basis of `F`, the Gram determinant of a `Zh`-basis of `Λ` is `2^j` for an integer `j`, and
the Gram determinant of every basis of `F` is `2^j` times the square of a nonzero rational.
-/

open Matrix

namespace OD3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

instance noZeroSMulDivisors_Zh : NoZeroSMulDivisors Zh (ι → ℚ) :=
  ⟨fun {r v} h => by
    have h' : (r : ℚ) • v = 0 := h
    rcases smul_eq_zero.1 h' with h1 | h1
    · left; exact Subtype.ext h1
    · right; exact h1⟩

lemma det_mem_Zh {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℚ)
    (hM : ∀ a b, M a b ∈ Zh) : M.det ∈ Zh := by
  let M' : Matrix κ κ Zh := fun a b => ⟨M a b, hM a b⟩
  have : M = M'.map Zh.subtype := by ext a b; rfl
  have h := RingHom.map_det Zh.subtype M'
  rw [RingHom.mapMatrix_apply] at h
  rw [this, ← h]
  exact (M'.det).2

lemma gram_det_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ] (v : κ → ι → ℚ) :
    0 ≤ (gram v).det := by
  let B : Matrix ι κ ℝ := Matrix.of fun i k => (v k i : ℝ)
  have hB : (gram v).map (Rat.castHom ℝ) = Bᴴ * B := by
    ext k l
    simp [gram, B, Matrix.mul_apply, dotProduct, of_apply]
  have h := (Matrix.posSemidef_conjTranspose_mul_self B).det_nonneg
  have h2 := RingHom.map_det (Rat.castHom ℝ) (gram v)
  rw [RingHom.mapMatrix_apply, hB] at h2
  rw [← h2, Rat.coe_castHom] at h
  exact_mod_cast h

lemma vec_mem_Zh_of_mem_lat {e : Matrix ι ι ℚ} (hZ : ∀ i j, e i j ∈ Zh) {v : ι → ℚ}
    (hv : v ∈ lat e) (i : ι) : v i ∈ Zh := by
  obtain ⟨x, hx, rfl⟩ := mem_lat.1 hv
  simp only [mulVec, dotProduct]
  exact Zh.sum_mem fun j _ => Zh.mul_mem (hZ i j) (hx j)

lemma idem_fix_of_mem_lat {e : Matrix ι ι ℚ} (hidem : e * e = e) {v : ι → ℚ} (hv : v ∈ lat e) :
    e *ᵥ v = v := by
  obtain ⟨x, _, rfl⟩ := mem_lat.1 hv
  rw [mulVec_mulVec, hidem]

lemma col_mem_lat (e : Matrix ι ι ℚ) (j : ι) : (fun i => e i j) ∈ lat e :=
  Submodule.subset_span ⟨j, rfl⟩

/-- A `Zh`-basis of `lat e` is linearly independent over ℚ. -/
lemma lat_basis_linIndep (e : Matrix ι ι ℚ) {κ : Type*} [Fintype κ]
    (b : Module.Basis κ Zh (lat e)) : LinearIndependent ℚ (fun i => (b i : ι → ℚ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  let D : ℕ := ∏ i, (g i).den
  have hD : (D : ℚ) ≠ 0 := by
    simp only [D, Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (g i).den_nz
  have hint : ∀ i, (D : ℚ) * g i ∈ Zh := by
    intro i
    have : (D : ℚ) * g i = (((∏ l ∈ Finset.univ.erase i, (g l).den : ℕ) : ℤ) * (g i).num : ℤ) := by
      simp only [D]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      push_cast
      rw [mul_assoc, Rat.den_mul_eq_num]
    rw [this]; exact intCast_mem_Zh _
  let a : κ → Zh := fun i => ⟨(D : ℚ) * g i, hint i⟩
  have ha : ∑ i, a i • b i = 0 := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]
    have : ∑ i, a i • (b i : ι → ℚ) = (D : ℚ) • ∑ i, g i • (b i : ι → ℚ) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]; rfl
    rw [this, hg, smul_zero]
  have := (Fintype.linearIndependent_iff.1 b.linearIndependent) a ha k
  have h2 : (D : ℚ) * g k = 0 := congrArg Subtype.val this
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd h hD
  · exact h

/-- A `Zh`-basis of `lat e` is a basis of `rng e`. -/
lemma lat_basis_isBasis (e : Matrix ι ι ℚ) {κ : Type*} [Fintype κ]
    (b : Module.Basis κ Zh (lat e)) : IsBasisOf (rng e) (fun i => (b i : ι → ℚ)) := by
  refine ⟨lat_basis_linIndep e b, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact lat_le_rng e (b i).2
  · intro v hv
    obtain ⟨x, rfl⟩ := mem_rng.1 hv
    have hcol : ∀ j, (fun i => e i j) ∈ Submodule.span ℚ (Set.range fun i => (b i : ι → ℚ)) := by
      intro j
      have h := b.sum_repr ⟨fun i => e i j, col_mem_lat e j⟩
      have h' := congrArg Subtype.val h
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
      rw [← h']
      refine Submodule.sum_mem _ fun k _ => ?_
      have : (b.repr ⟨fun i => e i j, col_mem_lat e j⟩ k) • (b k : ι → ℚ) =
          ((b.repr ⟨fun i => e i j, col_mem_lat e j⟩ k : ℚ)) • (b k : ι → ℚ) := rfl
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have : e *ᵥ x = ∑ j, x j • (fun i => e i j) := by
      ext i; simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hcol j)

/-- The Gram determinant of a `Zh`-basis of `lat e` is a power of `2`. -/
lemma lat_basis_gram (e : Matrix ι ι ℚ) (hsym : eᵀ = e) (hidem : e * e = e)
    (hZ : ∀ i j, e i j ∈ Zh) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ Zh (lat e)) :
    ∃ j : ℤ, (gram fun i => (b i : ι → ℚ)).det = (2 : ℚ) ^ j := by
  let bv : κ → ι → ℚ := fun k => (b k : ι → ℚ)
  let B : Matrix ι κ ℚ := Matrix.of fun i k => bv k i
  let C : Matrix κ ι ℚ := Matrix.of fun k j => ((b.repr ⟨fun i => e i j, col_mem_lat e j⟩ k : ℚ))
  have hA : ∀ j, ∑ k, C k j • bv k = fun i => e i j := by
    intro j
    have h := b.sum_repr ⟨fun i => e i j, col_mem_lat e j⟩
    have h' := congrArg Subtype.val h
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
    rw [← h']
    rfl
  have heBC : e = B * C := by
    ext i j
    have := congrFun (hA j) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_apply, ← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [B, C, bv, mul_comm]
  have heB : e * B = B := by
    ext i k
    have := congrFun (idem_fix_of_mem_lat hidem (b k).2) i
    simpa [Matrix.mul_apply, mulVec, dotProduct, B, bv] using this
  have hCB : C * B = 1 := by
    have hli := lat_basis_linIndep e b
    ext k k'
    -- bv k' = e bv k' = Σ_j bv k' j col_j = Σ_k (Σ_j bv k' j C k j) bv k
    have h1 : bv k' = ∑ k, (C * B) k k' • bv k := by
      have hfix : e *ᵥ bv k' = bv k' := idem_fix_of_mem_lat hidem (b k').2
      have e1 : e *ᵥ bv k' = ∑ j, bv k' j • (fun i => e i j) := by
        ext i; simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
      calc bv k' = e *ᵥ bv k' := hfix.symm
        _ = ∑ j, bv k' j • (fun i => e i j) := e1
        _ = ∑ j, bv k' j • ∑ k, C k j • bv k := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hA j]
        _ = ∑ k, (∑ j, bv k' j * C k j) • bv k := by
            simp only [Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_smul]
        _ = ∑ k, (C * B) k k' • bv k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            congr 1
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [B, mul_comm]
    have h2 : ∑ k, ((C * B) k k' - (1 : Matrix κ κ ℚ) k k') • bv k = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← h1]
      simp [one_apply]
    have := (Fintype.linearIndependent_iff.1 hli) _ h2 k
    exact sub_eq_zero.1 this
  have hgram : (gram bv) = Bᵀ * B := by
    ext k l
    simp [gram, B, Matrix.mul_apply, dotProduct]
  -- B = Cᵀ Θ, so C Cᵀ Θ = 1
  have hBCt : B = Cᵀ * (Bᵀ * B) := by
    have : e = Cᵀ * Bᵀ := by rw [← transpose_mul, ← heBC, hsym]
    rw [← Matrix.mul_assoc, ← this, heB]
  have hprod : (C * Cᵀ) * gram bv = 1 := by
    rw [hgram, Matrix.mul_assoc, ← hBCt, hCB]
  have hdet : (C * Cᵀ).det * (gram bv).det = 1 := by
    rw [← det_mul, hprod, det_one]
  have hZB : ∀ i k, B i k ∈ Zh := fun i k => vec_mem_Zh_of_mem_lat hZ (b k).2 i
  have hZC : ∀ k j, C k j ∈ Zh := fun k j => (b.repr ⟨fun i => e i j, col_mem_lat e j⟩ k).2
  have hdetG : (gram bv).det ∈ Zh := by
    apply det_mem_Zh
    intro k l
    simp only [gram, of_apply, dotProduct]
    exact Zh.sum_mem fun i _ => Zh.mul_mem (hZB i k) (hZB i l)
  have hdetC : (C * Cᵀ).det ∈ Zh := by
    apply det_mem_Zh
    intro k l
    rw [Matrix.mul_apply]
    exact Zh.sum_mem fun j _ => Zh.mul_mem (hZC k j) (hZC l j)
  have hpos : 0 < (gram bv).det := by
    rcases (gram_det_nonneg bv).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hdet; exact absurd hdet zero_ne_one
  rw [mul_comm] at hdet
  exact eq_two_zpow_of_mul_eq_one hdetG hdetC hdet hpos

/-- The lattice basis lemma. -/
theorem latgen (e : Matrix ι ι ℚ) (hsym : eᵀ = e) (hidem : e * e = e) (hZ : ∀ i j, e i j ∈ Zh) :
    Module.Free Zh (lat e) ∧ Module.Finite Zh (lat e) ∧
    Module.finrank Zh (lat e) = Module.finrank ℚ (rng e) ∧
    ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ Zh (lat e)),
      IsBasisOf (rng e) (fun i => (b i : ι → ℚ)) ∧
      ∃ j : ℤ, (gram fun i => (b i : ι → ℚ)).det = (2 : ℚ) ^ j := by
  have hfin : Module.Finite Zh (lat e) := Module.Finite.span_of_finite Zh (Set.finite_range _)
  have hfree : Module.Free Zh (lat e) := Module.free_of_finite_type_torsion_free'
  refine ⟨hfree, hfin, ?_, fun b => ⟨lat_basis_isBasis e b, lat_basis_gram e hsym hidem hZ b⟩⟩
  let b := Module.Free.chooseBasis Zh (lat e)
  have h1 := Module.finrank_eq_card_basis b
  have h2 := finrank_span_eq_card (lat_basis_linIndep e b)
  rw [(lat_basis_isBasis e b).2] at h2
  rw [h1, h2]

/-- The lattice basis lemma, last statement: the Gram determinant of every basis of `F` is `2^j`
times the square of a nonzero rational number, where `2^j` is the Gram determinant of a basis of
`Λ`. -/
theorem latgen_basis (e : Matrix ι ι ℚ) (_hsym : eᵀ = e) (_hidem : e * e = e)
    (_hZ : ∀ i j, e i j ∈ Zh) {κ : Type} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ Zh (lat e)) (j : ℤ)
    (hj : (gram fun i => (b i : ι → ℚ)).det = (2 : ℚ) ^ j)
    {κ' : Type} [Fintype κ'] [DecidableEq κ'] (w : κ' → ι → ℚ) (hw : IsBasisOf (rng e) w) :
    ∃ c : ℚ, c ≠ 0 ∧ (gram w).det = (2 : ℚ) ^ j * c ^ 2 := by
  obtain ⟨c, hc, h⟩ := gram_det_basis_change (lat_basis_isBasis e b) hw
  exact ⟨c, hc, by rw [h, hj]; ring⟩

/-- The lattice `Λ = lat e` of the lattice basis lemma has a basis (indexed by `Fin s`). -/
theorem latgen_exists_basis (e : Matrix ι ι ℚ) (hsym : eᵀ = e) (hidem : e * e = e)
    (hZ : ∀ i j, e i j ∈ Zh) :
    ∃ (s : ℕ) (b : Module.Basis (Fin s) Zh (lat e)) (j : ℤ),
      (gram fun i => (b i : ι → ℚ)).det = (2 : ℚ) ^ j := by
  have hfin : Module.Finite Zh (lat e) := Module.Finite.span_of_finite Zh (Set.finite_range _)
  have hfree : Module.Free Zh (lat e) := Module.free_of_finite_type_torsion_free'
  let b0 := Module.Free.chooseBasis Zh (lat e)
  let b := b0.reindex (Fintype.equivFin _)
  exact ⟨_, b, lat_basis_gram e hsym hidem hZ b⟩

end OD3
