import ODs.Six.Om

/-!
# (5,3)-families: bases of the sets `Λ_P` (the lattice basis lemma for `e I_P`)
-/

open Matrix Finset

namespace ODs
namespace Set53

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

lemma e_ind_symm {P : Finset ι} (hP : S.IsUnion P) : (S.e * ind P)ᵀ = S.e * ind P := by
  have hi : (ind P)ᵀ = ind P := by unfold ind; rw [diagonal_transpose]
  rw [transpose_mul, S.e_symm, hi, ← S.e_ind_comm hP]

lemma e_ind_dy (P : Finset ι) : ∀ j k, IsDy ((S.e * ind P) j k) := by
  have hind : DyMat (ind P) := by
    intro j k; rw [ind_apply]; split_ifs
    · exact ⟨1, 0, by norm_num⟩
    · exact isDy_zero
  exact dyMat_mul (fun j k => S.e_dy j k) hind

lemma mem_Fsp_iff {P : Finset ι} (hP : S.IsUnion P) (v : ι → ℚ) :
    v ∈ S.Fsp P ↔ (S.e * ind P) *ᵥ v = v := by
  constructor
  · intro hv
    rw [← mulVec_mulVec, ind_mulVec_of_supp hv.2, hv.1]
  · intro hv
    rw [S.Fsp_eq_range hP]
    exact ⟨v, by rw [Matrix.toLin'_apply, hv]⟩

/-- the lattice basis lemma for `e I_P` -/
theorem lat_basis {P : Finset ι} (hP : S.IsUnion P) :
    ∃ (d : ℕ) (b : Fin d → ι → ℚ), S.IsDBasis P b ∧ ∃ j : ℤ, (gram b).det = 2 ^ j := by
  obtain ⟨d, b, hb, hli, hspan, j, hj⟩ :=
    Lat.latgen (S.e * ind P) (S.e_ind_symm hP) (S.e_ind_idem hP) (S.e_ind_dy P)
  refine ⟨d, b, ⟨fun i => ⟨(S.mem_Fsp_iff hP _).mpr (hb i).1, (hb i).2⟩, hli,
    fun v hv => hspan v ((S.mem_Fsp_iff hP v).mp hv.1) hv.2⟩, j, hj⟩

/-- a rational vector is a rational multiple of a vector with integer entries -/
lemma exists_int_mul (v : ι → ℚ) : ∃ D : ℕ, 0 < D ∧ ∀ j, IsDy ((D : ℚ) * v j) := by
  refine ⟨∏ j, (v j).den, Finset.prod_pos (fun j _ => (v j).pos), fun j => ?_⟩
  have hdvd : (v j).den ∣ ∏ j, (v j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨c * (v j).num, 0, ?_⟩
  rw [hc]
  push_cast
  rw [pow_zero, div_one, mul_comm ((v j).den : ℚ) c, mul_assoc, ← Rat.mul_den_eq_num]
  ring

/-- a basis of `Λ_P` is a basis of `F_P` -/
theorem dbasis_qbasis {P : Finset ι} {d : ℕ} {b : Fin d → ι → ℚ} (hb : S.IsDBasis P b) :
    IsQBasis (S.Fsp P) b := by
  refine ⟨hb.2.1, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (hb.1 i).1
  · intro v hv
    obtain ⟨D, hD, hDv⟩ := exists_int_mul v
    have hmem : (D : ℚ) • v ∈ S.Lam P :=
      ⟨Submodule.smul_mem _ _ hv, fun j => by rw [Pi.smul_apply, smul_eq_mul]; exact hDv j⟩
    obtain ⟨c, -, hc⟩ := hb.2.2 _ hmem
    have hv' : v = ∑ i, ((D : ℚ)⁻¹ * c i) • b i := by
      have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
      have : v = (D : ℚ)⁻¹ • ((D : ℚ) • v) := by rw [smul_smul, inv_mul_cancel₀ hD', one_smul]
      rw [this, hc, Finset.smul_sum]
      simp only [smul_smul]
    rw [hv']
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

/-- the number of vectors of a basis is the dimension -/
theorem qbasis_card {V : Submodule ℚ (ι → ℚ)} {d : ℕ} {b : Fin d → ι → ℚ} (hb : IsQBasis V b) :
    d = Module.finrank ℚ V := by
  rw [← hb.2, finrank_span_eq_card hb.1, Fintype.card_fin]

lemma finrank_blk {t : ι} {m : ℕ} (h : (S.blk t).card = 8 * m) :
    Module.finrank ℚ (S.Fsp (S.blk t)) = m := by
  have := S.finrank_Fsp (S.isUnion_blk t)
  rw [h] at this
  push_cast at this
  exact_mod_cast (by linarith : (Module.finrank ℚ (S.Fsp (S.blk t)) : ℚ) = m)

end

end Set53
end ODs
