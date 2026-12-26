import Mathlib

/-!
# A basis matrix of a lattice in `ℚ ^ n`

`exists_basis_matrix`: a finitely generated `ℤ`-submodule `Λ` of `ℚ ^ n` that contains `d e_i` for all `i` (`d ≠ 0`) is the
set of all `B z`, `z` an integer vector, for a rational matrix `B` with nonzero determinant.
-/

open Matrix Module

namespace OD4.TwoQ

/-- the integer vector `z` as a rational vector -/
def cst {n : ℕ} (z : Fin n → ℤ) : Fin n → ℚ := fun i => (z i : ℚ)

theorem exists_basis_matrix {n : ℕ} (Λ : Submodule ℤ (Fin n → ℚ)) (hfg : Λ.FG) (d : ℚ) (hd : d ≠ 0)
    (hsub : ∀ i : Fin n, d • (Pi.single i 1 : Fin n → ℚ) ∈ Λ) :
    ∃ B : Matrix (Fin n) (Fin n) ℚ, IsUnit B.det ∧ ∀ x, x ∈ Λ ↔ ∃ z : Fin n → ℤ, B *ᵥ cst z = x := by
  haveI : Module.Finite ℤ Λ := Module.Finite.iff_fg.2 hfg
  haveI : Module.Free ℤ Λ := Module.free_of_finite_type_torsion_free'
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Module.Free.ChooseBasisIndex ℤ Λ) ℤ Λ, b = Module.Free.chooseBasis ℤ Λ :=
    ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Module.Free.ChooseBasisIndex ℤ Λ → (Fin n → ℚ), v = fun j => ((b j : Λ) : Fin n → ℚ) :=
    ⟨_, rfl⟩
  have hvΛ : ∀ j, v j ∈ Λ := fun j => by rw [hv]; exact (b j).2
  have hli : LinearIndependent ℤ v := by
    rw [hv]
    exact b.linearIndependent.map' Λ.subtype (Submodule.ker_subtype Λ)
  have hliQ : LinearIndependent ℚ v := LinearIndependent.localization ℚ (nonZeroDivisors ℤ) hli
  -- every element of `Λ` is an integer combination
  have repr : ∀ x ∈ Λ, ∃ c : Module.Free.ChooseBasisIndex ℤ Λ → ℤ, ∑ j, (c j : ℚ) • v j = x := by
    intro x hx
    refine ⟨fun j => b.repr ⟨x, hx⟩ j, ?_⟩
    have h := congrArg (fun y : Λ => (y : Fin n → ℚ)) (b.sum_repr ⟨x, hx⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    simp only [hv]
    rw [Int.cast_smul_eq_zsmul]
  have hspan : Submodule.span ℚ (Set.range v) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℚ (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨c, hc⟩ := repr _ (hsub i)
    have e : (Pi.basisFun ℚ (Fin n)) i = d⁻¹ • ∑ j, (c j : ℚ) • v j := by
      rw [hc, smul_smul, inv_mul_cancel₀ hd, one_smul, Pi.basisFun_apply]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ) = n := by
    have h1 := hliQ.fintype_card_le_finrank
    have h2 := finrank_le_of_span_eq_top hspan
    rw [Module.finrank_fin_fun] at h1 h2
    omega
  obtain ⟨e⟩ : Nonempty (Module.Free.ChooseBasisIndex ℤ Λ ≃ Fin n) := ⟨Fintype.equivFinOfCardEq hcard⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin n) (Fin n) ℚ, B = Matrix.of fun r c => v (e.symm c) r := ⟨_, rfl⟩
  have mulB : ∀ w : Fin n → ℚ, B *ᵥ w = ∑ j, w (e j) • v j := by
    intro w
    rw [← Equiv.sum_comp e.symm]
    funext r
    simp only [hB, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Equiv.apply_symm_apply]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  refine ⟨B, ?_, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · have hcol : LinearIndependent ℚ B.col := by
      have h := hliQ.comp e.symm e.symm.injective
      rw [hB]
      exact h
    exact (Matrix.isUnit_iff_isUnit_det B).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hcol)
  · obtain ⟨c, hc⟩ := repr x hx
    refine ⟨fun i => c (e.symm i), ?_⟩
    rw [mulB, ← hc]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cst, Equiv.symm_apply_apply]
  · rintro ⟨z, rfl⟩
    rw [mulB]
    refine Submodule.sum_mem _ fun j _ => ?_
    have h : cst z (e j) • v j = (z (e j)) • v j := by
      simp only [cst]
      rw [Int.cast_smul_eq_zsmul]
    rw [h]
    exact Submodule.smul_mem _ _ (hvΛ j)

end OD4.TwoQ
