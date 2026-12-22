import OD3.Lattice.Planes
import OD4.FiveQ.Frame

/-!
# An orthonormal basis of a space that is spanned by a frame

Let the space `W` be spanned by a frame, and let the Gram determinant of every basis of `W` be a square.
Then `W` has an orthonormal basis (`exists_orthonormal`): a basis taken from the frame is orthogonal, and
after scaling its norms are 1 or 2. The determinant shows that the norm 2 occurs an even number of times,
and two orthogonal vectors `v, w` of norm 2 can be replaced by `(v + w)/2` and `(v - w)/2`.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace OD4.FiveQ

open OD3

/-- `2^N` is a square of a rational number only for even `N`. -/
lemma even_of_two_pow_sq {N : ℕ} {c : ℚ} (h : (2 : ℚ) ^ N = c ^ 2) : Even N := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨i, rfl⟩ := hodd
  have h2 : IsSquare ((2 : ℕ) : ℚ) := by
    refine ⟨c / 2 ^ i, ?_⟩
    have h0 : (2 : ℚ) ^ i ≠ 0 := by positivity
    have h1 : (2 : ℚ) ^ (2 * i + 1) = 2 * (2 ^ i * 2 ^ i) := by ring
    rw [h1] at h
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero h0 h0)]
    push_cast
    linarith
  rw [Rat.isSquare_natCast_iff] at h2
  obtain ⟨r, hr⟩ := h2
  have : r < 2 := by nlinarith
  interval_cases r <;> omega

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The change of basis for the vectors of norm 2. -/
lemma pair_matrix (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    ∃ H H' : Matrix (α ⊕ (β ⊕ β)) (α ⊕ (β ⊕ β)) ℚ, H * H' = 1 ∧
      Hᵀ * (Matrix.fromBlocks 1 0 0 ((2 : ℚ) • 1)) * H = 1 := by
  let K : Matrix (β ⊕ β) (β ⊕ β) ℚ := Matrix.fromBlocks 1 1 1 (-1)
  have hKt : Kᵀ = K := by
    show (Matrix.fromBlocks 1 1 1 (-1))ᵀ = Matrix.fromBlocks 1 1 1 (-1)
    rw [fromBlocks_transpose, transpose_neg, transpose_one]
  have hK2 : K * K = (2 : ℚ) • 1 := by
    show Matrix.fromBlocks 1 1 1 (-1) * Matrix.fromBlocks 1 1 1 (-1) = _
    rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul]
    congr 1
    · rw [Matrix.one_mul, two_smul]
    · rw [Matrix.one_mul, Matrix.one_mul, add_neg_cancel, smul_zero]
    · rw [Matrix.one_mul, Matrix.mul_one, add_neg_cancel, smul_zero]
    · rw [Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, neg_neg, two_smul]
  refine ⟨Matrix.fromBlocks 1 0 0 ((1 / 2 : ℚ) • K), Matrix.fromBlocks 1 0 0 K, ?_, ?_⟩
  · rw [fromBlocks_multiply, ← fromBlocks_one]
    congr 1
    · simp
    · simp
    · simp
    · rw [Matrix.mul_zero, zero_add, Matrix.smul_mul, hK2, smul_smul]; norm_num
  · have e1 : (1 : Matrix (α ⊕ (β ⊕ β)) (α ⊕ (β ⊕ β)) ℚ) = Matrix.fromBlocks 1 0 0 1 :=
      fromBlocks_one.symm
    rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, e1]
    congr 1
    · simp
    · simp
    · simp
    · rw [transpose_smul, hKt]
      simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, transpose_zero, add_zero]
      have e2 : ((1 / 2 : ℚ) • K) * ((2 : ℚ) • (1 : Matrix (β ⊕ β) (β ⊕ β) ℚ)) = K := by
        rw [Matrix.mul_smul, Matrix.mul_one, smul_smul]; norm_num
      rw [e2, Matrix.mul_smul, hK2, smul_smul]
      norm_num

/-- A space that is spanned by a frame, and in which Gram determinants are squares, has an orthonormal
basis (the columns of `U`). -/
theorem exists_orthonormal (W : Submodule ℚ (ι → ℚ)) (S : Set (ι → ℚ)) (hS : IsFrame S)
    (hSW : Submodule.span ℚ S = W)
    (hsq : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (w : κ → ι → ℚ), IsBasisOf W w →
      ∃ c : ℚ, (gram w).det = c ^ 2) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (U : Matrix ι κ ℚ),
      Fintype.card κ = Module.finrank ℚ W ∧ Uᵀ * U = 1 ∧ (∀ z, U *ᵥ z ∈ W) ∧
      ∀ y ∈ W, ∃ z, U *ᵥ z = y := by
  classical
  -- a basis taken from the frame
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent ℚ S
  haveI : Finite b := hbli.finite
  haveI : Fintype b := Fintype.ofFinite b
  let v : b → ι → ℚ := fun x => (x : ι → ℚ)
  have hbas : IsBasisOf W v := by
    refine ⟨hbli, ?_⟩
    have : Set.range v = b := Subtype.range_coe
    rw [this, hbspan, hSW]
  have horth : ∀ x y : b, x ≠ y → v x ⬝ᵥ v y = 0 := by
    intro x y hxy
    rcases hS.orth _ (hbS x.2) _ (hbS y.2) with h | h | h
    · exact absurd (Subtype.ext h.symm) hxy
    · exfalso
      have h1 := Fintype.linearIndependent_iff.1 hbas.1 (Pi.single x 1 + Pi.single y 1) (by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single x (fun z _ hz => by rw [Pi.single_eq_of_ne hz, zero_smul])
            (fun hx => absurd (Finset.mem_univ x) hx),
          Finset.sum_eq_single y (fun z _ hz => by rw [Pi.single_eq_of_ne hz, zero_smul])
            (fun hy => absurd (Finset.mem_univ y) hy),
          Pi.single_eq_same, Pi.single_eq_same, one_smul, one_smul]
        show (x : ι → ℚ) + (y : ι → ℚ) = 0
        rw [h, add_neg_cancel]) x
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hxy, add_zero] at h1
      exact one_ne_zero h1
    · exact h
  choose a ha using fun x : b => hS.norm _ (hbS x.2)
  -- the number of the odd exponents is even
  have hgram : gram v = Matrix.diagonal fun x => (2 : ℚ) ^ a x := by
    ext x y
    show v x ⬝ᵥ v y = _
    by_cases hxy : x = y
    · subst hxy; rw [diagonal_apply_eq]; exact ha x
    · rw [diagonal_apply_ne _ hxy]; exact horth x y hxy
  obtain ⟨c, hc⟩ := hsq v hbas
  rw [hgram, det_diagonal, Finset.prod_pow_eq_pow_sum] at hc
  have heven : Even (Fintype.card {x : b // Odd (a x)}) := by
    rw [Fintype.card_subtype]
    exact (Finset.even_sum_iff_even_card_odd _).1 (even_of_two_pow_sq hc)
  obtain ⟨m, hm⟩ := heven
  -- the index type: even exponents, and two copies of `Fin m` for the odd ones
  let e2 : Fin m ⊕ Fin m ≃ {x : b // Odd (a x)} := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, hm])
  let E : {x : b // ¬Odd (a x)} ⊕ (Fin m ⊕ Fin m) ≃ b :=
    ((Equiv.refl _).sumCongr e2).trans ((Equiv.sumComm _ _).trans (Equiv.sumCompl fun x => Odd (a x)))
  have hE1 : ∀ i, E (Sum.inl i) = i.1 := fun _ => rfl
  have hE2 : ∀ i, E (Sum.inr i) = (e2 i).1 := fun _ => rfl
  let sc : b → ℚ := fun x => 1 / 2 ^ (a x / 2)
  have hsc : ∀ x, sc x ≠ 0 := fun x => by
    show 1 / (2 : ℚ) ^ (a x / 2) ≠ 0
    positivity
  have hnorm : ∀ x, sc x * sc x * 2 ^ a x = if Odd (a x) then 2 else 1 := by
    intro x
    show 1 / (2 : ℚ) ^ (a x / 2) * (1 / 2 ^ (a x / 2)) * 2 ^ a x = _
    have h0 : (2 : ℚ) ^ (a x / 2) ≠ 0 := by positivity
    split_ifs with h
    · have h1 : a x = a x / 2 + a x / 2 + 1 := by
        have := Nat.odd_iff.1 h; omega
      have h2 : (2 : ℚ) ^ a x = 2 ^ (a x / 2) * 2 ^ (a x / 2) * 2 := by
        conv_lhs => rw [h1, pow_add, pow_add, pow_one]
      rw [h2]; field_simp
    · have h1 : a x = a x / 2 + a x / 2 := by
        have := Nat.not_odd_iff.1 h; omega
      have h2 : (2 : ℚ) ^ a x = 2 ^ (a x / 2) * 2 ^ (a x / 2) := by
        conv_lhs => rw [h1, pow_add]
      rw [h2]; field_simp
  let V : Matrix ι ({x : b // ¬Odd (a x)} ⊕ (Fin m ⊕ Fin m)) ℚ :=
    Matrix.of fun j i => sc (E i) * v (E i) j
  have hVV0 : ∀ i i', (Vᵀ * V) i i' = sc (E i) * sc (E i') * (v (E i) ⬝ᵥ v (E i')) := by
    intro i i'
    rw [mul_apply]
    simp only [V, transpose_apply, of_apply, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hVVne : ∀ i i', i ≠ i' → (Vᵀ * V) i i' = 0 := by
    intro i i' h
    rw [hVV0, horth _ _ (fun h' => h (E.injective h')), mul_zero]
  have hVVeq : ∀ i, (Vᵀ * V) i i = if Odd (a (E i)) then 2 else 1 := by
    intro i
    rw [hVV0, ← hnorm (E i)]
    congr 1
    exact ha (E i)
  have hVV : Vᵀ * V = Matrix.fromBlocks 1 0 0 ((2 : ℚ) • 1) := by
    ext i i'
    by_cases h : i = i'
    · subst h
      rw [hVVeq]
      rcases i with i | i
      · rw [hE1, if_neg i.2, fromBlocks_apply₁₁, one_apply_eq]
      · rw [hE2, if_pos (e2 i).2, fromBlocks_apply₂₂, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
          mul_one]
    · rw [hVVne i i' h]
      rcases i with i | i <;> rcases i' with i' | i'
      · rw [fromBlocks_apply₁₁, one_apply_ne (fun h' => h (congrArg Sum.inl h'))]
      · rw [fromBlocks_apply₁₂]; rfl
      · rw [fromBlocks_apply₂₁]; rfl
      · rw [fromBlocks_apply₂₂, Matrix.smul_apply, one_apply_ne (fun h' => h (congrArg Sum.inr h')),
          smul_zero]
  have hvW : ∀ x, v x ∈ W := fun x => by
    rw [← hbas.2]; exact Submodule.subset_span ⟨x, rfl⟩
  have hVW : ∀ z, V *ᵥ z ∈ W := by
    intro z
    have : V *ᵥ z = ∑ i, (z i * sc (E i)) • v (E i) := by
      funext j
      rw [Finset.sum_apply]
      show ∑ i, V j i * z i = _
      refine Finset.sum_congr rfl fun i _ => ?_
      show sc (E i) * v (E i) j * z i = (z i * sc (E i)) * v (E i) j
      ring
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hvW _)
  have hWV : ∀ y ∈ W, ∃ z, V *ᵥ z = y := by
    intro y hy
    rw [← hbas.2] at hy
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hy
    refine ⟨fun i => d (E i) * (sc (E i))⁻¹, ?_⟩
    rw [← hd, ← Equiv.sum_comp E (fun x => d x • v x)]
    funext j
    rw [Finset.sum_apply]
    show ∑ i, V j i * (d (E i) * (sc (E i))⁻¹) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    show sc (E i) * v (E i) j * (d (E i) * (sc (E i))⁻¹) = d (E i) * v (E i) j
    have := hsc (E i)
    field_simp
  obtain ⟨H, H', hHH, hHD⟩ := pair_matrix {x : b // ¬Odd (a x)} (Fin m)
  refine ⟨_, inferInstance, inferInstance, V * H, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_congr E, ← hbas.2, finrank_span_eq_card hbas.1]
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hVV, ← Matrix.mul_assoc, hHD]
  · intro z
    rw [← mulVec_mulVec]; exact hVW _
  · intro y hy
    obtain ⟨z, rfl⟩ := hWV y hy
    exact ⟨H' *ᵥ z, by rw [mulVec_mulVec, Matrix.mul_assoc, hHH, Matrix.mul_one]⟩

end OD4.FiveQ
