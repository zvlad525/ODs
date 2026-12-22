import Mathlib

/-!
# The determinant of a skew matrix is a square

`skew_det_sq`: over a field in which `2 ≠ 0`. `skew_det_sq_gauss`: over the ring `ℤ[i]` of the
Gaussian integers (the square root lies in the fraction field and is integral).
-/

open Matrix

namespace OD4.Eades

/-- The determinant of a skew matrix over a field with `2 ≠ 0` is a square. Induction on the size:
an entry `b ≠ 0` at the place `(i,j)` gives a `2 × 2` block with the determinant `b²`, and its Schur
complement is skew. -/
theorem skew_det_sq_aux {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (n : ℕ) :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
      ∀ B : Matrix ι ι K, Bᵀ = -B → ∃ z : K, B.det = z ^ 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ι _ _ hcard B hB
  have hentry : ∀ i j, B j i = -B i j := fun i j => congrFun (congrFun hB i) j
  have hdiag : ∀ i, B i i = 0 := fun i => by
    have h := hentry i i
    have h' : (2 : K) * B i i = 0 := by linear_combination h
    exact (mul_eq_zero.1 h').resolve_left h2
  by_cases h0 : ∀ i j, B i j = 0
  · rcases isEmpty_or_nonempty ι with he | ⟨⟨a⟩⟩
    · exact ⟨1, by rw [Matrix.det_isEmpty]; ring⟩
    · exact ⟨0, by rw [Matrix.det_eq_zero_of_row_eq_zero a (h0 a)]; ring⟩
  · push Not at h0
    obtain ⟨i, j, hij⟩ := h0
    have hne : i ≠ j := fun h => hij (by rw [h]; exact hdiag j)
    let κ : Type := {x : ι // x ≠ i ∧ x ≠ j}
    let f : Fin 2 ⊕ κ → ι := Sum.elim ![i, j] Subtype.val
    have hf : Function.Bijective f := by
      constructor
      · rintro (a | a) (b | b) h
        · fin_cases a <;> fin_cases b
          · rfl
          · exact absurd h hne
          · exact absurd h.symm hne
          · rfl
        · exfalso; fin_cases a <;> simp [f] at h
          · exact b.2.1 h.symm
          · exact b.2.2 h.symm
        · exfalso; fin_cases b <;> simp [f] at h
          · exact a.2.1 h
          · exact a.2.2 h
        · exact congrArg Sum.inr (Subtype.ext h)
      · intro x
        by_cases hi : x = i
        · exact ⟨Sum.inl 0, by simp [f, hi]⟩
        · by_cases hj : x = j
          · exact ⟨Sum.inl 1, by simp [f, hj]⟩
          · exact ⟨Sum.inr ⟨x, hi, hj⟩, rfl⟩
    let e : Fin 2 ⊕ κ ≃ ι := Equiv.ofBijective f hf
    have hcardκ : Fintype.card κ < n := by
      have := Fintype.card_congr e
      rw [Fintype.card_sum, Fintype.card_fin, hcard] at this
      omega
    set b := B i j with hb
    let A : Matrix (Fin 2) (Fin 2) K := !![0, b; -b, 0]
    let A' : Matrix (Fin 2) (Fin 2) K := !![0, -b⁻¹; b⁻¹, 0]
    let U : Matrix (Fin 2) κ K := fun p x => B (f (Sum.inl p)) x.1
    let D : Matrix κ κ K := fun x y => B x.1 y.1
    have hAA' : A * A' = 1 := by
      ext p r
      fin_cases p <;> fin_cases r <;> simp [A, A', Matrix.mul_apply, Fin.sum_univ_two, hij]
    have hA'T : A'ᵀ = -A' := by
      ext p r
      fin_cases p <;> fin_cases r <;> simp [A']
    letI : Invertible A := ⟨A', mul_eq_one_comm.1 hAA', hAA'⟩
    have hinv : ⅟A = A' := rfl
    have hblocks : B.submatrix e e = fromBlocks A U (-Uᵀ) D := by
      ext p r
      rcases p with p | p <;> rcases r with r | r
      · show B (f (Sum.inl p)) (f (Sum.inl r)) = A p r
        fin_cases p <;> fin_cases r
        · simpa [f, A] using hdiag i
        · simp [f, A, hb]
        · simpa [f, A, hb] using hentry i j
        · simpa [f, A] using hdiag j
      · rfl
      · show B p.1 (f (Sum.inl r)) = -B (f (Sum.inl r)) p.1
        exact hentry _ _
      · rfl
    have hdet : B.det = A.det * (D - (-Uᵀ) * A' * U).det := by
      rw [← Matrix.det_submatrix_equiv_self e B, hblocks, Matrix.det_fromBlocks₁₁, hinv]
    have hDT : Dᵀ = -D := by
      ext x y; exact hentry _ _
    have hS : (D - (-Uᵀ) * A' * U)ᵀ = -(D - (-Uᵀ) * A' * U) := by
      rw [transpose_sub, transpose_mul, transpose_mul, transpose_neg, transpose_transpose, hA'T,
        hDT]
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, neg_neg]
      abel
    obtain ⟨z, hz⟩ := ih (Fintype.card κ) hcardκ κ rfl _ hS
    refine ⟨b * z, ?_⟩
    rw [hdet, hz]
    have hdA : A.det = b ^ 2 := by simp [A, Matrix.det_fin_two]; ring
    rw [hdA]; ring

/-- The determinant of a skew matrix over the Gaussian integers is the square of a Gaussian
integer. -/
theorem skew_det_sq_gauss {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι GaussianInt)
    (hB : Bᵀ = -B) : ∃ z : GaussianInt, B.det = z ^ 2 := by
  let K := FractionRing GaussianInt
  let φ : GaussianInt →+* K := algebraMap GaussianInt K
  have hφ : Function.Injective φ := IsFractionRing.injective GaussianInt K
  have h2 : (2 : K) ≠ 0 := by
    have h : φ 2 ≠ φ 0 := fun h => by
      have h' := congrArg Zsqrtd.re (hφ h)
      norm_num at h'
    simp only [map_zero] at h
    exact fun h' => h (by rw [← h']; exact map_ofNat φ 2)
  have hBK : (φ.mapMatrix B)ᵀ = -φ.mapMatrix B := by
    rw [← map_neg, ← hB]; rfl
  obtain ⟨w, hw⟩ := skew_det_sq_aux h2 (Fintype.card ι) ι rfl (φ.mapMatrix B) hBK
  rw [← RingHom.map_det] at hw
  have hint : IsIntegral GaussianInt (w ^ 2) := by rw [← hw]; exact isIntegral_algebraMap
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by norm_num) hint
  refine ⟨z, hφ ?_⟩
  rw [hw, map_pow]
  exact congrArg (· ^ 2) hz.symm

end OD4.Eades
