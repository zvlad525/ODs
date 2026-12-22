import OD4.FiveQ.Gauss

/-!
# Skew rational matrices `R` with `R² = -s`, `s ≡ 7 (mod 8)`: the order is divisible by 8

Let `R` be a skew rational matrix of order `4k` with `R² = -s I`, where `s ≡ 7 (mod 8)`. Then `k` is even
(`skew_order_even`). In the 2-adic integers `-s = r²`. The vectors `v` with 2-adic integer entries and
`R v = r v` form a lattice `L`. It is totally isotropic, and a 2-adic integer vector orthogonal to `L` lies
in `L`. So the reduction of `L` modulo 2 is a code as in `OD4/FiveQ/Gauss.lean`.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace OD4.FiveQ

/-- `-s` is a square in the 2-adic integers for `s ≡ 7 (mod 8)`. -/
lemma exists_sqrt (s : ℕ) (hs : s % 8 = 7) : ∃ r : ℤ_[2], r * r = -(s : ℤ_[2]) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, s + 1 = 8 * m := ⟨(s + 1) / 8, by omega⟩
  have h2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
    have := PadicInt.norm_p (p := 2)
    simpa using this
  let F : Polynomial ℤ_[2] := Polynomial.X ^ 2 + Polynomial.C (s : ℤ_[2])
  have e1 : Polynomial.aeval (1 : ℤ_[2]) F = 2 ^ 3 * (m : ℤ_[2]) := by
    have : ((s + 1 : ℕ) : ℤ_[2]) = ((8 * m : ℕ) : ℤ_[2]) := by rw [hm]
    push_cast at this
    simp only [F, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]
    linear_combination this
  have e2 : Polynomial.aeval (1 : ℤ_[2]) (Polynomial.derivative F) = 2 := by
    simp [F]
    norm_num
  have hn : ‖Polynomial.aeval (1 : ℤ_[2]) F‖ <
      ‖Polynomial.aeval (1 : ℤ_[2]) (Polynomial.derivative F)‖ ^ 2 := by
    rw [e1, e2, norm_mul, norm_pow, h2]
    have := PadicInt.norm_le_one (m : ℤ_[2])
    nlinarith [norm_nonneg (m : ℤ_[2])]
  obtain ⟨z, hz, -⟩ := hensels_lemma hn
  refine ⟨z, ?_⟩
  simp only [F, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply] at hz
  linear_combination hz

/-- reduction modulo 2 -/
noncomputable def red : ℤ_[2] →+* ZMod 2 := PadicInt.toZMod

lemma red_eq_zero {x : ℤ_[2]} (h : red x = 0) : ∃ y, x = 2 * y := by
  have h1 : x ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := h
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h1
  obtain ⟨y, hy⟩ := h1
  exact ⟨y, by rw [hy]; norm_num⟩

lemma red_two : red 2 = 0 := by
  have : red ((2 : ℕ) : ℤ_[2]) = ((2 : ℕ) : ZMod 2) := map_natCast red 2
  have h : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h] at this
  exact_mod_cast this

lemma red_lift (a : ZMod 2) : red ((a.val : ℕ) : ℤ_[2]) = a := by
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- The square of a 2-adic integer is `0` or `1` modulo 4. -/
lemma sq_mod4 (x : ℤ_[2]) : (2 : ℤ_[2]) ^ 2 ∣ x * x - (if red x = 0 then 0 else 1) := by
  split_ifs with h
  · obtain ⟨y, rfl⟩ := red_eq_zero h
    exact ⟨y * y, by ring⟩
  · have h1 : red (x - 1) = 0 := by
      rw [map_sub, map_one, (z2_cases (red x)).resolve_left h, sub_self]
    obtain ⟨y, hy⟩ := red_eq_zero h1
    have hx : x = 2 * y + 1 := by rw [← hy]; ring
    exact ⟨y * y + y, by rw [hx]; ring⟩

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- An isotropic vector of 2-adic integers has a number of odd entries that is divisible by 4. -/
lemma psi_red (v : κ → ℤ_[2]) (h : v ⬝ᵥ v = 0) : psi (fun j => red (v j)) = 1 := by
  have h1 : (2 : ℤ_[2]) ^ 2 ∣ ∑ j, (v j * v j - (if red (v j) = 0 then 0 else 1)) :=
    dvd_sum fun j _ => sq_mod4 (v j)
  rw [sum_sub_distrib] at h1
  have h2 : ∑ j, v j * v j = 0 := h
  have h3 : ∑ j, (if red (v j) = 0 then (0 : ℤ_[2]) else 1) =
      (((univ.filter fun j => ¬ red (v j) = 0).card : ℕ) : ℤ_[2]) := by
    rw [natCast_card_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : red (v j) = 0 <;> simp [h]
  rw [h2, h3, zero_sub, dvd_neg] at h1
  have h4 : 4 ∣ (univ.filter fun j => ¬ red (v j) = 0).card := by
    have h5 := (PadicInt.pow_p_dvd_int_iff (p := 2) 2
      (((univ.filter fun j => ¬ red (v j) = 0).card : ℕ) : ℤ)).1 (by exact_mod_cast h1)
    have h6 : ((4 : ℕ) : ℤ) ∣ (((univ.filter fun j => ¬ red (v j) = 0).card : ℕ) : ℤ) := by
      norm_num at h5 ⊢
      exact h5
    exact_mod_cast h6
  obtain ⟨m, hm⟩ := h4
  unfold psi phi
  rw [prod_ite, prod_const_one, one_mul, prod_const, hm, pow_mul, Complex.I_pow_four, one_pow]

/-- A skew rational matrix `R` of order `4k` with `R² = -s I`, `s ≡ 7 (mod 8)`, has `k` even. -/
theorem skew_order_even (R : Matrix κ κ ℚ) (hR : Rᵀ = -R) (s : ℕ) (hs : s % 8 = 7)
    (hR2 : R * R = (-(s : ℚ)) • (1 : Matrix κ κ ℚ)) {k : ℕ} (hk : Fintype.card κ = 4 * k) :
    Even k := by
  obtain ⟨r, hr⟩ := exists_sqrt s hs
  let ρ : ℚ_[2] := (r : ℚ_[2])
  have hρ : ρ * ρ = -(s : ℚ_[2]) := by
    have := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) hr
    push_cast at this
    exact this
  have hs0 : (s : ℚ_[2]) ≠ 0 := by
    have : s ≠ 0 := by omega
    exact_mod_cast this
  have hρ0 : ρ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hρ
    exact hs0 (neg_eq_zero.1 hρ.symm)
  -- the matrix over the 2-adic numbers
  let f : Matrix κ κ ℚ →+* Matrix κ κ ℚ_[2] := (algebraMap ℚ ℚ_[2]).mapMatrix
  let T : Matrix κ κ ℚ_[2] := f R
  have hTt : Tᵀ = -T := by
    have h : Tᵀ = f Rᵀ := rfl
    rw [h, hR, map_neg]
  have hT2 : T * T = (-(s : ℚ_[2])) • (1 : Matrix κ κ ℚ_[2]) := by
    have h : T * T = f (R * R) := (map_mul f R R).symm
    rw [h, hR2]
    ext i j
    simp only [f, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
    split_ifs <;> simp
  let N : Matrix κ κ ℚ_[2] := T - ρ • (1 : Matrix κ κ ℚ_[2])
  let P : Matrix κ κ ℚ_[2] := T + ρ • (1 : Matrix κ κ ℚ_[2])
  have hNP : N * P = 0 := by
    show (T - ρ • (1 : Matrix κ κ ℚ_[2])) * (T + ρ • (1 : Matrix κ κ ℚ_[2])) = 0
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hT2, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul, hρ]
    abel
  have hPt : Pᵀ = -N := by
    show (T + ρ • (1 : Matrix κ κ ℚ_[2]))ᵀ = -(T - ρ • (1 : Matrix κ κ ℚ_[2]))
    rw [transpose_add, transpose_smul, transpose_one, hTt]
    abel
  -- the lattice L is the kernel of g
  let ι' : (κ → ℤ_[2]) →ₗ[ℤ_[2]] (κ → ℚ_[2]) := (Algebra.linearMap ℤ_[2] ℚ_[2]).compLeft κ
  let g : (κ → ℤ_[2]) →ₗ[ℤ_[2]] (κ → ℚ_[2]) := (N.mulVecLin.restrictScalars ℤ_[2]) ∘ₗ ι'
  have hι : ∀ v j, ι' v j = (v j : ℚ_[2]) := fun _ _ => rfl
  have hg : ∀ v, g v = N *ᵥ ι' v := fun _ => rfl
  have hTv : ∀ v, g v = 0 → T *ᵥ ι' v = ρ • ι' v := by
    intro v hv
    rw [hg] at hv
    have : N *ᵥ ι' v = T *ᵥ ι' v - ρ • ι' v := by
      show (T - ρ • (1 : Matrix κ κ ℚ_[2])) *ᵥ ι' v = _
      rw [sub_mulVec, smul_mulVec, one_mulVec]
    rw [this] at hv
    exact sub_eq_zero.1 hv
  have hdot : ∀ v w : κ → ℤ_[2], ((v ⬝ᵥ w : ℤ_[2]) : ℚ_[2]) = ι' v ⬝ᵥ ι' w := by
    intro v w
    show algebraMap ℤ_[2] ℚ_[2] (∑ i, v i * w i) =
      ∑ i, algebraMap ℤ_[2] ℚ_[2] (v i) * algebraMap ℤ_[2] ℚ_[2] (w i)
    rw [map_sum]
    exact sum_congr rfl fun i _ => map_mul _ _ _
  -- L is totally isotropic
  have hiso : ∀ v w, g v = 0 → g w = 0 → v ⬝ᵥ w = 0 := by
    intro v w hv hw
    have h1 : (T *ᵥ ι' v) ⬝ᵥ ι' w = -(ι' v ⬝ᵥ (T *ᵥ ι' w)) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hTt, neg_mulVec, neg_dotProduct, neg_neg]
    rw [hTv v hv, hTv w hw, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h1
    have h2 : (2 * ρ) * (ι' v ⬝ᵥ ι' w) = 0 := by linear_combination h1
    have h3 := (mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero hρ0)
    rw [← hdot] at h3
    exact Subtype.ext h3
  -- a vector orthogonal to L lies in L
  have hdual : ∀ w, (∀ v, g v = 0 → w ⬝ᵥ v = 0) → g w = 0 := by
    intro w hw
    -- a multiple of the column j of P lies in L
    have hcol : ∀ j, ∑ i, (w i : ℚ_[2]) * P i j = 0 := by
      intro j
      obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
        (nonZeroDivisors ℤ_[2]) (fun i => P i j)
      choose z hz using hb
      have hz' : ∀ i, (z i : ℚ_[2]) = ((b : ℤ_[2]) : ℚ_[2]) * P i j := by
        intro i
        have := hz i
        rw [Algebra.smul_def] at this
        exact this
      have hb0 : ((b : ℤ_[2]) : ℚ_[2]) ≠ 0 := by
        have := nonZeroDivisors.ne_zero b.2
        exact fun h => this (Subtype.ext h)
      have hgz : g z = 0 := by
        rw [hg]
        funext i
        have h := congrFun (congrFun hNP i) j
        rw [mul_apply] at h
        show ∑ l, N i l * ι' z l = 0
        simp only [hι, hz']
        rw [sum_congr rfl fun l _ => show N i l * (((b : ℤ_[2]) : ℚ_[2]) * P l j) =
          ((b : ℤ_[2]) : ℚ_[2]) * (N i l * P l j) by ring, ← mul_sum, h]
        simp
      have h1 := hw z hgz
      have h2 : ((w ⬝ᵥ z : ℤ_[2]) : ℚ_[2]) = 0 := by rw [h1]; rfl
      rw [hdot] at h2
      simp only [dotProduct, hι, hz'] at h2
      rw [sum_congr rfl fun l _ => show (w l : ℚ_[2]) * (((b : ℤ_[2]) : ℚ_[2]) * P l j) =
        ((b : ℤ_[2]) : ℚ_[2]) * ((w l : ℚ_[2]) * P l j) by ring, ← mul_sum] at h2
      exact (mul_eq_zero.1 h2).resolve_left hb0
    rw [hg]
    have h3 : Pᵀ *ᵥ ι' w = 0 := by
      funext j
      show ∑ i, P i j * ι' w i = 0
      rw [← hcol j]
      exact sum_congr rfl fun i _ => mul_comm _ _
    rw [hPt, neg_mulVec] at h3
    exact neg_eq_zero.1 h3
  -- a linear projection onto L
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property g.rangeRestrict
    (LinearMap.id : LinearMap.range g →ₗ[ℤ_[2]] LinearMap.range g) g.surjective_rangeRestrict
  let π : (κ → ℤ_[2]) →ₗ[ℤ_[2]] (κ → ℤ_[2]) := LinearMap.id - σ ∘ₗ g.rangeRestrict
  have hπL : ∀ v, g (π v) = 0 := by
    intro v
    have h1 : g.rangeRestrict (σ (g.rangeRestrict v)) = g.rangeRestrict v :=
      LinearMap.congr_fun hσ (g.rangeRestrict v)
    have h2 : g (σ (g.rangeRestrict v)) = g v := congrArg Subtype.val h1
    show g (v - σ (g.rangeRestrict v)) = 0
    rw [map_sub, h2, sub_self]
  have hπid : ∀ v, g v = 0 → π v = v := by
    intro v hv
    have h1 : g.rangeRestrict v = 0 := Subtype.ext hv
    show v - σ (g.rangeRestrict v) = v
    rw [h1, map_zero, sub_zero]
  -- the code
  let red' : (κ → ℤ_[2]) →+ (κ → ZMod 2) :=
    { toFun := fun v j => red (v j)
      map_zero' := by funext j; exact map_zero red
      map_add' := fun v w => by funext j; exact map_add red _ _ }
  have hred' : ∀ v j, red' v j = red (v j) := fun _ _ => rfl
  have hreddot : ∀ v w : κ → ℤ_[2], red' v ⬝ᵥ red' w = red (v ⬝ᵥ w) := by
    intro v w
    simp only [dotProduct, hred', map_sum, map_mul]
  let C : AddSubgroup (κ → ZMod 2) := (LinearMap.ker g).toAddSubgroup.map red'
  have hC : ∀ c, c ∈ C ↔ ∃ v, g v = 0 ∧ red' v = c := by
    intro c
    show c ∈ (LinearMap.ker g).toAddSubgroup.map red' ↔ _
    rw [AddSubgroup.mem_map]
    rfl
  refine code_even C ?_ ?_ ?_ hk
  · intro c hc
    obtain ⟨v, hv, rfl⟩ := (hC c).1 hc
    exact psi_red v (hiso v v hv hv)
  · intro x hx c hc
    obtain ⟨v, hv, rfl⟩ := (hC x).1 hx
    obtain ⟨w, hw, rfl⟩ := (hC c).1 hc
    rw [hreddot, hiso v w hv hw, map_zero]
  · intro x hx
    let x' : κ → ℤ_[2] := fun j => (((x j).val : ℕ) : ℤ_[2])
    have hx' : red' x' = x := by funext j; exact red_lift (x j)
    have hy : ∀ j, ∃ y, x' ⬝ᵥ π (Pi.single j 1) = 2 * y := by
      intro j
      apply red_eq_zero
      rw [← hreddot, hx']
      exact hx _ ((hC _).2 ⟨_, hπL _, rfl⟩)
    choose y hy using hy
    have hort : ∀ v, g v = 0 → (x' - (2 : ℤ_[2]) • y) ⬝ᵥ v = 0 := by
      intro v hv
      have h1 : v = ∑ j, v j • π (Pi.single j 1) := by
        conv_lhs => rw [← hπid v hv, pi_eq_sum_univ' v]
        rw [map_sum]
        exact sum_congr rfl fun j _ => map_smul π _ _
      have h2 : x' ⬝ᵥ v = 2 * (y ⬝ᵥ v) := by
        conv_lhs => rw [h1]
        rw [dotProduct_sum]
        simp only [dotProduct_smul, hy, smul_eq_mul]
        simp only [dotProduct, mul_sum]
        exact sum_congr rfl fun j _ => by ring
      rw [sub_dotProduct, smul_dotProduct, h2, smul_eq_mul, sub_self]
    refine (hC x).2 ⟨_, hdual _ hort, ?_⟩
    funext j
    show red (x' j - 2 * y j) = x j
    rw [map_sub, map_mul, red_two, zero_mul, sub_zero]
    exact red_lift (x j)

end OD4.FiveQ
