import OD3.Family
import OD3.Lattice.Eidem
import OD3.Lattice.Planes
import OD3.Lattice.TwoForms
import OD4.SixOnes.Rel

/-!
# The space of dimension `2k`

`N 1, ..., N (8q+5)` are skew rational matrices of order `n = 8 * 16^q * k` with the square `-1` that anticommute pairwise, `a, b, c, d, f`
are the last five of them, and `e₀` is the matrix of the idempotent lemma for the first `8q`. The matrix
`e = e₀ (1 + a b f)/2 (1 + a b c d)/2` is a symmetric idempotent of trace `2k` (`exists_core`). The skew matrix `J = a b`, `J² = -1`, commutes
with `e`. A skew matrix `C` that anticommutes with all `N i` gives the symmetric matrix `X = b c C` that commutes with `e`,
anticommutes with `J`, and has the square `-C²` (`Ext`).

The Gram determinants of a basis of the space `e ℚ^n`, computed with different maps, give the conditions:
* `core_two_squares`: `X² = w` implies `w = x² + y²`, for `k` odd.
* `core_square`: `X² = s`, `Y² = t`, `X Y = -Y X` implies that `s t` is a square, for `k` odd.
* `core_three`: three such matrices with positive weights do not exist for `k` odd.
-/

open Matrix OD3

namespace OD4.SixOnes

variable {n : ℕ}

/-- the matrices `e`, `J` and the properties that are used -/
structure Core (k : ℕ) (e J : Matrix (Fin n) (Fin n) ℚ) : Prop where
  symm : eᵀ = e
  idem : e * e = e
  trace : e.trace = 2 * k
  skew : Jᵀ = -J
  sq : J * J = -1
  comm : J * e = e * J

/-- a symmetric matrix with the square `w` that commutes with `e` and anticommutes with `J` -/
structure Ext (e J X : Matrix (Fin n) (Fin n) ℚ) (w : ℕ) : Prop where
  symm : Xᵀ = X
  sq : X * X = (w : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)
  comm : X * e = e * X
  anti : X * J = -(J * X)

/-- From the normal form of a type with `8q+5` ones after the first one. -/
theorem exists_core (q k : ℕ) (hn : n = 8 * 16 ^ q * k) (N : ℕ → Matrix (Fin n) (Fin n) ℚ)
    (hN : CliffordFamily N (8 * q + 5)) :
    ∃ e J Y : Matrix (Fin n) (Fin n) ℚ, Core k e J ∧
      (∀ (C : Matrix (Fin n) (Fin n) ℚ) (w : ℕ), Cᵀ = -C → C * C = -(w : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) →
        (∀ i, 1 ≤ i → i ≤ 8 * q + 5 → C * N i = -(N i * C)) → Ext e J (Y * C) w) ∧
      ∀ C D : Matrix (Fin n) (Fin n) ℚ, (∀ i, 1 ≤ i → i ≤ 8 * q + 5 → C * N i = -(N i * C)) →
        (Y * C) * (Y * D) = -(C * D) := by
  have hone : ∀ i, 1 ≤ i → i ≤ 8 * q + 5 → N i * N i = -1 := fun i h1 h2 => (hN.1 i h1 h2).2
  have hsk : ∀ i, 1 ≤ i → i ≤ 8 * q + 5 → (N i)ᵀ = -N i := fun i h1 h2 => (hN.1 i h1 h2).1
  have hanti : ∀ i j, 1 ≤ i → i ≤ 8 * q + 5 → 1 ≤ j → j ≤ 8 * q + 5 → i ≠ j → N i * N j = -(N j * N i) := hN.2
  have h5 : A5 (N (8 * q + 1)) (N (8 * q + 2)) (N (8 * q + 3)) (N (8 * q + 4)) (N (8 * q + 5)) := by
    constructor
    any_goals first
      | exact hone _ (by omega) (by omega)
      | exact hanti _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨he1, he2, he3, he4⟩ := eidem_c N (8 * q + 5) q hN (by omega)
  have hNe : ∀ i, 8 * q < i → i ≤ 8 * q + 5 → N i * eQ N q = eQ N q * N i := fun i h1 h2 =>
    he4 (N i) fun l h3 h4 => hanti i l (by omega) h2 h3 (by omega) (by omega)
  have hN1 := hNe (8 * q + 1) (by omega) (by omega)
  have hN2 := hNe (8 * q + 2) (by omega) (by omega)
  have hN3 := hNe (8 * q + 3) (by omega) (by omega)
  have hN4 := hNe (8 * q + 4) (by omega) (by omega)
  have hN5 := hNe (8 * q + 5) (by omega) (by omega)
  have hs1 := hsk (8 * q + 1) (by omega) (by omega)
  have hs2 := hsk (8 * q + 2) (by omega) (by omega)
  have hs3 := hsk (8 * q + 3) (by omega) (by omega)
  have hs4 := hsk (8 * q + 4) (by omega) (by omega)
  have hs5 := hsk (8 * q + 5) (by omega) (by omega)
  have hAn : ∀ C : Matrix (Fin n) (Fin n) ℚ, (∀ i, 1 ≤ i → i ≤ 8 * q + 5 → C * N i = -(N i * C)) →
      An (N (8 * q + 1)) (N (8 * q + 2)) (N (8 * q + 3)) (N (8 * q + 4)) (N (8 * q + 5)) C ∧
        C * eQ N q = eQ N q * C := fun C hC =>
    ⟨⟨hC _ (by omega) (by omega), hC _ (by omega) (by omega), hC _ (by omega) (by omega),
      hC _ (by omega) (by omega), hC _ (by omega) (by omega)⟩, he4 C fun l h3 h4 => hC l h3 (by omega)⟩
  generalize N (8 * q + 1) = a at *
  generalize N (8 * q + 2) = b at *
  generalize N (8 * q + 3) = c at *
  generalize N (8 * q + 4) = d at *
  generalize N (8 * q + 5) = f at *
  generalize eQ N q = e0 at *
  have cm : ∀ {X Y : Matrix (Fin n) (Fin n) ℚ}, X * e0 = e0 * X → Y * e0 = e0 * Y →
      (X * Y) * e0 = e0 * (X * Y) := fun {X Y} hX hY => by
    rw [Matrix.mul_assoc, hY, ← Matrix.mul_assoc, hX, Matrix.mul_assoc]
  let w := a * b * c * d
  let P := a * b * f
  have hwt : wᵀ = w := by
    show (a * b * c * d)ᵀ = a * b * c * d
    rw [transpose_mul, transpose_mul, transpose_mul, hs1, hs2, hs3, hs4]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact h5.w_rev
  have hPt : Pᵀ = P := by
    show (a * b * f)ᵀ = a * b * f
    rw [transpose_mul, transpose_mul, hs1, hs2, hs5]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [h5.P_rev, neg_neg]
  have hwe : w * e0 = e0 * w := cm (cm (cm hN1 hN2) hN3) hN4
  have hPe : P * e0 = e0 * P := cm (cm hN1 hN2) hN5
  let Ps : List (Matrix (Fin n) (Fin n) ℚ) := [P, w]
  have mPs : ∀ {Z}, Z ∈ Ps → Z = P ∨ Z = w := fun h => by
    simpa only [Ps, List.mem_cons, List.not_mem_nil, or_false] using h
  have hhp := hp_props Ps
    (fun Z h => by rcases mPs h with rfl | rfl; exacts [hPt, hwt])
    (fun Z h => by rcases mPs h with rfl | rfl; exacts [h5.P_sq, h5.w_sq])
    (fun Z h Z' h' => by
      rcases mPs h with rfl | rfl <;> rcases mPs h' with rfl | rfl
      exacts [rfl, h5.w_P.symm, h5.w_P, rfl])
  have hc0 : e0 * hp Ps = hp Ps * e0 := hp_commute Ps e0 fun Z h => by
    rcases mPs h with rfl | rfl; exacts [hPe.symm, hwe.symm]
  obtain ⟨hesym, heidem⟩ := sym_idem_mul ⟨he1, he2⟩ hhp hc0
  have hcom : ∀ Z : Matrix (Fin n) (Fin n) ℚ, Z * e0 = e0 * Z → Z * P = P * Z → Z * w = w * Z →
      Z * (e0 * hp Ps) = (e0 * hp Ps) * Z := by
    intro Z h1 h2 h3
    have h4 : Z * hp Ps = hp Ps * Z := hp_commute Ps Z fun Z' h => by
      rcases mPs h with rfl | rfl; exacts [h2, h3]
    rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h4, Matrix.mul_assoc]
  have hbcU : IsUnit (b * c) := ⟨⟨b * c, -(b * c), by rw [Matrix.mul_neg, h5.bc_sq, neg_neg],
    by rw [Matrix.neg_mul, h5.bc_sq, neg_neg]⟩, rfl⟩
  have haU : IsUnit a := ⟨⟨a, -a, by rw [Matrix.mul_neg, h5.aa, neg_neg],
    by rw [Matrix.neg_mul, h5.aa, neg_neg]⟩, rfl⟩
  have htr : (e0 * hp Ps).trace = 2 * k := by
    have h := hp_trace e0 [(P, b * c), (w, a)]
      ⟨hbcU, h5.bc_P, cm hN2 hN3, by
        intro x hx
        rw [List.mem_singleton] at hx
        rw [hx]
        exact h5.bc_w, haU, h5.a_w, hN1, by simp, trivial⟩
    simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil] at h
    show (e0 * hp [P, w]).trace = _
    rw [h, he3, Fintype.card_fin]
    have hnQ : (n : ℚ) = 8 * 16 ^ q * k := by rw [hn]; push_cast; ring
    have h16 : (16 : ℚ) ^ q ≠ 0 := by positivity
    rw [hnQ]
    field_simp
    ring
  refine ⟨e0 * hp Ps, a * b, b * c, ⟨hesym, heidem, htr, ?_, h5.J_sq, hcom _ (cm hN1 hN2) h5.J_P h5.J_w⟩,
    fun C w' hCs hC2 hC => ?_, fun C D hC => (hAn C hC).1.X_X h5⟩
  · rw [transpose_mul, hs1, hs2, Matrix.neg_mul, Matrix.mul_neg, neg_neg, h5.ba]
  · obtain ⟨hA, hCe⟩ := hAn C hC
    refine ⟨?_, ?_, hcom _ (cm (cm hN2 hN3) hCe) (hA.X_P h5) (hA.X_w h5), hA.X_J h5⟩
    · rw [transpose_mul, transpose_mul, hs2, hs3, hCs]
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      rw [hA.X_rev h5, neg_neg]
    · rw [hA.X_X h5, hC2, neg_smul, neg_neg]

section

variable {k : ℕ} {e J X Y Z : Matrix (Fin n) (Fin n) ℚ}

lemma stab {e Z : Matrix (Fin n) (Fin n) ℚ} (h : Z * e = e * Z) : ∀ v ∈ rng e, Z *ᵥ v ∈ rng e := by
  intro v hv
  obtain ⟨x, rfl⟩ := mem_rng.1 hv
  exact mem_rng.2 ⟨Z *ᵥ x, by rw [mulVec_mulVec, mulVec_mulVec, h]⟩

/-- the Gram determinant, computed with a skew matrix with the square `-d` -/
lemma skew_planes {e T : Matrix (Fin n) (Fin n) ℚ} (hT : Tᵀ = -T) (d : ℚ) (hd : 0 < d)
    (hT2 : T * T = (-d) • (1 : Matrix (Fin n) (Fin n) ℚ)) (hc : T * e = e * T) :
    ∃ k : ℕ, Module.finrank ℚ (rng e) = 2 * k ∧
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (w : κ → Fin n → ℚ), IsBasisOf (rng e) w →
        ∃ c : ℚ, c ≠ 0 ∧ (gram w).det = d ^ k * c ^ 2 :=
  planes2_b (rng e) T d hd (stab hc)
    (fun v _ v' _ => by rw [dotProduct_mulVec, ← mulVec_transpose, hT, neg_mulVec, neg_dotProduct, neg_neg])
    (fun v _ => by rw [mulVec_mulVec, hT2, smul_mulVec, one_mulVec])

lemma Core.sq' (H : Core k e J) : J * J = (-(1 : ℚ)) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
  rw [H.sq, neg_smul, one_smul]

lemma Core.finrank (H : Core k e J) : Module.finrank ℚ (rng e) = 2 * k := by
  have h := finrank_rng H.idem
  rw [H.trace] at h
  exact_mod_cast h

theorem core_two_squares (H : Core k e J) (hk : Odd k) {w : ℕ} (hX : Ext e J X w) :
    ∃ x y : ℤ, (w : ℤ) = x ^ 2 + y ^ 2 := by
  by_cases hsq : IsSquare w
  · obtain ⟨r, hr⟩ := hsq
    exact ⟨r, 0, by rw [hr]; push_cast; ring⟩
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exact absurd (h ▸ ⟨0, rfl⟩ : IsSquare w) hsq
    · exact h
  have hdim := H.finrank
  obtain ⟨k1, hk1, hall⟩ := skew_planes H.skew 1 one_pos H.sq' H.comm
  have hns : ¬ ∃ r : ℚ, r ^ 2 = (w : ℚ) := by
    rintro ⟨r, hr⟩
    apply hsq
    rw [← Rat.isSquare_natCast_iff]
    exact ⟨r, by rw [← hr, sq]⟩
  obtain ⟨k2, v, x, y, hk2, hv, -, hdet⟩ := planes2_a (rng e) X (w : ℚ) (by exact_mod_cast hw0) hns
    (stab hX.comm) (fun v _ v' _ => by rw [dotProduct_mulVec, ← mulVec_transpose, hX.symm])
    (fun v _ => by rw [mulVec_mulVec, hX.sq, smul_mulVec, one_mulVec])
  have hkk2 : k2 = k := by omega
  subst hkk2
  obtain ⟨g, hg0, hg⟩ := hall v hv
  rw [one_pow] at hg
  refine (twoforms w hw0 hsq k2 hk 0 g hg0 x y ?_).1 Even.zero
  rw [zpow_zero, ← hg, hdet]

/-- the product of two such matrices is skew and commutes with `J` -/
lemma Ext.mul {s t : ℕ} (hX : Ext e J X s) (hY : Ext e J Y t) (hXY : X * Y = -(Y * X)) :
    (X * Y)ᵀ = -(X * Y) ∧ (X * Y) * (X * Y) = (-((s : ℚ) * t)) • (1 : Matrix (Fin n) (Fin n) ℚ) ∧
      (X * Y) * e = e * (X * Y) ∧ (X * Y) * J = J * (X * Y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [transpose_mul, hX.symm, hY.symm, hXY, neg_neg]
  · have h1 : (X * Y) * (X * Y) = -((X * X) * (Y * Y)) := by
      calc (X * Y) * (X * Y) = X * (Y * X) * Y := by simp only [Matrix.mul_assoc]
        _ = X * (-(X * Y)) * Y := by rw [hXY, neg_neg]
        _ = _ := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [h1, hX.sq, hY.sq, Matrix.smul_mul, Matrix.one_mul, smul_smul, neg_smul]
  · rw [Matrix.mul_assoc, hY.comm, ← Matrix.mul_assoc, hX.comm, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hY.anti, Matrix.mul_neg, ← Matrix.mul_assoc, hX.anti, Matrix.neg_mul, neg_neg,
      Matrix.mul_assoc]

theorem core_square (H : Core k e J) (hk : Odd k) {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (hX : Ext e J X s)
    (hY : Ext e J Y t) (hXY : X * Y = -(Y * X)) : IsSquare (s * t) := by
  obtain ⟨h1, h2, h3, -⟩ := hX.mul hY hXY
  have hst : (0 : ℚ) < (s : ℚ) * t := by
    have h1 : (0 : ℚ) < s := by exact_mod_cast hs
    have h2 : (0 : ℚ) < t := by exact_mod_cast ht
    positivity
  have hdim := H.finrank
  obtain ⟨k1, hk1, hall1⟩ := skew_planes H.skew 1 one_pos H.sq' H.comm
  obtain ⟨k2, hk2, hall2⟩ := skew_planes h1 _ hst h2 h3
  have hkk2 : k2 = k := by omega
  subst hkk2
  obtain ⟨v, hv⟩ : ∃ v : Fin (Module.finrank ℚ (rng e)) → Fin n → ℚ, IsBasisOf (rng e) v := by
    let b := Module.finBasis ℚ (rng e)
    refine ⟨fun i => (b i : Fin n → ℚ), b.linearIndependent.map' (rng e).subtype (Submodule.ker_subtype _), ?_⟩
    have h1 : Set.range (fun i => (b i : Fin n → ℚ)) = (rng e).subtype '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [h1, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  obtain ⟨g1, hg1, h4⟩ := hall1 v hv
  obtain ⟨g2, hg2, h5⟩ := hall2 v hv
  rw [h4, one_pow, one_mul] at h5
  obtain ⟨m, hm⟩ := hk
  rw [← Rat.isSquare_natCast_iff]
  refine ⟨g1 / (((s : ℚ) * t) ^ m * g2), ?_⟩
  have h6 : ((s : ℚ) * t) ^ m * g2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hst.ne') hg2
  push_cast
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero h6 h6)]
  rw [hm] at h5
  linear_combination -h5

theorem core_three (H : Core k e J) (hk : Odd k) {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hX : Ext e J X r) (hY : Ext e J Y s) (hZ : Ext e J Z t) (hXY : X * Y = -(Y * X)) (hXZ : X * Z = -(Z * X))
    (hYZ : Y * Z = -(Z * Y)) : False := by
  obtain ⟨m, hm⟩ := core_square H hk hr hs hX hY hXY
  have hm0 : (m : ℚ) ≠ 0 := by
    intro h0
    have h1 : m = 0 := by exact_mod_cast h0
    rw [h1] at hm
    have := Nat.mul_pos hr hs
    omega
  have hmQ : (r : ℚ) * s = m * m := by exact_mod_cast hm
  obtain ⟨a1, a2, a3, a4⟩ := hX.mul hY hXY
  -- the symmetric involution `S`
  let S : Matrix (Fin n) (Fin n) ℚ := (m : ℚ)⁻¹ • (J * (X * Y))
  have hSt : Sᵀ = S := by
    show ((m : ℚ)⁻¹ • (J * (X * Y)))ᵀ = (m : ℚ)⁻¹ • (J * (X * Y))
    rw [transpose_smul, transpose_mul, a1, H.skew, Matrix.neg_mul, Matrix.mul_neg, neg_neg, a4]
  have hS2 : S * S = 1 := by
    show ((m : ℚ)⁻¹ • (J * (X * Y))) * ((m : ℚ)⁻¹ • (J * (X * Y))) = 1
    have h1 : (J * (X * Y)) * (J * (X * Y)) = ((r : ℚ) * s) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
      calc (J * (X * Y)) * (J * (X * Y)) = J * ((X * Y) * J) * (X * Y) := by simp only [Matrix.mul_assoc]
        _ = (J * J) * ((X * Y) * (X * Y)) := by rw [a4]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [H.sq, a2, Matrix.neg_mul, Matrix.one_mul, neg_smul, neg_neg]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1, smul_smul, hmQ]
    rw [show (m : ℚ)⁻¹ * (m : ℚ)⁻¹ * (m * m) = 1 by field_simp, one_smul]
  have hSe : S * e = e * S := by
    show ((m : ℚ)⁻¹ • (J * (X * Y))) * e = e * ((m : ℚ)⁻¹ • (J * (X * Y)))
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, a3, ← Matrix.mul_assoc, H.comm, Matrix.mul_assoc]
  have hSJ : J * S = S * J := by
    show J * ((m : ℚ)⁻¹ • (J * (X * Y))) = ((m : ℚ)⁻¹ • (J * (X * Y))) * J
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc J (X * Y) J, a4]
  -- `Y Z` commutes with `e` and anticommutes with `S`
  obtain ⟨-, b2, b3, b4⟩ := hY.mul hZ hYZ
  have hU : IsUnit (Y * Z) := by
    have h0 : ((s : ℚ) * t) ≠ 0 := by
      have h1 : (s : ℚ) ≠ 0 := by exact_mod_cast hs.ne'
      have h2 : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
      exact mul_ne_zero h1 h2
    refine ⟨⟨Y * Z, (-((s : ℚ) * t)⁻¹) • (Y * Z), ?_, ?_⟩, rfl⟩
    · rw [Matrix.mul_smul, b2, smul_smul, neg_mul_neg, inv_mul_cancel₀ h0, one_smul]
    · rw [Matrix.smul_mul, b2, smul_smul, neg_mul_neg, inv_mul_cancel₀ h0, one_smul]
  have hZX : Z * X = -(X * Z) := by rw [hXZ, neg_neg]
  have hZY : Z * Y = -(Y * Z) := by rw [hYZ, neg_neg]
  have hYX : Y * X = -(X * Y) := by rw [hXY, neg_neg]
  have hXYa : (Y * Z) * (X * Y) = -((X * Y) * (Y * Z)) := by
    calc (Y * Z) * (X * Y) = Y * (Z * X) * Y := by simp only [Matrix.mul_assoc]
      _ = -((Y * X) * (Z * Y)) := by rw [hZX]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -((X * Y) * (Y * Z)) := by rw [hYX, hZY]; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  have hTS : (Y * Z) * S = -(S * (Y * Z)) := by
    show (Y * Z) * ((m : ℚ)⁻¹ • (J * (X * Y))) = -(((m : ℚ)⁻¹ • (J * (X * Y))) * (Y * Z))
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, ← Matrix.mul_assoc, b4, Matrix.mul_assoc J (Y * Z), hXYa,
      Matrix.mul_neg, Matrix.mul_assoc J (X * Y)]
  -- the half of the space on which `S = 1`
  have hhp := hp_props [S] (by simpa using hSt) (by simpa using hS2) (by simp)
  obtain ⟨-, c2⟩ := sym_idem_mul ⟨H.symm, H.idem⟩ hhp (hp_commute [S] e (by simpa using hSe.symm))
  have htr : (e * hp [S]).trace = k := by
    have h := hp_trace e [(S, Y * Z)] ⟨hU, hTS, b3, by simp, trivial⟩
    simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil] at h
    rw [h, H.trace]
    ring
  have hJ : J * (e * hp [S]) = (e * hp [S]) * J := by
    rw [← Matrix.mul_assoc, H.comm, Matrix.mul_assoc, hp_commute [S] J (by simpa using hSJ), Matrix.mul_assoc]
  obtain ⟨k1, hk1, -⟩ := skew_planes H.skew 1 one_pos H.sq' hJ
  have h := finrank_rng c2
  rw [htr, hk1] at h
  have h1 : 2 * k1 = k := by exact_mod_cast h
  obtain ⟨l, hl⟩ := hk
  omega

end

end OD4.SixOnes
