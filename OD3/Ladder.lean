import OD3.Quat
import OD3.Family
import OD3.Lattice.Key

/-!
# The quaternion algebra lemma and the proposition on rational `m`-lists

The quaternion algebra lemma is `b_quat` in `OD3/Quat.lean`. Here: the restrictions of matrices to
the space `rng e` (`resW`), the two forms that represent only `0` (`not_sq_six`, `aniso`), and
the proposition on rational `m`-lists, parts (a), (b), (c).
-/

open Matrix

namespace OD3

/-- An `m`-list of rational matrices (an `m`-list for the type `(1_m, 2, 3)` without the
conditions on the entries and supports): skew matrices `A 1, …, A (m-1)`, `B`, `C`, any two
of which anticommute, with `A i ^ 2 = -1`, `B ^ 2 = -2`, `C ^ 2 = -3`. -/
structure RatMList {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℚ) (B C : Matrix (Fin n) (Fin n) ℚ)
    (m : ℕ) : Prop where
  fam : CliffordFamily A (m - 1)
  skewB : Bᵀ = -B
  skewC : Cᵀ = -C
  sqB : B * B = (-2 : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)
  sqC : C * C = (-3 : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)
  AB : ∀ i, 1 ≤ i → i ≤ m - 1 → A i * B = -(B * A i)
  AC : ∀ i, 1 ≤ i → i ≤ m - 1 → A i * C = -(C * A i)
  BC : B * C = -(C * B)

/-! ## Restrictions to the space `rng e` -/

section Restrict

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma mulVec_mem_rng {e X : Matrix ι ι ℚ} (h : X * e = e * X) {v : ι → ℚ} (hv : v ∈ rng e) :
    X *ᵥ v ∈ rng e := by
  obtain ⟨x, rfl⟩ := mem_rng.1 hv
  exact mem_rng.2 ⟨X *ᵥ x, by rw [mulVec_mulVec, mulVec_mulVec, h]⟩

/-- The restriction of a matrix `X` that commutes with `e` to the space `rng e`. -/
noncomputable def resW (e X : Matrix ι ι ℚ) (h : X * e = e * X) : Module.End ℚ (rng e) :=
  X.mulVecLin.restrict (fun _ hv => mulVec_mem_rng h hv)

lemma resW_apply (e X : Matrix ι ι ℚ) (h : X * e = e * X) (v : rng e) :
    ((resW e X h v : rng e) : ι → ℚ) = X *ᵥ (v : ι → ℚ) := rfl

lemma resW_ext {e : Matrix ι ι ℚ} {f g : Module.End ℚ (rng e)}
    (h : ∀ v : rng e, ((f v : rng e) : ι → ℚ) = ((g v : rng e) : ι → ℚ)) : f = g :=
  LinearMap.ext fun v => Subtype.ext (h v)

lemma resW_congr {e X Y : Matrix ι ι ℚ} (hXY : X = Y) (hX : X * e = e * X)
    (hY : Y * e = e * Y) : resW e X hX = resW e Y hY := by
  subst hXY; rfl

lemma comm_mul' {X Y e : Matrix ι ι ℚ} (hX : X * e = e * X) (hY : Y * e = e * Y) :
    X * Y * e = e * (X * Y) := by
  rw [Matrix.mul_assoc, hY, ← Matrix.mul_assoc, hX, Matrix.mul_assoc]

lemma comm_neg' {X e : Matrix ι ι ℚ} (hX : X * e = e * X) : (-X) * e = e * (-X) := by
  rw [Matrix.neg_mul, Matrix.mul_neg, hX]

lemma comm_smul_one (e : Matrix ι ι ℚ) (c : ℚ) :
    (c • (1 : Matrix ι ι ℚ)) * e = e * (c • (1 : Matrix ι ι ℚ)) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

lemma resW_mul (e X Y : Matrix ι ι ℚ) (hX : X * e = e * X) (hY : Y * e = e * Y) :
    resW e (X * Y) (comm_mul' hX hY) = resW e X hX * resW e Y hY :=
  resW_ext fun v => by
    rw [resW_apply, Module.End.mul_apply, resW_apply, resW_apply, mulVec_mulVec]

lemma resW_eq_smul_one {e X : Matrix ι ι ℚ} (hX : X * e = e * X) (c : ℚ)
    (h : X = c • (1 : Matrix ι ι ℚ)) : resW e X hX = c • (1 : Module.End ℚ (rng e)) :=
  resW_ext fun v => by
    rw [resW_apply, h, smul_mulVec, one_mulVec, LinearMap.smul_apply, Module.End.one_apply,
      Submodule.coe_smul]

lemma resW_eq_neg {e X Y : Matrix ι ι ℚ} (hX : X * e = e * X) (hY : Y * e = e * Y)
    (h : X = -Y) : resW e X hX = -resW e Y hY :=
  resW_ext fun v => by
    rw [resW_apply, h, neg_mulVec, LinearMap.neg_apply, Submodule.coe_neg, resW_apply]

lemma dot_mulVec_sym {X : Matrix ι ι ℚ} (hX : Xᵀ = X) (u w : ι → ℚ) :
    (X *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (X *ᵥ w) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hX]

lemma dot_self_nonneg (w : ι → ℚ) : 0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)

end Restrict

lemma anti_symm' {R : Type*} [Ring R] {X Y : R} (h : X * Y = -(Y * X)) : Y * X = -(X * Y) := by
  rw [h, neg_neg]

/-- From `D ∣ dim rng e` and `trace e = n / D'` we get `D' D ∣ n`. -/
lemma dvd_of_trace {n : ℕ} {e : Matrix (Fin n) (Fin n) ℚ} (he2 : e * e = e) (D k : ℕ) (hD : 0 < D)
    (htr : e.trace = (n : ℚ) / (D : ℚ)) (hk : k ∣ Module.finrank ℚ (rng e)) : D * k ∣ n := by
  have h := finrank_rng he2
  rw [htr] at h
  obtain ⟨c, hc⟩ := hk
  have h1 : ((k * c : ℕ) : ℚ) = (n : ℚ) / D := by rw [← hc]; exact h
  have hD' : (D : ℚ) ≠ 0 := by positivity
  have h2 : (n : ℚ) = ((D * k * c : ℕ) : ℚ) := by
    push_cast at h1 ⊢
    rw [eq_div_iff hD'] at h1
    linear_combination (-1 : ℚ) * h1
  exact ⟨c, by exact_mod_cast h2⟩

/-! ## Forms that represent only `0` -/

lemma not_sq_six (s t : ℚ) (h : s * s - 6 * (t * t) = 0) : s = 0 ∧ t = 0 := by
  by_cases ht : t = 0
  · subst ht
    refine ⟨?_, rfl⟩
    have : s * s = 0 := by linarith
    exact mul_self_eq_zero.1 this
  · exfalso
    have h6 : IsSquare ((6 : ℕ) : ℚ) := ⟨s / t, by
      rw [div_mul_div_comm, eq_div_iff (mul_ne_zero ht ht)]
      push_cast
      linarith⟩
    rw [Rat.isSquare_natCast_iff] at h6
    obtain ⟨r, hr⟩ := h6
    have : r ≤ 2 := by nlinarith
    interval_cases r <;> omega

lemma aniso_int : ∀ N : ℕ, ∀ x0 x1 x2 x3 : ℤ, x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 ≤ (N : ℤ) →
    x0 ^ 2 - 2 * x1 ^ 2 - 3 * x2 ^ 2 + 6 * x3 ^ 2 = 0 → x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 := by
  intro N
  induction N with
  | zero =>
    intro x0 x1 x2 x3 hN _
    have hN : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 ≤ 0 := by exact_mod_cast hN
    have h0 : x0 ^ 2 = 0 := by nlinarith [sq_nonneg x0, sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]
    have h1 : x1 ^ 2 = 0 := by nlinarith [sq_nonneg x0, sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]
    have h2 : x2 ^ 2 = 0 := by nlinarith [sq_nonneg x0, sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]
    have h3 : x3 ^ 2 = 0 := by nlinarith [sq_nonneg x0, sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]
    exact ⟨pow_eq_zero_iff (by norm_num) |>.1 h0, pow_eq_zero_iff (by norm_num) |>.1 h1,
      pow_eq_zero_iff (by norm_num) |>.1 h2, pow_eq_zero_iff (by norm_num) |>.1 h3⟩
  | succ N ih =>
    intro x0 x1 x2 x3 hN h
    have k1 : ∀ a b c d : ZMod 3, a ^ 2 - 2 * b ^ 2 - 3 * c ^ 2 + 6 * d ^ 2 = 0 →
        a = 0 ∧ b = 0 := by decide
    have h' : ((x0 : ZMod 3)) ^ 2 - 2 * (x1 : ZMod 3) ^ 2 - 3 * (x2 : ZMod 3) ^ 2 +
        6 * (x3 : ZMod 3) ^ 2 = 0 := by
      have := congrArg (fun z : ℤ => (z : ZMod 3)) h
      push_cast at this
      exact this
    obtain ⟨ha, hb⟩ := k1 _ _ _ _ h'
    obtain ⟨y0, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x0 3).1 ha
    obtain ⟨y1, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x1 3).1 hb
    have h2 : 3 * y0 ^ 2 - 6 * y1 ^ 2 - x2 ^ 2 + 2 * x3 ^ 2 = 0 := by
      have : 3 * (3 * y0 ^ 2 - 6 * y1 ^ 2 - x2 ^ 2 + 2 * x3 ^ 2) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h3 | h3
      · norm_num at h3
      · exact h3
    have k2 : ∀ a b c d : ZMod 3, 3 * a ^ 2 - 6 * b ^ 2 - c ^ 2 + 2 * d ^ 2 = 0 →
        c = 0 ∧ d = 0 := by decide
    have h2' : 3 * ((y0 : ZMod 3)) ^ 2 - 6 * (y1 : ZMod 3) ^ 2 - (x2 : ZMod 3) ^ 2 +
        2 * (x3 : ZMod 3) ^ 2 = 0 := by
      have := congrArg (fun z : ℤ => (z : ZMod 3)) h2
      push_cast at this
      exact this
    obtain ⟨hc, hd⟩ := k2 _ _ _ _ h2'
    obtain ⟨y2, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x2 3).1 hc
    obtain ⟨y3, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x3 3).1 hd
    have h4 : y0 ^ 2 - 2 * y1 ^ 2 - 3 * y2 ^ 2 + 6 * y3 ^ 2 = 0 := by
      have : 3 * (y0 ^ 2 - 2 * y1 ^ 2 - 3 * y2 ^ 2 + 6 * y3 ^ 2) = 0 := by linear_combination h2
      rcases mul_eq_zero.1 this with h3 | h3
      · norm_num at h3
      · exact h3
    by_cases hz : y0 = 0 ∧ y1 = 0 ∧ y2 = 0 ∧ y3 = 0
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hz
      simp
    · exfalso
      apply hz
      apply ih y0 y1 y2 y3 _ h4
      have hpos : 0 < y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 := by
        by_contra hle
        push Not at hle
        have e0 : y0 ^ 2 = 0 := by nlinarith [sq_nonneg y0, sq_nonneg y1, sq_nonneg y2, sq_nonneg y3]
        have e1 : y1 ^ 2 = 0 := by nlinarith [sq_nonneg y0, sq_nonneg y1, sq_nonneg y2, sq_nonneg y3]
        have e2 : y2 ^ 2 = 0 := by nlinarith [sq_nonneg y0, sq_nonneg y1, sq_nonneg y2, sq_nonneg y3]
        have e3 : y3 ^ 2 = 0 := by nlinarith [sq_nonneg y0, sq_nonneg y1, sq_nonneg y2, sq_nonneg y3]
        exact hz ⟨pow_eq_zero_iff (by norm_num) |>.1 e0, pow_eq_zero_iff (by norm_num) |>.1 e1,
          pow_eq_zero_iff (by norm_num) |>.1 e2, pow_eq_zero_iff (by norm_num) |>.1 e3⟩
      push_cast at hN ⊢
      nlinarith

/-- `x₀² - 2x₁² - 3x₂² + 6x₃²` represents `0` over the rationals only trivially. -/
lemma aniso (c0 c1 c2 c3 : ℚ) (h : c0 * c0 - 2 * (c1 * c1) - 3 * (c2 * c2) + 6 * (c3 * c3) = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  set D : ℕ := c0.den * c1.den * c2.den * c3.den with hD
  have hD0 : (D : ℚ) ≠ 0 := by positivity
  have hint : ∀ c : ℚ, c.den ∣ D → ∃ z : ℤ, c * D = z := by
    intro c hc
    obtain ⟨r, hr⟩ := hc
    refine ⟨c.num * r, ?_⟩
    rw [hr]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  obtain ⟨z0, hz0⟩ := hint c0 ⟨c1.den * c2.den * c3.den, by rw [hD]; ring⟩
  obtain ⟨z1, hz1⟩ := hint c1 ⟨c0.den * c2.den * c3.den, by rw [hD]; ring⟩
  obtain ⟨z2, hz2⟩ := hint c2 ⟨c0.den * c1.den * c3.den, by rw [hD]; ring⟩
  obtain ⟨z3, hz3⟩ := hint c3 ⟨c0.den * c1.den * c2.den, by rw [hD]; ring⟩
  have hz : z0 ^ 2 - 2 * z1 ^ 2 - 3 * z2 ^ 2 + 6 * z3 ^ 2 = 0 := by
    have : ((z0 ^ 2 - 2 * z1 ^ 2 - 3 * z2 ^ 2 + 6 * z3 ^ 2 : ℤ) : ℚ) = 0 := by
      push_cast
      rw [← hz0, ← hz1, ← hz2, ← hz3]
      linear_combination (D : ℚ) ^ 2 * h
    exact_mod_cast this
  obtain ⟨r0, r1, r2, r3⟩ := aniso_int (z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2).toNat z0 z1 z2 z3
    (by rw [Int.toNat_of_nonneg (by positivity)]) hz
  rw [r0, Int.cast_zero, mul_eq_zero] at hz0
  rw [r1, Int.cast_zero, mul_eq_zero] at hz1
  rw [r2, Int.cast_zero, mul_eq_zero] at hz2
  rw [r3, Int.cast_zero, mul_eq_zero] at hz3
  exact ⟨hz0.resolve_right hD0, hz1.resolve_right hD0, hz2.resolve_right hD0,
    hz3.resolve_right hD0⟩

lemma not_sq_six_int (x : ℤ) (h : (6 : ℤ) = x ^ 2) : False := by
  have h1 : x < 3 := by nlinarith
  have h2 : -3 < x := by nlinarith
  interval_cases x <;> omega

lemma not_sq_three_int (x : ℤ) (h : (6 : ℤ) = 2 * x ^ 2) : False := by
  have h1 : x < 2 := by nlinarith
  have h2 : -2 < x := by nlinarith
  interval_cases x <;> omega

/-! ## The proposition on rational `m`-lists -/

variable {n : ℕ}

set_option maxHeartbeats 1600000 in
/-- The proposition on rational `m`-lists, part (a). -/
theorem laddernec_a {m : ℕ} (hm2 : 2 ≤ m) (A : ℕ → Matrix (Fin n) (Fin n) ℚ)
    (B C : Matrix (Fin n) (Fin n) ℚ) (h : RatMList A B C m) (hm : m % 8 = 2) :
    2 ^ (m / 2 + 2) ∣ n := by
  obtain ⟨q, rfl⟩ : ∃ q, m = 8 * q + 2 := ⟨m / 8, by omega⟩
  have hQ : CliffordFamily A (8 * q + 1) := (show 8 * q + 2 - 1 = 8 * q + 1 by omega) ▸ h.fam
  have hAB : ∀ i, 1 ≤ i → i ≤ 8 * q + 1 → A i * B = -(B * A i) :=
    fun i h1 h2 => h.AB i h1 (by omega)
  have hAC : ∀ i, 1 ≤ i → i ≤ 8 * q + 1 → A i * C = -(C * A i) :=
    fun i h1 h2 => h.AC i h1 (by omega)
  obtain ⟨he1, he2, he3, hanti⟩ := eidem_c A (8 * q + 1) q hQ (by omega)
  generalize eQ A q = e at he1 he2 he3 hanti
  -- the list A_{8q+1}, B, C
  let N3 : ℕ → Matrix (Fin n) (Fin n) ℚ :=
    fun i => if i = 1 then A (8 * q + 1) else if i = 2 then B else C
  have hN1 : N3 1 = A (8 * q + 1) := by simp [N3]
  have hN2 : N3 2 = B := by simp [N3]
  have hN3 : N3 3 = C := by simp [N3]
  have hA1 := hQ.1 (8 * q + 1) (by omega) le_rfl
  have hanti3 : AntiOn N3 [1, 2, 3] := by
    intro i hi j hj hij
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      simp only [hN1, hN2, hN3] <;>
      first
      | exact absurd rfl hij
      | exact hAB _ (by omega) le_rfl
      | exact anti_symm' (hAB _ (by omega) le_rfl)
      | exact hAC _ (by omega) le_rfl
      | exact anti_symm' (hAC _ (by omega) le_rfl)
      | exact h.BC
      | exact anti_symm' h.BC
  obtain ⟨hzT, hz2⟩ := signs_a_list N3 (fun i => if i = 1 then 1 else if i = 2 then 2 else 3)
    [1, 2, 3] (by decide)
    (by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · rw [hN1]; exact hA1.1
      · rw [hN2]; exact h.skewB
      · rw [hN3]; exact h.skewC)
    (by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · rw [hN1, hA1.2]; simp
      · rw [hN2, h.sqB]; norm_num
      · rw [hN3, h.sqC]; norm_num)
    hanti3
  set z := lprod N3 [1, 2, 3] with hz
  norm_num at hzT hz2
  have hzcomm : ∀ i ∈ [1, 2, 3], N3 i * z = z * N3 i := by
    intro i hi
    have := lprod_self N3 [1, 2, 3] (by decide) hanti3 i hi
    rw [← hz] at this
    rw [this]; norm_num
  have hzA1 : A (8 * q + 1) * z = z * A (8 * q + 1) := by
    have := hzcomm 1 (by simp); rwa [hN1] at this
  have hzanti : ∀ i, 1 ≤ i → i ≤ 8 * q → z * A i = -(A i * z) := by
    intro i h1 h2
    have := lprod_anti N3 [1, 2, 3] (A i) (by
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · rw [hN1]; exact hQ.2 i (8 * q + 1) h1 (by omega) (by omega) le_rfl (by omega)
      · rw [hN2]; exact hAB i h1 (by omega)
      · rw [hN3]; exact hAC i h1 (by omega))
    rw [← hz] at this
    rw [this]; norm_num
  have hze : z * e = e * z := hanti z hzanti
  have hA1e : A (8 * q + 1) * e = e * A (8 * q + 1) :=
    hanti _ (fun i h1 h2 => hQ.2 (8 * q + 1) i (by omega) le_rfl h1 (by omega) (by omega))
  have hBe : B * e = e * B :=
    hanti _ (fun i h1 h2 => anti_symm' (hAB i h1 (by omega)))
  -- the space W and the maps
  set zW := resW (e) z hze with hzW
  set α := resW (e) (A (8 * q + 1)) hA1e with hα
  set β := resW (e) B hBe with hβ
  have hz2W : zW * zW = (6 : ℚ) • 1 := by
    rw [hzW, ← resW_mul]; exact resW_eq_smul_one _ 6 hz2
  have hαz : α * zW = zW * α := by
    rw [hα, hzW, ← resW_mul, ← resW_mul]; exact resW_congr hzA1 _ _
  have hαβ : α * β = -(β * α) := by
    rw [hα, hβ, ← resW_mul, ← resW_mul]; exact resW_eq_neg _ _ (hAB _ (by omega) le_rfl)
  have hα2 : α * α = (-1 : ℚ) • 1 := by
    rw [hα, ← resW_mul]; exact resW_eq_smul_one _ (-1) (by rw [hA1.2]; simp)
  have hβ2 : β * β = (-2 : ℚ) • 1 := by
    rw [hβ, ← resW_mul]; exact resW_eq_smul_one _ (-2) h.sqB
  let Z : Submodule ℚ (Module.End ℚ (rng (e))) := Submodule.span ℚ (Set.range ![1, zW])
  have memZ : ∀ x, x ∈ Z ↔ ∃ s t : ℚ, s • (1 : Module.End ℚ (rng (e))) + t • zW = x := by
    intro x
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨c 0, c 1, by simp [Fin.sum_univ_two]⟩
    · rintro ⟨s, t, rfl⟩; exact ⟨![s, t], by simp [Fin.sum_univ_two]⟩
  have pm : ∀ s t s' t' : ℚ, (s • (1 : Module.End ℚ (rng (e))) + t • zW) * (s' • 1 + t' • zW) =
      (s * s' + 6 * (t * t')) • 1 + (s * t' + t * s') • zW := by
    intro s t s' t'
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hz2W, smul_smul]
    module
  have hone : (1 : Module.End ℚ (rng (e))) ∈ Z := (memZ 1).2 ⟨1, 0, by simp⟩
  have hmul : ∀ x ∈ Z, ∀ y ∈ Z, x * y ∈ Z := by
    intro x hx y hy
    obtain ⟨s, t, rfl⟩ := (memZ x).1 hx
    obtain ⟨s', t', rfl⟩ := (memZ y).1 hy
    rw [pm]; exact (memZ _).2 ⟨_, _, rfl⟩
  have hcomm : ∀ x ∈ Z, ∀ y ∈ Z, x * y = y * x := by
    intro x hx y hy
    obtain ⟨s, t, rfl⟩ := (memZ x).1 hx
    obtain ⟨s', t', rfl⟩ := (memZ y).1 hy
    rw [pm, pm, show s * s' + 6 * (t * t') = s' * s + 6 * (t' * t) by ring,
      show s * t' + t * s' = s' * t + t' * s by ring]
  have hinv : ∀ x ∈ Z, x ≠ 0 → ∃ y ∈ Z, x * y = 1 ∧ y * x = 1 := by
    intro x hx hx0
    obtain ⟨s, t, rfl⟩ := (memZ x).1 hx
    have hD : s * s - 6 * (t * t) ≠ 0 := by
      intro hD
      obtain ⟨rfl, rfl⟩ := not_sq_six s t hD
      apply hx0; simp
    refine ⟨(s / (s * s - 6 * (t * t))) • 1 + (-t / (s * s - 6 * (t * t))) • zW,
      (memZ _).2 ⟨_, _, rfl⟩, ?_, ?_⟩
    · rw [pm]
      have c1 : s * (s / (s * s - 6 * (t * t))) + 6 * (t * (-t / (s * s - 6 * (t * t)))) = 1 := by
        rw [← div_self hD]; ring
      have c2 : s * (-t / (s * s - 6 * (t * t))) + t * (s / (s * s - 6 * (t * t))) = 0 := by ring
      rw [c1, c2, one_smul, zero_smul, add_zero]
    · rw [pm]
      have c1 : s / (s * s - 6 * (t * t)) * s + 6 * (-t / (s * s - 6 * (t * t)) * t) = 1 := by
        rw [← div_self hD]; ring
      have c2 : s / (s * s - 6 * (t * t)) * t + -t / (s * s - 6 * (t * t)) * s = 0 := by ring
      rw [c1, c2, one_smul, zero_smul, add_zero]
  have hαZ : ∀ x ∈ Z, α * x = x * α := by
    intro x hx
    obtain ⟨s, t, rfl⟩ := (memZ x).1 hx
    rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_one,
      one_mul, hαz]
  have hβz : β * zW = zW * β := by
    rw [hβ, hzW, ← resW_mul, ← resW_mul]
    exact resW_congr (by have := hzcomm 2 (by simp); rwa [hN2] at this) _ _
  have hβZ : ∀ x ∈ Z, β * x = x * β := by
    intro x hx
    obtain ⟨s, t, rfl⟩ := (memZ x).1 hx
    rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_one,
      one_mul, hβz]
  have ha : (-1 : ℚ) • (1 : Module.End ℚ (rng (e))) ∈ Z := Z.smul_mem _ hone
  have hb : (-2 : ℚ) • (1 : Module.End ℚ (rng (e))) ∈ Z := Z.smul_mem _ hone
  -- the maps of `Z` are symmetric
  have hsymZ : ∀ x ∈ Z, ∀ u w : (rng (e)), ((x u : (rng (e))) : Fin n → ℚ) ⬝ᵥ (w : Fin n → ℚ) =
      (u : Fin n → ℚ) ⬝ᵥ ((x w : (rng (e))) : Fin n → ℚ) := by
    intro x hx u w
    obtain ⟨s, t, rfl⟩ := (memZ x).1 hx
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
      Submodule.coe_add, Submodule.coe_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, hzW, resW_apply, dot_mulVec_sym hzT]
  have hnorm : ∀ x₀ ∈ Z, ∀ x₁ ∈ Z, ∀ x₂ ∈ Z, ∀ x₃ ∈ Z,
      x₀ * x₀ - (-1 : ℚ) • (1 : Module.End ℚ (rng (e))) * (x₁ * x₁) -
        (-2 : ℚ) • (1 : Module.End ℚ (rng (e))) * (x₂ * x₂) +
        (-1 : ℚ) • (1 : Module.End ℚ (rng (e))) * ((-2 : ℚ) • (1 : Module.End ℚ (rng (e)))) * (x₃ * x₃) = 0 →
        x₀ = 0 ∧ x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 := by
    intro x0 h0 x1 h1 x2 h2 x3 h3 hν
    have hν' : x0 * x0 + x1 * x1 + (2 : ℚ) • (x2 * x2) + (2 : ℚ) • (x3 * x3) = 0 := by
      rw [← hν]
      simp only [smul_mul_assoc, one_mul, smul_smul]
      module
    have key : ∀ v : (rng (e)), ((x0 v : (rng (e))) : Fin n → ℚ) ⬝ᵥ ((x0 v : (rng (e))) : Fin n → ℚ) +
        ((x1 v : (rng (e))) : Fin n → ℚ) ⬝ᵥ ((x1 v : (rng (e))) : Fin n → ℚ) +
        2 * (((x2 v : (rng (e))) : Fin n → ℚ) ⬝ᵥ ((x2 v : (rng (e))) : Fin n → ℚ)) +
        2 * (((x3 v : (rng (e))) : Fin n → ℚ) ⬝ᵥ ((x3 v : (rng (e))) : Fin n → ℚ)) = 0 := by
      intro v
      have hv := congrArg (fun f : Module.End ℚ (rng (e)) => ((f v : (rng (e))) : Fin n → ℚ) ⬝ᵥ (v : Fin n → ℚ)) hν'
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
        Submodule.coe_add, Submodule.coe_smul, add_dotProduct, smul_dotProduct, smul_eq_mul,
        LinearMap.zero_apply, ZeroMemClass.coe_zero, zero_dotProduct] at hv
      rw [hsymZ x0 h0, hsymZ x1 h1, hsymZ x2 h2, hsymZ x3 h3] at hv
      exact hv
    have zero_of : ∀ x : Module.End ℚ (rng (e)), (∀ v : (rng (e)), ((x v : (rng (e))) : Fin n → ℚ) = 0) → x = 0 :=
      fun x hx => LinearMap.ext fun v => Subtype.ext (hx v)
    refine ⟨zero_of x0 fun v => ?_, zero_of x1 fun v => ?_, zero_of x2 fun v => ?_,
      zero_of x3 fun v => ?_⟩ <;>
    · apply dotProduct_self_eq_zero.1
      have := key v
      linarith [dot_self_nonneg ((x0 v : (rng (e))) : Fin n → ℚ), dot_self_nonneg ((x1 v : (rng (e))) : Fin n → ℚ),
        dot_self_nonneg ((x2 v : (rng (e))) : Fin n → ℚ), dot_self_nonneg ((x3 v : (rng (e))) : Fin n → ℚ)]
  have hbq := b_quat Z hone hmul hcomm hinv α β _ _ ha hb hαZ hβZ hαβ hα2 hβ2 hnorm
  have h8 : 8 ∣ Module.finrank ℚ (rng (e)) := by
    rcases Nat.eq_zero_or_pos (Module.finrank ℚ (rng (e))) with h0 | hpos
    · rw [h0]; exact dvd_zero 8
    · obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
      have h1 : (1 : Module.End ℚ (rng (e))) ≠ 0 := fun h1 => hv (by
        have := congrArg (fun f : Module.End ℚ (rng (e)) => f v) h1
        simpa using this)
      have hli : LinearIndependent ℚ ![(1 : Module.End ℚ (rng (e))), zW] := by
        rw [LinearIndependent.pair_iffₛ]
        intro s0 t0 s1 t1 hst0
        have hst : (s0 - s1) • (1 : Module.End ℚ (rng e)) + (t0 - t1) • zW = 0 := by
          calc (s0 - s1) • (1 : Module.End ℚ (rng e)) + (t0 - t1) • zW
              = (s0 • 1 + t0 • zW) - (s1 • 1 + t1 • zW) := by module
            _ = 0 := by rw [hst0]; exact sub_self (s1 • (1 : Module.End ℚ (rng e)) + t1 • zW)
        suffices h' : s0 - s1 = 0 ∧ t0 - t1 = 0 from ⟨sub_eq_zero.1 h'.1, sub_eq_zero.1 h'.2⟩
        generalize s0 - s1 = s at hst ⊢
        generalize t0 - t1 = t at hst ⊢
        have h2 := congrArg (fun f => f * (s • (1 : Module.End ℚ (rng (e))) + (-t) • zW)) hst
        simp only [zero_mul] at h2
        rw [pm] at h2
        have h3 : s * s - 6 * (t * t) = 0 := by
          have h4 : (s * s + 6 * (t * -t)) • (1 : Module.End ℚ (rng (e))) = 0 := by
            rw [show s * -t + t * s = 0 by ring, zero_smul, add_zero] at h2; exact h2
          rcases smul_eq_zero.1 h4 with h5 | h5
          · linarith
          · exact absurd h5 h1
        exact not_sq_six s t h3
      have hZ2 : Module.finrank ℚ Z = 2 := by
        simpa using finrank_span_eq_card hli
      rw [hZ2] at hbq
      exact hbq
  have := dvd_of_trace he2 (16 ^ q) 8 (by positivity)
    (by rw [he3, Fintype.card_fin]; push_cast; ring) h8
  rw [show (8 * q + 2) / 2 + 2 = 4 * q + 3 by omega, pow_add, pow_mul]
  norm_num
  exact this

set_option maxHeartbeats 1600000 in
/-- The proposition on rational `m`-lists, part (b). -/
theorem laddernec_b {m : ℕ} (hm2 : 2 ≤ m) (A : ℕ → Matrix (Fin n) (Fin n) ℚ)
    (B C : Matrix (Fin n) (Fin n) ℚ) (h : RatMList A B C m) (hm : m % 8 = 7) :
    2 ^ (m / 2 + 2) ∣ n := by
  obtain ⟨q, rfl⟩ : ∃ q, m = 8 * q + 7 := ⟨m / 8, by omega⟩
  have hQ : CliffordFamily A (8 * q + 6) := (show 8 * q + 7 - 1 = 8 * q + 6 by omega) ▸ h.fam
  have hAB : ∀ i, 1 ≤ i → i ≤ 8 * q + 6 → A i * B = -(B * A i) :=
    fun i h1 h2 => h.AB i h1 (by omega)
  have hAC : ∀ i, 1 ≤ i → i ≤ 8 * q + 6 → A i * C = -(C * A i) :=
    fun i h1 h2 => h.AC i h1 (by omega)
  obtain ⟨he1, he2, he3, hanti⟩ := eidem_c A (8 * q + 6) q hQ (by omega)
  have hQ' : CliffordFamily (fun i => A (8 * q + i)) 6 := hQ.shift (8 * q) 6 (by omega)
  obtain ⟨f1, f2, -⟩ := eidem_a _ hQ'
  have heN : ∀ i, 1 ≤ i → i ≤ 6 → eQ A q * A (8 * q + i) = A (8 * q + i) * eQ A q :=
    fun i h1 h2 => eQ_commute_Q A (8 * q + 6) q hQ (8 * q + i) (by omega) (by omega)
  have hc : eQ A q * e6 (fun i => A (8 * q + i)) = e6 (fun i => A (8 * q + i)) * eQ A q :=
    (eidem_commute _ 6 _ heN).1 le_rfl
  have hsi := sym_idem_mul ⟨he1, he2⟩ ⟨f1, f2⟩ hc
  have Etr : (eQ A q * e6 (fun i => A (8 * q + i))).trace =
      (n : ℚ) / ((8 * 16 ^ q : ℕ) : ℚ) := by
    rw [eidem_a_trace _ hQ' _ heN, he3, Fintype.card_fin]
    push_cast
    rw [div_div, mul_comm ((16 : ℚ) ^ q) 8]
  -- J = A_{8q+1} ⋯ A_{8q+6}
  have hLmem : ∀ k ∈ List.range' (8 * q + 1) 6, 8 * q + 1 ≤ k ∧ k ≤ 8 * q + 6 := by
    intro k hk; rw [List.mem_range'_1] at hk; omega
  have hantiL : AntiOn A (List.range' (8 * q + 1) 6) := fun i hi j hj hij =>
    hQ.2 i j (by have := hLmem i hi; omega) (hLmem i hi).2 (by have := hLmem j hj; omega)
      (hLmem j hj).2 hij
  obtain ⟨-, hJ2⟩ := signs_a_list A (fun _ => 1) (List.range' (8 * q + 1) 6) List.nodup_range'
    (fun k hk => (hQ.1 k (by have := hLmem k hk; omega) (hLmem k hk).2).1)
    (fun k hk => by rw [(hQ.1 k (by have := hLmem k hk; omega) (hLmem k hk).2).2]; simp)
    hantiL
  set J := lprod A (List.range' (8 * q + 1) 6) with hJ
  have hJJ : J * J = (-1 : ℚ) • 1 := by
    rw [hJ2, List.length_range']
    congr 1
    norm_num [List.map_const']
  have hJB : B * J = J * B := by
    have := lprod_anti A (List.range' (8 * q + 1) 6) B
      (fun j hj => anti_symm' (hAB j (by have := hLmem j hj; omega) (hLmem j hj).2))
    rw [← hJ, List.length_range'] at this
    rw [this]; norm_num
  have hJC : C * J = J * C := by
    have := lprod_anti A (List.range' (8 * q + 1) 6) C
      (fun j hj => anti_symm' (hAC j (by have := hLmem j hj; omega) (hLmem j hj).2))
    rw [← hJ, List.length_range'] at this
    rw [this]; norm_num
  have hAJ : ∀ i, 1 ≤ i → i ≤ 6 → A (8 * q + i) * J = -(J * A (8 * q + i)) := by
    intro i h1 h2
    have := lprod_self A (List.range' (8 * q + 1) 6) List.nodup_range' hantiL (8 * q + i)
      (by rw [List.mem_range'_1]; omega)
    rw [← hJ, List.length_range'] at this
    rw [this]; norm_num
  have hAJ' : ∀ i, 1 ≤ i → i ≤ 8 * q → A i * J = J * A i := by
    intro i h1 h2
    have := lprod_anti A (List.range' (8 * q + 1) 6) (A i)
      (fun j hj => hQ.2 i j h1 (by omega) (by have := hLmem j hj; omega) (hLmem j hj).2
        (by have := hLmem j hj; omega))
    rw [← hJ, List.length_range'] at this
    rw [this]; norm_num
  have jj : ∀ P R : Matrix (Fin n) (Fin n) ℚ, P * J = J * P → (J * P) * (J * R) = (J * J) * (P * R) := by
    intro P R hP
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P J R, hP, Matrix.mul_assoc J P R,
      ← Matrix.mul_assoc J J]
  have hXX : (J * B) * (J * B) = (2 : ℚ) • 1 := by
    rw [jj B B hJB, hJJ, h.sqB, Matrix.smul_mul, Matrix.one_mul, smul_smul]; norm_num
  have hYY : (J * C) * (J * C) = (3 : ℚ) • 1 := by
    rw [jj C C hJC, hJJ, h.sqC, Matrix.smul_mul, Matrix.one_mul, smul_smul]; norm_num
  have hXY : (J * B) * (J * C) = -((J * C) * (J * B)) := by
    rw [jj B C hJB, jj C B hJC, h.BC, Matrix.mul_neg]
  -- J B and J C commute with E
  have comm6 : ∀ P : Matrix (Fin n) (Fin n) ℚ, (∀ i, 1 ≤ i → i ≤ 8 * q + 6 → A i * P = -(P * A i)) →
      (J * P) * (eQ A q * e6 (fun i => A (8 * q + i))) =
        (eQ A q * e6 (fun i => A (8 * q + i))) * (J * P) := by
    intro P hP
    have h6 : ∀ i, 1 ≤ i → i ≤ 6 → (J * P) * A (8 * q + i) = A (8 * q + i) * (J * P) := by
      intro i h1 h2
      rw [← Matrix.mul_assoc (A (8 * q + i)) J P, hAJ i h1 h2, Matrix.neg_mul,
        Matrix.mul_assoc J (A (8 * q + i)) P, hP _ (by omega) (by omega), Matrix.mul_neg, neg_neg,
        Matrix.mul_assoc]
    have h8 : ∀ i, 1 ≤ i → i ≤ 8 * q → (J * P) * A i = -(A i * (J * P)) := by
      intro i h1 h2
      rw [← Matrix.mul_assoc (A i) J P, hAJ' i h1 h2, Matrix.mul_assoc J (A i) P,
        hP i h1 (by omega), Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    have he : (J * P) * eQ A q = eQ A q * (J * P) := hanti _ h8
    have hf : (J * P) * e6 (fun i => A (8 * q + i)) = e6 (fun i => A (8 * q + i)) * (J * P) :=
      (eidem_commute _ 6 (J * P) h6).1 le_rfl
    rw [← Matrix.mul_assoc, he, Matrix.mul_assoc, hf, ← Matrix.mul_assoc]
  have XE := comm6 B hAB
  have YE := comm6 C hAC
  generalize eQ A q * e6 (fun i => A (8 * q + i)) = E at hsi Etr XE YE
  -- the maps of `rng E`
  set α := resW E (J * B) XE with hα
  set β := resW E (J * C) YE with hβ
  have hα2 : α * α = (2 : ℚ) • 1 := by rw [hα, ← resW_mul]; exact resW_eq_smul_one _ 2 hXX
  have hβ2 : β * β = (3 : ℚ) • 1 := by rw [hβ, ← resW_mul]; exact resW_eq_smul_one _ 3 hYY
  have hαβ : α * β = -(β * α) := by
    rw [hα, hβ, ← resW_mul, ← resW_mul]; exact resW_eq_neg _ _ hXY
  let Z : Submodule ℚ (Module.End ℚ (rng E)) := Submodule.span ℚ {1}
  have memZ : ∀ x, x ∈ Z ↔ ∃ c : ℚ, c • (1 : Module.End ℚ (rng E)) = x :=
    fun x => Submodule.mem_span_singleton
  have hone : (1 : Module.End ℚ (rng E)) ∈ Z := Submodule.mem_span_singleton_self 1
  have sm : ∀ c d : ℚ, (c • (1 : Module.End ℚ (rng E))) * (d • 1) = (c * d) • 1 := by
    intro c d; rw [smul_mul_smul_comm, one_mul]
  have hmul : ∀ x ∈ Z, ∀ y ∈ Z, x * y ∈ Z := by
    intro x hx y hy
    obtain ⟨c, rfl⟩ := (memZ x).1 hx
    obtain ⟨d, rfl⟩ := (memZ y).1 hy
    rw [sm]; exact Z.smul_mem _ hone
  have hcomm : ∀ x ∈ Z, ∀ y ∈ Z, x * y = y * x := by
    intro x hx y hy
    obtain ⟨c, rfl⟩ := (memZ x).1 hx
    obtain ⟨d, rfl⟩ := (memZ y).1 hy
    rw [sm, sm, mul_comm]
  have hinv : ∀ x ∈ Z, x ≠ 0 → ∃ y ∈ Z, x * y = 1 ∧ y * x = 1 := by
    intro x hx hx0
    obtain ⟨c, rfl⟩ := (memZ x).1 hx
    have hc0 : c ≠ 0 := by rintro rfl; exact hx0 (zero_smul _ _)
    refine ⟨c⁻¹ • 1, Z.smul_mem _ hone, ?_, ?_⟩
    · rw [sm, mul_inv_cancel₀ hc0, one_smul]
    · rw [sm, inv_mul_cancel₀ hc0, one_smul]
  have scal : ∀ f : Module.End ℚ (rng E), ∀ x ∈ Z, f * x = x * f := by
    intro f x hx
    obtain ⟨c, rfl⟩ := (memZ x).1 hx
    rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have ha : (2 : ℚ) • (1 : Module.End ℚ (rng E)) ∈ Z := Z.smul_mem _ hone
  have hb : (3 : ℚ) • (1 : Module.End ℚ (rng E)) ∈ Z := Z.smul_mem _ hone
  have hnorm : ∀ x₀ ∈ Z, ∀ x₁ ∈ Z, ∀ x₂ ∈ Z, ∀ x₃ ∈ Z,
      x₀ * x₀ - (2 : ℚ) • (1 : Module.End ℚ (rng E)) * (x₁ * x₁) -
        (3 : ℚ) • (1 : Module.End ℚ (rng E)) * (x₂ * x₂) +
        (2 : ℚ) • (1 : Module.End ℚ (rng E)) * ((3 : ℚ) • (1 : Module.End ℚ (rng E))) *
          (x₃ * x₃) = 0 →
        x₀ = 0 ∧ x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 := by
    intro x0 h0 x1 h1 x2 h2 x3 h3 hν
    obtain ⟨c0, rfl⟩ := (memZ x0).1 h0
    obtain ⟨c1, rfl⟩ := (memZ x1).1 h1
    obtain ⟨c2, rfl⟩ := (memZ x2).1 h2
    obtain ⟨c3, rfl⟩ := (memZ x3).1 h3
    have hν' : (c0 * c0 - 2 * (c1 * c1) - 3 * (c2 * c2) + 6 * (c3 * c3)) •
        (1 : Module.End ℚ (rng E)) = 0 := by
      rw [← hν]
      simp only [sm]
      module
    by_cases h1 : (1 : Module.End ℚ (rng E)) = 0
    · simp [h1]
    · obtain ⟨r0, r1, r2, r3⟩ := aniso c0 c1 c2 c3 ((smul_eq_zero.1 hν').resolve_right h1)
      simp [r0, r1, r2, r3]
  have hbq := b_quat Z hone hmul hcomm hinv α β _ _ ha hb (scal α) (scal β) hαβ hα2 hβ2 hnorm
  have h4 : 4 ∣ Module.finrank ℚ (rng E) := by
    rcases Nat.eq_zero_or_pos (Module.finrank ℚ (rng E)) with h0 | hpos
    · rw [h0]; exact dvd_zero 4
    · obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
      have h1 : (1 : Module.End ℚ (rng E)) ≠ 0 := fun h1 => hv (by
        have := congrArg (fun f : Module.End ℚ (rng E) => f v) h1
        simpa using this)
      have hZ1 : Module.finrank ℚ Z = 1 := by
        simpa using finrank_span_singleton (K := ℚ) (V := Module.End ℚ (rng E)) (v := 1) h1
      rw [hZ1] at hbq
      simpa using hbq
  have := dvd_of_trace hsi.2 (8 * 16 ^ q) 4 (by positivity) Etr h4
  rw [show (8 * q + 7) / 2 + 2 = 4 * q + 5 by omega]
  convert this using 1
  rw [pow_add, pow_mul]
  ring

set_option maxHeartbeats 800000 in
/-- The proposition on rational `m`-lists, part (c). -/
theorem laddernec_c {m : ℕ} (hm2 : 2 ≤ m) (A : ℕ → Matrix (Fin n) (Fin n) ℚ)
    (B C : Matrix (Fin n) (Fin n) ℚ) (h : RatMList A B C m) (hm : m % 8 = 0)
    (hZ : ∀ i, 1 ≤ i → i ≤ m - 1 → ∀ a b, A i a b ∈ Zh) :
    2 ^ (m / 2 + 2) ∣ n := by
  obtain ⟨q, rfl⟩ : ∃ q, m = 8 * q + 8 := ⟨m / 8 - 1, by omega⟩
  have hQ0 : CliffordFamily A (8 * q + 7) := (show 8 * q + 8 - 1 = 8 * q + 7 by omega) ▸ h.fam
  -- replace `A i` by `0` outside `1, …, 8q+7`
  let A' : ℕ → Matrix (Fin n) (Fin n) ℚ := fun i => if 1 ≤ i ∧ i ≤ 8 * q + 7 then A i else 0
  have hA' : ∀ i, 1 ≤ i → i ≤ 8 * q + 7 → A' i = A i := fun i h1 h2 => if_pos ⟨h1, h2⟩
  have hQ : CliffordFamily A' (8 * q + 7) :=
    ⟨fun i h1 h2 => by rw [hA' i h1 h2]; exact hQ0.1 i h1 h2,
     fun i j h1 h2 h3 h4 h5 => by rw [hA' i h1 h2, hA' j h3 h4]; exact hQ0.2 i j h1 h2 h3 h4 h5⟩
  have hZ' : ∀ i a b, A' i a b ∈ Zh := by
    intro i a b
    by_cases hi : 1 ≤ i ∧ i ≤ 8 * q + 7
    · rw [hA' i hi.1 hi.2]; exact hZ i hi.1 (by omega) a b
    · simp only [A', if_neg hi, Matrix.zero_apply]; exact Zh.zero_mem
  have hBA : ∀ i, 1 ≤ i → i ≤ 8 * q + 7 → B * A' i = -(A' i * B) := fun i h1 h2 => by
    rw [hA' i h1 h2]; exact anti_symm' (h.AB i h1 (by omega))
  have hBunit : IsUnit B := ⟨⟨B, (-(1 / 2 : ℚ)) • B,
    by rw [Matrix.mul_smul, h.sqB, smul_smul]; norm_num,
    by rw [Matrix.smul_mul, h.sqB, smul_smul]; norm_num⟩, rfl⟩
  obtain ⟨E1, E2, Etr⟩ := eidem_c_plus A' q hQ B hBunit hBA
  have EZ := (eidem_Zh A' hZ').2.2.2 q
  -- Y = B C
  let N2 : ℕ → Matrix (Fin n) (Fin n) ℚ := fun i => if i = 1 then B else C
  have hN1 : N2 1 = B := by simp [N2]
  have hN2 : N2 2 = C := by simp [N2]
  have hanti2 : AntiOn N2 [1, 2] := by
    intro i hi j hj hij
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp only [hN1, hN2] <;>
      first | exact absurd rfl hij | exact h.BC | exact anti_symm' h.BC
  obtain ⟨hYT, hY2⟩ := signs_a_list N2 (fun i => if i = 1 then 2 else 3) [1, 2] (by decide)
    (by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · rw [hN1]; exact h.skewB
      · rw [hN2]; exact h.skewC)
    (by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · rw [hN1, h.sqB]; norm_num
      · rw [hN2, h.sqC]; norm_num)
    hanti2
  set Y := lprod N2 [1, 2] with hY
  have hYT' : Yᵀ = -Y := by rw [hYT]; norm_num
  have hY2' : Y * Y = (-((6 : ℕ) : ℚ)) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    rw [hY2]; norm_num
  have hYA : ∀ i, 1 ≤ i → i ≤ 8 * q + 7 → Y * A' i = A' i * Y := by
    intro i h1 h2
    have := lprod_anti N2 [1, 2] (A' i) (by
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · rw [hN1, hA' i h1 h2]; exact h.AB i h1 (by omega)
      · rw [hN2, hA' i h1 h2]; exact h.AC i h1 (by omega))
    rw [← hY] at this
    rw [this]; norm_num
  have hYe : Y * eplus A' q = eplus A' q * Y :=
    (eidem_commute A' (8 * q + 7) Y hYA).2.2.2 q le_rfl
  obtain ⟨sb, b, j, hj⟩ := latgen_exists_basis _ E1 E2 EZ
  obtain ⟨k, hk, hodd⟩ := key_b _ E1 E2 EZ b j hj 6 (by norm_num) Y hYT' hYe hY2'
  have hkeven : Even k := by
    by_contra hk'
    obtain ⟨hev, hod⟩ := hodd (Nat.not_even_iff_odd.1 hk')
    rcases Int.even_or_odd j with hj' | hj'
    · obtain ⟨x, hx⟩ := hev hj'; exact not_sq_six_int x (by exact_mod_cast hx)
    · obtain ⟨x, hx⟩ := hod hj'; exact not_sq_three_int x (by exact_mod_cast hx)
  obtain ⟨r, hr⟩ := hkeven
  have := dvd_of_trace E2 (16 ^ (q + 1)) 4 (by positivity)
    (by rw [Etr, Fintype.card_fin]; push_cast; ring) ⟨r, by rw [hk, hr]; ring⟩
  rw [show (8 * q + 8) / 2 + 2 = 4 * q + 6 by omega]
  convert this using 1
  rw [pow_add, pow_mul]
  ring

end OD3
