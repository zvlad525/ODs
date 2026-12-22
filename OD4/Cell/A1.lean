import OD3.Quat

/-!
# Lemma A, first tools: dimensions of subspaces that maps respect

All spaces are subspaces `U` of one finite dimensional rational space `V`, and the maps are
endomorphisms of `V`. `Stab U X` says that `X` maps `U` into itself, `fixS U P` is the space of the
vectors `v` of `U` with `P v = v`.

* `half`: if `P ^ 2 = 1` and some map that is injective on `U` anticommutes with `P`, then
  `dim U = 2 dim (fixS U P)`.
* `even_finrank`: if `J ^ 2 = -1` on `U`, then `dim U` is even.
* `four_dvd_finrank`: the case of a quaternion division algebra over the rational numbers.
-/

open Module

namespace OD4.Cell

section Half

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- the map `X` maps the subspace `U` into itself -/
def Stab (U : Submodule ℚ V) (X : Module.End ℚ V) : Prop := ∀ v ∈ U, X v ∈ U

lemma Stab.mul {U : Submodule ℚ V} {X Y : Module.End ℚ V} (hX : Stab U X) (hY : Stab U Y) :
    Stab U (X * Y) := fun v hv => hX _ (hY v hv)

lemma Stab.neg {U : Submodule ℚ V} {X : Module.End ℚ V} (hX : Stab U X) : Stab U (-X) :=
  fun v hv => by rw [LinearMap.neg_apply]; exact U.neg_mem (hX v hv)

lemma Stab.add {U : Submodule ℚ V} {X Y : Module.End ℚ V} (hX : Stab U X) (hY : Stab U Y) :
    Stab U (X + Y) :=
  fun v hv => by rw [LinearMap.add_apply]; exact U.add_mem (hX v hv) (hY v hv)

lemma Stab.top (X : Module.End ℚ V) : Stab ⊤ X := fun _ _ => Submodule.mem_top

lemma Stab.inf {U U' : Submodule ℚ V} {X : Module.End ℚ V} (h : Stab U X) (h' : Stab U' X) :
    Stab (U ⊓ U') X := fun v hv => ⟨h v hv.1, h' v hv.2⟩

/-- the vectors of `U` that `P` fixes -/
def fixS (U : Submodule ℚ V) (P : Module.End ℚ V) : Submodule ℚ V := U ⊓ LinearMap.ker (P - 1)

lemma mem_fixS {U : Submodule ℚ V} {P : Module.End ℚ V} {v : V} :
    v ∈ fixS U P ↔ v ∈ U ∧ P v = v := by
  simp only [fixS, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
    sub_eq_zero]

lemma fixS_le (U : Submodule ℚ V) (P : Module.End ℚ V) : fixS U P ≤ U := fun _ hv => (mem_fixS.1 hv).1

lemma apply_comm {X P : Module.End ℚ V} (h : X * P = P * X) (v : V) : X (P v) = P (X v) :=
  LinearMap.congr_fun h v

lemma apply_anti {X P : Module.End ℚ V} (h : X * P = -(P * X)) (v : V) : X (P v) = -P (X v) :=
  LinearMap.congr_fun h v

lemma Stab.fix {U : Submodule ℚ V} {X P : Module.End ℚ V} (hX : Stab U X) (h : X * P = P * X) :
    Stab (fixS U P) X := by
  intro v hv
  rw [mem_fixS] at hv ⊢
  exact ⟨hX v hv.1, by rw [← apply_comm h, hv.2]⟩

/-- a map that anticommutes with `P` exchanges the two eigenspaces -/
lemma fixS_anti {U U' : Submodule ℚ V} {X P : Module.End ℚ V} (hX : ∀ v ∈ U, X v ∈ U')
    (h : X * P = -(P * X)) : ∀ v ∈ fixS U P, X v ∈ fixS U' (-P) := by
  intro v hv
  rw [mem_fixS] at hv ⊢
  exact ⟨hX v hv.1, by rw [LinearMap.neg_apply, ← apply_anti h, hv.2]⟩

variable [FiniteDimensional ℚ V]

lemma finrank_le_of_injOn {U U' : Submodule ℚ V} {X : Module.End ℚ V} (hX : ∀ v ∈ U, X v ∈ U')
    (hinj : ∀ v ∈ U, X v = 0 → v = 0) : finrank ℚ U ≤ finrank ℚ U' := by
  apply LinearMap.finrank_le_finrank_of_injective (f := LinearMap.restrict X hX)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h1 : X (v : V) = 0 := by
    have := congrArg Subtype.val hv
    simpa using this
  exact Subtype.ext (hinj v v.2 h1)

/-- The two eigenspaces of `P` have the same dimension. -/
theorem half {U : Submodule ℚ V} {P Y : Module.End ℚ V} (hP : Stab U P) (hY : Stab U Y)
    (hPP : P * P = 1) (hYP : Y * P = -(P * Y)) (hinj : ∀ v ∈ U, Y v = 0 → v = 0) :
    finrank ℚ U = 2 * finrank ℚ (fixS U P) := by
  have hPPv : ∀ v, P (P v) = v := fun v => LinearMap.congr_fun hPP v
  have h1 : finrank ℚ (fixS U P) ≤ finrank ℚ (fixS U (-P)) :=
    finrank_le_of_injOn (fixS_anti hY hYP) fun v hv => hinj v (fixS_le _ _ hv)
  have h2 : finrank ℚ (fixS U (-P)) ≤ finrank ℚ (fixS U P) := by
    have hYP' : Y * (-P) = -((-P) * Y) := by rw [mul_neg, hYP, neg_mul]
    have h := finrank_le_of_injOn (fixS_anti hY hYP') fun v hv => hinj v (fixS_le _ _ hv)
    rwa [neg_neg] at h
  have hsup : fixS U P ⊔ fixS U (-P) = U := by
    apply le_antisymm (sup_le (fixS_le _ _) (fixS_le _ _))
    intro v hv
    have hv2 : v = (1 / 2 : ℚ) • (v + P v) + (1 / 2 : ℚ) • (v - P v) := by module
    rw [hv2]
    apply Submodule.add_mem_sup
    · rw [mem_fixS]
      refine ⟨U.smul_mem _ (U.add_mem hv (hP v hv)), ?_⟩
      rw [map_smul, map_add, hPPv, add_comm]
    · rw [mem_fixS]
      refine ⟨U.smul_mem _ (U.sub_mem hv (hP v hv)), ?_⟩
      rw [LinearMap.neg_apply, map_smul, map_sub, hPPv]
      module
  have hinf : fixS U P ⊓ fixS U (-P) = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hv1, hv2⟩
    have e1 := (mem_fixS.1 hv1).2
    have e2 := (mem_fixS.1 hv2).2
    rw [LinearMap.neg_apply, e1] at e2
    rw [Submodule.mem_bot]
    have h3 : (2 : ℚ) • v = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← e2]
      exact neg_add_cancel v
    exact (smul_eq_zero.1 h3).resolve_left (by norm_num)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (fixS U P) (fixS U (-P))
  rw [hsup, hinf, finrank_bot] at h
  omega

omit [FiniteDimensional ℚ V] in
lemma restrict_mul_eq {U : Submodule ℚ V} {X Y : Module.End ℚ V} (hX : Stab U X) (hY : Stab U Y)
    (v : U) : (((X.restrict hX) * (Y.restrict hY)) v : V) = X (Y v) := rfl

/-- A space on which a map has the square `-1` has an even dimension. -/
theorem even_finrank {U : Submodule ℚ V} {J : Module.End ℚ V} (hJ : Stab U J)
    (hJJ : ∀ v ∈ U, J (J v) = -v) : 2 ∣ finrank ℚ U := by
  have h : (J.restrict hJ) * (J.restrict hJ) = (-1 : ℚ) • (1 : Module.End ℚ U) := by
    ext v
    rw [restrict_mul_eq, hJJ v v.2]
    simp
  have hd := congrArg LinearMap.det h
  rw [map_mul, LinearMap.det_smul, map_one, mul_one] at hd
  by_contra hodd
  have ho : Odd (finrank ℚ U) := by
    rw [← Nat.not_even_iff_odd]
    exact fun he => hodd he.two_dvd
  rw [ho.neg_one_pow] at hd
  have := mul_self_nonneg (LinearMap.det (J.restrict hJ))
  rw [hd] at this
  norm_num at this

/-- Two anticommuting maps `α, β` with rational squares `a, b` such that the form
`x0² - a x1² - b x2² + a b x3²` represents `0` only trivially: the dimension is divisible by 4. -/
theorem four_dvd_finrank {U : Submodule ℚ V} {α β : Module.End ℚ V} (hα : Stab U α)
    (hβ : Stab U β) (a b : ℚ) (hαα : ∀ v ∈ U, α (α v) = a • v) (hββ : ∀ v ∈ U, β (β v) = b • v)
    (hαβ : ∀ v ∈ U, α (β v) = -β (α v))
    (hn : ∀ x0 x1 x2 x3 : ℚ, x0 * x0 - a * (x1 * x1) - b * (x2 * x2) + a * b * (x3 * x3) = 0 →
      x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0) :
    4 ∣ finrank ℚ U := by
  by_cases hU : U = ⊥
  · rw [hU, finrank_bot]; exact dvd_zero _
  haveI : Nontrivial U := (Submodule.nontrivial_iff_ne_bot).2 hU
  have h1 : (1 : Module.End ℚ U) ≠ 0 := one_ne_zero
  have mem : ∀ x : Module.End ℚ U, x ∈ (ℚ ∙ (1 : Module.End ℚ U)) ↔
      ∃ c : ℚ, c • (1 : Module.End ℚ U) = x := fun x => Submodule.mem_span_singleton
  have key := OD3.b_quat (V := U) (ℚ ∙ (1 : Module.End ℚ U)) ((mem _).2 ⟨1, one_smul _ _⟩)
    (by
      intro x hx y hy
      obtain ⟨c, rfl⟩ := (mem x).1 hx
      obtain ⟨c', rfl⟩ := (mem y).1 hy
      exact (mem _).2 ⟨c * c', by rw [smul_mul_smul_comm, one_mul]⟩)
    (by
      intro x hx y hy
      obtain ⟨c, rfl⟩ := (mem x).1 hx
      obtain ⟨c', rfl⟩ := (mem y).1 hy
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm])
    (by
      intro x hx hx0
      obtain ⟨c, rfl⟩ := (mem x).1 hx
      have hc : c ≠ 0 := by rintro rfl; exact hx0 (zero_smul _ _)
      refine ⟨c⁻¹ • 1, (mem _).2 ⟨_, rfl⟩, ?_, ?_⟩
      · rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_mul, one_smul]
      · rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_mul, one_smul])
    (α.restrict hα) (β.restrict hβ) (a • 1) (b • 1) ((mem _).2 ⟨_, rfl⟩) ((mem _).2 ⟨_, rfl⟩)
    (by
      intro x hx
      obtain ⟨c, rfl⟩ := (mem x).1 hx
      rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
    (by
      intro x hx
      obtain ⟨c, rfl⟩ := (mem x).1 hx
      rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
    (by
      ext v
      rw [LinearMap.neg_apply, Submodule.coe_neg, restrict_mul_eq, restrict_mul_eq]
      exact hαβ v v.2)
    (by
      ext v
      rw [restrict_mul_eq, hαα v v.2]
      simp)
    (by
      ext v
      rw [restrict_mul_eq, hββ v v.2]
      simp)
    (by
      intro x0 h0 x1 h1' x2 h2 x3 h3 h
      obtain ⟨c0, rfl⟩ := (mem x0).1 h0
      obtain ⟨c1, rfl⟩ := (mem x1).1 h1'
      obtain ⟨c2, rfl⟩ := (mem x2).1 h2
      obtain ⟨c3, rfl⟩ := (mem x3).1 h3
      simp only [smul_mul_smul_comm, one_mul] at h
      have h2 : (c0 * c0 - a * (c1 * c1) - b * (c2 * c2) + a * b * (c3 * c3)) •
          (1 : Module.End ℚ U) = 0 := by
        rw [add_smul, sub_smul, sub_smul]; exact h
      have h' := (smul_eq_zero.1 h2).resolve_right h1
      obtain ⟨r0, r1, r2, r3⟩ := hn c0 c1 c2 c3 h'
      rw [r0, r1, r2, r3]
      simp)
  rwa [finrank_span_singleton h1, mul_one] at key

end Half

/-! ## Two forms that represent only `0` -/

lemma aniso_one (x0 x1 x2 x3 : ℚ)
    (h : x0 * x0 - (-1) * (x1 * x1) - (-1) * (x2 * x2) + (-1) * (-1) * (x3 * x3) = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 := by
  have p0 := mul_self_nonneg x0
  have p1 := mul_self_nonneg x1
  have p2 := mul_self_nonneg x2
  have p3 := mul_self_nonneg x3
  exact ⟨mul_self_eq_zero.1 (by linarith), mul_self_eq_zero.1 (by linarith),
    mul_self_eq_zero.1 (by linarith), mul_self_eq_zero.1 (by linarith)⟩

lemma sq_four_zero {x0 x1 x2 x3 : ℤ} (h : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 ≤ 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 := by
  have p0 := sq_nonneg x0
  have p1 := sq_nonneg x1
  have p2 := sq_nonneg x2
  have p3 := sq_nonneg x3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine (pow_eq_zero_iff (two_ne_zero)).1 ?_ <;> linarith

lemma aniso_three_int : ∀ N : ℕ, ∀ x0 x1 x2 x3 : ℤ, x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 ≤ (N : ℤ) →
    x0 ^ 2 + x1 ^ 2 - 3 * x2 ^ 2 - 3 * x3 ^ 2 = 0 → x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 := by
  intro N
  induction N with
  | zero =>
    intro x0 x1 x2 x3 hN _
    exact sq_four_zero (by exact_mod_cast hN)
  | succ N ih =>
    intro x0 x1 x2 x3 hN h
    have k1 : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
    have h3 : (3 : ZMod 3) = 0 := by decide
    have h' : ((x0 : ZMod 3)) ^ 2 + (x1 : ZMod 3) ^ 2 = 0 := by
      have := congrArg (fun z : ℤ => (z : ZMod 3)) h
      push_cast at this
      rw [h3] at this
      simpa using this
    obtain ⟨ha, hb⟩ := k1 _ _ h'
    obtain ⟨y0, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x0 3).1 ha
    obtain ⟨y1, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x1 3).1 hb
    push_cast at h hN
    have h2 : x2 ^ 2 + x3 ^ 2 = 3 * (y0 ^ 2 + y1 ^ 2) := by linarith
    have h2' : ((x2 : ZMod 3)) ^ 2 + (x3 : ZMod 3) ^ 2 = 0 := by
      have := congrArg (fun z : ℤ => (z : ZMod 3)) h2
      push_cast at this
      rw [h3, zero_mul] at this
      exact this
    obtain ⟨hc, hd⟩ := k1 _ _ h2'
    obtain ⟨y2, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x2 3).1 hc
    obtain ⟨y3, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x3 3).1 hd
    push_cast at h h2 hN
    have h4 : y0 ^ 2 + y1 ^ 2 - 3 * y2 ^ 2 - 3 * y3 ^ 2 = 0 := by linarith
    by_cases hz : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 ≤ 0
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := sq_four_zero hz
      simp
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := ih y0 y1 y2 y3 (by linarith) h4
      simp

lemma aniso_three (c0 c1 c2 c3 : ℚ)
    (h : c0 * c0 - (-1) * (c1 * c1) - 3 * (c2 * c2) + (-1) * 3 * (c3 * c3) = 0) :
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
  have hz : z0 ^ 2 + z1 ^ 2 - 3 * z2 ^ 2 - 3 * z3 ^ 2 = 0 := by
    have : ((z0 ^ 2 + z1 ^ 2 - 3 * z2 ^ 2 - 3 * z3 ^ 2 : ℤ) : ℚ) = 0 := by
      push_cast
      rw [← hz0, ← hz1, ← hz2, ← hz3]
      linear_combination (D : ℚ) ^ 2 * h
    exact_mod_cast this
  obtain ⟨r0, r1, r2, r3⟩ := aniso_three_int (z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2).toNat z0 z1 z2 z3
    (by rw [Int.toNat_of_nonneg (by positivity)]) hz
  rw [r0, Int.cast_zero, mul_eq_zero] at hz0
  rw [r1, Int.cast_zero, mul_eq_zero] at hz1
  rw [r2, Int.cast_zero, mul_eq_zero] at hz2
  rw [r3, Int.cast_zero, mul_eq_zero] at hz3
  exact ⟨hz0.resolve_right hD0, hz1.resolve_right hD0, hz2.resolve_right hD0,
    hz3.resolve_right hD0⟩

end OD4.Cell
