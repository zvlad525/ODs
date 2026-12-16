import Mathlib

/-!
# The quaternion algebra lemma

`dvd_finrank_of_division`: the maximal direct sum argument, for any rational space
`D` of maps of `V` that contains `1`, is closed under products, and whose nonzero maps have a left
inverse in `D`. `b_quat`: the space `D` of the maps `x₀ + x₁α + x₂β + x₃αβ` (`xᵢ ∈ Z`) is such a
space, of dimension `4 dim Z` (`quat_norm`: `(x₀ - γ)(x₀ + γ) = x₀² - a x₁² - b x₂² + ab x₃²`).
-/

namespace OD3

open Module

section Division

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- The dimension of `D` divides the dimension of `V`. -/
theorem dvd_finrank_of_division (D : Submodule ℚ (Module.End ℚ V))
    (hone : (1 : Module.End ℚ V) ∈ D) (hmul : ∀ x ∈ D, ∀ y ∈ D, x * y ∈ D)
    (hinv : ∀ x ∈ D, x ≠ 0 → ∃ y ∈ D, y * x = 1) :
    finrank ℚ D ∣ finrank ℚ V := by
  classical
  let orb : V → Submodule ℚ V := fun w => LinearMap.range ((LinearMap.applyₗ w).domRestrict D)
  have mem_orb : ∀ w v, v ∈ orb w ↔ ∃ δ ∈ D, δ w = v := by
    intro w v
    simp only [orb, LinearMap.mem_range, LinearMap.domRestrict_apply,
      LinearMap.applyₗ_apply_apply, Subtype.exists, exists_prop]
  have orb_inv : ∀ w, ∀ δ ∈ D, ∀ v ∈ orb w, δ v ∈ orb w := by
    intro w δ hδ v hv
    obtain ⟨δ0, hδ0, rfl⟩ := (mem_orb w v).1 hv
    exact (mem_orb w _).2 ⟨δ * δ0, hmul δ hδ δ0 hδ0, rfl⟩
  have orb_rank : ∀ w, w ≠ 0 → finrank ℚ (orb w) = finrank ℚ D := by
    intro w hw
    apply LinearMap.finrank_range_of_inj
    intro x y hxy
    have hxy' : (x : Module.End ℚ V) w = (y : Module.End ℚ V) w := hxy
    by_contra hne
    have hne' : (x : Module.End ℚ V) - y ≠ 0 := fun h => hne (Subtype.ext (sub_eq_zero.1 h))
    obtain ⟨z, -, hz1⟩ := hinv _ (D.sub_mem x.2 y.2) hne'
    apply hw
    have h0 : ((x : Module.End ℚ V) - y) w = 0 := by rw [LinearMap.sub_apply, hxy', sub_self]
    have := congrArg z h0
    rwa [← Module.End.mul_apply, hz1, Module.End.one_apply, map_zero] at this
  let Inv : Submodule ℚ V → Prop := fun U => ∀ δ ∈ D, ∀ u ∈ U, δ u ∈ U
  suffices h : ∀ s : ℕ, ∀ U : Submodule ℚ V, Inv U → finrank ℚ D ∣ finrank ℚ U →
      finrank ℚ V - finrank ℚ U = s → finrank ℚ D ∣ finrank ℚ V by
    refine h _ ⊥ (fun δ _ u hu => ?_) (by rw [finrank_bot]; exact dvd_zero _) rfl
    rw [Submodule.mem_bot] at hu ⊢
    rw [hu, map_zero]
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro U hU hdvd hs
  by_cases htop : U = ⊤
  · rw [htop, finrank_top] at hdvd; exact hdvd
  obtain ⟨w, hw⟩ : ∃ w, w ∉ U := by
    by_contra h
    push Not at h
    exact htop (eq_top_iff.2 fun v _ => h v)
  have hw0 : w ≠ 0 := fun h => hw (h ▸ U.zero_mem)
  have hdisj : U ⊓ orb w = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hvU, hvO⟩
    obtain ⟨δ, hδ, rfl⟩ := (mem_orb w v).1 hvO
    rw [Submodule.mem_bot]
    by_contra hne
    have hδ0 : δ ≠ 0 := by rintro rfl; exact hne rfl
    obtain ⟨δ', hδ', h1⟩ := hinv δ hδ hδ0
    apply hw
    have := hU δ' hδ' _ hvU
    rwa [← Module.End.mul_apply, h1, Module.End.one_apply] at this
  have hrank := Submodule.finrank_sup_add_finrank_inf_eq U (orb w)
  rw [hdisj, finrank_bot, add_zero, orb_rank w hw0] at hrank
  have hwmem : w ∈ orb w := (mem_orb w w).2 ⟨1, hone, rfl⟩
  have hpos : 0 < finrank ℚ (orb w) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨w, hwmem⟩, fun h => hw0 (congrArg Subtype.val h)⟩
  rw [orb_rank w hw0] at hpos
  have hle : finrank ℚ (U ⊔ orb w : Submodule ℚ V) ≤ finrank ℚ V := Submodule.finrank_le _
  refine ih (finrank ℚ V - finrank ℚ (U ⊔ orb w : Submodule ℚ V)) (by omega) (U ⊔ orb w) ?_ ?_ rfl
  · intro δ hδ v hv
    obtain ⟨u, hu, o, ho, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    exact Submodule.add_mem_sup (hU δ hδ u hu) (orb_inv w δ hδ o ho)
  · rw [hrank]; exact dvd_add hdvd dvd_rfl

end Division

section Ring

variable {R : Type*} [Ring R]

lemma mm {e y : R} (x f : R) (h : Commute e y) : (x * e) * (y * f) = (x * y) * (e * f) := by
  rw [mul_assoc, ← mul_assoc e, h.eq, mul_assoc, ← mul_assoc]

lemma quat_sq (α β a b x1 x2 x3 : R)
    (hα2 : α * α = a) (hβ2 : β * β = b) (hαβ : α * β = -(β * α))
    (c1α : Commute α x1) (c2α : Commute α x2) (c3α : Commute α x3)
    (c1β : Commute β x1) (c2β : Commute β x2) (c3β : Commute β x3)
    (cbα : Commute α b) (c12 : Commute x1 x2) (c13 : Commute x1 x3) (c23 : Commute x2 x3) :
    (x1 * α + x2 * β + x3 * (α * β)) * (x1 * α + x2 * β + x3 * (α * β)) =
      x1 * x1 * a + x2 * x2 * b - x3 * x3 * (a * b) := by
  have c1αβ : Commute (α * β) x1 := c1α.mul_left c1β
  have c2αβ : Commute (α * β) x2 := c2α.mul_left c2β
  have c3αβ : Commute (α * β) x3 := c3α.mul_left c3β
  have p13 : α * (α * β) = a * β := by rw [← mul_assoc, hα2]
  have p21 : β * α = -(α * β) := by rw [hαβ, neg_neg]
  have p23 : β * (α * β) = -(b * α) := by
    rw [← mul_assoc, p21, neg_mul, mul_assoc, hβ2, cbα.eq]
  have p31 : α * β * α = -(a * β) := by
    rw [mul_assoc, p21, mul_neg, ← mul_assoc, hα2]
  have p32 : α * β * β = b * α := by rw [mul_assoc, hβ2, cbα.eq]
  have p33 : α * β * (α * β) = -(a * b) := by
    rw [← mul_assoc, p31, neg_mul, mul_assoc, hβ2]
  simp only [add_mul, mul_add]
  rw [mm _ _ c1α, mm _ _ c2α, mm _ _ c3α, mm _ _ c1β, mm _ _ c2β, mm _ _ c3β, mm _ _ c1αβ,
    mm _ _ c2αβ, mm _ _ c3αβ]
  rw [hα2, hβ2, p13, p21, p23, p31, p32, p33, ← c12.eq, ← c13.eq, ← c23.eq]
  simp only [mul_neg]
  abel

lemma quat_norm (α β a b x0 x1 x2 x3 : R)
    (hα2 : α * α = a) (hβ2 : β * β = b) (hαβ : α * β = -(β * α))
    (c0α : Commute α x0) (c1α : Commute α x1) (c2α : Commute α x2) (c3α : Commute α x3)
    (c0β : Commute β x0) (c1β : Commute β x1) (c2β : Commute β x2) (c3β : Commute β x3)
    (cbα : Commute α b) (c01 : Commute x0 x1) (c02 : Commute x0 x2) (c03 : Commute x0 x3)
    (c12 : Commute x1 x2) (c13 : Commute x1 x3) (c23 : Commute x2 x3)
    (d1 : Commute (x1 * x1) a) (d2 : Commute (x2 * x2) b) (d3 : Commute (x3 * x3) (a * b)) :
    (x0 - (x1 * α + x2 * β + x3 * (α * β))) * (x0 + (x1 * α + x2 * β + x3 * (α * β))) =
      x0 * x0 - a * (x1 * x1) - b * (x2 * x2) + a * b * (x3 * x3) := by
  have hsq := quat_sq α β a b x1 x2 x3 hα2 hβ2 hαβ c1α c2α c3α c1β c2β c3β cbα c12 c13 c23
  have hc : Commute x0 (x1 * α + x2 * β + x3 * (α * β)) :=
    ((c01.mul_right c0α.symm).add_right (c02.mul_right c0β.symm)).add_right
      (c03.mul_right (c0α.symm.mul_right c0β.symm))
  generalize x1 * α + x2 * β + x3 * (α * β) = γ at hsq hc ⊢
  rw [sub_mul, mul_add, mul_add, hc.eq, hsq, d1.eq, d2.eq, d3.eq]
  abel

end Ring

/-- The quaternion algebra lemma, for linear maps of a finite dimensional rational vector space `V`.
`Z` is a rational subspace of maps that commute with each other, contains `1`, is closed under
products, and every nonzero map of `Z` has an inverse in `Z`. -/
theorem b_quat {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (Z : Submodule ℚ (Module.End ℚ V)) (hone : 1 ∈ Z)
    (hmul : ∀ x ∈ Z, ∀ y ∈ Z, x * y ∈ Z) (hcomm : ∀ x ∈ Z, ∀ y ∈ Z, x * y = y * x)
    (hinv : ∀ x ∈ Z, x ≠ 0 → ∃ y ∈ Z, x * y = 1 ∧ y * x = 1)
    (α β a b : Module.End ℚ V) (ha : a ∈ Z) (hb : b ∈ Z)
    (hαZ : ∀ x ∈ Z, α * x = x * α) (hβZ : ∀ x ∈ Z, β * x = x * β)
    (hαβ : α * β = -(β * α)) (hα2 : α * α = a) (hβ2 : β * β = b)
    (hnorm : ∀ x₀ ∈ Z, ∀ x₁ ∈ Z, ∀ x₂ ∈ Z, ∀ x₃ ∈ Z,
      x₀ * x₀ - a * (x₁ * x₁) - b * (x₂ * x₂) + a * b * (x₃ * x₃) = 0 →
        x₀ = 0 ∧ x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0) :
    4 * Module.finrank ℚ Z ∣ Module.finrank ℚ V := by
  have p21 : β * α = -(α * β) := by rw [hαβ, neg_neg]
  have p23 : β * (α * β) = -(b * α) := by
    rw [← mul_assoc, p21, neg_mul, mul_assoc, hβ2, hαZ b hb]
  have qn : ∀ x0 ∈ Z, ∀ x1 ∈ Z, ∀ x2 ∈ Z, ∀ x3 ∈ Z,
      (x0 - (x1 * α + x2 * β + x3 * (α * β))) * (x0 + (x1 * α + x2 * β + x3 * (α * β))) =
        x0 * x0 - a * (x1 * x1) - b * (x2 * x2) + a * b * (x3 * x3) :=
    fun x0 h0 x1 h1 x2 h2 x3 h3 => quat_norm α β a b x0 x1 x2 x3 hα2 hβ2 hαβ
      (hαZ x0 h0) (hαZ x1 h1) (hαZ x2 h2) (hαZ x3 h3)
      (hβZ x0 h0) (hβZ x1 h1) (hβZ x2 h2) (hβZ x3 h3) (hαZ b hb)
      (hcomm x0 h0 x1 h1) (hcomm x0 h0 x2 h2) (hcomm x0 h0 x3 h3)
      (hcomm x1 h1 x2 h2) (hcomm x1 h1 x3 h3) (hcomm x2 h2 x3 h3)
      (hcomm _ (hmul x1 h1 x1 h1) a ha) (hcomm _ (hmul x2 h2 x2 h2) b hb)
      (hcomm _ (hmul x3 h3 x3 h3) _ (hmul a ha b hb))
  let Φ : (Z × Z × Z × Z) →ₗ[ℚ] Module.End ℚ V :=
    { toFun := fun x => (x.1 : Module.End ℚ V) + ((x.2.1 : Module.End ℚ V) * α +
        (x.2.2.1 : Module.End ℚ V) * β + (x.2.2.2 : Module.End ℚ V) * (α * β))
      map_add' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_mul]; abel
      map_smul' := fun c x => by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_mul_assoc, smul_add,
          RingHom.id_apply] }
  let D := LinearMap.range Φ
  have memD : ∀ x0 ∈ Z, ∀ x1 ∈ Z, ∀ x2 ∈ Z, ∀ x3 ∈ Z,
      x0 + (x1 * α + x2 * β + x3 * (α * β)) ∈ D :=
    fun x0 h0 x1 h1 x2 h2 x3 h3 => ⟨(⟨x0, h0⟩, ⟨x1, h1⟩, ⟨x2, h2⟩, ⟨x3, h3⟩), rfl⟩
  have memD' : ∀ δ ∈ D, ∃ x0 ∈ Z, ∃ x1 ∈ Z, ∃ x2 ∈ Z, ∃ x3 ∈ Z,
      δ = x0 + (x1 * α + x2 * β + x3 * (α * β)) := by
    rintro δ ⟨x, rfl⟩
    exact ⟨_, x.1.2, _, x.2.1.2, _, x.2.2.1.2, _, x.2.2.2.2, rfl⟩
  have hZmul : ∀ y ∈ Z, ∀ δ ∈ D, y * δ ∈ D := by
    intro y hy δ hδ
    obtain ⟨x0, h0, x1, h1, x2, h2, x3, h3, rfl⟩ := memD' δ hδ
    have := memD _ (hmul y hy x0 h0) _ (hmul y hy x1 h1) _ (hmul y hy x2 h2) _ (hmul y hy x3 h3)
    convert this using 1
    simp only [mul_add, mul_assoc]
  have hαmul : ∀ δ ∈ D, α * δ ∈ D := by
    intro δ hδ
    obtain ⟨x0, h0, x1, h1, x2, h2, x3, h3, rfl⟩ := memD' δ hδ
    have := memD _ (hmul x1 h1 a ha) _ h0 _ (hmul x3 h3 a ha) _ h2
    convert this using 1
    have e0 : α * x0 = x0 * α := hαZ x0 h0
    have e1 : α * (x1 * α) = x1 * a := by rw [← mul_assoc, hαZ x1 h1, mul_assoc, hα2]
    have e2 : α * (x2 * β) = x2 * (α * β) := by rw [← mul_assoc, hαZ x2 h2, mul_assoc]
    have e3 : α * (x3 * (α * β)) = x3 * a * β := by
      rw [← mul_assoc, hαZ x3 h3, mul_assoc, ← mul_assoc α α β, hα2, ← mul_assoc]
    rw [mul_add, mul_add, mul_add, e0, e1, e2, e3]
    abel
  have hβmul : ∀ δ ∈ D, β * δ ∈ D := by
    intro δ hδ
    obtain ⟨x0, h0, x1, h1, x2, h2, x3, h3, rfl⟩ := memD' δ hδ
    have := memD _ (hmul x2 h2 b hb) _ (Z.neg_mem (hmul x3 h3 b hb)) _ h0 _ (Z.neg_mem h1)
    convert this using 1
    have f0 : β * x0 = x0 * β := hβZ x0 h0
    have f1 : β * (x1 * α) = -(x1 * (α * β)) := by
      rw [← mul_assoc, hβZ x1 h1, mul_assoc, p21, mul_neg]
    have f2 : β * (x2 * β) = x2 * b := by rw [← mul_assoc, hβZ x2 h2, mul_assoc, hβ2]
    have f3 : β * (x3 * (α * β)) = -(x3 * b * α) := by
      rw [← mul_assoc, hβZ x3 h3, mul_assoc, p23, mul_neg, ← mul_assoc]
    rw [mul_add, mul_add, mul_add, f0, f1, f2, f3]
    simp only [neg_mul]
    abel
  have hDmul : ∀ x ∈ D, ∀ y ∈ D, x * y ∈ D := by
    intro δ' hδ' δ hδ
    obtain ⟨y0, g0, y1, g1, y2, g2, y3, g3, rfl⟩ := memD' δ' hδ'
    simp only [add_mul, mul_assoc]
    exact D.add_mem (hZmul y0 g0 δ hδ) (D.add_mem (D.add_mem (hZmul y1 g1 _ (hαmul δ hδ))
      (hZmul y2 g2 _ (hβmul δ hδ))) (hZmul y3 g3 _ (hαmul _ (hβmul δ hδ))))
  have hνZ : ∀ x0 ∈ Z, ∀ x1 ∈ Z, ∀ x2 ∈ Z, ∀ x3 ∈ Z,
      x0 * x0 - a * (x1 * x1) - b * (x2 * x2) + a * b * (x3 * x3) ∈ Z :=
    fun x0 h0 x1 h1 x2 h2 x3 h3 => Z.add_mem (Z.sub_mem (Z.sub_mem (hmul x0 h0 x0 h0)
      (hmul a ha _ (hmul x1 h1 x1 h1))) (hmul b hb _ (hmul x2 h2 x2 h2)))
      (hmul _ (hmul a ha b hb) _ (hmul x3 h3 x3 h3))
  have hDinv : ∀ x ∈ D, x ≠ 0 → ∃ y ∈ D, y * x = 1 := by
    intro δ hδ hne
    obtain ⟨x0, h0, x1, h1, x2, h2, x3, h3, rfl⟩ := memD' δ hδ
    have hn := qn x0 h0 x1 h1 x2 h2 x3 h3
    have hν0 : x0 * x0 - a * (x1 * x1) - b * (x2 * x2) + a * b * (x3 * x3) ≠ 0 := by
      intro hz
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hnorm x0 h0 x1 h1 x2 h2 x3 h3 hz
      apply hne
      simp
    obtain ⟨ν', hν'Z, -, hν'1⟩ := hinv _ (hνZ x0 h0 x1 h1 x2 h2 x3 h3) hν0
    refine ⟨ν' * (x0 - (x1 * α + x2 * β + x3 * (α * β))), hZmul ν' hν'Z _ ?_, ?_⟩
    · convert memD x0 h0 (-x1) (Z.neg_mem h1) (-x2) (Z.neg_mem h2) (-x3) (Z.neg_mem h3) using 1
      simp only [neg_mul]
      abel
    · rw [mul_assoc, hn, hν'1]
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : (x.1 : Module.End ℚ V) + ((x.2.1 : Module.End ℚ V) * α +
        (x.2.2.1 : Module.End ℚ V) * β + (x.2.2.2 : Module.End ℚ V) * (α * β)) = 0 := hx
    have hn := qn _ x.1.2 _ x.2.1.2 _ x.2.2.1.2 _ x.2.2.2.2
    rw [hx', mul_zero] at hn
    obtain ⟨r0, r1, r2, r3⟩ := hnorm _ x.1.2 _ x.2.1.2 _ x.2.2.1.2 _ x.2.2.2.2 hn.symm
    exact Prod.ext (Subtype.ext r0) (Prod.ext (Subtype.ext r1)
      (Prod.ext (Subtype.ext r2) (Subtype.ext r3)))
  have hone' : (1 : Module.End ℚ V) ∈ D := by
    simpa using memD 1 hone 0 Z.zero_mem 0 Z.zero_mem 0 Z.zero_mem
  have hdvd := dvd_finrank_of_division D hone' hDmul hDinv
  have hD : finrank ℚ D = 4 * finrank ℚ Z := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_prod]
    ring
  rw [← hD]
  exact hdvd

end OD3
