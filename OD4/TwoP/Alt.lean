import Mathlib

/-!
# Alternating forms on finite dimensional spaces

`ω` is an alternating bilinear form on the space `V`, `W` a subspace of `V`, and `rad ω W` the radical of `ω` on `W`.

* `alt_even`: `dim W - dim (rad ω W)` is even.
* `alt_four`: if there is a map `g` of `W` to itself with `ω (g v) w = ω v (g w)` and `ω (g (g v)) w = δ * ω v w`, where `δ` is
  not a square of the field and `2 ≠ 0`, then `4` divides `dim W - dim (rad ω W)`.
-/

open Module

namespace OD4.TwoP

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- the radical of the form `ω` on the subspace `W` -/
def rad (ω : V →ₗ[K] V →ₗ[K] K) (W : Submodule K V) : Submodule K V where
  carrier := {v | v ∈ W ∧ ∀ w ∈ W, ω v w = 0}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨W.add_mem ha hb, fun w hw => ?_⟩
    rw [map_add, LinearMap.add_apply, ha' w hw, hb' w hw, add_zero]
  zero_mem' := ⟨W.zero_mem, fun w _ => by rw [map_zero, LinearMap.zero_apply]⟩
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    refine ⟨W.smul_mem c ha, fun w hw => ?_⟩
    rw [map_smul, LinearMap.smul_apply, ha' w hw, smul_zero]

lemma mem_rad {ω : V →ₗ[K] V →ₗ[K] K} {W : Submodule K V} {v : V} :
    v ∈ rad ω W ↔ v ∈ W ∧ ∀ w ∈ W, ω v w = 0 := Iff.rfl

lemma alt_neg {ω : V →ₗ[K] V →ₗ[K] K} (hω : ∀ x, ω x x = 0) (x y : V) : ω x y = -ω y x := by
  have h := hω (x + y)
  simp only [map_add, LinearMap.add_apply, hω, zero_add, add_zero] at h
  linear_combination h

/-- the dimension of an image of a subspace -/
lemma finrank_map_ker {V' : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V] (f : V →ₗ[K] V')
    (S : Submodule K V) :
    finrank K (S.map f) + finrank K ↥(S ⊓ LinearMap.ker f) = finrank K S := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  have e1 : LinearMap.range (f.domRestrict S) = S.map f := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w.1, w.2, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  have e2 : (LinearMap.ker (f.domRestrict S)).map S.subtype = S ⊓ LinearMap.ker f := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact Submodule.mem_inf.2 ⟨w.2, LinearMap.mem_ker.2 (LinearMap.mem_ker.1 hw)⟩
    · intro hv
      obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hv
      exact ⟨⟨v, h1⟩, LinearMap.mem_ker.2 (LinearMap.mem_ker.1 h2), rfl⟩
  have e3 := Submodule.finrank_map_subtype_eq S (LinearMap.ker (f.domRestrict S))
  rw [e2] at e3
  rw [e1, ← e3] at h
  exact h

lemma exists_one {ω : V →ₗ[K] V →ₗ[K] K} {W : Submodule K V} (h0 : rad ω W ≠ W) :
    ∃ x ∈ W, ∃ y ∈ W, ω x y = 1 := by
  by_contra hno
  apply h0
  refine le_antisymm (fun v hv => hv.1) fun v hv => ⟨hv, fun w hw => ?_⟩
  by_contra hne
  refine hno ⟨v, hv, (ω v w)⁻¹ • w, W.smul_mem _ hw, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne]

variable [FiniteDimensional K V]

/-- a plane on which the form is nondegenerate is split off -/
lemma peel {ω : V →ₗ[K] V →ₗ[K] K} (hω : ∀ x, ω x x = 0) (W : Submodule K V) {x y : V}
    (hx : x ∈ W) (hy : y ∈ W) (hxy : ω x y = 1) :
    rad ω (W ⊓ (LinearMap.ker (ω x) ⊓ LinearMap.ker (ω y))) = rad ω W ∧
    finrank K W = finrank K ↥(W ⊓ (LinearMap.ker (ω x) ⊓ LinearMap.ker (ω y))) + 2 := by
  have hyx : ω y x = -1 := by rw [alt_neg hω, hxy]
  constructor
  · ext v
    simp only [mem_rad, Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨hv, hxv, hyv⟩, h⟩
      refine ⟨hv, fun w hw => ?_⟩
      have hvx : ω v x = 0 := by rw [alt_neg hω, hxv, neg_zero]
      have hvy : ω v y = 0 := by rw [alt_neg hω, hyv, neg_zero]
      have h1 : ω v (w - ω x w • y + ω y w • x) = 0 := by
        refine h _ ⟨W.add_mem (W.sub_mem hw (W.smul_mem _ hy)) (W.smul_mem _ hx), ?_, ?_⟩
        · simp only [map_add, map_sub, map_smul, smul_eq_mul, hω, hxy]
          ring
        · simp only [map_add, map_sub, map_smul, smul_eq_mul, hω, hyx]
          ring
      simp only [map_add, map_sub, map_smul, smul_eq_mul, hvx, hvy, mul_zero, sub_zero, add_zero] at h1
      exact h1
    · rintro ⟨hv, h⟩
      refine ⟨⟨hv, ?_, ?_⟩, fun w hw => h w hw.1⟩
      · rw [alt_neg hω, h x hx, neg_zero]
      · rw [alt_neg hω, h y hy, neg_zero]
  · have h := finrank_map_ker ((ω x).prod (ω y)) W
    have htop : W.map ((ω x).prod (ω y)) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨a, b⟩ -
      refine ⟨a • y - b • x, W.sub_mem (W.smul_mem _ hy) (W.smul_mem _ hx), ?_⟩
      refine Prod.ext ?_ ?_
      · show ω x (a • y - b • x) = a
        simp only [map_sub, map_smul, smul_eq_mul, hω, hxy]
        ring
      · show ω y (a • y - b • x) = b
        simp only [map_sub, map_smul, smul_eq_mul, hω, hyx]
        ring
    rw [htop, finrank_top, Module.finrank_prod, finrank_self, LinearMap.ker_prod] at h
    omega

/-- the rank of an alternating form is even -/
theorem alt_even {ω : V →ₗ[K] V →ₗ[K] K} (hω : ∀ x, ω x x = 0) :
    ∀ (m : ℕ) (W : Submodule K V), finrank K W ≤ m → ∃ r, finrank K W = finrank K (rad ω W) + 2 * r := by
  intro m
  induction m with
  | zero =>
    intro W hW
    have h1 : rad ω W ≤ W := fun v hv => hv.1
    have h2 := Submodule.finrank_mono h1
    exact ⟨0, by omega⟩
  | succ m ih =>
    intro W hW
    by_cases h0 : rad ω W = W
    · exact ⟨0, by rw [h0, mul_zero, add_zero]⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := exists_one h0
      obtain ⟨h1, h2⟩ := peel hω W hx hy hxy
      obtain ⟨r, hr⟩ := ih _ (by omega : finrank K ↥(W ⊓ (LinearMap.ker (ω x) ⊓ LinearMap.ker (ω y))) ≤ m)
      rw [h1] at hr
      exact ⟨r + 1, by omega⟩

/-- the rank of an alternating form with a self-adjoint map whose square is `δ`, not a square, is divisible by 4 -/
theorem alt_four (h2 : (2 : K) ≠ 0) {ω : V →ₗ[K] V →ₗ[K] K} (hω : ∀ x, ω x x = 0) {δ : K} (hδ : ¬ IsSquare δ)
    (g : V → V) :
    ∀ (m : ℕ) (W : Submodule K V), finrank K W ≤ m → (∀ v ∈ W, g v ∈ W) →
      (∀ v ∈ W, ∀ w ∈ W, ω (g v) w = ω v (g w)) → (∀ v ∈ W, ∀ w ∈ W, ω (g (g v)) w = δ * ω v w) →
      ∃ r, finrank K W = finrank K (rad ω W) + 4 * r := by
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    exact hδ ⟨0, by rw [mul_zero]⟩
  intro m
  induction m with
  | zero =>
    intro W hW _ _ _
    have h1 : rad ω W ≤ W := fun v hv => hv.1
    have h2 := Submodule.finrank_mono h1
    exact ⟨0, by omega⟩
  | succ m ih =>
    intro W hW hg hsa hsq
    by_cases h0 : rad ω W = W
    · exact ⟨0, by rw [h0, mul_zero, add_zero]⟩
    · obtain ⟨x, hx, y0, hy0, hxy0⟩ := exists_one h0
      have hgx := hg x hx
      -- a vector `y` with `ω x y = 1` and `ω (g x) y = 0`
      obtain ⟨y, hy, hxy, hgxy⟩ : ∃ y ∈ W, ω x y = 1 ∧ ω (g x) y = 0 := by
        by_contra hno
        have key : ∀ z ∈ W, ω (g x) z = 0 → ω x z = 0 := by
          intro z hz hz0
          by_contra hne
          refine hno ⟨(ω x z)⁻¹ • z, W.smul_mem _ hz, ?_, ?_⟩
          · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne]
          · rw [map_smul, hz0, smul_zero]
        have hz := key (ω (g x) y0 • g y0 - ω (g x) (g y0) • y0)
          (W.sub_mem (W.smul_mem _ (hg y0 hy0)) (W.smul_mem _ hy0))
          (by rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring)
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hxy0] at hz
        have e1 : ω x (g y0) = ω (g x) y0 := (hsa x hx y0 hy0).symm
        have e2 : ω (g x) (g y0) = δ := by
          rw [← hsa (g x) hgx y0 hy0, hsq x hx y0 hy0, hxy0, mul_one]
        rw [e1, e2] at hz
        exact hδ ⟨ω (g x) y0, by linear_combination (-1 : K) * hz⟩
      have hgy := hg y hy
      have self0 : ∀ v ∈ W, ω v (g v) = 0 := by
        intro v hv
        have e1 := hsa v hv v hv
        have e2 := alt_neg hω v (g v)
        have e3 : (2 : K) * ω v (g v) = 0 := by linear_combination e2 - e1
        exact (mul_eq_zero.1 e3).resolve_left h2
      have a1 := self0 x hx
      have b3 := self0 y hy
      have b1 : ω x (g y) = 0 := by rw [← hsa x hx y hy]; exact hgxy
      have b2 : ω (g x) (g y) = δ := by rw [← hsa (g x) hgx y hy, hsq x hx y hy, hxy, mul_one]
      have b4 : ω y (g x) = 0 := by rw [alt_neg hω, hgxy, neg_zero]
      obtain ⟨p1, p2⟩ := peel hω W hx hy hxy
      obtain ⟨W1, hW1⟩ : ∃ W1, W1 = W ⊓ (LinearMap.ker (ω x) ⊓ LinearMap.ker (ω y)) := ⟨_, rfl⟩
      rw [← hW1] at p1 p2
      have mem1 : ∀ v, v ∈ W1 ↔ v ∈ W ∧ ω x v = 0 ∧ ω y v = 0 := by
        intro v
        rw [hW1, Submodule.mem_inf, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
      have hgx1 : g x ∈ W1 := (mem1 _).2 ⟨hgx, a1, b4⟩
      have hgy1 : δ⁻¹ • g y ∈ W1 := W1.smul_mem _ ((mem1 _).2 ⟨hgy, b1, b3⟩)
      have hone : ω (g x) (δ⁻¹ • g y) = 1 := by rw [map_smul, b2, smul_eq_mul, inv_mul_cancel₀ hδ0]
      obtain ⟨q1, q2⟩ := peel hω W1 hgx1 hgy1 hone
      obtain ⟨W2, hW2⟩ : ∃ W2, W2 = W1 ⊓ (LinearMap.ker (ω (g x)) ⊓ LinearMap.ker (ω (δ⁻¹ • g y))) :=
        ⟨_, rfl⟩
      rw [← hW2] at q1 q2
      have mem2 : ∀ v, v ∈ W2 ↔ v ∈ W1 ∧ ω (g x) v = 0 ∧ ω (g y) v = 0 := by
        intro v
        rw [hW2, Submodule.mem_inf, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, map_smul,
          LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right (inv_ne_zero hδ0)]
      have le2 : ∀ v ∈ W2, v ∈ W := fun v hv => ((mem1 v).1 ((mem2 v).1 hv).1).1
      -- `g` maps the rest to itself
      have pres : ∀ v ∈ W2, g v ∈ W2 := by
        intro v hv
        obtain ⟨hv1, vgx, vgy⟩ := (mem2 v).1 hv
        obtain ⟨hvW, vx, vy⟩ := (mem1 v).1 hv1
        refine (mem2 _).2 ⟨(mem1 _).2 ⟨hg v hvW, ?_, ?_⟩, ?_, ?_⟩
        · rw [← hsa x hx v hvW]; exact vgx
        · rw [← hsa y hy v hvW]; exact vgy
        · rw [← hsa (g x) hgx v hvW, hsq x hx v hvW, vx, mul_zero]
        · rw [← hsa (g y) hgy v hvW, hsq y hy v hvW, vy, mul_zero]
      obtain ⟨r, hr⟩ := ih W2 (by omega) pres (fun v hv w hw => hsa v (le2 v hv) w (le2 w hw))
        (fun v hv w hw => hsq v (le2 v hv) w (le2 w hw))
      rw [q1, p1] at hr
      exact ⟨r + 1, by omega⟩

end OD4.TwoP
