import OD4.TwoP.Alt

/-!
# The core of the proof on a space of dimension `4 k`

`U` is a space of dimension `4 k` over a field with `2 ≠ 0`, `b` a nondegenerate symmetric form on `U`, and `p`, `q`, `t` are
self-adjoint maps that anticommute in pairs, with `ker p = im p`, `ker q = im q` and `t² = u ≠ 0`. For every `y` with
`p (q y) = 0` there is a `y'` with `p y' = - q y` and `q y' = ε p y`. If `k` is odd, then `-ε` is a square.

Proof. `Y = ker (p q)`; the form `ω (y, z) = b (p y, t z)` is alternating, its radical on `Y` is `im p + im q`, so its rank on
`Y` is `2 k - 2 rank (p q)`. The map `y ↦ y'` is self-adjoint for `ω` and has the square `-ε`. If `-ε` is not a square, the
rank is divisible by 4 (`alt_four`), and `rank (p q)` is even because `b (p q x, y)` is alternating (`alt_even`). So `k` is even.
-/

open Module

namespace OD4.TwoP

theorem core {K : Type*} [Field K] {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (h2 : (2 : K) ≠ 0) (b : U →ₗ[K] U →ₗ[K] K) (hsym : ∀ x y, b x y = b y x)
    (hnd : ∀ x, (∀ y, b x y = 0) → x = 0) (p q t : U →ₗ[K] U)
    (hp : ∀ x y, b (p x) y = b x (p y)) (hq : ∀ x y, b (q x) y = b x (q y))
    (ht : ∀ x y, b (t x) y = b x (t y))
    (hqp : ∀ x, q (p x) = -p (q x)) (htp : ∀ x, t (p x) = -p (t x)) (htq : ∀ x, t (q x) = -q (t x))
    (kp : ∀ x, p x = 0 ↔ ∃ y, p y = x) (kq : ∀ x, q x = 0 ↔ ∃ y, q y = x)
    (u : K) (hu : u ≠ 0) (htt : ∀ x, t (t x) = u • x)
    (ε : K) (star : ∀ y, p (q y) = 0 → ∃ y', p y' = -q y ∧ q y' = ε • p y)
    (k : ℕ) (hk : Odd k) (hdim : finrank K U = 4 * k) : IsSquare (-ε) := by
  by_contra hδ
  have hpp : ∀ x, p (p x) = 0 := fun x => (kp _).2 ⟨x, rfl⟩
  have hqq : ∀ x, q (q x) = 0 := fun x => (kq _).2 ⟨x, rfl⟩
  have half0 : ∀ c : K, c = -c → c = 0 := by
    intro c hc
    have h : (2 : K) * c = 0 := by linear_combination hc
    exact (mul_eq_zero.1 h).resolve_left h2
  obtain ⟨Y, hY⟩ : ∃ Y, Y = LinearMap.ker (p ∘ₗ q) := ⟨_, rfl⟩
  have memY : ∀ y, y ∈ Y ↔ p (q y) = 0 := by
    intro y
    rw [hY, LinearMap.mem_ker, LinearMap.comp_apply]
  -- the skew map `p q`
  have hB : ∀ x, (b ∘ₗ (p ∘ₗ q)) x x = 0 := by
    intro x
    apply half0
    show b (p (q x)) x = -b (p (q x)) x
    calc b (p (q x)) x = b x (q (p x)) := by rw [hp, hq]
      _ = -b (p (q x)) x := by rw [hqp, map_neg, hsym x]
  obtain ⟨r, hr⟩ := alt_even hB _ ⊤ le_rfl
  have radB : rad (b ∘ₗ (p ∘ₗ q)) ⊤ = Y := by
    ext x
    rw [mem_rad, memY]
    constructor
    · rintro ⟨-, h⟩
      exact hnd _ fun y => h y Submodule.mem_top
    · intro h
      refine ⟨Submodule.mem_top, fun w _ => ?_⟩
      show b (p (q x)) w = 0
      rw [h, map_zero, LinearMap.zero_apply]
  rw [radB, finrank_top, hdim] at hr
  -- the form on `Y`
  obtain ⟨ω, hωa⟩ : ∃ ω : U →ₗ[K] U →ₗ[K] K, ∀ x y, ω x y = b (p x) (t y) :=
    ⟨b.compl₁₂ p t, fun x y => rfl⟩
  have hω : ∀ x, ω x x = 0 := by
    intro x
    apply half0
    rw [hωa]
    calc b (p x) (t x) = b (t (p x)) x := (ht _ _).symm
      _ = -b (p (t x)) x := by rw [htp, map_neg, LinearMap.neg_apply]
      _ = -b (p x) (t x) := by rw [hp, hsym (t x)]
  choose! g hg using star
  have hgY : ∀ v ∈ Y, g v ∈ Y := by
    intro v hv
    rw [memY, (hg v ((memY v).1 hv)).2, map_smul, hpp, smul_zero]
  have g1 : ∀ v ∈ Y, ∀ w, ω (g v) w = -b (q v) (t w) := by
    intro v hv w
    rw [hωa, (hg v ((memY v).1 hv)).1, map_neg, LinearMap.neg_apply]
  have hsa : ∀ v ∈ Y, ∀ w ∈ Y, ω (g v) w = ω v (g w) := by
    intro v hv w hw
    rw [g1 v hv w, hωa]
    symm
    calc b (p v) (t (g w)) = b (t (p v)) (g w) := (ht _ _).symm
      _ = -b (t v) (p (g w)) := by rw [htp, map_neg, LinearMap.neg_apply, hp]
      _ = b (t v) (q w) := by rw [(hg w ((memY w).1 hw)).1, map_neg, neg_neg]
      _ = b (q (t v)) w := (hq _ _).symm
      _ = -b (t (q v)) w := by rw [htq, map_neg, LinearMap.neg_apply, neg_neg]
      _ = -b (q v) (t w) := by rw [ht]
  have hsq : ∀ v ∈ Y, ∀ w ∈ Y, ω (g (g v)) w = -ε * ω v w := by
    intro v hv w _
    rw [g1 (g v) (hgY v hv) w, (hg v ((memY v).1 hv)).2, map_smul, LinearMap.smul_apply, smul_eq_mul, hωa,
      neg_mul]
  obtain ⟨r', hr'⟩ := alt_four h2 hω hδ g _ Y le_rfl hgY hsa hsq
  -- the radical
  have kp' : LinearMap.ker p = LinearMap.range p := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    exact kp x
  have kq' : LinearMap.ker q = LinearMap.range q := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    exact kq x
  have hbsurj : Function.Surjective b := by
    have hinj : Function.Injective b := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      exact hnd x fun y => by rw [hx, LinearMap.zero_apply]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := K) (V := U)).symm).1 hinj
  have radω : rad ω Y = LinearMap.range p ⊔ LinearMap.range q := by
    ext y
    rw [mem_rad, Submodule.mem_sup]
    constructor
    · rintro ⟨-, h⟩
      have hφ : b (t (p y)) ∈ LinearMap.range (p ∘ₗ q).dualMap := by
        rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
        intro w hw
        rw [← hY] at hw
        have h1 := h w hw
        rw [hωa] at h1
        rw [ht]
        exact h1
      obtain ⟨ψ, hψ⟩ := hφ
      obtain ⟨z, rfl⟩ := hbsurj ψ
      have e1 : t (p y) = q (p z) := by
        apply sub_eq_zero.1
        apply hnd
        intro w
        have h1 := congrArg (fun f => f w) hψ
        have h1' : b z (p (q w)) = b (t (p y)) w := h1
        rw [map_sub, LinearMap.sub_apply, ← h1', hq, hp, sub_self]
      have e2 : u • p y = -p (q (t z)) := by
        rw [← htt, e1, htq, htp, map_neg, neg_neg, hqp]
      refine ⟨y - q (-(u⁻¹ • t z)), ?_, q (-(u⁻¹ • t z)), ⟨_, rfl⟩, by rw [sub_add_cancel]⟩
      rw [LinearMap.mem_range, ← kp, map_sub, map_neg, map_neg, map_smul, map_smul, sub_neg_eq_add]
      have e3 : p y = u⁻¹ • (u • p y) := by rw [smul_smul, inv_mul_cancel₀ hu, one_smul]
      rw [e3, e2, smul_neg, neg_add_cancel]
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨c, rfl⟩, rfl⟩
      have h0 : p (q (p a + q c)) = 0 := by
        rw [map_add, hqq, add_zero, hqp, map_neg, hpp, neg_zero]
      refine ⟨(memY _).2 h0, fun w hw => ?_⟩
      have hw0 := (memY w).1 hw
      have e4 : q (p (t w)) = 0 := by
        have e5 : q (t w) = -t (q w) := by rw [htq, neg_neg]
        have e6 : p (t (q w)) = -t (p (q w)) := by rw [htp, neg_neg]
        rw [hqp, e5, map_neg, e6, hw0, map_zero]
        simp only [neg_zero]
      rw [hωa, map_add, hpp, zero_add, hp, hq, e4, map_zero]
  -- the dimensions
  have d1 := LinearMap.finrank_range_add_finrank_ker p
  rw [kp', hdim] at d1
  have d2 := LinearMap.finrank_range_add_finrank_ker q
  rw [kq', hdim] at d2
  have d3 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range p) (LinearMap.range q)
  rw [← radω] at d3
  have d4 := finrank_map_ker p (LinearMap.range q)
  rw [← LinearMap.range_comp, kp', inf_comm] at d4
  have d5 := LinearMap.finrank_range_add_finrank_ker (p ∘ₗ q)
  rw [← hY, hdim] at d5
  obtain ⟨c, hc⟩ := hk
  omega

end OD4.TwoP
