import Mathlib

/-!
# A symmetric idempotent of rank `n / 8` from six skew anticommuting matrices

`N 0, …, N 5` are skew anticommuting matrices over a field `K` with `2 ≠ 0`, `N i ^ 2 = - a i` with `a i ≠ 0`, and every
equation `a s² + b t² = c` with nonzero `a`, `b`, `c` is solvable in `K` (for example `K = ZMod p`, `binary_universal`).
Then there is a symmetric idempotent `E` with `8 * rank E = n` that commutes with every matrix that commutes with the `N i`
(`exists_idem`).

Two of the matrices, `x` and `y`, can be replaced by `s x + t y` and `-t b x + s a y` (`rot`). In this way one finds three
symmetric commuting products `A₁`, `A₂`, `A₃` of three anticommuting skew matrices, each with the square 1, and
`E = (1 + A₁) (1 + A₂) (1 + A₃) / 8`.
-/

open Matrix

namespace OD4.TwoP

section Ring

variable {R : Type*} [Ring R]

/-- `x` and `y` anticommute -/
def AC (x y : R) : Prop := x * y = -(y * x)

lemma AC.symm {x y : R} (h : AC x y) : AC y x := by
  unfold AC at *
  rw [h, neg_neg]

/-- anticommuting, commuting, anticommuting -/
lemma aca {x y z T : R} (hx : AC x T) (hy : Commute y T) (hz : AC z T) : Commute (x * y * z) T := by
  unfold AC at hx hz
  have hy' : y * T = T * y := hy
  show x * y * z * T = T * (x * y * z)
  calc x * y * z * T = x * y * (z * T) := by rw [mul_assoc]
    _ = -(x * (y * T) * z) := by rw [hz]; noncomm_ring
    _ = -((x * T) * y * z) := by rw [hy']; noncomm_ring
    _ = T * (x * y * z) := by rw [hx]; noncomm_ring

/-- commuting, anticommuting, anticommuting -/
lemma caa {x y z T : R} (hx : Commute x T) (hy : AC y T) (hz : AC z T) : Commute (x * y * z) T := by
  unfold AC at hy hz
  have hx' : x * T = T * x := hx
  show x * y * z * T = T * (x * y * z)
  calc x * y * z * T = x * y * (z * T) := by rw [mul_assoc]
    _ = -(x * (y * T) * z) := by rw [hz]; noncomm_ring
    _ = (x * T) * y * z := by rw [hy]; noncomm_ring
    _ = T * (x * y * z) := by rw [hx']; noncomm_ring

/-- anticommuting three times -/
lemma aaa {x y z T : R} (hx : AC x T) (hy : AC y T) (hz : AC z T) : AC (x * y * z) T := by
  unfold AC at *
  calc x * y * z * T = x * y * (z * T) := by rw [mul_assoc]
    _ = -(x * (y * T) * z) := by rw [hz]; noncomm_ring
    _ = (x * T) * y * z := by rw [hy]; noncomm_ring
    _ = -(T * (x * y * z)) := by rw [hx]; noncomm_ring

/-- commuting, anticommuting, commuting -/
lemma cac {x y z T : R} (hx : Commute x T) (hy : AC y T) (hz : Commute z T) : AC (x * y * z) T := by
  unfold AC at *
  have hx' : x * T = T * x := hx
  have hz' : z * T = T * z := hz
  calc x * y * z * T = x * y * (z * T) := by rw [mul_assoc]
    _ = x * (y * T) * z := by rw [hz']; noncomm_ring
    _ = -((x * T) * y * z) := by rw [hy]; noncomm_ring
    _ = -(T * (x * y * z)) := by rw [hx']; noncomm_ring

lemma aa {x y T : R} (hx : AC x T) (hy : AC y T) : Commute (x * y) T := by
  unfold AC at hx hy
  show x * y * T = T * (x * y)
  calc x * y * T = x * (y * T) := by rw [mul_assoc]
    _ = -((x * T) * y) := by rw [hy]; noncomm_ring
    _ = T * (x * y) := by rw [hx]; noncomm_ring

/-- the product `x y` anticommutes with `x` and with `y` -/
lemma ac_left {x y : R} (h : AC x y) : AC (x * y) x := by
  unfold AC at *
  have h' : y * x = -(x * y) := by rw [h, neg_neg]
  calc x * y * x = x * (y * x) := by rw [mul_assoc]
    _ = -(x * (x * y)) := by rw [h']; noncomm_ring

lemma ac_right {x y : R} (h : AC x y) : AC (x * y) y := by
  unfold AC at *
  calc x * y * y = -(y * x) * y := by rw [h]
    _ = -(y * (x * y)) := by noncomm_ring

end Ring

section Mat

variable {K : Type*} [Field K] {n : ℕ}

/-- `x` is skew and has the square `-a` -/
structure Sk (x : Matrix (Fin n) (Fin n) K) (a : K) : Prop where
  skew : xᵀ = -x
  sq : x * x = (-a) • (1 : Matrix (Fin n) (Fin n) K)

lemma ac_comb {x y z : Matrix (Fin n) (Fin n) K} (s t : K) (hx : AC z x) (hy : AC z y) :
    AC z (s • x + t • y) := by
  unfold AC at *
  rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, hx, hy, smul_neg, smul_neg,
    neg_add]

lemma comm_comb {x y z : Matrix (Fin n) (Fin n) K} (s t : K) (hx : Commute z x) (hy : Commute z y) :
    Commute z (s • x + t • y) := by
  have hx' : z * x = x * z := hx
  have hy' : z * y = y * z := hy
  show z * (s • x + t • y) = (s • x + t • y) * z
  rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, hx', hy']

/-- a combination of two anticommuting skew matrices, and the matrix orthogonal to it -/
lemma rot {x y : Matrix (Fin n) (Fin n) K} {a b c s t : K} (hx : Sk x a) (hy : Sk y b) (hxy : AC x y)
    (hc : a * s ^ 2 + b * t ^ 2 = c) :
    Sk (s • x + t • y) c ∧ Sk ((-(t * b)) • x + (s * a) • y) (a * b * c) ∧
      AC (s • x + t • y) ((-(t * b)) • x + (s * a) • y) := by
  have hyx : y * x = -(x * y) := by
    unfold AC at hxy
    rw [hxy, neg_neg]
  have sk : ∀ s t : K, (s • x + t • y)ᵀ = -(s • x + t • y) := by
    intro s t
    rw [transpose_add, transpose_smul, transpose_smul, hx.skew, hy.skew, smul_neg, smul_neg, neg_add]
  have ex : ∀ s t s' t' : K, (s • x + t • y) * (s' • x + t' • y) =
      (-(a * s * s' + b * t * t')) • (1 : Matrix (Fin n) (Fin n) K) + (s * t' - t * s') • (x * y) := by
    intro s t s' t'
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hx.sq, hy.sq, hyx]
    module
  refine ⟨⟨sk _ _, ?_⟩, ⟨sk _ _, ?_⟩, ?_⟩
  · rw [ex, ← hc]
    module
  · rw [ex, ← hc]
    module
  · unfold AC
    rw [ex, ex]
    module

/-- the product of three anticommuting skew matrices is symmetric -/
lemma triple_symm {x y z : Matrix (Fin n) (Fin n) K} {a b c : K} (hx : Sk x a) (hy : Sk y b) (hz : Sk z c)
    (hxy : AC x y) (hxz : AC x z) (hyz : AC y z) : (x * y * z)ᵀ = x * y * z := by
  unfold AC at hxy hxz hyz
  have zy : z * y = -(y * z) := by rw [hyz, neg_neg]
  have yx : y * x = -(x * y) := by rw [hxy, neg_neg]
  have zx : z * x = -(x * z) := by rw [hxz, neg_neg]
  have e1 : z * y * x = -(x * y * z) := by
    calc z * y * x = z * (y * x) := by rw [mul_assoc]
      _ = -((z * x) * y) := by rw [yx]; noncomm_ring
      _ = x * (z * y) := by rw [zx]; noncomm_ring
      _ = -(x * y * z) := by rw [zy]; noncomm_ring
  rw [transpose_mul, transpose_mul, hx.skew, hy.skew, hz.skew, neg_mul_neg, neg_mul, ← mul_assoc, e1, neg_neg]

/-- the square of the product of three anticommuting skew matrices -/
lemma triple_sq {x y z : Matrix (Fin n) (Fin n) K} {a b c : K} (hx : Sk x a) (hy : Sk y b) (hz : Sk z c)
    (hxy : AC x y) (hxz : AC x z) (hyz : AC y z) (h1 : a * b * c = 1) : (x * y * z) * (x * y * z) = 1 := by
  have h : Commute z (x * y) := (aa hxz hyz).symm
  have h' : z * (x * y) = x * y * z := h
  have hyx : y * x = -(x * y) := by
    unfold AC at hxy
    rw [hxy, neg_neg]
  calc (x * y * z) * (x * y * z) = x * y * (z * (x * y)) * z := by noncomm_ring
    _ = x * (y * x) * y * (z * z) := by rw [h']; noncomm_ring
    _ = -((x * x) * (y * y) * (z * z)) := by rw [hyx]; noncomm_ring
    _ = (a * b * c) • (1 : Matrix (Fin n) (Fin n) K) := by
      rw [hx.sq, hy.sq, hz.sq]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
      module
    _ = 1 := by rw [h1, one_smul]

lemma isUnit_det_of_sq {x : Matrix (Fin n) (Fin n) K} {a : K} (hx : Sk x a) (ha : a ≠ 0) : IsUnit x.det := by
  have h := congrArg Matrix.det hx.sq
  rw [det_mul, det_smul, det_one, mul_one] at h
  exact isUnit_of_mul_isUnit_left (h ▸ (IsUnit.mk0 _ (pow_ne_zero _ (neg_ne_zero.2 ha))))

/-- an idempotent is halved by an involution that commutes with it and is conjugate to its negative -/
lemma half_rank (h2 : (2 : K) ≠ 0) {M A x : Matrix (Fin n) (Fin n) K} (hM : M * M = M) (hA : A * A = 1)
    (hMA : Commute M A) (hx : IsUnit x.det) (hxM : Commute x M) (hxA : AC x A) :
    M.rank = 2 * (M * ((1 / 2 : K) • (1 + A))).rank := by
  have hMA' : M * A = A * M := hMA
  have hxM' : x * M = M * x := hxM
  have hxA' : x * A = -(A * x) := hxA
  have h12 : (1 / 2 : K) + 1 / 2 = 1 := by rw [← two_mul, mul_one_div_cancel h2]
  obtain ⟨P, hP⟩ : ∃ P, P = M * ((1 / 2 : K) • (1 + A)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = M * ((1 / 2 : K) • (1 - A)) := ⟨_, rfl⟩
  have hPQ : P + Q = M := by
    rw [hP, hQ, ← mul_add, ← smul_add, add_add_sub_cancel, smul_add, ← add_smul, h12, one_smul, mul_one]
  have hxP : x * P = Q * x := by
    rw [hP, hQ, ← mul_assoc, hxM', mul_assoc, mul_assoc, mul_smul_comm, smul_mul_assoc, mul_add, sub_mul, hxA', mul_one,
      one_mul, sub_eq_add_neg]
  have r1 : P.rank = Q.rank := by
    rw [← rank_mul_eq_right_of_isUnit_det x P hx, hxP, rank_mul_eq_left_of_isUnit_det x Q hx]
  have q4 : ∀ X Y : Matrix (Fin n) (Fin n) K, Commute M X →
      (M * ((1 / 2 : K) • X)) * (M * ((1 / 2 : K) • Y)) = (1 / 2 * (1 / 2) : K) • (M * (X * Y)) := by
    intro X Y hX
    have hX' : M * X = X * M := hX
    rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    calc M * X * (M * Y) = M * (X * M) * Y := by noncomm_ring
      _ = (M * M) * (X * Y) := by rw [← hX']; noncomm_ring
      _ = M * (X * Y) := by rw [hM]
  have cP : Commute M (1 + A) := (Commute.one_right M).add_right hMA
  have cQ : Commute M (1 - A) := (Commute.one_right M).sub_right hMA
  have m1 : (1 + A) * (1 - A) = 0 := by
    calc (1 + A) * (1 - A) = 1 - A * A := by noncomm_ring
      _ = 0 := by rw [hA, sub_self]
  have m2 : (1 - A) * (1 + A) = 0 := by
    calc (1 - A) * (1 + A) = 1 - A * A := by noncomm_ring
      _ = 0 := by rw [hA, sub_self]
  have hPQ0 : P * Q = 0 := by rw [hP, hQ, q4 _ _ cP, m1, mul_zero, smul_zero]
  have hQP0 : Q * P = 0 := by rw [hP, hQ, q4 _ _ cQ, m2, mul_zero, smul_zero]
  have hMP : M * P = P := by rw [hP, ← mul_assoc, hM]
  have hMQ : M * Q = Q := by rw [hQ, ← mul_assoc, hM]
  have hPP : P * P = P := by
    calc P * P = (P + Q) * P := by rw [add_mul, hQP0, add_zero]
      _ = P := by rw [hPQ, hMP]
  have hQQ : Q * Q = Q := by
    calc Q * Q = (P + Q) * Q := by rw [add_mul, hPQ0, zero_add]
      _ = Q := by rw [hPQ, hMQ]
  -- the images
  have hsup : LinearMap.range P.mulVecLin ⊔ LinearMap.range Q.mulVecLin = LinearMap.range M.mulVecLin := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rintro _ ⟨v, rfl⟩
        refine ⟨P *ᵥ v, ?_⟩
        show M *ᵥ (P *ᵥ v) = P *ᵥ v
        rw [mulVec_mulVec, hMP]
      · rintro _ ⟨v, rfl⟩
        refine ⟨Q *ᵥ v, ?_⟩
        show M *ᵥ (Q *ᵥ v) = Q *ᵥ v
        rw [mulVec_mulVec, hMQ]
    · rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_sup]
      refine ⟨P *ᵥ v, ⟨v, rfl⟩, Q *ᵥ v, ⟨v, rfl⟩, ?_⟩
      show P *ᵥ v + Q *ᵥ v = M *ᵥ v
      rw [← add_mulVec, hPQ]
  have hinf : LinearMap.range P.mulVecLin ⊓ LinearMap.range Q.mulVecLin = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := Submodule.mem_inf.1 hv
    have ha' : P *ᵥ a = v := ha
    have hb' : Q *ᵥ b = v := hb
    have h1 : P *ᵥ v = v := by rw [← ha', mulVec_mulVec, hPP]
    have h2 : P *ᵥ v = 0 := by rw [← hb', mulVec_mulVec, hPQ0, zero_mulVec]
    rw [Submodule.mem_bot, ← h1, h2]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range P.mulVecLin) (LinearMap.range Q.mulVecLin)
  rw [hsup, hinf, finrank_bot, add_zero] at h
  have h' : M.rank = P.rank + Q.rank := h
  rw [h', ← r1, ← hP, two_mul]

/-- the symmetric idempotent of rank `n / 8` -/
theorem exists_idem (h2 : (2 : K) ≠ 0)
    (univ : ∀ a b c : K, a ≠ 0 → b ≠ 0 → c ≠ 0 → ∃ s t : K, a * s ^ 2 + b * t ^ 2 = c)
    (N : Fin 6 → Matrix (Fin n) (Fin n) K) (a : Fin 6 → K) (ha : ∀ i, a i ≠ 0) (hN : ∀ i, Sk (N i) (a i))
    (hac : ∀ i j, i ≠ j → AC (N i) (N j)) :
    ∃ E : Matrix (Fin n) (Fin n) K, Eᵀ = E ∧ E * E = E ∧ 8 * E.rank = n ∧
      ∀ Z, (∀ i, Commute Z (N i)) → Commute Z E := by
  have i0 := ha 0
  have i1 := ha 1
  have i2 := ha 2
  have i3 := ha 3
  have i4 := ha 4
  have i5 := ha 5
  have ac01 : AC (N 0) (N 1) := hac 0 1 (by decide)
  have ac02 : AC (N 0) (N 2) := hac 0 2 (by decide)
  have ac03 : AC (N 0) (N 3) := hac 0 3 (by decide)
  have ac04 : AC (N 0) (N 4) := hac 0 4 (by decide)
  have ac05 : AC (N 0) (N 5) := hac 0 5 (by decide)
  have ac12 : AC (N 1) (N 2) := hac 1 2 (by decide)
  have ac13 : AC (N 1) (N 3) := hac 1 3 (by decide)
  have ac14 : AC (N 1) (N 4) := hac 1 4 (by decide)
  have ac15 : AC (N 1) (N 5) := hac 1 5 (by decide)
  have ac23 : AC (N 2) (N 3) := hac 2 3 (by decide)
  have ac42 : AC (N 4) (N 2) := hac 4 2 (by decide)
  have ac43 : AC (N 4) (N 3) := hac 4 3 (by decide)
  have ac52 : AC (N 5) (N 2) := hac 5 2 (by decide)
  have ac53 : AC (N 5) (N 3) := hac 5 3 (by decide)
  have ac54 : AC (N 5) (N 4) := hac 5 4 (by decide)
  -- first rotation: `y2`, `y3` instead of `N 2`, `N 3`
  have c1 : (a 0 * a 1)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero i0 i1)
  obtain ⟨s1, t1, h1⟩ := univ (a 2) (a 3) _ i2 i3 c1
  obtain ⟨ky2, ky3, ac_y⟩ := rot (hN 2) (hN 3) ac23 h1
  have hy2 : ∃ y, y = s1 • N 2 + t1 • N 3 := ⟨_, rfl⟩
  have hy3 : ∃ y, y = (-(t1 * a 3)) • N 2 + (s1 * a 2) • N 3 := ⟨_, rfl⟩
  obtain ⟨y2, ey2⟩ := hy2
  obtain ⟨y3, ey3⟩ := hy3
  rw [← ey2] at ky2
  rw [← ey3] at ky3
  rw [← ey2, ← ey3] at ac_y
  have a0y2 : AC (N 0) y2 := by rw [ey2]; exact ac_comb _ _ ac02 ac03
  have a0y3 : AC (N 0) y3 := by rw [ey3]; exact ac_comb _ _ ac02 ac03
  have a1y2 : AC (N 1) y2 := by rw [ey2]; exact ac_comb _ _ ac12 ac13
  have a1y3 : AC (N 1) y3 := by rw [ey3]; exact ac_comb _ _ ac12 ac13
  have a4y2 : AC (N 4) y2 := by rw [ey2]; exact ac_comb _ _ ac42 ac43
  have a4y3 : AC (N 4) y3 := by rw [ey3]; exact ac_comb _ _ ac42 ac43
  have a5y2 : AC (N 5) y2 := by rw [ey2]; exact ac_comb _ _ ac52 ac53
  have a5y3 : AC (N 5) y3 := by rw [ey3]; exact ac_comb _ _ ac52 ac53
  -- second rotation: `z3`, `z4` instead of `y3`, `N 4`
  obtain ⟨b3, hb3⟩ : ∃ b, b = a 2 * a 3 * (a 0 * a 1)⁻¹ := ⟨_, rfl⟩
  have b3n : b3 ≠ 0 := by rw [hb3]; exact mul_ne_zero (mul_ne_zero i2 i3) c1
  rw [← hb3] at ky3
  have c2 : (a 0 * a 5)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero i0 i5)
  obtain ⟨s2, t2, h2'⟩ := univ b3 (a 4) _ b3n i4 c2
  obtain ⟨kz3, kz4, ac_z⟩ := rot ky3 (hN 4) a4y3.symm h2'
  obtain ⟨z3, ez3⟩ : ∃ z, z = s2 • y3 + t2 • N 4 := ⟨_, rfl⟩
  obtain ⟨z4, ez4⟩ : ∃ z, z = (-(t2 * a 4)) • y3 + (s2 * b3) • N 4 := ⟨_, rfl⟩
  rw [← ez3] at kz3
  rw [← ez4] at kz4
  rw [← ez3, ← ez4] at ac_z
  have a0z3 : AC (N 0) z3 := by rw [ez3]; exact ac_comb _ _ a0y3 ac04
  have a0z4 : AC (N 0) z4 := by rw [ez4]; exact ac_comb _ _ a0y3 ac04
  have a1z3 : AC (N 1) z3 := by rw [ez3]; exact ac_comb _ _ a1y3 ac14
  have a1z4 : AC (N 1) z4 := by rw [ez4]; exact ac_comb _ _ a1y3 ac14
  have a2z3 : AC y2 z3 := by rw [ez3]; exact ac_comb _ _ ac_y a4y2.symm
  have a2z4 : AC y2 z4 := by rw [ez4]; exact ac_comb _ _ ac_y a4y2.symm
  have a5z3 : AC (N 5) z3 := by rw [ez3]; exact ac_comb _ _ a5y3 ac54
  have a5z4 : AC (N 5) z4 := by rw [ez4]; exact ac_comb _ _ a5y3 ac54
  -- third: `g` in the span of `z3`, `N 5`
  obtain ⟨b4, hb4⟩ : ∃ b, b = b3 * a 4 * (a 0 * a 5)⁻¹ := ⟨_, rfl⟩
  have b4n : b4 ≠ 0 := by rw [hb4]; exact mul_ne_zero (mul_ne_zero b3n i4) c2
  rw [← hb4] at kz4
  have c3 : (a 1 * b4)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero i1 b4n)
  obtain ⟨s3, t3, h3⟩ := univ (a 0 * a 5)⁻¹ (a 5) _ c2 i5 c3
  obtain ⟨kg, -, -⟩ := rot kz3 (hN 5) a5z3.symm h3
  obtain ⟨g, eg⟩ : ∃ g, g = s3 • z3 + t3 • N 5 := ⟨_, rfl⟩
  rw [← eg] at kg
  have a0g : AC (N 0) g := by rw [eg]; exact ac_comb _ _ a0z3 ac05
  have a1g : AC (N 1) g := by rw [eg]; exact ac_comb _ _ a1z3 ac15
  have a2g : AC y2 g := by rw [eg]; exact ac_comb _ _ a2z3 a5y2.symm
  have a4g : AC z4 g := by rw [eg]; exact ac_comb _ _ ac_z.symm a5z4.symm
  have a35g : AC (z3 * N 5) g := by
    rw [eg]
    exact ac_comb _ _ (ac_left a5z3.symm) (ac_right a5z3.symm)
  -- the three products
  obtain ⟨A1, hA1⟩ : ∃ A, A = N 0 * N 1 * y2 := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A, A = N 0 * z3 * N 5 := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ A, A = N 1 * g * z4 := ⟨_, rfl⟩
  have sq1 : A1 * A1 = 1 := by
    rw [hA1]
    exact triple_sq (hN 0) (hN 1) ky2 ac01 a0y2 a1y2 (mul_inv_cancel₀ (mul_ne_zero i0 i1))
  have sq2 : A2 * A2 = 1 := by
    rw [hA2]
    refine triple_sq (hN 0) kz3 (hN 5) a0z3 ac05 a5z3.symm ?_
    have h := mul_inv_cancel₀ (mul_ne_zero i0 i5)
    linear_combination h
  have sq3 : A3 * A3 = 1 := by
    rw [hA3]
    refine triple_sq (hN 1) kg kz4 a1g a1z4 a4g.symm ?_
    have h := mul_inv_cancel₀ (mul_ne_zero i1 b4n)
    linear_combination h
  have tr1 : A1ᵀ = A1 := by rw [hA1]; exact triple_symm (hN 0) (hN 1) ky2 ac01 a0y2 a1y2
  have tr2 : A2ᵀ = A2 := by rw [hA2]; exact triple_symm (hN 0) kz3 (hN 5) a0z3 ac05 a5z3.symm
  have tr3 : A3ᵀ = A3 := by rw [hA3]; exact triple_symm (hN 1) kg kz4 a1g a1z4 a4g.symm
  -- `N 0`, `N 1`, `N 5` and the products
  have self : ∀ x : Matrix (Fin n) (Fin n) K, Commute x x := fun x => Commute.refl x
  have n0A1 : Commute (N 0) A1 := by rw [hA1]; exact (caa (self _) ac01.symm a0y2.symm).symm
  have n0A2 : Commute (N 0) A2 := by rw [hA2]; exact (caa (self _) a0z3.symm ac05.symm).symm
  have n0A3 : AC (N 0) A3 := by rw [hA3]; exact (aaa ac01.symm a0g.symm a0z4.symm).symm
  have n1A1 : Commute (N 1) A1 := by rw [hA1]; exact (aca ac01 (self _) a1y2.symm).symm
  have n1A2 : AC (N 1) A2 := by rw [hA2]; exact (aaa ac01 a1z3.symm ac15.symm).symm
  have n1A3 : Commute (N 1) A3 := by rw [hA3]; exact (caa (self _) a1g.symm a1z4.symm).symm
  have n5A1 : AC (N 5) A1 := by rw [hA1]; exact (aaa ac05 ac15 a5y2.symm).symm
  have y2A2 : AC y2 A2 := by rw [hA2]; exact (aaa a0y2 a2z3.symm a5y2).symm
  have y2A3 : AC y2 A3 := by rw [hA3]; exact (aaa a1y2 a2g.symm a2z4.symm).symm
  have c12 : Commute A1 A2 := by
    rw [hA1]
    exact caa n0A2 n1A2 y2A2
  have c13 : Commute A1 A3 := by
    rw [hA1]
    exact aca n0A3 n1A3 y2A3
  have m35 : AC (z3 * N 5) A3 := by
    rw [hA3]
    refine (cac ?_ a35g.symm ?_).symm
    · exact (aa a1z3.symm ac15.symm).symm
    · exact (aa ac_z a5z4).symm
  have c23 : Commute A2 A3 := by
    rw [hA2, mul_assoc]
    exact aa n0A3 m35
  -- the idempotent
  have h4 : (1 / 2 : K) + 1 / 2 = 1 := by rw [← two_mul, mul_one_div_cancel h2]
  have idem : ∀ A : Matrix (Fin n) (Fin n) K, A * A = 1 →
      ((1 / 2 : K) • (1 + A)) * ((1 / 2 : K) • (1 + A)) = (1 / 2 : K) • (1 + A) := by
    intro A hA
    have e : (1 + A) * (1 + A) = (2 : K) • (1 + A) := by
      calc (1 + A) * (1 + A) = 1 + A + A + A * A := by noncomm_ring
        _ = (2 : K) • (1 + A) := by rw [hA]; module
    rw [smul_mul_assoc, mul_smul_comm, e, smul_smul, smul_smul]
    congr 1
    linear_combination (1 / 2 : K) * h4
  have cp : ∀ Z A : Matrix (Fin n) (Fin n) K, Commute Z A → Commute Z ((1 / 2 : K) • (1 + A)) :=
    fun Z A h => ((Commute.one_right Z).add_right h).smul_right _
  have trp : ∀ A : Matrix (Fin n) (Fin n) K, Aᵀ = A → ((1 / 2 : K) • (1 + A))ᵀ = (1 / 2 : K) • (1 + A) := by
    intro A h
    rw [transpose_smul, transpose_add, transpose_one, h]
  obtain ⟨F1, hF1⟩ : ∃ F, F = (1 / 2 : K) • (1 + A1) := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F, F = (1 / 2 : K) • (1 + A2) := ⟨_, rfl⟩
  obtain ⟨F3, hF3⟩ : ∃ F, F = (1 / 2 : K) • (1 + A3) := ⟨_, rfl⟩
  have d1 : F1 * F1 = F1 := by rw [hF1]; exact idem A1 sq1
  have d2 : F2 * F2 = F2 := by rw [hF2]; exact idem A2 sq2
  have d3 : F3 * F3 = F3 := by rw [hF3]; exact idem A3 sq3
  have cF1 : ∀ Z, Commute Z A1 → Commute Z F1 := fun Z h => by rw [hF1]; exact cp Z A1 h
  have cF2 : ∀ Z, Commute Z A2 → Commute Z F2 := fun Z h => by rw [hF2]; exact cp Z A2 h
  have cF3 : ∀ Z, Commute Z A3 → Commute Z F3 := fun Z h => by rw [hF3]; exact cp Z A3 h
  have f12 : Commute F1 F2 := cF2 _ (cF1 _ c12.symm).symm
  have f13 : Commute F1 F3 := cF3 _ (cF1 _ c13.symm).symm
  have f23 : Commute F2 F3 := cF3 _ (cF2 _ c23.symm).symm
  have mulidem : ∀ X Y : Matrix (Fin n) (Fin n) K, X * X = X → Y * Y = Y → Commute X Y → X * Y * (X * Y) = X * Y := by
    intro X Y hX hY h
    have h' : X * Y = Y * X := h
    calc X * Y * (X * Y) = X * (Y * X) * Y := by noncomm_ring
      _ = (X * X) * (Y * Y) := by rw [← h']; noncomm_ring
      _ = X * Y := by rw [hX, hY]
  have d12 : F1 * F2 * (F1 * F2) = F1 * F2 := mulidem _ _ d1 d2 f12
  have rk0 : (1 : Matrix (Fin n) (Fin n) K).rank = 2 * (1 * F1).rank := by
    rw [hF1]
    exact half_rank h2 (one_mul 1) sq1 (Commute.one_left _) (isUnit_det_of_sq (hN 5) i5) (Commute.one_right _) n5A1
  have rk1 : F1.rank = 2 * (F1 * F2).rank := by
    rw [hF2]
    exact half_rank h2 d1 sq2 (cF1 _ c12.symm).symm (isUnit_det_of_sq (hN 1) i1) (cF1 _ n1A1) n1A2
  have rk2 : (F1 * F2).rank = 2 * (F1 * F2 * F3).rank := by
    rw [hF3]
    exact half_rank h2 d12 sq3 ((cF1 _ c13.symm).symm.mul_left (cF2 _ c23.symm).symm)
      (isUnit_det_of_sq (hN 0) i0) ((cF1 _ n0A1).mul_right (cF2 _ n0A2)) n0A3
  refine ⟨F1 * F2 * F3, ?_, mulidem _ _ d12 d3 (f13.mul_left f23), ?_, ?_⟩
  · have t1 : F1ᵀ = F1 := by rw [hF1]; exact trp A1 tr1
    have t2 : F2ᵀ = F2 := by rw [hF2]; exact trp A2 tr2
    have t3 : F3ᵀ = F3 := by rw [hF3]; exact trp A3 tr3
    have e12 : F2 * F1 = F1 * F2 := f12.symm
    have e3 : F3 * (F1 * F2) = F1 * F2 * F3 := (f13.mul_left f23).symm
    rw [transpose_mul, transpose_mul, t1, t2, t3, e12, e3]
  · rw [rank_one, one_mul, Fintype.card_fin] at rk0
    omega
  · intro Z hZ
    have zy2 : Commute Z y2 := by rw [ey2]; exact comm_comb _ _ (hZ 2) (hZ 3)
    have zy3 : Commute Z y3 := by rw [ey3]; exact comm_comb _ _ (hZ 2) (hZ 3)
    have zz3 : Commute Z z3 := by rw [ez3]; exact comm_comb _ _ zy3 (hZ 4)
    have zz4 : Commute Z z4 := by rw [ez4]; exact comm_comb _ _ zy3 (hZ 4)
    have zg : Commute Z g := by rw [eg]; exact comm_comb _ _ zz3 (hZ 5)
    refine ((cF1 _ ?_).mul_right (cF2 _ ?_)).mul_right (cF3 _ ?_)
    · rw [hA1]; exact ((hZ 0).mul_right (hZ 1)).mul_right zy2
    · rw [hA2]; exact ((hZ 0).mul_right zz3).mul_right (hZ 5)
    · rw [hA3]; exact ((hZ 1).mul_right zg).mul_right zz4

end Mat

/-- a binary form over `ZMod p`, `p` odd, with nonzero coefficients represents everything -/
lemma binary_universal (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (a b c : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ s t : ZMod p, a * s ^ 2 + b * t ^ 2 = c := by
  obtain ⟨s, t, h⟩ := FiniteField.exists_root_sum_quadratic
    (f := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C 0)
    (g := Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C (-c))
    (Polynomial.degree_quadratic ha) (Polynomial.degree_quadratic hb)
    (by rw [ZMod.card]; exact hp.out.eq_two_or_odd.resolve_left hp2)
  refine ⟨s, t, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at h
  linear_combination h

end OD4.TwoP
