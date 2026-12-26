import OD4.TwoP.Alt
import OD4.TwoQ.FrameQ

/-!
# The core over `ZMod p` for a lattice with `p L^# ⊆ L ⊆ L^#`

Matrices of order `32 k` over `ZMod p`, `p` an odd prime (think of coordinates of the dual lattice `L^#`):

* `F`, `S` symmetric with `S F = 0` and `ker S = im F` (`F` is the Gram matrix of `L` in the dual basis and `S` is `p` times the
  Gram matrix of `L^#`, both modulo `p`);
* six anticommuting matrices `N i` with nonzero scalar squares, skew for both forms: `N F = - F Nᵀ`, `Nᵀ S = - S N`;
* `P`, `T` self-adjoint (`P F = F Pᵀ`, `Pᵀ S = S P`, the same for `T`), `P² = 0`, `ker P = im P`, `T² = u ≠ 0`, `T P = - P T`;
* `G` skew (`G F = - F Gᵀ`, `Gᵀ S = - S G`) with `G² = δ` and `G (T P) = - (T P) G`;
* `P`, `T`, `G` commute with the `N i`;
* a matrix `C` whose image is a Lagrangian for `S`: `Cᵀ S C = 0`, `ker (Cᵀ S) ⊆ im C`, and `N i C = C D i`.

`mat_coreQ`: if `k` is odd, then `δ` is a square.

Proof. `E` is the idempotent of rank `4 k` of `exists_idem2`; it satisfies `E F = F Eᵀ`, `Eᵀ S = S E`, `E C = C D`.
`U = im E`, `U' = im Eᵀ`, `H = U ∩ ker S = F U'`. With `c = dim (H ∩ ker P)`:
`dim P H = dim H - c` is divisible by 4 (the alternating form `x · T P F y` on `U'`, `alt_four` with `Gᵀ`);
`dim S P U = 2 k - c` is divisible by 4 (the alternating form `x · S P T y` on `U`, `alt_four` with `G`);
`L = U ∩ ker (Cᵀ S)` has `2 dim L = 4 k + dim H`, the form `x · S G y` is alternating on `L` and its radical there is mapped
to itself by `G`, so `dim L` is even and `dim H` is divisible by 4. Hence `2 k` is divisible by 4.
-/

open Matrix Module

namespace OD4.TwoQ

open OD4.TwoP

section Gen

variable {K : Type*} [Field K]

/-- a subspace that is mapped to itself by a map with the square `δ`, not a square, has even dimension -/
lemma even_of_sq {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (W : Submodule K V)
    (f : Module.End K V) (hW : ∀ v ∈ W, f v ∈ W) {δ : K} (hδ : ¬ IsSquare δ) (hf : ∀ v ∈ W, f (f v) = δ • v) :
    ∃ e, finrank K W = 2 * e := by
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    exact hδ ⟨0, by rw [mul_zero]⟩
  have rme : ∀ v : W, (((f.restrict hW) * (f.restrict hW)) v : V) = f (f v) := fun v => rfl
  have h : (f.restrict hW) * (f.restrict hW) = δ • (1 : Module.End K W) := by
    ext v
    rw [rme, hf v v.2]
    simp
  have hd := congrArg LinearMap.det h
  rw [map_mul, LinearMap.det_smul, map_one, mul_one] at hd
  rcases Nat.even_or_odd' (finrank K W) with ⟨m, hm | hm⟩
  · exact ⟨m, hm⟩
  · exfalso
    rw [hm] at hd
    have e : δ ^ (2 * m + 1) = δ ^ m * δ ^ m * δ := by ring
    have hm0 : δ ^ m ≠ 0 := pow_ne_zero _ hδ0
    refine hδ ⟨LinearMap.det (f.restrict hW) * (δ ^ m)⁻¹, ?_⟩
    have e2 : LinearMap.det (f.restrict hW) * (δ ^ m)⁻¹ * (LinearMap.det (f.restrict hW) * (δ ^ m)⁻¹) =
        (LinearMap.det (f.restrict hW) * LinearMap.det (f.restrict hW)) * ((δ ^ m)⁻¹ * (δ ^ m)⁻¹) := by ring
    have e3 : δ ^ m * δ ^ m * δ * ((δ ^ m)⁻¹ * (δ ^ m)⁻¹) =
        δ * ((δ ^ m * (δ ^ m)⁻¹) * (δ ^ m * (δ ^ m)⁻¹)) := by ring
    rw [e2, hd, e, e3, mul_inv_cancel₀ hm0, mul_one, mul_one]

variable {n : ℕ}

/-- the bilinear form `x · M y` -/
lemma formOf (M : Matrix (Fin n) (Fin n) K) :
    ∃ ω : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K, ∀ x y, ω x y = x ⬝ᵥ (M *ᵥ y) :=
  ⟨LinearMap.mk₂ K (fun x y => x ⬝ᵥ (M *ᵥ y))
    (fun x y z => by rw [add_dotProduct])
    (fun c x y => by rw [smul_dotProduct])
    (fun x y z => by rw [mulVec_add, dotProduct_add])
    (fun c x y => by rw [mulVec_smul, dotProduct_smul]), fun _ _ => rfl⟩

lemma dot_mulVec (M : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) : x ⬝ᵥ (M *ᵥ y) = (Mᵀ *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]

lemma mulVec_dot (M : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) : (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [dot_mulVec, transpose_transpose]

/-- the form of a skew matrix is alternating -/
lemma skew_self (h2 : (2 : K) ≠ 0) (M : Matrix (Fin n) (Fin n) K) (hM : Mᵀ = -M) (x : Fin n → K) :
    x ⬝ᵥ (M *ᵥ x) = 0 := by
  have e := dot_mulVec M x x
  rw [hM, neg_mulVec, neg_dotProduct] at e
  rw [dotProduct_comm (M *ᵥ x) x] at e
  have h : (2 : K) * (x ⬝ᵥ (M *ᵥ x)) = 0 := by linear_combination e
  exact (mul_eq_zero.1 h).resolve_left h2

end Gen

theorem mat_coreQ (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) {k : ℕ} (hk : Odd k)
    (N : Fin 6 → Matrix (Fin (32 * k)) (Fin (32 * k)) (ZMod p)) (a : Fin 6 → ZMod p) (ha : ∀ i, a i ≠ 0)
    (hN : ∀ i, N i * N i = (-(a i)) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) (ZMod p)))
    (hac : ∀ i j, i ≠ j → AC (N i) (N j))
    (F S P T G C : Matrix (Fin (32 * k)) (Fin (32 * k)) (ZMod p))
    (hφ : Fᵀ = F) (hψ : Sᵀ = S) (hψφ : S * F = 0)
    (ex : ∀ x, S *ᵥ x = 0 → ∃ y, F *ᵥ y = x)
    (Nφ : ∀ i, N i * F = -(F * (N i)ᵀ)) (Nψ : ∀ i, (N i)ᵀ * S = -(S * N i))
    (cπ : ∀ i, Commute P (N i)) (ct : ∀ i, Commute T (N i)) (cg : ∀ i, Commute G (N i))
    (πφ : P * F = F * Pᵀ) (πψ : Pᵀ * S = S * P) (tφ : T * F = F * Tᵀ) (tψ : Tᵀ * S = S * T)
    (gφ : G * F = -(F * Gᵀ)) (gψ : Gᵀ * S = -(S * G))
    (hππ : P * P = 0) (kπ : ∀ y, P *ᵥ y = 0 → ∃ z, P *ᵥ z = y)
    (u : ZMod p) (hu : u ≠ 0) (htt : T * T = u • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) (ZMod p)))
    (htπ : AC T P)
    (δ : ZMod p) (hgg : G * G = δ • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) (ZMod p))) (hgτ : AC G (T * P))
    (hC0 : Cᵀ * S * C = 0) (hC1 : ∀ x, (Cᵀ * S) *ᵥ x = 0 → ∃ z, C *ᵥ z = x)
    (hCN : ∀ i, ∃ D, N i * C = C * D) : IsSquare δ := by
  by_contra hδ
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h')
  have hTP : T * P = -(P * T) := htπ
  have hPT : P * T = -(T * P) := by rw [hTP, neg_neg]
  have hG1 : G * (T * P) = -(T * P * G) := hgτ
  -- the idempotent
  have hP : ∃ E : Matrix (Fin (32 * k)) (Fin (32 * k)) (ZMod p), E * E = E ∧ 8 * E.rank = 32 * k ∧
      (∀ Z, (∀ i, Commute Z (N i)) → Commute Z E) ∧
      (E * F = F * Eᵀ ∧ Eᵀ * S = S * E ∧ ∃ D, E * C = C * D) := by
    refine exists_idem2 h2 (fun a b c ha hb _ => binary_universal p hp2 a b c ha hb) N a ha hN hac
      (fun x x' => x * F = F * x' ∧ x' * S = S * x ∧ ∃ D, x * C = C * D) ?_ ?_ ?_ ?_ ?_
    · exact ⟨by rw [one_mul, mul_one], by rw [one_mul, mul_one], 1, by rw [one_mul, mul_one]⟩
    · rintro x x' y y' ⟨h1, h3, D, h4⟩ ⟨h5, h6, D', h7⟩
      exact ⟨by rw [add_mul, mul_add, h1, h5], by rw [add_mul, mul_add, h3, h6], D + D',
        by rw [add_mul, mul_add, h4, h7]⟩
    · rintro c x x' ⟨h1, h3, D, h4⟩
      exact ⟨by rw [smul_mul_assoc, mul_smul_comm, h1], by rw [smul_mul_assoc, mul_smul_comm, h3], c • D,
        by rw [smul_mul_assoc, mul_smul_comm, h4]⟩
    · rintro x x' y y' ⟨h1, h3, D, h4⟩ ⟨h5, h6, D', h7⟩
      refine ⟨?_, ?_, D * D', ?_⟩
      · rw [mul_assoc x y F, h5, ← mul_assoc x F y', h1, mul_assoc F x' y']
      · rw [mul_assoc x' y' S, h6, ← mul_assoc x' S y, h3, mul_assoc S x y]
      · rw [mul_assoc x y C, h7, ← mul_assoc x C D', h4, mul_assoc C D D']
    · intro i
      obtain ⟨D, hD⟩ := hCN i
      exact ⟨by rw [Nφ i, mul_neg], by rw [neg_mul, Nψ i, neg_neg], D, hD⟩
  obtain ⟨E, hEE, hrk, hEc, hE1, hE2, D0, hE3⟩ := hP
  have hEE' : Eᵀ * Eᵀ = Eᵀ := by rw [← transpose_mul, hEE]
  have cP : P * E = E * P := hEc P cπ
  have cT : T * E = E * T := hEc T ct
  have cG : G * E = E * G := hEc G cg
  have cG' : Eᵀ * Gᵀ = Gᵀ * Eᵀ := by rw [← transpose_mul, ← transpose_mul, cG]
  have mv : ∀ (A B : Matrix (Fin (32 * k)) (Fin (32 * k)) (ZMod p)) (v : Fin (32 * k) → ZMod p),
      A *ᵥ (B *ᵥ v) = (A * B) *ᵥ v := fun A B v => by rw [mulVec_mulVec]
  have mk : ∀ (A : Matrix (Fin (32 * k)) (Fin (32 * k)) (ZMod p)) (x : Fin (32 * k) → ZMod p),
      x ∈ LinearMap.ker A.mulVecLin ↔ A *ᵥ x = 0 :=
    fun A x => ⟨fun h => LinearMap.mem_ker.1 h, fun h => LinearMap.mem_ker.2 h⟩
  have mm : ∀ (A : Matrix (Fin (32 * k)) (Fin (32 * k)) (ZMod p))
      (W : Submodule (ZMod p) (Fin (32 * k) → ZMod p)) (y : Fin (32 * k) → ZMod p),
      y ∈ W.map A.mulVecLin ↔ ∃ x ∈ W, A *ᵥ x = y :=
    fun A W y => ⟨fun h => Submodule.mem_map.1 h, fun h => Submodule.mem_map.2 h⟩
  have sE : ∀ A : Matrix (Fin (32 * k)) (Fin (32 * k)) (ZMod p), A * E = E * A → ∀ v,
      E *ᵥ (A *ᵥ v) = A *ᵥ (E *ᵥ v) := fun A h v => by rw [mv, mv, h]
  have vE1 : ∀ v, E *ᵥ (F *ᵥ v) = F *ᵥ (Eᵀ *ᵥ v) := fun v => by rw [mv, mv, hE1]
  have vE2 : ∀ v, Eᵀ *ᵥ (S *ᵥ v) = S *ᵥ (E *ᵥ v) := fun v => by rw [mv, mv, hE2]
  -- the two spaces
  obtain ⟨U, hU⟩ : ∃ U, U = LinearMap.range E.mulVecLin := ⟨_, rfl⟩
  obtain ⟨U', hU'⟩ : ∃ U', U' = LinearMap.range Eᵀ.mulVecLin := ⟨_, rfl⟩
  have memU : ∀ x, x ∈ U ↔ E *ᵥ x = x := by
    intro x
    rw [hU]
    constructor
    · rintro ⟨v, rfl⟩
      show E *ᵥ (E *ᵥ v) = E *ᵥ v
      rw [mulVec_mulVec, hEE]
    · intro h
      exact ⟨x, h⟩
  have memU' : ∀ x, x ∈ U' ↔ Eᵀ *ᵥ x = x := by
    intro x
    rw [hU']
    constructor
    · rintro ⟨v, rfl⟩
      show Eᵀ *ᵥ (Eᵀ *ᵥ v) = Eᵀ *ᵥ v
      rw [mulVec_mulVec, hEE']
    · intro h
      exact ⟨x, h⟩
  have dimU : finrank (ZMod p) U = 4 * k := by
    have h : finrank (ZMod p) U = E.rank := by rw [hU]; rfl
    omega
  have gg : ∀ v : Fin (32 * k) → ZMod p, G *ᵥ (G *ᵥ v) = δ • v := fun v => by
    rw [mv, hgg, smul_mulVec, one_mulVec]
  have ggT : Gᵀ * Gᵀ = δ • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) (ZMod p)) := by
    rw [← transpose_mul, hgg, transpose_smul, transpose_one]
  have gg' : ∀ v : Fin (32 * k) → ZMod p, Gᵀ *ᵥ (Gᵀ *ᵥ v) = δ • v := fun v => by
    rw [mv, ggT, smul_mulVec, one_mulVec]
  -- first form: `x · (S P T) y` on `U`
  have sk2 : (S * P * T)ᵀ = -(S * P * T) := by
    calc (S * P * T)ᵀ = Tᵀ * (Pᵀ * S) := by rw [transpose_mul, transpose_mul, hψ]
      _ = (Tᵀ * S) * P := by rw [πψ]; noncomm_ring
      _ = S * (T * P) := by rw [tψ]; noncomm_ring
      _ = -(S * P * T) := by rw [hTP]; noncomm_ring
  have m2 : Gᵀ * (S * P * T) = S * P * T * G := by
    calc Gᵀ * (S * P * T) = (Gᵀ * S) * (P * T) := by noncomm_ring
      _ = -(S * (G * (P * T))) := by rw [gψ]; noncomm_ring
      _ = S * (G * (T * P)) := by rw [hPT]; noncomm_ring
      _ = -(S * (T * P) * G) := by rw [hG1]; noncomm_ring
      _ = S * P * T * G := by rw [hTP]; noncomm_ring
  have k2 : S * P * T = -(Tᵀ * (S * P)) := by
    calc S * P * T = S * (P * T) := by noncomm_ring
      _ = -((S * T) * P) := by rw [hPT]; noncomm_ring
      _ = -(Tᵀ * (S * P)) := by rw [← tψ]; noncomm_ring
  have tt' : Tᵀ * Tᵀ = u • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) (ZMod p)) := by
    rw [← transpose_mul, htt, transpose_smul, transpose_one]
  have eM2 : Eᵀ * (S * P * T) = S * P * T * E := by
    calc Eᵀ * (S * P * T) = (Eᵀ * S) * P * T := by noncomm_ring
      _ = S * (E * P) * T := by rw [hE2]; noncomm_ring
      _ = S * P * (E * T) := by rw [← cP]; noncomm_ring
      _ = S * P * T * E := by rw [← cT]; noncomm_ring
  obtain ⟨w2, hw2⟩ := formOf (S * P * T)
  have alt2 : ∀ x, w2 x x = 0 := fun x => by
    rw [hw2]
    exact skew_self h2 _ sk2 x
  have gU : ∀ v ∈ U, G *ᵥ v ∈ U := by
    intro v hv
    rw [memU] at hv ⊢
    rw [sE G cG, hv]
  obtain ⟨r2, hr2⟩ := alt_four h2 alt2 hδ (fun v => G *ᵥ v) (finrank (ZMod p) U) U le_rfl gU
    (fun v _ w _ => by
      calc w2 (G *ᵥ v) w = (G *ᵥ v) ⬝ᵥ ((S * P * T) *ᵥ w) := hw2 _ _
        _ = v ⬝ᵥ (Gᵀ *ᵥ ((S * P * T) *ᵥ w)) := mulVec_dot _ _ _
        _ = v ⬝ᵥ ((S * P * T) *ᵥ (G *ᵥ w)) := by rw [mv, mv, m2]
        _ = w2 v (G *ᵥ w) := (hw2 _ _).symm)
    (fun v _ w _ => by
      show w2 (G *ᵥ (G *ᵥ v)) w = δ * w2 v w
      rw [gg, map_smul, LinearMap.smul_apply, smul_eq_mul])
  have rad2 : rad w2 U = U ⊓ LinearMap.ker (S * P).mulVecLin := by
    ext v
    rw [mem_rad, Submodule.mem_inf, mk]
    constructor
    · rintro ⟨hv, h⟩
      refine ⟨hv, ?_⟩
      have hv' := (memU v).1 hv
      have z : (S * P * T) *ᵥ v = 0 := by
        apply dotProduct_eq_zero
        intro w0
        have h1 := h (E *ᵥ w0) ((memU _).2 (by rw [mv E E, hEE]))
        rw [hw2, dot_mulVec, sk2, neg_mulVec, neg_dotProduct, neg_eq_zero, dot_mulVec, mv, eM2,
          ← mv (S * P * T) E v, hv'] at h1
        exact h1
      have z2 : Tᵀ *ᵥ ((S * P) *ᵥ v) = 0 := by
        rw [k2, neg_mulVec, neg_eq_zero, ← mv Tᵀ (S * P) v] at z
        exact z
      have z3 : Tᵀ *ᵥ (Tᵀ *ᵥ ((S * P) *ᵥ v)) = 0 := by rw [z2, mulVec_zero]
      rw [mv Tᵀ Tᵀ, tt', smul_mulVec, one_mulVec] at z3
      exact (smul_eq_zero.1 z3).resolve_left hu
    · rintro ⟨hv, h⟩
      refine ⟨hv, fun w _ => ?_⟩
      rw [hw2, dot_mulVec, sk2, neg_mulVec, k2, neg_mulVec, neg_neg, ← mv Tᵀ (S * P) v, h, mulVec_zero,
        zero_dotProduct]
  have d2 := finrank_map_ker (S * P).mulVecLin U
  rw [← rad2] at d2
  -- second form: `x · (T P F) y` on `U'`
  have sk1 : (T * P * F)ᵀ = -(T * P * F) := by
    calc (T * P * F)ᵀ = F * (Pᵀ * Tᵀ) := by rw [transpose_mul, transpose_mul, hφ]
      _ = (F * Pᵀ) * Tᵀ := by noncomm_ring
      _ = P * (F * Tᵀ) := by rw [← πφ]; noncomm_ring
      _ = P * (T * F) := by rw [tφ]
      _ = -(T * P * F) := by rw [hTP]; noncomm_ring
  have m1 : G * (T * P * F) = T * P * F * Gᵀ := by
    calc G * (T * P * F) = (G * (T * P)) * F := by noncomm_ring
      _ = -(T * P * (G * F)) := by rw [hG1]; noncomm_ring
      _ = T * P * F * Gᵀ := by rw [gφ]; noncomm_ring
  have eM1 : E * (T * P * F) = T * P * F * Eᵀ := by
    calc E * (T * P * F) = (E * T) * P * F := by noncomm_ring
      _ = T * (E * P) * F := by rw [← cT]; noncomm_ring
      _ = T * P * (E * F) := by rw [← cP]; noncomm_ring
      _ = T * P * F * Eᵀ := by rw [hE1]; noncomm_ring
  obtain ⟨w1, hw1⟩ := formOf (T * P * F)
  have alt1 : ∀ x, w1 x x = 0 := fun x => by
    rw [hw1]
    exact skew_self h2 _ sk1 x
  have gU' : ∀ v ∈ U', Gᵀ *ᵥ v ∈ U' := by
    intro v hv
    rw [memU'] at hv ⊢
    rw [mv, cG', ← mv Gᵀ Eᵀ v, hv]
  obtain ⟨r1, hr1⟩ := alt_four h2 alt1 hδ (fun v => Gᵀ *ᵥ v) (finrank (ZMod p) U') U' le_rfl gU'
    (fun v _ w _ => by
      calc w1 (Gᵀ *ᵥ v) w = (Gᵀ *ᵥ v) ⬝ᵥ ((T * P * F) *ᵥ w) := hw1 _ _
        _ = v ⬝ᵥ (G *ᵥ ((T * P * F) *ᵥ w)) := by rw [mulVec_dot, transpose_transpose]
        _ = v ⬝ᵥ ((T * P * F) *ᵥ (Gᵀ *ᵥ w)) := by rw [mv, mv, m1]
        _ = w1 v (Gᵀ *ᵥ w) := (hw1 _ _).symm)
    (fun v _ w _ => by
      show w1 (Gᵀ *ᵥ (Gᵀ *ᵥ v)) w = δ * w1 v w
      rw [gg', map_smul, LinearMap.smul_apply, smul_eq_mul])
  have rad1 : rad w1 U' = U' ⊓ LinearMap.ker (P * F).mulVecLin := by
    ext v
    rw [mem_rad, Submodule.mem_inf, mk]
    constructor
    · rintro ⟨hv, h⟩
      refine ⟨hv, ?_⟩
      have hv' := (memU' v).1 hv
      have z : (T * P * F) *ᵥ v = 0 := by
        apply dotProduct_eq_zero
        intro w0
        have h1 := h (Eᵀ *ᵥ w0) ((memU' _).2 (by rw [mv Eᵀ Eᵀ, hEE']))
        rw [hw1, dot_mulVec, sk1, neg_mulVec, neg_dotProduct, neg_eq_zero, dot_mulVec, transpose_transpose,
          mv, eM1, ← mv (T * P * F) Eᵀ v, hv'] at h1
        exact h1
      have z2 : T *ᵥ ((P * F) *ᵥ v) = 0 := by
        rw [mv, ← mul_assoc]
        exact z
      have z3 : T *ᵥ (T *ᵥ ((P * F) *ᵥ v)) = 0 := by rw [z2, mulVec_zero]
      rw [mv T T, htt, smul_mulVec, one_mulVec] at z3
      exact (smul_eq_zero.1 z3).resolve_left hu
    · rintro ⟨hv, h⟩
      refine ⟨hv, fun w _ => ?_⟩
      have z : (T * P * F) *ᵥ v = 0 := by
        rw [mul_assoc, ← mv T (P * F) v, h, mulVec_zero]
      rw [hw1, dot_mulVec, sk1, neg_mulVec, z, neg_zero, zero_dotProduct]
  have d1 := finrank_map_ker (P * F).mulVecLin U'
  rw [← rad1] at d1
  -- `H = U ∩ ker S`
  obtain ⟨H, hH⟩ : ∃ H, H = U ⊓ LinearMap.ker S.mulVecLin := ⟨_, rfl⟩
  have memH : ∀ x, x ∈ H ↔ E *ᵥ x = x ∧ S *ᵥ x = 0 := by
    intro x
    rw [hH, Submodule.mem_inf, memU, mk]
  have e1 : U'.map (P * F).mulVecLin = H.map P.mulVecLin := by
    ext y
    rw [mm, mm]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨F *ᵥ x, (memH _).2 ⟨?_, ?_⟩, by rw [mv]⟩
      · rw [vE1, (memU' x).1 hx]
      · rw [mv, hψφ, zero_mulVec]
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hx1, hx2⟩ := (memH x).1 hx
      obtain ⟨a0, ha0⟩ := ex x hx2
      refine ⟨Eᵀ *ᵥ a0, (memU' _).2 (by rw [mv Eᵀ Eᵀ, hEE']), ?_⟩
      rw [← mv P F, ← vE1, ha0, hx1]
  rw [e1] at d1
  have a1 := finrank_map_ker P.mulVecLin H
  have e2 : U.map P.mulVecLin = U ⊓ LinearMap.ker P.mulVecLin := by
    ext y
    rw [mm, Submodule.mem_inf, mk, memU]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by rw [sE P cP, (memU x).1 hx], by rw [mv, hππ, zero_mulVec]⟩
    · rintro ⟨hy1, hy2⟩
      obtain ⟨z, hz⟩ := kπ y hy2
      refine ⟨E *ᵥ z, (memU _).2 (by rw [mv E E, hEE]), ?_⟩
      rw [← sE P cP, hz, hy1]
  have b1 := finrank_map_ker P.mulVecLin U
  rw [← e2] at b1
  have e3 : U.map (S * P).mulVecLin = (U.map P.mulVecLin).map S.mulVecLin := by
    ext y
    rw [mm, mm]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨P *ᵥ x, (mm _ _ _).2 ⟨x, hx, rfl⟩, by rw [mv]⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (mm _ _ _).1 hz
      exact ⟨x, hx, by rw [mv]⟩
  have c1 := finrank_map_ker S.mulVecLin (U.map P.mulVecLin)
  have e4 : U.map P.mulVecLin ⊓ LinearMap.ker S.mulVecLin = H ⊓ LinearMap.ker P.mulVecLin := by
    ext y
    rw [e2, hH]
    simp only [Submodule.mem_inf]
    tauto
  rw [← e3, e4] at c1
  -- the Lagrangian
  obtain ⟨L, hL⟩ : ∃ L, L = U ⊓ LinearMap.ker (Cᵀ * S).mulVecLin := ⟨_, rfl⟩
  have memL : ∀ x, x ∈ L ↔ E *ᵥ x = x ∧ (Cᵀ * S) *ᵥ x = 0 := by
    intro x
    rw [hL, Submodule.mem_inf, memU, mk]
  have ECL : ∀ z, E *ᵥ (C *ᵥ z) ∈ L := by
    intro z
    refine (memL _).2 ⟨by rw [mv E E, hEE], ?_⟩
    rw [mv E C z, hE3, ← mv C D0 z, mv (Cᵀ * S) C, hC0, zero_mulVec]
  have HL : H ≤ L := by
    intro x hx
    obtain ⟨h1, h3⟩ := (memH x).1 hx
    exact (memL x).2 ⟨h1, by rw [← mv Cᵀ S x, h3, mulVec_zero]⟩
  have LC : ∀ x ∈ L, ∃ z, E *ᵥ (C *ᵥ z) = x := by
    intro x hx
    obtain ⟨h1, h3⟩ := (memL x).1 hx
    obtain ⟨z, hz⟩ := hC1 x h3
    exact ⟨z, by rw [hz, h1]⟩
  have iso : ∀ x ∈ L, ∀ y ∈ L, x ⬝ᵥ (S *ᵥ y) = 0 := by
    intro x hx y hy
    obtain ⟨h1, h3⟩ := (memL y).1 hy
    obtain ⟨z, hz⟩ := hC1 x ((memL x).1 hx).2
    rw [← hz, mulVec_dot, mv, h3, dotProduct_zero]
  have tC : (Cᵀ * S)ᵀ = S * C := by rw [transpose_mul, transpose_transpose, hψ]
  have so : ∀ z, E *ᵥ z = z → (∀ y ∈ L, z ⬝ᵥ (S *ᵥ y) = 0) → z ∈ L := by
    intro z hz h
    refine (memL z).2 ⟨hz, ?_⟩
    apply dotProduct_eq_zero
    intro w0
    rw [mulVec_dot, tC, ← mv S C w0]
    have h1 := h _ (ECL w0)
    rw [← vE2, dot_mulVec, transpose_transpose, hz] at h1
    exact h1
  have rk1 : U.map (Cᵀ * S).mulVecLin = LinearMap.range (Cᵀ * S * E).mulVecLin := by
    ext y
    rw [mm]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, ?_⟩
      show (Cᵀ * S * E) *ᵥ x = (Cᵀ * S) *ᵥ x
      rw [← mv (Cᵀ * S) E x, (memU x).1 hx]
    · rintro ⟨x, rfl⟩
      refine ⟨E *ᵥ x, (memU _).2 (by rw [mv E E, hEE]), ?_⟩
      show (Cᵀ * S) *ᵥ (E *ᵥ x) = (Cᵀ * S * E) *ᵥ x
      rw [mv]
  have tr : (S * E * C)ᵀ = Cᵀ * S * E := by
    rw [transpose_mul, transpose_mul, hψ, hE2, mul_assoc]
  have rk3 : LinearMap.range (S * E * C).mulVecLin = L.map S.mulVecLin := by
    ext y
    rw [mm]
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨E *ᵥ (C *ᵥ z), ECL z, ?_⟩
      show S *ᵥ (E *ᵥ (C *ᵥ z)) = (S * E * C) *ᵥ z
      rw [mv E C z, mv S (E * C) z, ← mul_assoc]
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hz⟩ := LC x hx
      refine ⟨z, ?_⟩
      show (S * E * C) *ᵥ z = S *ᵥ x
      rw [← hz, mv E C z, mv S (E * C) z, ← mul_assoc]
  have l1 := finrank_map_ker (Cᵀ * S).mulVecLin U
  rw [← hL] at l1
  have l2 : finrank (ZMod p) (U.map (Cᵀ * S).mulVecLin) = finrank (ZMod p) (L.map S.mulVecLin) := by
    rw [rk1, ← rk3]
    show (Cᵀ * S * E).rank = (S * E * C).rank
    rw [← tr, rank_transpose]
  have l3 := finrank_map_ker S.mulVecLin L
  have e5 : L ⊓ LinearMap.ker S.mulVecLin = H := by
    apply le_antisymm
    · intro x hx
      obtain ⟨h1, h3⟩ := Submodule.mem_inf.1 hx
      exact (memH x).2 ⟨((memL x).1 h1).1, (mk _ _).1 h3⟩
    · intro x hx
      exact Submodule.mem_inf.2 ⟨HL hx, (mk _ _).2 ((memH x).1 hx).2⟩
  rw [e5] at l3
  -- third form: `x · (S G) y` on `L`
  have sk3 : (S * G)ᵀ = -(S * G) := by rw [transpose_mul, hψ, gψ]
  obtain ⟨w3, hw3⟩ := formOf (S * G)
  have alt3 : ∀ x, w3 x x = 0 := fun x => by
    rw [hw3]
    exact skew_self h2 _ sk3 x
  obtain ⟨r3, hr3⟩ := alt_even alt3 (finrank (ZMod p) L) L le_rfl
  have radG : ∀ v ∈ rad w3 L, G.mulVecLin v ∈ rad w3 L := by
    intro v hv
    show G *ᵥ v ∈ rad w3 L
    obtain ⟨hvL, hv0⟩ := mem_rad.1 hv
    have hvE := ((memL v).1 hvL).1
    have key : ∀ y, (G *ᵥ v) ⬝ᵥ (S *ᵥ y) = -(v ⬝ᵥ ((S * G) *ᵥ y)) := by
      intro y
      rw [mulVec_dot, mv, gψ, neg_mulVec, dotProduct_neg]
    have hGL : G *ᵥ v ∈ L := by
      refine so _ (by rw [sE G cG, hvE]) (fun y hy => ?_)
      rw [key, ← hw3, hv0 y hy, neg_zero]
    refine mem_rad.2 ⟨hGL, fun y hy => ?_⟩
    rw [hw3, ← mv S G y, key, ← mv S G (G *ᵥ y), gg, mulVec_smul, dotProduct_smul, iso v hvL y hy, smul_zero,
      neg_zero]
  obtain ⟨e0, he0⟩ := even_of_sq (rad w3 L) G.mulVecLin radG hδ (fun v _ => gg v)
  obtain ⟨j, hj⟩ := hk
  omega

end OD4.TwoQ
