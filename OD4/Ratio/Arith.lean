import Mathlib
import OD4.Pairs.Arith

/-!
# The arithmetic of two weights with ratio 2

From `P Pᵀ = diag(s)` with `s 0 * s 1` twice a square: after a permutation
`s = (g c' x², 2 g c' y², g e' z², 2 g e' w²)` with `c'`, `e'` of the form `a² + 2 b²`.
The last step is a direct descent: a prime `q ≡ 5, 7 (mod 8)` cannot divide `c` exactly once and
not divide `e` if there is a rational `4 × 4` matrix `U` with `U Uᵀ = diag(c, 2c, e, 2e)`.
No theorem on quadratic forms over local fields is needed.
-/

open Matrix Finset

namespace OD4.Ratio

open OD4.Pairs

/-- `-2` is not a square modulo a prime `q ≡ 5, 7 (mod 8)`. -/
lemma two_dvd_of {q : ℕ} [hq : Fact q.Prime] (h8 : q % 8 = 5 ∨ q % 8 = 7) (a b : ℤ)
    (h : (q : ℤ) ∣ 2 * a ^ 2 + b ^ 2) : (q : ℤ) ∣ a ∧ (q : ℤ) ∣ b := by
  have hq2 : q ≠ 2 := by omega
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  push_cast at h
  have ha : (a : ZMod q) = 0 := by
    by_contra ha
    have : IsSquare (-2 : ZMod q) := by
      refine ⟨(b : ZMod q) / a, ?_⟩
      field_simp
      linear_combination -h
    have := (ZMod.exists_sq_eq_neg_two_iff hq2).1 this
    omega
  refine ⟨ha, ?_⟩
  rw [ha, zero_pow two_ne_zero, mul_zero, zero_add] at h
  exact pow_eq_zero_iff two_ne_zero |>.1 h

/-- The descent. -/
lemma no_integral {q : ℕ} [hq : Fact q.Prime] (h8 : q % 8 = 5 ∨ q % 8 = 7) (τ e : ℕ)
    (hτ : ¬ q ∣ τ) (he : ¬ q ∣ e) :
    ∀ N : ℕ, 0 < N → ∀ W : Matrix (Fin 4) (Fin 4) ℤ,
      ∑ j, W 0 j ^ 2 = ((q * τ : ℕ) : ℤ) * (N : ℤ) ^ 2 →
      (∀ j, (e : ℤ) * (2 * W 0 j ^ 2 + W 1 j ^ 2)
          + ((q * τ : ℕ) : ℤ) * (2 * W 2 j ^ 2 + W 3 j ^ 2)
        = 2 * ((q * τ : ℕ) : ℤ) * e * (N : ℤ) ^ 2) → False := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro hN W hrow hcol
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq.out
  have hq0 : (q : ℤ) ≠ 0 := hqp.ne_zero
  have hτ' : ¬ (q : ℤ) ∣ τ := fun h => hτ (Int.natCast_dvd_natCast.1 h)
  have he' : ¬ (q : ℤ) ∣ e := fun h => he (Int.natCast_dvd_natCast.1 h)
  push_cast at hrow hcol
  have d01 : ∀ j, (q : ℤ) ∣ W 0 j ∧ (q : ℤ) ∣ W 1 j := by
    intro j
    apply two_dvd_of h8
    have : (q : ℤ) ∣ (e : ℤ) * (2 * W 0 j ^ 2 + W 1 j ^ 2) :=
      ⟨2 * (τ : ℤ) * e * (N : ℤ) ^ 2 - τ * (2 * W 2 j ^ 2 + W 3 j ^ 2),
        by linear_combination hcol j⟩
    exact (hqp.dvd_or_dvd this).resolve_left he'
  choose V0 h0 using fun j => (d01 j).1
  choose V1 h1 using fun j => (d01 j).2
  have hqN : q ∣ N := by
    have e1 : (q : ℤ) * (∑ j, V0 j ^ 2) = τ * (N : ℤ) ^ 2 := by
      apply mul_left_cancel₀ hq0
      have : ∑ j, W 0 j ^ 2 = (q : ℤ) ^ 2 * ∑ j, V0 j ^ 2 := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [h0]; ring
      linear_combination hrow - this
    have : (q : ℤ) ∣ (τ : ℤ) * (N : ℤ) ^ 2 := ⟨_, e1.symm⟩
    have h := (hqp.dvd_or_dvd this).resolve_left hτ'
    exact Int.natCast_dvd_natCast.1 (hqp.dvd_of_dvd_pow h)
  obtain ⟨M, rfl⟩ := hqN
  have d23 : ∀ j, (q : ℤ) ∣ W 2 j ∧ (q : ℤ) ∣ W 3 j := by
    intro j
    apply two_dvd_of h8
    have : (q : ℤ) ∣ (τ : ℤ) * (2 * W 2 j ^ 2 + W 3 j ^ 2) := by
      refine ⟨2 * (q : ℤ) * τ * e * (M : ℤ) ^ 2 - e * (2 * V0 j ^ 2 + V1 j ^ 2), ?_⟩
      apply mul_left_cancel₀ hq0
      have h := hcol j
      rw [h0, h1] at h
      push_cast at h
      linear_combination h
    exact (hqp.dvd_or_dvd this).resolve_left hτ'
  choose V2 h2 using fun j => (d23 j).1
  choose V3 h3 using fun j => (d23 j).2
  have hM : 0 < M := Nat.pos_of_mul_pos_left hN
  have hlt : M < q * M := lt_mul_of_one_lt_left hM hq.out.one_lt
  refine ih M hlt hM (Matrix.of ![V0, V1, V2, V3]) ?_ ?_
  · change ∑ j, V0 j ^ 2 = _
    apply mul_left_cancel₀ (pow_ne_zero 2 hq0)
    have : ∑ j, W 0 j ^ 2 = (q : ℤ) ^ 2 * ∑ j, V0 j ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [h0]; ring
    rw [← this, hrow]; push_cast; ring
  · intro j
    change (e : ℤ) * (2 * V0 j ^ 2 + V1 j ^ 2)
      + ((q * τ : ℕ) : ℤ) * (2 * V2 j ^ 2 + V3 j ^ 2) = _
    apply mul_left_cancel₀ (pow_ne_zero 2 hq0)
    have h := hcol j
    rw [h0, h1, h2, h3] at h
    push_cast at h ⊢
    linear_combination h

/-- A rational `U` with `U Uᵀ = diag(c, 2c, e, 2e)` excludes a prime `q ≡ 5, 7 (mod 8)` that
divides the squarefree number `c` and does not divide `e`. -/
lemma no_prime (c e q : ℕ) (hq : q.Prime) (h8 : q % 8 = 5 ∨ q % 8 = 7) (hc : 0 < c)
    (he0 : 0 < e) (hsf : Squarefree c) (hqc : q ∣ c) (hqe : ¬ q ∣ e)
    (U : Matrix (Fin 4) (Fin 4) ℚ)
    (hU : U * Uᵀ = Matrix.diagonal (fun i => (((![c, 2 * c, e, 2 * e] : Fin 4 → ℕ) i : ℕ) : ℚ))) :
    False := by
  haveI := Fact.mk hq
  obtain ⟨τ, hτc⟩ := hqc
  have hτ : ¬ q ∣ τ := by
    intro h
    have : q * q ∣ c := hτc ▸ Nat.mul_dvd_mul_left q h
    exact hq.not_isUnit (hsf q this)
  have hcq : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have heq : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.2 he0.ne'
  set d : Fin 4 → ℚ := fun i => (((![c, 2 * c, e, 2 * e] : Fin 4 → ℕ) i : ℕ) : ℚ) with hd
  have e0 : d 0 = c := rfl
  have e1 : d 1 = 2 * c := by
    show (((2 * c : ℕ)) : ℚ) = 2 * c
    norm_num
  have e2 : d 2 = e := rfl
  have e3 : d 3 = 2 * e := by
    show (((2 * e : ℕ)) : ℚ) = 2 * e
    norm_num
  have hd0 : ∀ i, d i ≠ 0 := by
    intro i
    fin_cases i
    · show d 0 ≠ 0
      rw [e0]; exact hcq
    · show d 1 ≠ 0
      rw [e1]; exact mul_ne_zero two_ne_zero hcq
    · show d 2 ≠ 0
      rw [e2]; exact heq
    · show d 3 ≠ 0
      rw [e3]; exact mul_ne_zero two_ne_zero heq
  -- the columns
  have hcolQ : Uᵀ * Matrix.diagonal (fun i => (d i)⁻¹) * U = 1 := by
    have h1 : U * (Uᵀ * Matrix.diagonal (fun i => (d i)⁻¹)) = 1 := by
      rw [← Matrix.mul_assoc, hU, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      exact mul_inv_cancel₀ (hd0 i)
    exact mul_eq_one_comm.1 h1
  -- clearing denominators
  set N : ℕ := ∏ p : Fin 4 × Fin 4, (U p.1 p.2).den with hNdef
  have hN : 0 < N := prod_pos fun p _ => Rat.den_pos _
  have hint : ∀ i j, ∃ w : ℤ, (w : ℚ) = N * U i j := by
    intro i j
    obtain ⟨m, hm⟩ : (U i j).den ∣ N :=
      dvd_prod_of_mem (fun p : Fin 4 × Fin 4 => (U p.1 p.2).den) (mem_univ (i, j))
    refine ⟨m * (U i j).num, ?_⟩
    rw [hm]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose W hW using hint
  refine no_integral h8 τ e hτ hqe N hN (Matrix.of W) ?_ ?_
  · have h := congrFun (congrFun hU 0) 0
    rw [Matrix.mul_apply, diagonal_apply_eq] at h
    simp only [transpose_apply] at h
    change ∑ j, U 0 j * U 0 j = d 0 at h
    rw [e0] at h
    rw [← hτc]
    have : ∑ j, (W 0 j : ℚ) ^ 2 = (c : ℚ) * (N : ℚ) ^ 2 := by
      rw [← h, sum_mul]
      exact sum_congr rfl fun j _ => by rw [hW]; ring
    exact_mod_cast this
  · intro j
    have h := congrFun (congrFun hcolQ j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    simp only [mul_diagonal, transpose_apply, Fin.sum_univ_four] at h
    rw [e0, e1, e2, e3] at h
    have h' : 2 * (e : ℚ) * U 0 j ^ 2 + e * U 1 j ^ 2 + 2 * c * U 2 j ^ 2 + c * U 3 j ^ 2
        = 2 * c * e := by
      have k : 2 * (e : ℚ) * U 0 j ^ 2 + e * U 1 j ^ 2 + 2 * c * U 2 j ^ 2 + c * U 3 j ^ 2
          = 2 * c * e * (U 0 j * (c : ℚ)⁻¹ * U 0 j + U 1 j * (2 * (c : ℚ))⁻¹ * U 1 j
            + U 2 j * (e : ℚ)⁻¹ * U 2 j + U 3 j * (2 * (e : ℚ))⁻¹ * U 3 j) := by
        field_simp
        try ring
      rw [k, h, mul_one]
    rw [← hτc]
    have : (e : ℚ) * (2 * (W 0 j : ℚ) ^ 2 + (W 1 j : ℚ) ^ 2)
        + (c : ℚ) * (2 * (W 2 j : ℚ) ^ 2 + (W 3 j : ℚ) ^ 2)
        = 2 * (c : ℚ) * e * (N : ℚ) ^ 2 := by
      rw [hW, hW, hW, hW]
      linear_combination (N : ℚ) ^ 2 * h'
    exact_mod_cast this

/-! ## The numbers `a² + 2 b²` -/

/-- A prime `p ≡ 1, 3 (mod 8)` is `a² + 2 b²`. -/
lemma prime_rep (p : ℕ) (hp : p.Prime) (h8 : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ a b : ℕ, p = a ^ 2 + 2 * b ^ 2 := by
  haveI := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  obtain ⟨t, ht⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).2 h8
  set k := Nat.sqrt p with hk
  have hk2 : k ^ 2 < p := by
    refine lt_of_le_of_ne (Nat.sqrt_le' p) fun h => ?_
    have hd : k ∣ p := ⟨k, by rw [← h, sq]⟩
    rcases (Nat.dvd_prime hp).1 hd with h1 | h1
    · rw [h1] at h
      exact hp.one_lt.ne' (by rw [← h, one_pow])
    · rw [h1, sq] at h
      have : 1 * p < p * p := Nat.mul_lt_mul_of_pos_right hp.one_lt hp.pos
      omega
  let F : Fin (k + 1) × Fin (k + 1) → ZMod p := fun x => (x.1.val : ZMod p) - t * (x.2.val : ZMod p)
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (k + 1) × Fin (k + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin, ← sq]
    exact Nat.lt_succ_sqrt' p
  obtain ⟨⟨u1, v1⟩, ⟨u2, v2⟩, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt F hcard
  set X : ℤ := (u1.val : ℤ) - (u2.val : ℤ) with hX
  set Y : ℤ := (v1.val : ℤ) - (v2.val : ℤ) with hY
  have hXY : (X : ZMod p) = t * (Y : ZMod p) := by
    simp only [F] at heq
    rw [hX, hY]
    push_cast
    linear_combination heq
  have hdvd : (p : ℤ) ∣ X ^ 2 + 2 * Y ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hXY]
    linear_combination -(Y : ZMod p) ^ 2 * ht
  have bound : ∀ a b : Fin (k + 1), ((a.val : ℤ) - (b.val : ℤ)) ^ 2 < (p : ℤ) := by
    intro a b
    have h1 : ((a.val : ℤ) - (b.val : ℤ)) ^ 2 ≤ (k : ℤ) ^ 2 := by
      have ha := a.isLt
      have hb := b.isLt
      exact sq_le_sq' (by omega) (by omega)
    have h2 : (k : ℤ) ^ 2 < p := by exact_mod_cast hk2
    omega
  have hX2 : X ^ 2 < p := bound _ _
  have hY2 : Y ^ 2 < p := bound _ _
  have hpos : 0 < X ^ 2 + 2 * Y ^ 2 := by
    have hn : ¬ (X = 0 ∧ Y = 0) := by
      rintro ⟨h1, h2⟩
      apply hne
      have e1 : u1 = u2 := Fin.ext (by omega)
      have e2 : v1 = v2 := Fin.ext (by omega)
      rw [e1, e2]
    by_cases h1 : X = 0
    · have h2 : Y ≠ 0 := fun h => hn ⟨h1, h⟩
      have : 0 < Y ^ 2 := by positivity
      nlinarith [sq_nonneg X]
    · have : 0 < X ^ 2 := by positivity
      nlinarith [sq_nonneg Y]
  obtain ⟨m, hm⟩ := hdvd
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hm0 : 0 < m := by
    by_contra h
    have : (p : ℤ) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0.le (not_lt.1 h)
    omega
  have hm3 : m < 3 := by
    by_contra h
    have : (p : ℤ) * 3 ≤ (p : ℤ) * m := mul_le_mul_of_nonneg_left (not_lt.1 h) hp0.le
    omega
  have hm12 : m = 1 ∨ m = 2 := by omega
  rcases hm12 with rfl | rfl
  · refine ⟨X.natAbs, Y.natAbs, ?_⟩
    have : (p : ℤ) = (X.natAbs : ℤ) ^ 2 + 2 * (Y.natAbs : ℤ) ^ 2 := by
      rw [Int.natAbs_sq, Int.natAbs_sq]; omega
    exact_mod_cast this
  · have h2X : (2 : ℤ) ∣ X := by
      have : (2 : ℤ) ∣ X ^ 2 := ⟨(p : ℤ) - Y ^ 2, by linear_combination hm⟩
      exact Int.prime_two.dvd_of_dvd_pow this
    obtain ⟨k', hk'⟩ := h2X
    refine ⟨Y.natAbs, k'.natAbs, ?_⟩
    have : (p : ℤ) = (Y.natAbs : ℤ) ^ 2 + 2 * (k'.natAbs : ℤ) ^ 2 := by
      rw [Int.natAbs_sq, Int.natAbs_sq]
      rw [hk'] at hm
      have h4 : 2 * (p : ℤ) = 2 * (Y ^ 2 + 2 * k' ^ 2) := by linear_combination -hm
      omega
    exact_mod_cast this

lemma mul_rep {m n : ℕ} (hm : ∃ a b : ℕ, m = a ^ 2 + 2 * b ^ 2)
    (hn : ∃ a b : ℕ, n = a ^ 2 + 2 * b ^ 2) : ∃ a b : ℕ, m * n = a ^ 2 + 2 * b ^ 2 := by
  obtain ⟨a, b, rfl⟩ := hm
  obtain ⟨c, d, rfl⟩ := hn
  refine ⟨((a : ℤ) * c - 2 * b * d).natAbs, a * d + b * c, ?_⟩
  have : (((a ^ 2 + 2 * b ^ 2) * (c ^ 2 + 2 * d ^ 2) : ℕ) : ℤ)
      = ((((a : ℤ) * c - 2 * b * d).natAbs : ℤ)) ^ 2 + 2 * ((a * d + b * c : ℕ) : ℤ) ^ 2 := by
    rw [Int.natAbs_sq]
    push_cast
    ring
  exact_mod_cast this

/-- A number whose prime divisors are all `≡ 1, 3 (mod 8)` is `a² + 2 b²`. -/
lemma rep_of_primes (r : ℕ) (h : ∀ q, q.Prime → q ∣ r → q % 8 = 1 ∨ q % 8 = 3) :
    ∃ a b : ℕ, r = a ^ 2 + 2 * b ^ 2 := by
  induction r using induction_on_primes with
  | zero => exact ⟨0, 0, rfl⟩
  | one => exact ⟨1, 0, rfl⟩
  | prime_mul p a hp ih =>
    refine mul_rep (prime_rep p hp (h p hp (dvd_mul_right _ _))) (ih fun q hq hqa => ?_)
    exact h q hq (hqa.mul_left _)

/-! ## The form of the type -/

/-- Two positive numbers with `a b` twice a square are `c x²` and `2 c y²` in some order, with `c`
odd and squarefree. -/
lemma two_form (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h : ∃ m : ℕ, a * b = 2 * m ^ 2) :
    ∃ c x y : ℕ, Squarefree c ∧ 0 < c ∧ ¬ 2 ∣ c ∧
      ((a = c * x ^ 2 ∧ b = 2 * c * y ^ 2) ∨ (a = 2 * c * y ^ 2 ∧ b = c * x ^ 2)) := by
  obtain ⟨m, hm⟩ := h
  have hsq : IsSquare (2 * a * b) := ⟨2 * m, by rw [mul_assoc, hm]; ring⟩
  obtain ⟨t, x, y, hsf, ht, -, -, hx, hy⟩ := same_part (Nat.mul_pos two_pos ha) hb hsq
  by_cases h2 : 2 ∣ t
  · obtain ⟨c, rfl⟩ := h2
    have hc2 : ¬ 2 ∣ c := by
      intro h
      have : 2 * 2 ∣ 2 * c := Nat.mul_dvd_mul_left 2 h
      exact Nat.prime_two.not_isUnit (hsf 2 this)
    refine ⟨c, x, y, hsf.squarefree_of_dvd (dvd_mul_left _ _), by omega, hc2, Or.inl ⟨?_, hy⟩⟩
    have : 2 * a = 2 * (c * x ^ 2) := by rw [hx]; ring
    omega
  · have h2x : 2 ∣ x := by
      have : 2 ∣ t * x ^ 2 := ⟨a, hx.symm⟩
      rcases (Nat.Prime.dvd_mul Nat.prime_two).1 this with h | h
      · exact absurd h h2
      · exact Nat.prime_two.dvd_of_dvd_pow h
    obtain ⟨x0, rfl⟩ := h2x
    refine ⟨t, y, x0, hsf, ht, h2, Or.inr ⟨?_, hy⟩⟩
    have : 2 * a = 2 * (2 * t * x0 ^ 2) := by rw [hx]; ring
    omega

/-- **The arithmetic of two weights with ratio 2.** -/
theorem ratio_form (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) (P : Matrix (Fin 4) (Fin 4) ℚ)
    (hP : P * Pᵀ = Matrix.diagonal (fun i => ((s i : ℕ) : ℚ)))
    (h01 : ∃ m : ℕ, s 0 * s 1 = 2 * m ^ 2) :
    ∃ (σ : Equiv.Perm (Fin 4)) (g c e x y z w : ℕ), (∃ a b : ℕ, c = a ^ 2 + 2 * b ^ 2) ∧
      (∃ a b : ℕ, e = a ^ 2 + 2 * b ^ 2) ∧
      s (σ 0) = g * c * x ^ 2 ∧ s (σ 1) = 2 * (g * c) * y ^ 2 ∧
      s (σ 2) = g * e * z ^ 2 ∧ s (σ 3) = 2 * (g * e) * w ^ 2 := by
  -- the other two weights
  have h23 : ∃ m : ℕ, s 2 * s 3 = 2 * m ^ 2 := by
    have hprod : IsSquare (∏ i, s i) := by
      rw [← Rat.isSquare_natCast_iff]
      refine ⟨P.det, ?_⟩
      have h := congrArg Matrix.det hP
      rw [det_mul, det_transpose, det_diagonal] at h
      rw [Nat.cast_prod]; exact h.symm
    obtain ⟨m, hm⟩ := h01
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact (Nat.mul_pos (hs 0) (hs 1)).ne' (by simpa using hm)
    have h2 : IsSquare (2 * (s 2 * s 3)) := by
      refine isSquare_of_sq_mul (m := m) hm0 ?_
      have e : m * m * (2 * (s 2 * s 3)) = ∏ i, s i := by
        rw [Fin.prod_univ_four]
        calc m * m * (2 * (s 2 * s 3)) = 2 * m ^ 2 * (s 2 * s 3) := by ring
          _ = _ := by rw [← hm]; ring
      rw [e]; exact hprod
    obtain ⟨r, hr⟩ := h2
    have hr2 : 2 ∣ r := by
      have : 2 ∣ r * r := ⟨s 2 * s 3, hr.symm⟩
      exact ((Nat.Prime.dvd_mul Nat.prime_two).1 this).elim id id
    obtain ⟨r0, rfl⟩ := hr2
    refine ⟨r0, ?_⟩
    have : 2 * (s 2 * s 3) = 2 * (2 * r0 ^ 2) := by rw [hr]; ring
    omega
  obtain ⟨c, x, y, hsf, hc, hc2, hab⟩ := two_form _ _ (hs 0) (hs 1) h01
  obtain ⟨e, z, w, hsf', he, he2, hcd⟩ := two_form _ _ (hs 2) (hs 3) h23
  -- the order of the weights
  obtain ⟨σ, h0, h1, h2, h3⟩ : ∃ σ : Equiv.Perm (Fin 4), s (σ 0) = c * x ^ 2 ∧
      s (σ 1) = 2 * c * y ^ 2 ∧ s (σ 2) = e * z ^ 2 ∧ s (σ 3) = 2 * e * w ^ 2 := by
    rcases hab with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rcases hcd with ⟨a2, a3⟩ | ⟨a2, a3⟩
    · exact ⟨Equiv.refl _, a0, a1, a2, a3⟩
    · exact ⟨Equiv.swap 2 3, a0, a1, a3, a2⟩
    · exact ⟨Equiv.swap 0 1, a1, a0, a2, a3⟩
    · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 2 3), a1, a0, a3, a2⟩
  have pos : ∀ (i : Fin 4) (k v : ℕ), s i = k * v ^ 2 → (v : ℚ) ≠ 0 := by
    intro i k v h hv
    have h0v : v = 0 := by exact_mod_cast hv
    have := hs i
    rw [h, h0v, zero_pow two_ne_zero, mul_zero] at this
    exact lt_irrefl 0 this
  -- the rows divided by the square roots
  set r : Fin 4 → ℕ := ![x, y, z, w] with hr
  set t : Fin 4 → ℕ := ![c, 2 * c, e, 2 * e] with htdef
  have hr0 : ∀ i, (r i : ℚ) ≠ 0 := by
    intro i
    fin_cases i
    · exact pos _ _ _ h0
    · exact pos _ _ _ h1
    · exact pos _ _ _ h2
    · exact pos _ _ _ h3
  have hsc : ∀ i, s (σ i) = t i * r i ^ 2 := by
    intro i; fin_cases i <;> assumption
  have hP' : (P.submatrix σ (Equiv.refl _)) * (P.submatrix σ (Equiv.refl _))ᵀ
      = Matrix.diagonal (fun k => ((s (σ k) : ℕ) : ℚ)) := by
    rw [transpose_submatrix, submatrix_mul_equiv, hP, submatrix_diagonal_equiv]
    rfl
  set U : Matrix (Fin 4) (Fin 4) ℚ :=
    Matrix.diagonal (fun i => ((r i : ℚ))⁻¹) * P.submatrix σ (Equiv.refl _) with hUdef
  have hU : U * Uᵀ = Matrix.diagonal (fun i => ((t i : ℕ) : ℚ)) := by
    rw [hUdef, transpose_mul, diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (P.submatrix σ (Equiv.refl _)), hP', diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    congr 1
    funext i
    rw [hsc i]
    have := hr0 i
    push_cast
    field_simp
  -- the two parts
  set g := Nat.gcd c e with hg
  obtain ⟨c', hc'⟩ : g ∣ c := Nat.gcd_dvd_left _ _
  obtain ⟨e', he'⟩ : g ∣ e := Nat.gcd_dvd_right _ _
  have coprime : ∀ (a b q : ℕ), Squarefree a → q.Prime → ∀ a', a = Nat.gcd a b * a' → q ∣ a' →
      ¬ q ∣ b := by
    intro a b q hsa hq a' ha' hqa' hqb
    have hqa : q ∣ a := by rw [ha']; exact hqa'.mul_left _
    have hqg : q ∣ Nat.gcd a b := Nat.dvd_gcd hqa hqb
    have : q * q ∣ a := by
      have h := Nat.mul_dvd_mul hqg hqa'
      rwa [← ha'] at h
    exact hq.not_isUnit (hsa q this)
  have mod8 : ∀ q, q.Prime → ¬ 2 ∣ q → ¬ (q % 8 = 5 ∨ q % 8 = 7) → q % 8 = 1 ∨ q % 8 = 3 := by
    intro q _ h2q h
    omega
  have csum : ∃ a b : ℕ, c' = a ^ 2 + 2 * b ^ 2 := by
    refine rep_of_primes c' fun q hq hqc' => ?_
    have hqc : q ∣ c := by rw [hc']; exact hqc'.mul_left _
    refine mod8 q hq (fun h => hc2 (h.trans hqc)) fun h8 => ?_
    exact no_prime c e q hq h8 hc he hsf hqc (coprime c e q hsf hq c' hc' hqc') U hU
  have esum : ∃ a b : ℕ, e' = a ^ 2 + 2 * b ^ 2 := by
    refine rep_of_primes e' fun q hq hqe' => ?_
    have hqe : q ∣ e := by rw [he']; exact hqe'.mul_left _
    refine mod8 q hq (fun h => he2 (h.trans hqe)) fun h8 => ?_
    have hnc : ¬ q ∣ c :=
      coprime e c q hsf' hq e' (by rw [Nat.gcd_comm, ← hg]; exact he') hqe'
    let π : Fin 4 ≃ Fin 4 := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
    refine no_prime e c q hq h8 he hc hsf' hqe hnc (U.submatrix π (Equiv.refl _)) ?_
    rw [transpose_submatrix, submatrix_mul_equiv, hU, submatrix_diagonal_equiv]
    congr 1
    funext i
    have : t (π i) = (![e, 2 * e, c, 2 * c] : Fin 4 → ℕ) i := by
      fin_cases i <;> rfl
    exact congrArg (fun n : ℕ => (n : ℚ)) this
  refine ⟨σ, g, c', e', x, y, z, w, csum, esum, ?_, ?_, ?_, ?_⟩
  · rw [h0, ← hc']
  · rw [h1, ← hc']
  · rw [h2, ← he']
  · rw [h3, ← he']

end OD4.Ratio
