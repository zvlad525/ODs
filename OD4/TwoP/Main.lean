import OD4.TwoP.Lift

/-!
# Ten integer matrices of order `32 k`, `k` odd

`two_weights_int`: if exactly two of the ten numbers `c l` are divisible by the odd prime `p`, and these are `p r` and `p s`
with `r`, `s` not divisible by `p`, then `- r s` is a square modulo `p`.

`N i = X (i+1) (X 0)ᵀ` are nine skew anticommuting matrices with the squares `- c 0 c (i+1)`. With `w = N 0 ⋯ N 5` the matrices
`w N 6`, `w N 7`, `w N 8` are symmetric, anticommute and commute with `N 0, …, N 5`.
-/

open Matrix

namespace OD4.TwoP

section Ring

variable {R : Type*} [Ring R]

lemma acc {x y z T : R} (hx : AC x T) (hy : Commute y T) (hz : Commute z T) : AC (x * y * z) T := by
  unfold AC at *
  have hy' : y * T = T * y := hy
  have hz' : z * T = T * z := hz
  calc x * y * z * T = x * y * (z * T) := by rw [mul_assoc]
    _ = x * (y * T) * z := by rw [hz']; noncomm_ring
    _ = (x * T) * y * z := by rw [hy']; noncomm_ring
    _ = -(T * (x * y * z)) := by rw [hx]; noncomm_ring

lemma cca {x y z T : R} (hx : Commute x T) (hy : Commute y T) (hz : AC z T) : AC (x * y * z) T := by
  unfold AC at *
  have hx' : x * T = T * x := hx
  have hy' : y * T = T * y := hy
  calc x * y * z * T = x * y * (z * T) := by rw [mul_assoc]
    _ = -(x * (y * T) * z) := by rw [hz]; noncomm_ring
    _ = -((x * T) * y * z) := by rw [hy']; noncomm_ring
    _ = -(T * (x * y * z)) := by rw [hx']; noncomm_ring

end Ring

variable {n : ℕ}

/-- the product of six skew anticommuting matrices -/
lemma six_prod (N : Fin 6 → Matrix (Fin n) (Fin n) ℤ) (a : Fin 6 → ℤ) (hsk : ∀ i, (N i)ᵀ = -N i)
    (hsq : ∀ i, N i * N i = (-(a i)) • (1 : Matrix (Fin n) (Fin n) ℤ)) (hac : ∀ i j, i ≠ j → AC (N i) (N j)) :
    ∃ w : Matrix (Fin n) (Fin n) ℤ, wᵀ = -w ∧
      w * w = (-(a 0 * a 1 * a 2 * a 3 * a 4 * a 5)) • (1 : Matrix (Fin n) (Fin n) ℤ) ∧
      (∀ i, AC w (N i)) ∧ ∀ Z, (∀ i, AC Z (N i)) → Commute w Z := by
  have pair : ∀ i j, i ≠ j → (N i * N j)ᵀ = -(N i * N j) := by
    intro i j hij
    have h := hac j i hij.symm
    unfold AC at h
    rw [transpose_mul, hsk, hsk, neg_mul_neg, h]
  have psq : ∀ i j, i ≠ j → (N i * N j) * (N i * N j) = (-(a i * a j)) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    intro i j hij
    have h := hac j i hij.symm
    unfold AC at h
    calc (N i * N j) * (N i * N j) = N i * (N j * N i) * N j := by noncomm_ring
      _ = -((N i * N i) * (N j * N j)) := by rw [h]; noncomm_ring
      _ = (-(a i * a j)) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
        rw [hsq, hsq, smul_mul_assoc, one_mul, smul_smul, ← neg_smul]
        congr 1
        ring
  have cc : ∀ i j l, i ≠ l → j ≠ l → Commute (N i * N j) (N l) := fun i j l h h' => aa (hac i l h) (hac j l h')
  have cc2 : ∀ i j l m, i ≠ l → j ≠ l → i ≠ m → j ≠ m → Commute (N i * N j) (N l * N m) :=
    fun i j l m h1 h2 h3 h4 => (cc i j l h1 h2).mul_right (cc i j m h3 h4)
  have ab := cc2 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have ac := cc2 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
  have bc := cc2 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
  have ta := pair 0 1 (by decide)
  have tb := pair 2 3 (by decide)
  have tc := pair 4 5 (by decide)
  have qa := psq 0 1 (by decide)
  have qb := psq 2 3 (by decide)
  have qc := psq 4 5 (by decide)
  refine ⟨(N 0 * N 1) * (N 2 * N 3) * (N 4 * N 5), ?_, ?_, ?_, ?_⟩
  · have e1 : (N 2 * N 3) * (N 0 * N 1) = (N 0 * N 1) * (N 2 * N 3) := ab.symm
    have e2 : (N 4 * N 5) * ((N 0 * N 1) * (N 2 * N 3)) = (N 0 * N 1) * (N 2 * N 3) * (N 4 * N 5) :=
      (ac.mul_left bc).symm
    rw [transpose_mul, transpose_mul (N 0 * N 1), ta, tb, tc, neg_mul_neg, neg_mul, e1, e2]
  · have e1 : (N 2 * N 3) * (N 0 * N 1) = (N 0 * N 1) * (N 2 * N 3) := ab.symm
    have e2 : (N 4 * N 5) * ((N 0 * N 1) * (N 2 * N 3)) = (N 0 * N 1) * (N 2 * N 3) * (N 4 * N 5) :=
      (ac.mul_left bc).symm
    generalize N 0 * N 1 = A at *
    generalize N 2 * N 3 = B at *
    generalize N 4 * N 5 = C at *
    calc A * B * C * (A * B * C) = A * B * (C * (A * B)) * C := by simp only [mul_assoc]
      _ = A * (B * A) * B * (C * C) := by rw [e2]; simp only [mul_assoc]
      _ = (A * A) * (B * B) * (C * C) := by rw [e1]; simp only [mul_assoc]
      _ = (-(a 0 * a 1 * a 2 * a 3 * a 4 * a 5)) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
        rw [qa, qb, qc, smul_mul_assoc, one_mul, smul_smul, smul_mul_assoc, one_mul, smul_smul]
        congr 1
        ring
  · have h01 := hac 0 1 (by decide)
    have h23 := hac 2 3 (by decide)
    have h45 := hac 4 5 (by decide)
    intro i
    fin_cases i
    · exact acc (ac_left h01) (cc 2 3 0 (by decide) (by decide)) (cc 4 5 0 (by decide) (by decide))
    · exact acc (ac_right h01) (cc 2 3 1 (by decide) (by decide)) (cc 4 5 1 (by decide) (by decide))
    · exact cac (cc 0 1 2 (by decide) (by decide)) (ac_left h23) (cc 4 5 2 (by decide) (by decide))
    · exact cac (cc 0 1 3 (by decide) (by decide)) (ac_right h23) (cc 4 5 3 (by decide) (by decide))
    · exact cca (cc 0 1 4 (by decide) (by decide)) (cc 2 3 4 (by decide) (by decide)) (ac_left h45)
    · exact cca (cc 0 1 5 (by decide) (by decide)) (cc 2 3 5 (by decide) (by decide)) (ac_right h45)
  · intro Z hZ
    have z : ∀ i j, Commute (N i * N j) Z := fun i j => aa (hZ i).symm (hZ j).symm
    exact ((z 0 1).mul_left (z 2 3)).mul_left (z 4 5)

/-- `Xᵀ X = c` follows from `X Xᵀ = c` -/
lemma transpose_mul_self_of {X : Matrix (Fin n) (Fin n) ℤ} {c : ℤ} (hc : c ≠ 0)
    (h : X * Xᵀ = c • (1 : Matrix (Fin n) (Fin n) ℤ)) : Xᵀ * X = c • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  have hd : X.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det h
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at h1
    exact pow_ne_zero _ hc h1.symm
  have h2 : X * (Xᵀ * X - c • (1 : Matrix (Fin n) (Fin n) ℤ)) = 0 := by
    rw [mul_sub, ← mul_assoc, h, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, sub_self]
  have h3 : X.adjugate * (X * (Xᵀ * X - c • (1 : Matrix (Fin n) (Fin n) ℤ))) = 0 := by rw [h2, mul_zero]
  rw [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul] at h3
  exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_left hd)

/-- nine skew anticommuting matrices from ten matrices -/
lemma normal (c : Fin 10 → ℤ) (X : Fin 10 → Matrix (Fin n) (Fin n) ℤ)
    (horth : ∀ l, X l * (X l)ᵀ = c l • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hanti : ∀ l m, l ≠ m → X l * (X m)ᵀ + X m * (X l)ᵀ = 0) (h0 : c 0 ≠ 0) :
    ∃ N : Fin 9 → Matrix (Fin n) (Fin n) ℤ, (∀ i, (N i)ᵀ = -N i) ∧
      (∀ i, N i * N i = (-(c 0 * c i.succ)) • (1 : Matrix (Fin n) (Fin n) ℤ)) ∧
      ∀ i j, i ≠ j → AC (N i) (N j) := by
  have h00 := transpose_mul_self_of h0 (horth 0)
  have flip : ∀ i : Fin 9, X i.succ * (X 0)ᵀ = -(X 0 * (X i.succ)ᵀ) := fun i =>
    eq_neg_of_add_eq_zero_left (hanti i.succ 0 (Fin.succ_ne_zero i))
  have key : ∀ i j : Fin 9, X i.succ * (X 0)ᵀ * (X j.succ * (X 0)ᵀ) = (-(c 0)) • (X i.succ * (X j.succ)ᵀ) := by
    intro i j
    calc X i.succ * (X 0)ᵀ * (X j.succ * (X 0)ᵀ) = -(X i.succ * ((X 0)ᵀ * X 0) * (X j.succ)ᵀ) := by
          rw [flip j, mul_neg]
          simp only [mul_assoc]
      _ = (-(c 0)) • (X i.succ * (X j.succ)ᵀ) := by
          rw [h00, mul_smul_comm, mul_one, smul_mul_assoc, neg_smul]
  refine ⟨fun i => X i.succ * (X 0)ᵀ, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · show (X i.succ * (X 0)ᵀ)ᵀ = -(X i.succ * (X 0)ᵀ)
    rw [transpose_mul, transpose_transpose, flip, neg_neg]
  · show X i.succ * (X 0)ᵀ * (X i.succ * (X 0)ᵀ) = _
    rw [key, horth, smul_smul]
    congr 1
    ring
  · show X i.succ * (X 0)ᵀ * (X j.succ * (X 0)ᵀ) = -(X j.succ * (X 0)ᵀ * (X i.succ * (X 0)ᵀ))
    have h := eq_neg_of_add_eq_zero_left (hanti i.succ j.succ fun h => hij (Fin.succ_injective _ h))
    rw [key, key, h, smul_neg]

/-- the theorem with the two special weights at the places 7 and 8 -/
theorem two_weights_fixed {k : ℕ} (hk : Odd k) (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (c : Fin 10 → ℤ)
    (X : Fin 10 → Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ)
    (horth : ∀ l, X l * (X l)ᵀ = c l • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ))
    (hanti : ∀ l m, l ≠ m → X l * (X m)ᵀ + X m * (X l)ᵀ = 0) (r s : ℤ) (h7 : c 7 = p * r) (h8 : c 8 = p * s)
    (hr : ¬ (p : ℤ) ∣ r) (hs : ¬ (p : ℤ) ∣ s) (hl : ∀ l, l ≠ 7 → l ≠ 8 → ¬ (p : ℤ) ∣ c l) :
    IsSquare ((-(r * s) : ℤ) : ZMod p) := by
  have nz : ∀ z : ℤ, ¬ (p : ℤ) ∣ z → (z : ZMod p) ≠ 0 := fun z hz h =>
    hz ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).1 h)
  have n0 := nz _ (hl 0 (by decide) (by decide))
  have n9 := nz _ (hl 9 (by decide) (by decide))
  have h0 : c 0 ≠ 0 := by
    intro h
    exact hl 0 (by decide) (by decide) (h ▸ dvd_zero _)
  obtain ⟨N, sk, sq, ac⟩ := normal c X horth hanti h0
  obtain ⟨M, hM⟩ : ∃ M : Fin 6 → Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ,
      ∀ i, M i = N (Fin.castLE (by decide) i) := ⟨_, fun _ => rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin 6 → ℤ, ∀ i, a i = c 0 * c (Fin.castLE (by decide : 6 ≤ 9) i).succ :=
    ⟨_, fun _ => rfl⟩
  have an : ∀ i, (a i : ZMod p) ≠ 0 := by
    intro i
    rw [ha, Int.cast_mul]
    refine mul_ne_zero n0 (nz _ (hl _ ?_ ?_))
    · revert i; decide
    · revert i; decide
  have Msk : ∀ i, (M i)ᵀ = -M i := fun i => by rw [hM, sk]
  have Msq : ∀ i, M i * M i = (-(a i)) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ) := fun i => by
    rw [hM, sq, ha]
  have Mac : ∀ i j, i ≠ j → AC (M i) (M j) := fun i j hij => by
    rw [hM, hM]
    exact ac _ _ fun h => hij (Fin.castLE_injective _ h)
  obtain ⟨w, wt, w2, wM, wc⟩ := six_prod M a Msk Msq Mac
  have RM : ∀ j : Fin 9, 6 ≤ j → ∀ i, AC (N j) (M i) := by
    intro j hj i
    rw [hM]
    refine ac _ _ fun h => ?_
    have h1 : (j : ℕ) = (i : ℕ) := by rw [h]; rfl
    have h2 : 6 ≤ (j : ℕ) := hj
    have h3 := i.isLt
    omega
  have w6 := wc (N 6) (RM 6 (by decide))
  have w7 := wc (N 7) (RM 7 (by decide))
  have w8 := wc (N 8) (RM 8 (by decide))
  -- the three products
  have tr : ∀ R : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ, Rᵀ = -R → Commute w R → (w * R)ᵀ = w * R := by
    intro R hR h
    have h' : w * R = R * w := h
    rw [transpose_mul, hR, wt, neg_mul_neg, h']
  have pr : ∀ R R' : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ, Commute w R → (w * R) * (w * R') = (w * w) * (R * R') := by
    intro R R' h
    have h' : w * R = R * w := h
    calc (w * R) * (w * R') = w * (R * w) * R' := by simp only [mul_assoc]
      _ = (w * w) * (R * R') := by rw [← h']; simp only [mul_assoc]
  have prac : ∀ R R' : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ, Commute w R → Commute w R' → AC R R' →
      AC (w * R) (w * R') := by
    intro R R' h h' h''
    unfold AC at *
    rw [pr R R' h, pr R' R h', h'', mul_neg]
  have cm : ∀ j : Fin 9, 6 ≤ j → ∀ i, Commute (w * N j) (M i) := fun j hj i => aa (wM i) (RM j hj i)
  obtain ⟨m, hm⟩ : ∃ m, m = a 0 * a 1 * a 2 * a 3 * a 4 * a 5 := ⟨_, rfl⟩
  rw [← hm] at w2
  have mn : (m : ZMod p) ≠ 0 := by
    rw [hm]
    push_cast
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (an 0) (an 1)) (an 2)) (an 3)) (an 4)) (an 5)
  have sq' : ∀ j : Fin 9, Commute w (N j) →
      (w * N j) * (w * N j) = (m * c 0 * c j.succ) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ) := by
    intro j h
    rw [pr _ _ h, w2, sq, smul_mul_assoc, one_mul, smul_smul]
    congr 1
    ring
  have s6 := sq' 6 w6
  have s7 := sq' 7 w7
  have s8 := sq' 8 w8
  rw [show (6 : Fin 9).succ = 7 from rfl, h7, show m * c 0 * ((p : ℤ) * r) = (p : ℤ) * (m * c 0 * r) by ring] at s6
  rw [show (7 : Fin 9).succ = 8 from rfl, h8, show m * c 0 * ((p : ℤ) * s) = (p : ℤ) * (m * c 0 * s) by ring] at s7
  rw [show (8 : Fin 9).succ = 9 from rfl] at s8
  have rn := nz r hr
  have sn := nz s hs
  have un : ((m * c 0 * r : ℤ) : ZMod p) ≠ 0 := by
    push_cast
    exact mul_ne_zero (mul_ne_zero mn n0) rn
  have vn : ((m * c 0 * s : ℤ) : ZMod p) ≠ 0 := by
    push_cast
    exact mul_ne_zero (mul_ne_zero mn n0) sn
  have wn : ((m * c 0 * c 9 : ℤ) : ZMod p) ≠ 0 := by
    push_cast
    exact mul_ne_zero (mul_ne_zero mn n0) n9
  obtain ⟨y, hy⟩ := mat_int p hp2 hk M a an Msk Msq Mac (w * N 6) (w * N 7) (w * N 8) (tr _ (sk 6) w6)
    (tr _ (sk 7) w7) (tr _ (sk 8) w8) (cm 6 (by decide)) (cm 7 (by decide)) (cm 8 (by decide))
    (prac _ _ w7 w6 (ac 7 6 (by decide))) (prac _ _ w8 w6 (ac 8 6 (by decide))) (prac _ _ w8 w7 (ac 8 7 (by decide)))
    _ _ _ un vn wn s6 s7 s8
  -- the square class
  refine ⟨(r : ZMod p) * y, ?_⟩
  have h1 : ((m * c 0 * r : ℤ) : ZMod p)⁻¹ * ((m * c 0 * s : ℤ) : ZMod p) = (r : ZMod p)⁻¹ * (s : ZMod p) := by
    push_cast
    have hc := mul_ne_zero mn n0
    field_simp
  rw [h1] at hy
  have h2 : (r : ZMod p) * (r : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ rn
  push_cast
  linear_combination (r : ZMod p) ^ 2 * hy + (r : ZMod p) * (s : ZMod p) * h2

/-- If exactly two of ten numbers `c l` are divisible by the odd prime `p`, both exactly once, `c i = p r`, `c j = p s`, then
`- r s` is a square modulo `p`. -/
theorem two_weights_int {k : ℕ} (hk : Odd k) (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (c : Fin 10 → ℤ)
    (X : Fin 10 → Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ)
    (horth : ∀ l, X l * (X l)ᵀ = c l • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ))
    (hanti : ∀ l m, l ≠ m → X l * (X m)ᵀ + X m * (X l)ᵀ = 0)
    (i j : Fin 10) (hij : i ≠ j) (r s : ℤ) (hi : c i = p * r) (hj : c j = p * s)
    (hr : ¬ (p : ℤ) ∣ r) (hs : ¬ (p : ℤ) ∣ s) (hl : ∀ l, l ≠ i → l ≠ j → ¬ (p : ℤ) ∣ c l) :
    IsSquare ((-(r * s) : ℤ) : ZMod p) := by
  -- a permutation with `7 ↦ i`, `8 ↦ j`
  obtain ⟨σ, h7, h8⟩ : ∃ σ : Equiv.Perm (Fin 10), σ 7 = i ∧ σ 8 = j := by
    obtain ⟨j', hj'⟩ : ∃ j', Equiv.swap 7 i j' = j := ⟨Equiv.swap 7 i j, Equiv.swap_apply_self _ _ _⟩
    have h7j : (7 : Fin 10) ≠ j' := by
      rintro rfl
      rw [Equiv.swap_apply_left] at hj'
      exact hij hj'
    refine ⟨(Equiv.swap 8 j').trans (Equiv.swap 7 i), ?_, ?_⟩
    · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) h7j, Equiv.swap_apply_left]
    · rw [Equiv.trans_apply, Equiv.swap_apply_left, hj']
  refine two_weights_fixed hk p hp2 (fun l => c (σ l)) (fun l => X (σ l)) (fun l => horth _)
    (fun l m hlm => hanti _ _ fun h => hlm (σ.injective h)) r s (by rw [h7, hi]) (by rw [h8, hj]) hr hs
    (fun l h h' => hl _ (fun e => h ?_) (fun e => h' ?_))
  · exact σ.injective (e.trans h7.symm)
  · exact σ.injective (e.trans h8.symm)

end OD4.TwoP
