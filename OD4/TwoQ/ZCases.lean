import OD4.TwoQ.ZStable

/-!
# The two cases for three symmetric integer matrices

`N 0, …, N 5` are skew anticommuting integer matrices of order `32 k`, `k` odd, with the squares `- a i`, `a i` not divisible by the
odd prime `p`; `P1`, `P2`, `P3` are symmetric integer matrices that anticommute with each other and commute with the `N i`.

* `case_a`: if the squares are `p u1`, `p u2`, `p² u3` with `u1`, `u2`, `u3` not divisible by `p`, then `- u1 u2` is a square modulo `p`.
* `case_b`: if the squares are `p u1`, `p² u2`, `p² u3`, then `- u2 u3` is a square modulo `p`.
-/

open Matrix

namespace OD4.TwoQ.Z

open OD4.TwoP

variable {n : ℕ}

lemma ac_smul {x y : Matrix (Fin n) (Fin n) ℚ} (s t : ℚ) (h : AC x y) : AC (s • x) (t • y) := by
  unfold AC at *
  rw [smul_mul_smul_comm, smul_mul_smul_comm, h, smul_neg, mul_comm s t]

lemma commute_smul {x y : Matrix (Fin n) (Fin n) ℚ} (s t : ℚ) (h : Commute x y) : Commute (s • x) (t • y) := by
  have h' : x * y = y * x := h
  show s • x * t • y = t • y * s • x
  rw [smul_mul_smul_comm, smul_mul_smul_comm, h', mul_comm s t]

lemma ac_toQ {X Y : Matrix (Fin n) (Fin n) ℤ} (h : AC X Y) : AC (toQ X) (toQ Y) := by
  unfold AC at *
  rw [← toQ_mul, ← toQ_mul, h, toQ_neg]

lemma commute_toQ {X Y : Matrix (Fin n) (Fin n) ℤ} (h : Commute X Y) : Commute (toQ X) (toQ Y) := by
  have h' : X * Y = Y * X := h
  show toQ X * toQ Y = toQ Y * toQ X
  rw [← toQ_mul, ← toQ_mul, h']

/-- the square of `s X` for an integer matrix `X` -/
lemma sq_smul_toQ {X : Matrix (Fin n) (Fin n) ℤ} {x y : ℤ} (s : ℚ) (h : X * X = x • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hs : s * s * (x : ℚ) = (y : ℚ)) :
    (s • toQ X) * (s • toQ X) = (y : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
  rw [smul_mul_smul_comm, ← toQ_mul, h, toQ_smul, toQ_one, smul_smul, hs]

lemma isInt_smul_toQ (X : Matrix (Fin n) (Fin n) ℤ) {q s : ℚ} (z : ℤ) (h : q * s = (z : ℚ)) :
    IsInt (q • (s • toQ X)) := ⟨z • X, by rw [toQ_smul, smul_smul, h]⟩

/-- the square of a product of two anticommuting matrices -/
lemma ac_sq {X Y : Matrix (Fin n) (Fin n) ℤ} {x y : ℤ} (h : AC X Y) (hX : X * X = x • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hY : Y * Y = y • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    (X * Y) * (X * Y) = (-(x * y)) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  have h' : Y * X = -(X * Y) := h.symm
  calc (X * Y) * (X * Y) = X * (Y * X) * Y := by simp only [mul_assoc]
    _ = -((X * X) * (Y * Y)) := by rw [h', mul_neg, neg_mul]; simp only [mul_assoc]
    _ = (-(x * y)) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
      rw [hX, hY, smul_mul_assoc, one_mul, smul_smul, neg_smul]

/-- the general step: `a`, `b`, `c` with the relations of one of the two cases -/
theorem three_maps (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) {k : ℕ} (hk : Odd k)
    (N : Fin 6 → Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ) (a : Fin 6 → ℤ) (ha : ∀ i, (a i : ZMod p) ≠ 0)
    (hN : ∀ i, N i * N i = (-(a i)) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ)) (hsk : ∀ i, (N i)ᵀ = -N i)
    (hac : ∀ i j, i ≠ j → AC (N i) (N j))
    (P T G : Matrix (Fin (32 * k)) (Fin (32 * k)) ℚ) (Pt : Pᵀ = P) (Tt : Tᵀ = T) (Gt : Gᵀ = -G)
    (cP : ∀ i, Commute P (toQ (N i))) (cT : ∀ i, Commute T (toQ (N i))) (cG : ∀ i, Commute G (toQ (N i)))
    (u1 : ℤ) (hu1 : (u1 : ZMod p) ≠ 0)
    (hPP : P * P = (((p : ℤ) * u1 : ℤ) : ℚ) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℚ))
    (u : ℤ) (hu : (u : ZMod p) ≠ 0) (hTT : T * T = (u : ℚ) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℚ))
    (hTP : AC T P)
    (δ : ℤ) (hGG : G * G = (δ : ℚ) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℚ))
    (hG : (Commute G T ∧ AC G P) ∨ (AC G T ∧ Commute G P))
    (iP : IsInt P) (iT : IsInt ((((p : ℤ) ^ 2 : ℤ) : ℚ) • T)) (iG : IsInt ((((p : ℤ) ^ 2 : ℤ) : ℚ) • G))
    (iTG : IsInt ((((p : ℤ) ^ 2 : ℤ) : ℚ) • (T * G))) : IsSquare ((δ : ℤ) : ZMod p) := by
  have hGTP : AC G (T * P) := by
    unfold AC
    rcases hG with ⟨h, h'⟩ | ⟨h, h'⟩
    · have e : G * T = T * G := h
      have e' : G * P = -(P * G) := h'
      rw [← mul_assoc, e, mul_assoc, e', mul_neg, mul_assoc]
    · have e : G * T = -(T * G) := h
      have e' : G * P = P * G := h'
      rw [← mul_assoc, e, neg_mul, mul_assoc, e', mul_assoc]
  obtain ⟨A, hfg, h1, h2, sP, sT, sG, sN⟩ := exists_stable ((p : ℤ) ^ 2) P T G ((p : ℤ) * u1) u δ hPP hTT hGG (Or.inr hTP)
    (hG.elim (fun h => Or.inr h.2) fun h => Or.inl h.2) (hG.elim (fun h => Or.inl h.1) fun h => Or.inr h.1) Pt Tt Gt
    (fun i => toQ (N i)) (fun i => ⟨N i, rfl⟩) (fun i => (cP i).symm) (fun i => (cT i).symm) (fun i => (cG i).symm)
    iP iT iG iTG
  exact rat_coreQ p hp2 hk N a ha hN hsk hac P T G Pt Tt Gt cP cT cG u1 hu1 hPP u hu hTT hTP δ hGG hGTP A hfg h1 h2 sP sT sG sN

section Cases

variable (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) {k : ℕ} (hk : Odd k)
  (N : Fin 6 → Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ) (a : Fin 6 → ℤ) (ha : ∀ i, (a i : ZMod p) ≠ 0)
  (hN : ∀ i, N i * N i = (-(a i)) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ)) (hsk : ∀ i, (N i)ᵀ = -N i)
  (hac : ∀ i j, i ≠ j → AC (N i) (N j))
  (P1 P2 P3 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ) (t1 : P1ᵀ = P1) (t2 : P2ᵀ = P2) (t3 : P3ᵀ = P3)
  (c1 : ∀ i, Commute P1 (N i)) (c2 : ∀ i, Commute P2 (N i)) (c3 : ∀ i, Commute P3 (N i))
  (h12 : AC P1 P2) (h13 : AC P1 P3) (h23 : AC P2 P3) (u1 u2 u3 : ℤ)

include hp2 hk ha hN hsk hac t1 t2 t3 c1 c2 c3 h12 h13 h23

theorem case_a (hu1 : (u1 : ZMod p) ≠ 0) (hu3 : (u3 : ZMod p) ≠ 0)
    (s1 : P1 * P1 = ((p : ℤ) * u1) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ))
    (s2 : P2 * P2 = ((p : ℤ) * u2) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ))
    (s3 : P3 * P3 = ((p : ℤ) ^ 2 * u3) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ)) :
    IsSquare ((-(u1 * u2) : ℤ) : ZMod p) := by
  have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have e12 : P2 * P1 = -(P1 * P2) := h12.symm
  have c312 : Commute P3 (P1 * P2) := (aa h13 h23).symm
  have a121 : AC (P1 * P2) P1 := ac_left h12
  have s12 := ac_sq h12 s1 s2
  refine three_maps p hp2 hk N a ha hN hsk hac (toQ P1) ((p : ℚ)⁻¹ • toQ P3) ((p : ℚ)⁻¹ • toQ (P1 * P2)) ?_ ?_ ?_
    (fun i => commute_toQ (c1 i)) (fun i => ?_) (fun i => ?_) u1 hu1 ?_ u3 hu3 ?_ ?_ (-(u1 * u2)) ?_ (Or.inl ⟨?_, ?_⟩)
    ⟨P1, rfl⟩ ?_ ?_ ?_
  · rw [← toQ_transpose, t1]
  · rw [transpose_smul, ← toQ_transpose, t3]
  · rw [transpose_smul, ← toQ_transpose, transpose_mul, t1, t2, e12, toQ_neg, smul_neg]
  · have h := commute_smul (p : ℚ)⁻¹ 1 (commute_toQ (c3 i))
    rwa [one_smul] at h
  · have h := commute_smul (p : ℚ)⁻¹ 1 (commute_toQ ((c1 i).mul_left (c2 i)))
    rwa [one_smul] at h
  · rw [← toQ_mul, s1, toQ_smul, toQ_one]
  · refine sq_smul_toQ _ s3 ?_
    push_cast
    field_simp
  · have h := ac_smul (p : ℚ)⁻¹ 1 (ac_toQ h13.symm)
    rwa [one_smul] at h
  · refine sq_smul_toQ _ s12 ?_
    push_cast
    field_simp
  · exact commute_smul _ _ (commute_toQ c312.symm)
  · have h := ac_smul (p : ℚ)⁻¹ 1 (ac_toQ a121)
    rwa [one_smul] at h
  · refine isInt_smul_toQ P3 (p : ℤ) ?_
    push_cast
    field_simp
  · refine isInt_smul_toQ (P1 * P2) (p : ℤ) ?_
    push_cast
    field_simp
  · rw [smul_mul_smul_comm, ← toQ_mul]
    refine isInt_smul_toQ (P3 * (P1 * P2)) 1 ?_
    push_cast
    field_simp

theorem case_b (hu1 : (u1 : ZMod p) ≠ 0) (hu2 : (u2 : ZMod p) ≠ 0)
    (s1 : P1 * P1 = ((p : ℤ) * u1) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ))
    (s2 : P2 * P2 = ((p : ℤ) ^ 2 * u2) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ))
    (s3 : P3 * P3 = ((p : ℤ) ^ 2 * u3) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ)) :
    IsSquare ((-(u2 * u3) : ℤ) : ZMod p) := by
  have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have e23 : P3 * P2 = -(P2 * P3) := h23.symm
  have c231 : Commute (P2 * P3) P1 := aa h12.symm h13.symm
  have a232 : AC (P2 * P3) P2 := ac_left h23
  have s23 := ac_sq h23 s2 s3
  refine three_maps p hp2 hk N a ha hN hsk hac (toQ P1) ((p : ℚ)⁻¹ • toQ P2) (((p : ℚ)⁻¹ * (p : ℚ)⁻¹) • toQ (P2 * P3))
    ?_ ?_ ?_ (fun i => commute_toQ (c1 i)) (fun i => ?_) (fun i => ?_) u1 hu1 ?_ u2 hu2 ?_ ?_ (-(u2 * u3)) ?_
    (Or.inr ⟨?_, ?_⟩) ⟨P1, rfl⟩ ?_ ?_ ?_
  · rw [← toQ_transpose, t1]
  · rw [transpose_smul, ← toQ_transpose, t2]
  · rw [transpose_smul, ← toQ_transpose, transpose_mul, t2, t3, e23, toQ_neg, smul_neg]
  · have h := commute_smul (p : ℚ)⁻¹ 1 (commute_toQ (c2 i))
    rwa [one_smul] at h
  · have h := commute_smul ((p : ℚ)⁻¹ * (p : ℚ)⁻¹) 1 (commute_toQ ((c2 i).mul_left (c3 i)))
    rwa [one_smul] at h
  · rw [← toQ_mul, s1, toQ_smul, toQ_one]
  · refine sq_smul_toQ _ s2 ?_
    push_cast
    field_simp
  · have h := ac_smul (p : ℚ)⁻¹ 1 (ac_toQ h12.symm)
    rwa [one_smul] at h
  · refine sq_smul_toQ _ s23 ?_
    push_cast
    field_simp
  · exact ac_smul _ _ (ac_toQ a232)
  · have h := commute_smul ((p : ℚ)⁻¹ * (p : ℚ)⁻¹) 1 (commute_toQ c231)
    rwa [one_smul] at h
  · refine isInt_smul_toQ P2 (p : ℤ) ?_
    push_cast
    field_simp
  · refine isInt_smul_toQ (P2 * P3) 1 ?_
    push_cast
    field_simp
  · rw [smul_mul_smul_comm, ← toQ_mul, ← mul_assoc P2 P2 P3, s2, smul_mul_assoc, one_mul]
    refine ⟨((p : ℤ) * u2) • P3, ?_⟩
    rw [toQ_smul, toQ_smul, smul_smul, smul_smul]
    congr 1
    push_cast
    field_simp

end Cases

end OD4.TwoQ.Z
