import OD4.TenVar.Second

/-!
# The argument over a ring in which the needed square roots exist
-/

open Matrix

namespace OD4.TenVar

variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [CharZero R]

/-- Ten matrices of order `32 k` over `R`, `M i (M i)ᵀ = s i I`, pairwise anticommuting, such that
`s 0` and `s 0 * s i`, `i = 1, …, 7`, have invertible square roots. Then `(s 8 * s 9)^k` is a unit
times a square. -/
theorem core (h2 : IsUnit (2 : R)) {k : ℕ} (s : Fin 10 → ℕ) (hs : ∀ i, 0 < s i)
    (M : Fin 10 → Matrix (Fin (32 * k)) (Fin (32 * k)) R)
    (horth : ∀ i, M i * (M i)ᵀ = (s i : R) • 1)
    (hanti : ∀ i j, i ≠ j → M i * (M j)ᵀ + M j * (M i)ᵀ = 0)
    (hs0 : IsUnit (s 0 : R)) (r : Fin 10 → R)
    (hr : ∀ i : Fin 10, i ≠ 0 → (i : ℕ) < 8 → IsUnit (r i) ∧ r i * r i = (s 0 : R) * s i) :
    ∃ w z : R, IsUnit w ∧ ((s 8 : R) * s 9) ^ k * w = z ^ 2 := by
  have hsR : ∀ i, (s i : R) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hs i).ne'
  -- the transposed products
  have htm : ∀ i, (M i)ᵀ * M i = (s i : R) • 1 := by
    intro i
    have hdet : (M i).det ≠ 0 := by
      intro h
      have h' := congrArg Matrix.det (horth i)
      rw [Matrix.det_mul, h, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h'
      exact pow_ne_zero _ (hsR i) h'.symm
    have h0 : M i * ((M i)ᵀ * M i - (s i : R) • 1) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, horth i, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one, sub_self]
    have h1 := congrArg ((M i).adjugate * ·) h0
    simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_zero] at h1
    exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left hdet)
  have htanti : ∀ i j, i ≠ j → (M j)ᵀ * M i = -((M i)ᵀ * M j) := by
    intro i j hij
    have h := congrArg (fun A => (M i)ᵀ * A * M i) (hanti i j hij)
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at h
    have e1 : (M i)ᵀ * (M i * (M j)ᵀ) * M i = (s i : R) • ((M j)ᵀ * M i) := by
      rw [← Matrix.mul_assoc, htm i, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
    have e2 : (M i)ᵀ * (M j * (M i)ᵀ) * M i = (s i : R) • ((M i)ᵀ * M j) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc (M j), htm i, Matrix.mul_smul, Matrix.mul_one,
        Matrix.mul_smul]
    rw [e1, e2, ← smul_add] at h
    exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 h).resolve_left (hsR i))
  set F : Fin 10 → Matrix (Fin (32 * k)) (Fin (32 * k)) R := fun i => (M 0)ᵀ * M i with hF
  have hFsk : ∀ i, i ≠ 0 → (F i)ᵀ = -F i := by
    intro i hi
    simp only [hF, transpose_mul, transpose_transpose]
    exact htanti 0 i hi.symm
  have hFmul : ∀ i j, i ≠ 0 → F i * F j = -((s 0 : R) • ((M i)ᵀ * M j)) := by
    intro i j hi
    have h : M i * (M 0)ᵀ = -(M 0 * (M i)ᵀ) := eq_neg_of_add_eq_zero_left (hanti i 0 hi)
    calc F i * F j = (M 0)ᵀ * (M i * (M 0)ᵀ) * M j := by simp only [hF, Matrix.mul_assoc]
      _ = -(((M 0)ᵀ * M 0) * ((M i)ᵀ * M j)) := by
          rw [h]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -((s 0 : R) • ((M i)ᵀ * M j)) := by rw [htm 0, Matrix.smul_mul, Matrix.one_mul]
  have hFsq : ∀ i, i ≠ 0 → F i * F i = -(((s 0 : R) * s i) • 1) := by
    intro i hi
    rw [hFmul i i hi, htm i, smul_smul]
  have hFac : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → AC (F i) (F j) := by
    intro i j hi hj hij
    show F i * F j = -(F j * F i)
    rw [hFmul i j hi, hFmul j i hj, htanti i j hij, smul_neg, neg_neg]
  -- the six matrices with square `-1`
  have hinv : ∀ i : Fin 10, ∃ ri : R, i ≠ 0 → (i : ℕ) < 8 → r i * ri = 1 := by
    intro i
    by_cases hi : i ≠ 0 ∧ (i : ℕ) < 8
    · obtain ⟨ri, h⟩ := (hr i hi.1 hi.2).1.exists_right_inv
      exact ⟨ri, fun _ _ => h⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose ri hri using hinv
  set H : Fin 10 → Matrix (Fin (32 * k)) (Fin (32 * k)) R := fun i => ri i • F i with hH
  have hHsk : ∀ i, i ≠ 0 → (H i)ᵀ = -H i := by
    intro i hi
    simp only [hH, transpose_smul, hFsk i hi, smul_neg]
  have hHsq : ∀ i : Fin 10, i ≠ 0 → (i : ℕ) < 8 → H i * H i = -1 := by
    intro i hi h8
    have e : ri i * ri i * ((s 0 : R) * s i) = 1 := by
      rw [← (hr i hi h8).2]
      linear_combination (r i * ri i + 1) * hri i hi h8
    simp only [hH, Matrix.smul_mul, Matrix.mul_smul, hFsq i hi, smul_neg, smul_smul]
    rw [← mul_assoc, e, one_smul]
  have hHac : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → AC (H i) (H j) := by
    intro i j hi hj hij
    show H i * H j = -(H j * H i)
    simp only [hH, Matrix.smul_mul, Matrix.mul_smul]
    rw [hFac i j hi hj hij, smul_neg, smul_neg, smul_comm]
  have hHF : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → AC (H i) (F j) := by
    intro i j hi hj hij
    show H i * F j = -(F j * H i)
    simp only [hH, Matrix.smul_mul, Matrix.mul_smul]
    rw [hFac i j hi hj hij, smul_neg]
  have mk : ∀ a b c : Fin 10, a ≠ 0 → b ≠ 0 → c ≠ 0 → (a : ℕ) < 8 → (b : ℕ) < 8 →
      (c : ℕ) < 8 → a ≠ b → a ≠ c → b ≠ c → Triple (H a) (H b) (H c) :=
    fun a b c a0 b0 c0 a8 b8 c8 ab ac bc =>
      ⟨hHsq a a0 a8, hHsq b b0 b8, hHsq c c0 c8, hHac a b a0 b0 ab, hHac a c a0 c0 ac,
        hHac b c b0 c0 bc⟩
  have T1 : Triple (H 1) (H 2) (H 4) := by apply mk <;> decide
  have T2 : Triple (H 2) (H 3) (H 5) := by apply mk <;> decide
  have T3 : Triple (H 3) (H 4) (H 6) := by apply mk <;> decide
  have TA : Triple (H 1) (H 2) (H 3) := by apply mk <;> decide
  have TB : Triple (H 4) (H 5) (H 6) := by apply mk <;> decide
  have ac : ∀ i j : Fin 10, i ≠ 0 → j ≠ 0 → i ≠ j → AC (H i) (H j) := hHac
  -- the idempotent
  set U1 := H 1 * H 2 * H 4 with hU1
  set U2 := H 2 * H 3 * H 5 with hU2
  set U3 := H 3 * H 4 * H 6 with hU3
  have c12 : Commute U1 U2 := by
    have a1 : Commute U1 (H 2) := T1.comm₂
    have a2 : AC U1 (H 3) := T1.anti (ac _ _ (by decide) (by decide) (by decide))
      (ac _ _ (by decide) (by decide) (by decide)) (ac _ _ (by decide) (by decide) (by decide))
    have a3 : AC U1 (H 5) := T1.anti (ac _ _ (by decide) (by decide) (by decide))
      (ac _ _ (by decide) (by decide) (by decide)) (ac _ _ (by decide) (by decide) (by decide))
    rw [hU2, mul_assoc]
    exact a1.mul_right (a2.symm.mul_AC a3.symm).symm
  have c13 : Commute U1 U3 := by
    have a1 : AC U1 (H 3) := T1.anti (ac _ _ (by decide) (by decide) (by decide))
      (ac _ _ (by decide) (by decide) (by decide)) (ac _ _ (by decide) (by decide) (by decide))
    have a2 : Commute U1 (H 4) := T1.comm₃
    have a3 : AC U1 (H 6) := T1.anti (ac _ _ (by decide) (by decide) (by decide))
      (ac _ _ (by decide) (by decide) (by decide)) (ac _ _ (by decide) (by decide) (by decide))
    exact ((AC.mul_comm' a1.symm a2.symm).symm |> fun h => (h.symm.mul_AC a3.symm).symm)
  have c23 : Commute U2 U3 := by
    have a1 : Commute U2 (H 3) := T2.comm₂
    have a2 : AC U2 (H 4) := T2.anti (ac _ _ (by decide) (by decide) (by decide))
      (ac _ _ (by decide) (by decide) (by decide)) (ac _ _ (by decide) (by decide) (by decide))
    have a3 : AC U2 (H 6) := T2.anti (ac _ _ (by decide) (by decide) (by decide))
      (ac _ _ (by decide) (by decide) (by decide)) (ac _ _ (by decide) (by decide) (by decide))
    rw [hU3, mul_assoc]
    exact a1.mul_right (a2.symm.mul_AC a3.symm).symm
  -- traces
  have h1U1 : Commute (H 1) U1 := T1.comm₁.symm
  have h2U1 : Commute (H 2) U1 := T1.comm₂.symm
  have h2U2 : Commute (H 2) U2 := T2.comm₁.symm
  have h3U1 : AC (H 3) U1 := (T1.anti (ac _ _ (by decide) (by decide) (by decide))
    (ac _ _ (by decide) (by decide) (by decide)) (ac _ _ (by decide) (by decide) (by decide))).symm
  have h1U2 : AC (H 1) U2 := (T2.anti (ac _ _ (by decide) (by decide) (by decide))
    (ac _ _ (by decide) (by decide) (by decide)) (ac _ _ (by decide) (by decide) (by decide))).symm
  have h1U3 : AC (H 1) U3 := (T3.anti (ac _ _ (by decide) (by decide) (by decide))
    (ac _ _ (by decide) (by decide) (by decide)) (ac _ _ (by decide) (by decide) (by decide))).symm
  have h2U3 : AC (H 2) U3 := (T3.anti (ac _ _ (by decide) (by decide) (by decide))
    (ac _ _ (by decide) (by decide) (by decide)) (ac _ _ (by decide) (by decide) (by decide))).symm
  have cm : ∀ {x y z : Matrix (Fin (32 * k)) (Fin (32 * k)) R}, Commute x y → AC x z →
      AC x (y * z) := fun h h' => (AC.comm_mul h.symm h'.symm).symm
  have ma : ∀ {x y z : Matrix (Fin (32 * k)) (Fin (32 * k)) R}, AC x y → Commute x z →
      AC x (y * z) := fun h h' => (AC.mul_comm' h.symm h'.symm).symm
  have h11 : H 1 * H 1 = -1 := T1.sa
  have h22 : H 2 * H 2 = -1 := T1.sb
  have h33 : H 3 * H 3 = -1 := T2.sb
  have t1 : U1.trace = 0 := trace_eq_zero_of_AC h2 h33 h3U1
  have t2 : U2.trace = 0 := trace_eq_zero_of_AC h2 h11 h1U2
  have t3 : U3.trace = 0 := trace_eq_zero_of_AC h2 h11 h1U3
  have t12 : (U1 * U2).trace = 0 := trace_eq_zero_of_AC h2 h11 (cm h1U1 h1U2)
  have t13 : (U1 * U3).trace = 0 := trace_eq_zero_of_AC h2 h11 (cm h1U1 h1U3)
  have t23 : (U2 * U3).trace = 0 := trace_eq_zero_of_AC h2 h22 (cm h2U2 h2U3)
  have t123 : (U1 * U2 * U3).trace = 0 := by
    have : Commute (H 2) (U1 * U2) := h2U1.mul_right h2U2
    exact trace_eq_zero_of_AC h2 h22 (cm this h2U3)
  obtain ⟨c2, hc2⟩ := h2.exists_right_inv
  set c : R := c2 * c2 * c2 with hc
  have h8c : c * 8 = 1 := by
    have : c * 8 = (2 * c2) * (2 * c2) * (2 * c2) := by rw [hc]; ring
    rw [this, hc2, one_mul, one_mul]
  set P := (1 + U1) * (1 + U2) * (1 + U3) with hP
  set e := c • P with he
  have d1 : Commute (1 + U1) (1 + U2) :=
    (Commute.one_left _).add_left ((Commute.one_right _).add_right c12)
  have d2 : Commute (1 + U1) (1 + U3) :=
    (Commute.one_left _).add_left ((Commute.one_right _).add_right c13)
  have d3 : Commute (1 + U2) (1 + U3) :=
    (Commute.one_left _).add_left ((Commute.one_right _).add_right c23)
  have sq2 : ∀ U : Matrix (Fin (32 * k)) (Fin (32 * k)) R, U * U = 1 →
      (1 + U) ^ 2 = (2 : R) • (1 + U) := by
    intro U hU
    rw [sq, add_mul, one_mul, mul_add, mul_one, hU, two_smul, add_comm U 1]
  have hee : e * e = e := by
    have hPP : P * P = (8 : R) • P := by
      rw [← sq, hP, (d2.mul_left d3).mul_pow, d1.mul_pow, sq2 U1 T1.sq, sq2 U2 T2.sq,
        sq2 U3 T3.sq]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      norm_num
    rw [he, Matrix.smul_mul, Matrix.mul_smul, hPP, smul_smul, smul_smul,
      show c * c * 8 = c by rw [mul_assoc, h8c, mul_one]]
  have U1T : U1ᵀ = U1 := T1.symm_mat (hHsk _ (by decide)) (hHsk _ (by decide))
    (hHsk _ (by decide))
  have U2T : U2ᵀ = U2 := T2.symm_mat (hHsk _ (by decide)) (hHsk _ (by decide))
    (hHsk _ (by decide))
  have U3T : U3ᵀ = U3 := T3.symm_mat (hHsk _ (by decide)) (hHsk _ (by decide))
    (hHsk _ (by decide))
  have heT : eᵀ = e := by
    have : Pᵀ = P := by
      rw [hP, transpose_mul, transpose_mul]
      simp only [transpose_add, transpose_one, U1T, U2T, U3T]
      rw [d1.symm.eq]
      exact (d2.symm.mul_right d3.symm).eq
    rw [he, transpose_smul, this]
  have htre : e.trace = ((4 * k : ℕ) : R) := by
    have hPx : P = 1 + U1 + U2 + U3 + U1 * U2 + U1 * U3 + U2 * U3 + U1 * U2 * U3 := by
      rw [hP]
      simp only [mul_add, add_mul, one_mul, mul_one]
      abel
    have : P.trace = ((32 * k : ℕ) : R) := by
      rw [hPx]
      simp only [Matrix.trace_add, t1, t2, t3, t12, t13, t23, t123, add_zero, Matrix.trace_one,
        Fintype.card_fin]
    rw [he, Matrix.trace_smul, this, smul_eq_mul]
    push_cast
    linear_combination (4 * (k : R)) * h8c
  -- restriction to the image of `e`
  obtain ⟨V, X, hXV, hVX, hG, hGu⟩ := exists_restrict (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) R)
    e transpose_one (by rw [Matrix.det_one]; exact isUnit_one) hee
    (by rw [Matrix.mul_one, Matrix.one_mul, heT]) (4 * k) htre
  rw [Matrix.mul_one] at hG hGu
  -- the three self-adjoint operators
  set w := (H 1 * H 2 * H 3) * (H 4 * H 5 * H 6) with hw
  have AB : AC (H 1 * H 2 * H 3) (H 4 * H 5 * H 6) := by
    have a : ∀ j : Fin 10, j ≠ 0 → 1 ≠ j → 2 ≠ j → 3 ≠ j → AC (H 1 * H 2 * H 3) (H j) :=
      fun j j0 j1 j2 j3 => TA.anti (ac _ _ (by decide) j0 j1) (ac _ _ (by decide) j0 j2)
        (ac _ _ (by decide) j0 j3)
    have a4 := a 4 (by decide) (by decide) (by decide) (by decide)
    have a5 := a 5 (by decide) (by decide) (by decide) (by decide)
    have a6 := a 6 (by decide) (by decide) (by decide) (by decide)
    exact (AC.comm_mul (a4.symm.mul_AC a5.symm).symm.symm a6.symm).symm
  have wT : wᵀ = -w := by
    have A : (H 1 * H 2 * H 3)ᵀ = H 1 * H 2 * H 3 := TA.symm_mat (hHsk _ (by decide))
      (hHsk _ (by decide)) (hHsk _ (by decide))
    have B : (H 4 * H 5 * H 6)ᵀ = H 4 * H 5 * H 6 := TB.symm_mat (hHsk _ (by decide))
      (hHsk _ (by decide)) (hHsk _ (by decide))
    rw [hw, transpose_mul, A, B]
    exact AB.symm
  have ww : w * w = -1 := by
    have : w * w = -(((H 1 * H 2 * H 3) * (H 1 * H 2 * H 3)) *
        ((H 4 * H 5 * H 6) * (H 4 * H 5 * H 6))) := by
      rw [hw, mul_assoc, ← mul_assoc (H 4 * H 5 * H 6), AB.symm, neg_mul, mul_neg]
      simp only [mul_assoc]
    rw [this, TA.sq, TB.sq, one_mul]
  have wH : ∀ i : Fin 10, i ≠ 0 → (i : ℕ) < 7 → AC (H i) w := by
    intro i hi h7
    have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
      revert hi h7; revert i; decide
    have inA : Commute (H 1) (H 1 * H 2 * H 3) ∧ Commute (H 2) (H 1 * H 2 * H 3) ∧
        Commute (H 3) (H 1 * H 2 * H 3) := ⟨TA.comm₁.symm, TA.comm₂.symm, TA.comm₃.symm⟩
    have inB : Commute (H 4) (H 4 * H 5 * H 6) ∧ Commute (H 5) (H 4 * H 5 * H 6) ∧
        Commute (H 6) (H 4 * H 5 * H 6) := ⟨TB.comm₁.symm, TB.comm₂.symm, TB.comm₃.symm⟩
    have outA : ∀ j : Fin 10, j ≠ 0 → 1 ≠ j → 2 ≠ j → 3 ≠ j → AC (H j) (H 1 * H 2 * H 3) :=
      fun j j0 j1 j2 j3 => (TA.anti (ac _ _ (by decide) j0 j1) (ac _ _ (by decide) j0 j2)
        (ac _ _ (by decide) j0 j3)).symm
    have outB : ∀ j : Fin 10, j ≠ 0 → 4 ≠ j → 5 ≠ j → 6 ≠ j → AC (H j) (H 4 * H 5 * H 6) :=
      fun j j0 j1 j2 j3 => (TB.anti (ac _ _ (by decide) j0 j1) (ac _ _ (by decide) j0 j2)
        (ac _ _ (by decide) j0 j3)).symm
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm inA.1 (outB 1 (by decide) (by decide) (by decide) (by decide))
    · exact cm inA.2.1 (outB 2 (by decide) (by decide) (by decide) (by decide))
    · exact cm inA.2.2 (outB 3 (by decide) (by decide) (by decide) (by decide))
    · exact ma (outA 4 (by decide) (by decide) (by decide) (by decide)) inB.1
    · exact ma (outA 5 (by decide) (by decide) (by decide) (by decide)) inB.2.1
    · exact ma (outA 6 (by decide) (by decide) (by decide) (by decide)) inB.2.2
  have wF : ∀ j : Fin 10, 7 ≤ (j : ℕ) → Commute w (F j) := by
    intro j hj
    have j0 : j ≠ 0 := by rintro rfl; simp at hj
    have ne : ∀ i : Fin 10, (i : ℕ) < 7 → i ≠ j := fun i hi h => by subst h; omega
    have hf : ∀ i : Fin 10, i ≠ 0 → (i : ℕ) < 7 → AC (H i) (F j) :=
      fun i i0 i7 => hHF i j i0 j0 (ne i i7)
    have A : AC (H 1 * H 2 * H 3) (F j) := TA.anti (hf 1 (by decide) (by decide))
      (hf 2 (by decide) (by decide)) (hf 3 (by decide) (by decide))
    have B : AC (H 4 * H 5 * H 6) (F j) := TB.anti (hf 4 (by decide) (by decide))
      (hf 5 (by decide) (by decide)) (hf 6 (by decide) (by decide))
    exact A.mul_AC B
  set C : Fin 10 → Matrix (Fin (32 * k)) (Fin (32 * k)) R := fun j => w * F j with hC
  have CT : ∀ j : Fin 10, 7 ≤ (j : ℕ) → (C j)ᵀ = C j := by
    intro j hj
    have j0 : j ≠ 0 := by rintro rfl; simp at hj
    simp only [hC, transpose_mul, hFsk j j0, wT, neg_mul_neg]
    exact (wF j hj).eq.symm
  have CC : ∀ j l : Fin 10, 7 ≤ (j : ℕ) → C j * C l = -(F j * F l) := by
    intro j l hj
    calc C j * C l = w * (F j * w) * F l := by simp only [hC, mul_assoc]
      _ = (w * w) * (F j * F l) := by rw [← (wF j hj).eq]; simp only [mul_assoc]
      _ = -(F j * F l) := by rw [ww, neg_one_mul]
  have Csq : ∀ j : Fin 10, 7 ≤ (j : ℕ) → C j * C j = ((s 0 : R) * s j) • 1 := by
    intro j hj
    have j0 : j ≠ 0 := by rintro rfl; simp at hj
    rw [CC j j hj, hFsq j j0, neg_neg]
  have Cac : ∀ j l : Fin 10, 7 ≤ (j : ℕ) → 7 ≤ (l : ℕ) → j ≠ l → AC (C j) (C l) := by
    intro j l hj hl hjl
    have j0 : j ≠ 0 := by rintro rfl; simp at hj
    have l0 : l ≠ 0 := by rintro rfl; simp at hl
    show C j * C l = -(C l * C j)
    rw [CC j l hj, CC l j hl, hFac j l j0 l0 hjl, neg_neg]
  have HC : ∀ (i j : Fin 10), i ≠ 0 → (i : ℕ) < 7 → 7 ≤ (j : ℕ) → Commute (H i) (C j) := by
    intro i j i0 i7 hj
    have j0 : j ≠ 0 := by rintro rfl; simp at hj
    have hij : i ≠ j := fun h => by subst h; omega
    exact (wH i i0 i7).symm.symm |> fun h => by
      have h' : AC (F j) (H i) := (hHF i j i0 j0 hij).symm
      exact (AC.mul_AC h.symm h').symm
  have eC : ∀ j : Fin 10, 7 ≤ (j : ℕ) → e * C j = C j * e := by
    intro j hj
    have k1 : ∀ i : Fin 10, i ≠ 0 → (i : ℕ) < 7 → Commute (C j) (H i) :=
      fun i i0 i7 => (HC i j i0 i7 hj).symm
    have u1 : Commute (C j) U1 := ((k1 1 (by decide) (by decide)).mul_right
      (k1 2 (by decide) (by decide))).mul_right (k1 4 (by decide) (by decide))
    have u2 : Commute (C j) U2 := ((k1 2 (by decide) (by decide)).mul_right
      (k1 3 (by decide) (by decide))).mul_right (k1 5 (by decide) (by decide))
    have u3 : Commute (C j) U3 := ((k1 3 (by decide) (by decide)).mul_right
      (k1 4 (by decide) (by decide))).mul_right (k1 6 (by decide) (by decide))
    have hPc : Commute (C j) P := (((Commute.one_right _).add_right u1).mul_right
      ((Commute.one_right _).add_right u2)).mul_right ((Commute.one_right _).add_right u3)
    rw [he, Matrix.smul_mul, Matrix.mul_smul, hPc.eq]
  set D : Fin 10 → Matrix (Fin (4 * k)) (Fin (4 * k)) R := fun j => X * C j * V with hD
  have DG : ∀ j : Fin 10, 7 ≤ (j : ℕ) → (D j)ᵀ * (Vᵀ * V) = (Vᵀ * V) * D j := by
    intro j hj
    have h := gram_restrict (G := (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) R)) hXV hVX (eC j hj)
    rw [Matrix.mul_one, Matrix.one_mul] at h
    have h' := congrArg Matrix.transpose h
    rw [transpose_mul, hG] at h'
    simp only [hD]
    rw [h', h, transpose_mul, transpose_mul, transpose_transpose, CT j hj]
    simp only [hC, Matrix.mul_assoc]
  have DD : ∀ j l : Fin 10, 7 ≤ (l : ℕ) → D j * D l = X * (C j * C l) * V :=
    fun j l hl => restrict_mul hXV hVX (eC l hl)
  have Dsq : ∀ j : Fin 10, 7 ≤ (j : ℕ) → D j * D j = ((s 0 : R) * s j) • 1 := by
    intro j hj
    rw [DD j j hj, Csq j hj, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hXV]
  have Dac : ∀ j l : Fin 10, 7 ≤ (j : ℕ) → 7 ≤ (l : ℕ) → j ≠ l → AC (D j) (D l) := by
    intro j l hj hl hjl
    show D j * D l = -(D l * D j)
    rw [DD j l hl, DD l j hj, Cac j l hj hl hjl, Matrix.mul_neg, Matrix.neg_mul]
  have h7 := hr 7 (by decide) (by decide)
  have A2 : D 7 * D 7 = (r 7 * r 7) • 1 := by rw [Dsq 7 (by decide), h7.2]
  obtain ⟨u, z, hu, h⟩ := second_step h2 (Vᵀ * V) (D 7) (D 8) (D 9) hG hGu (DG 7 (by decide))
    (DG 8 (by decide)) (DG 9 (by decide)) (Dac 7 8 (by decide) (by decide) (by decide))
    (Dac 7 9 (by decide) (by decide) (by decide)) (Dac 8 9 (by decide) (by decide) (by decide))
    (r 7) ((s 0 : R) * s 8) ((s 0 : R) * s 9) h7.1 (mul_ne_zero (hsR 0) (hsR 8)) A2
    (Dsq 8 (by decide)) (Dsq 9 (by decide))
  refine ⟨(s 0 : R) ^ (2 * k) * u, z, (hs0.pow _).mul hu, ?_⟩
  rw [← h]; ring

end OD4.TenVar
