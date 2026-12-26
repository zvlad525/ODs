import OD4.TwoQ.ZDual
import OD4.TwoQ.LiftQ

/-!
# From rational matrices and a stable lattice to `int_coreQ`

`rat_int_coreQ` is `int_coreQ` with the identities stated over `ℚ`. `rat_coreQ`: `P`, `T`, `G` are rational matrices, `N i` integer
matrices with the usual relations, `A` is a finitely generated lattice that contains `ℤⁿ` and is mapped to itself by all of
them, and `p² (x · y)` is an integer for all `x`, `y` in `A`; then `δ = G²` is a square modulo `p`.
-/

open Matrix

namespace OD4.TwoQ.Z

open OD4.TwoP

variable {n : ℕ}

lemma ac_of_toQ {X Y : Matrix (Fin n) (Fin n) ℤ} (h : AC (toQ X) (toQ Y)) : AC X Y := by
  unfold AC at *
  apply toQ_inj
  rw [toQ_neg, toQ_mul, toQ_mul, h]

lemma commute_of_toQ {X Y : Matrix (Fin n) (Fin n) ℤ} (h : Commute (toQ X) (toQ Y)) : Commute X Y := by
  apply toQ_inj
  rw [toQ_mul, toQ_mul]
  exact h

theorem rat_int_coreQ (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) {k : ℕ} (hk : Odd k)
    (N D : Fin 6 → Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ) (a : Fin 6 → ℤ) (ha : ∀ i, (a i : ZMod p) ≠ 0)
    (hN : ∀ i, toQ (N i) * toQ (N i) = ((-(a i) : ℤ) : ℚ) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℚ))
    (hac : ∀ i j, i ≠ j → AC (toQ (N i)) (toQ (N j)))
    (F S P T G C M W V : Matrix (Fin (32 * k)) (Fin (32 * k)) ℚ)
    (iF : IsInt F) (iS : IsInt S) (iP : IsInt P) (iT : IsInt T) (iG : IsInt G) (iC : IsInt C) (iM : IsInt M)
    (iW : IsInt W) (iV : IsInt V)
    (hφ : Fᵀ = F) (hψ : Sᵀ = S)
    (hSF : S * F = ((p : ℤ) : ℚ) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℚ))
    (hFS : F * S = ((p : ℤ) : ℚ) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℚ))
    (Nφ : ∀ i, toQ (N i) * F = -(F * (toQ (N i))ᵀ)) (Nψ : ∀ i, (toQ (N i))ᵀ * S = -(S * toQ (N i)))
    (cπ : ∀ i, Commute P (toQ (N i))) (ct : ∀ i, Commute T (toQ (N i))) (cg : ∀ i, Commute G (toQ (N i)))
    (πφ : P * F = F * Pᵀ) (πψ : Pᵀ * S = S * P) (tφ : T * F = F * Tᵀ) (tψ : Tᵀ * S = S * T)
    (gφ : G * F = -(F * Gᵀ)) (gψ : Gᵀ * S = -(S * G))
    (u1 : ℤ) (hu1 : (u1 : ZMod p) ≠ 0)
    (hPP : P * P = (((p : ℤ) * u1 : ℤ) : ℚ) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℚ))
    (u : ℤ) (hu : (u : ZMod p) ≠ 0) (htt : T * T = (u : ℚ) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℚ))
    (htπ : AC T P)
    (δ : ℤ) (hgg : G * G = (δ : ℚ) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℚ)) (hgτ : AC G (T * P))
    (hC0 : Cᵀ * S * C = (((p : ℤ) : ℚ) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℚ)) * W) (hWV : W * V = 1)
    (hCM : C * M = F) (hCN : ∀ i, toQ (N i) * C = C * toQ (D i)) : IsSquare ((δ : ℤ) : ZMod p) := by
  obtain ⟨F, rfl⟩ := iF
  obtain ⟨S, rfl⟩ := iS
  obtain ⟨P, rfl⟩ := iP
  obtain ⟨T, rfl⟩ := iT
  obtain ⟨G, rfl⟩ := iG
  obtain ⟨C, rfl⟩ := iC
  obtain ⟨M, rfl⟩ := iM
  obtain ⟨W, rfl⟩ := iW
  obtain ⟨V, rfl⟩ := iV
  refine int_coreQ p hp2 hk N a ha (fun i => toQ_inj ?_) (fun i j hij => ac_of_toQ (hac i j hij)) F S P T G C M W V
    (toQ_inj hφ) (toQ_inj hψ) (toQ_inj ?_) (toQ_inj ?_) (fun i => toQ_inj ?_) (fun i => toQ_inj ?_)
    (fun i => commute_of_toQ (cπ i)) (fun i => commute_of_toQ (ct i)) (fun i => commute_of_toQ (cg i))
    (toQ_inj ?_) (toQ_inj ?_) (toQ_inj ?_) (toQ_inj ?_) (toQ_inj ?_) (toQ_inj ?_) u1 hu1 (toQ_inj ?_) u hu (toQ_inj ?_)
    (ac_of_toQ htπ) δ (toQ_inj ?_) (ac_of_toQ ?_) (toQ_inj ?_) (toQ_inj ?_) (toQ_inj ?_)
    (fun i => ⟨D i, toQ_inj ?_⟩)
  · rw [toQ_mul, toQ_smul, toQ_one, hN i]
  · rw [toQ_mul, toQ_smul, toQ_one, hSF]
  · rw [toQ_mul, toQ_smul, toQ_one, hFS]
  · rw [toQ_mul, toQ_neg, toQ_mul, toQ_transpose, Nφ i]
  · rw [toQ_mul, toQ_neg, toQ_mul, toQ_transpose, Nψ i]
  · rw [toQ_mul, toQ_mul, toQ_transpose, πφ]
  · rw [toQ_mul, toQ_mul, toQ_transpose, πψ]
  · rw [toQ_mul, toQ_mul, toQ_transpose, tφ]
  · rw [toQ_mul, toQ_mul, toQ_transpose, tψ]
  · rw [toQ_mul, toQ_neg, toQ_mul, toQ_transpose, gφ]
  · rw [toQ_mul, toQ_neg, toQ_mul, toQ_transpose, gψ]
  · rw [toQ_mul, toQ_smul, toQ_one, hPP]
  · rw [toQ_mul, toQ_smul, toQ_one, htt]
  · rw [toQ_mul, toQ_smul, toQ_one, hgg]
  · rw [toQ_mul]
    exact hgτ
  · rw [toQ_mul, toQ_mul, toQ_mul, toQ_transpose, toQ_smul, toQ_one, hC0]
  · rw [toQ_mul, toQ_one, hWV]
  · rw [toQ_mul, hCM]
  · rw [toQ_mul, toQ_mul, hCN i]

/-- `Bᵀ g B⁻ᵀ` is integral if `gᵀ` maps the lattice of `B` to itself -/
lemma isInt_conj {L : Submodule ℤ (Fin n → ℚ)} {B : Matrix (Fin n) (Fin n) ℚ} (hB : IsBas L B)
    {g : Matrix (Fin n) (Fin n) ℚ} (hg : Stab gᵀ L) : IsInt (Bᵀ * g * (B⁻¹)ᵀ) := by
  have h : IsInt (B⁻¹ * (gᵀ * B)) := by
    refine isInt_inv_mul hB.1 fun z => ?_
    rw [← mulVec_mulVec]
    exact (hB.2 _).1 (hg _ ((hB.2 _).2 ⟨z, rfl⟩))
  have h2 := h.transpose
  rwa [transpose_mul, transpose_mul, transpose_transpose] at h2

theorem rat_coreQ (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) {k : ℕ} (hk : Odd k)
    (N : Fin 6 → Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ) (a : Fin 6 → ℤ) (ha : ∀ i, (a i : ZMod p) ≠ 0)
    (hN : ∀ i, N i * N i = (-(a i)) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ)) (hsk : ∀ i, (N i)ᵀ = -N i)
    (hac : ∀ i j, i ≠ j → AC (N i) (N j))
    (P T G : Matrix (Fin (32 * k)) (Fin (32 * k)) ℚ) (Pt : Pᵀ = P) (Tt : Tᵀ = T) (Gt : Gᵀ = -G)
    (cP : ∀ i, Commute P (toQ (N i))) (cT : ∀ i, Commute T (toQ (N i))) (cG : ∀ i, Commute G (toQ (N i)))
    (u1 : ℤ) (hu1 : (u1 : ZMod p) ≠ 0)
    (hPP : P * P = (((p : ℤ) * u1 : ℤ) : ℚ) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℚ))
    (u : ℤ) (hu : (u : ZMod p) ≠ 0) (hTT : T * T = (u : ℚ) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℚ))
    (hTP : AC T P)
    (δ : ℤ) (hGG : G * G = (δ : ℚ) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℚ)) (hGTP : AC G (T * P))
    (A : Submodule ℤ (Fin (32 * k) → ℚ)) (hfg : A.FG) (h1 : Zn (32 * k) ≤ A)
    (h2 : A ≤ dualL (scaleL ((p : ℤ) ^ 2) A)) (sP : Stab P A) (sT : Stab T A) (sG : Stab G A)
    (sN : ∀ i, Stab (toQ (N i)) A) : IsSquare ((δ : ℤ) : ZMod p) := by
  have p0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hp.out.ne_zero
  obtain ⟨L, F1, B, B1, hB, hB1, LF, pL, FF, FF', sL, sF⟩ := exists_pair (p : ℤ) p0 A hfg h1 h2
  have LL : L ≤ dualL L := (LF.trans FF).trans (dualL_anti LF)
  have Nt : ∀ i, (toQ (N i))ᵀ = -toQ (N i) := fun i => by rw [← toQ_transpose, hsk, toQ_neg]
  have NtA : ∀ i, Stab (toQ (N i))ᵀ A := fun i => by rw [Nt]; exact (sN i).neg
  have NZ : ∀ i, Stab (toQ (N i)) (Zn (32 * k)) := fun i => IsInt.stab ⟨N i, rfl⟩
  have NtZ : ∀ i, Stab (toQ (N i))ᵀ (Zn (32 * k)) := fun i => by rw [Nt]; exact (NZ i).neg
  have tL : ∀ g : Matrix (Fin (32 * k)) (Fin (32 * k)) ℚ, Stab g A → Stab gᵀ A → Stab gᵀ L := fun g h h' =>
    sL gᵀ h' (by rwa [transpose_transpose])
  -- the inverse matrices
  obtain ⟨J, hJ⟩ : ∃ J, J = B⁻¹ := ⟨_, rfl⟩
  obtain ⟨J1, hJ1⟩ : ∃ J, J = B1⁻¹ := ⟨_, rfl⟩
  have JB : J * B = 1 := by rw [hJ]; exact nonsing_inv_mul B hB.1
  have BJ : B * J = 1 := by rw [hJ]; exact mul_nonsing_inv B hB.1
  have BJ1 : B1 * J1 = 1 := by rw [hJ1]; exact mul_nonsing_inv B1 hB1.1
  have JBt : Jᵀ * Bᵀ = 1 := by rw [← transpose_mul, BJ, transpose_one]
  have BJt : Bᵀ * Jᵀ = 1 := by rw [← transpose_mul, JB, transpose_one]
  have BJ1t : J1ᵀ * B1ᵀ = 1 := by rw [← transpose_mul, BJ1, transpose_one]
  have J1B1 : J1 * B1 = 1 := by rw [hJ1]; exact nonsing_inv_mul B1 hB1.1
  have BJ1t' : B1ᵀ * J1ᵀ = 1 := by rw [← transpose_mul, J1B1, transpose_one]
  have BJ' : ∀ X : Matrix (Fin (32 * k)) (Fin (32 * k)) ℚ, B * (J * X) = X := fun X => by
    rw [← mul_assoc, BJ, one_mul]
  have JB' : ∀ X : Matrix (Fin (32 * k)) (Fin (32 * k)) ℚ, J * (B * X) = X := fun X => by
    rw [← mul_assoc, JB, one_mul]
  have BJ1' : ∀ X : Matrix (Fin (32 * k)) (Fin (32 * k)) ℚ, B1 * (J1 * X) = X := fun X => by
    rw [← mul_assoc, BJ1, one_mul]
  have JBt' : ∀ X : Matrix (Fin (32 * k)) (Fin (32 * k)) ℚ, Jᵀ * (Bᵀ * X) = X := fun X => by
    rw [← mul_assoc, JBt, one_mul]
  have BJt' : ∀ X : Matrix (Fin (32 * k)) (Fin (32 * k)) ℚ, Bᵀ * (Jᵀ * X) = X := fun X => by
    rw [← mul_assoc, BJt, one_mul]
  -- conjugation by `Bᵀ`
  obtain ⟨cj, hcj⟩ : ∃ cj : Matrix (Fin (32 * k)) (Fin (32 * k)) ℚ → Matrix (Fin (32 * k)) (Fin (32 * k)) ℚ,
      ∀ g, cj g = Bᵀ * g * Jᵀ := ⟨_, fun _ => rfl⟩
  have cjm : ∀ g h, cj g * cj h = cj (g * h) := fun g h => by
    simp only [hcj, mul_assoc, JBt']
  have cjn : ∀ g, cj (-g) = -cj g := fun g => by rw [hcj, hcj, mul_neg, neg_mul]
  have cjs : ∀ c : ℚ, cj (c • 1) = c • 1 := fun c => by
    rw [hcj, mul_smul_comm, smul_mul_assoc, mul_one, BJt]
  have cjac : ∀ g h, AC g h → AC (cj g) (cj h) := fun g h e => by
    unfold AC at *
    rw [cjm, cjm, e, cjn]
  have cjc : ∀ g h, Commute g h → Commute (cj g) (cj h) := fun g h e => by
    have e' : g * h = h * g := e
    show cj g * cj h = cj h * cj g
    rw [cjm, cjm, e']
  have cji : ∀ g, Stab g A → Stab gᵀ A → IsInt (cj g) := fun g h h' => by
    rw [hcj, hJ]
    exact isInt_conj hB (tL g h h')
  have cjF : ∀ g, cj g * (Bᵀ * B) = Bᵀ * (g * B) := fun g => by
    simp only [hcj, mul_assoc, JBt']
  have cjF' : ∀ g, Bᵀ * B * (cj g)ᵀ = Bᵀ * (gᵀ * B) := fun g => by
    simp only [hcj, transpose_mul, transpose_transpose, mul_assoc, BJ']
  have cjS : ∀ g, (cj g)ᵀ * (((p : ℤ) : ℚ) • (J * Jᵀ)) = ((p : ℤ) : ℚ) • (J * (gᵀ * Jᵀ)) := fun g => by
    rw [mul_smul_comm]
    simp only [hcj, transpose_mul, transpose_transpose, mul_assoc, BJ']
  have cjS' : ∀ g, (((p : ℤ) : ℚ) • (J * Jᵀ)) * cj g = ((p : ℤ) : ℚ) • (J * (g * Jᵀ)) := fun g => by
    rw [smul_mul_assoc]
    simp only [hcj, mul_assoc, JBt']
  -- the integer matrices of the maps `N i`
  have iN : ∀ i, IsInt (cj (toQ (N i))) := fun i => cji _ (sN i) (NtA i)
  choose Nh hNh using iN
  have iD : ∀ i, IsInt (J1 * (toQ (N i) * B1)) := fun i => by
    rw [hJ1]
    refine isInt_inv_mul hB1.1 fun z => ?_
    rw [← mulVec_mulVec]
    exact (hB1.2 _).1 (sF _ (sN i) (NtA i) (NZ i) (NtZ i) _ ((hB1.2 _).2 ⟨z, rfl⟩))
  choose D hD using iD
  have PtA : Stab Pᵀ A := by rw [Pt]; exact sP
  have TtA : Stab Tᵀ A := by rw [Tt]; exact sT
  have GtA : Stab Gᵀ A := by rw [Gt]; exact sG.neg
  have dB := hB.dual
  have dB1 := hB1.dual
  rw [← hJ] at dB
  rw [← hJ1] at dB1
  refine rat_int_coreQ p hp2 hk Nh D a ha (fun i => ?_) (fun i j hij => ?_) (Bᵀ * B) (((p : ℤ) : ℚ) • (J * Jᵀ))
    (cj P) (cj T) (cj G) (Bᵀ * B1) (J1 * B) (B1ᵀ * B1) (J1 * J1ᵀ) ?_ ?_ (cji _ sP PtA) (cji _ sT TtA) (cji _ sG GtA)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) ?_ ?_ ?_ ?_ ?_ ?_
    u1 hu1 ?_ u hu ?_ (cjac _ _ hTP) δ ?_ ?_ ?_ ?_ ?_ (fun i => ?_)
  · rw [hNh, cjm, ← toQ_mul, hN, toQ_smul, toQ_one, cjs]
  · rw [hNh, hNh]
    refine cjac _ _ ?_
    have h := hac i j hij
    unfold AC at *
    rw [← toQ_mul, ← toQ_mul, h, toQ_neg]
  · exact isInt_transpose_mul fun z z' => LL ((hB.2 _).2 ⟨z, rfl⟩) _ ((hB.2 _).2 ⟨z', rfl⟩)
  · rw [← mul_smul_comm, hJ]
    refine isInt_inv_mul hB.1 fun z => (hB.2 _).1 (pL ?_)
    refine ⟨Jᵀ *ᵥ cst z, (dB.2 _).2 ⟨z, rfl⟩, ?_⟩
    show (p : ℤ) • (Jᵀ *ᵥ cst z) = _
    rw [← hJ, smul_mulVec, Int.cast_smul_eq_zsmul]
  · exact isInt_transpose_mul fun z z' => FF (LF ((hB.2 _).2 ⟨z, rfl⟩)) _ ((hB1.2 _).2 ⟨z', rfl⟩)
  · rw [hJ1]
    exact isInt_inv_mul hB1.1 fun z => (hB1.2 _).1 (LF ((hB.2 _).2 ⟨z, rfl⟩))
  · exact isInt_transpose_mul fun z z' => FF ((hB1.2 _).2 ⟨z, rfl⟩) _ ((hB1.2 _).2 ⟨z', rfl⟩)
  · have h : IsInt (B1⁻¹ * J1ᵀ) := isInt_inv_mul hB1.1 fun z => (hB1.2 _).1 (FF' ((dB1.2 _).2 ⟨z, rfl⟩))
    rwa [← hJ1] at h
  · rw [transpose_mul, transpose_transpose]
  · rw [transpose_smul, transpose_mul, transpose_transpose]
  · rw [smul_mul_assoc]
    simp only [mul_assoc, JBt', JB]
  · rw [mul_smul_comm]
    simp only [mul_assoc, BJ', BJt]
  · rw [hNh, cjF, cjF', Nt, neg_mul, mul_neg, neg_neg]
  · rw [hNh, cjS, cjS', Nt, neg_mul, mul_neg, smul_neg]
  · rw [hNh]
    exact cjc _ _ (cP i)
  · rw [hNh]
    exact cjc _ _ (cT i)
  · rw [hNh]
    exact cjc _ _ (cG i)
  · rw [cjF, cjF', Pt]
  · rw [cjS, cjS', Pt]
  · rw [cjF, cjF', Tt]
  · rw [cjS, cjS', Tt]
  · rw [cjF, cjF', Gt, neg_mul, mul_neg, neg_neg]
  · rw [cjS, cjS', Gt, neg_mul, mul_neg, smul_neg]
  · rw [cjm, hPP, cjs]
  · rw [cjm, hTT, cjs]
  · rw [cjm, hGG, cjs]
  · rw [cjm]
    exact cjac _ _ hGTP
  · rw [transpose_mul, transpose_transpose, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, one_mul]
    simp only [mul_assoc, BJ', JBt']
  · rw [mul_assoc, BJ1', BJ1t']
  · rw [mul_assoc, BJ1']
  · rw [hNh, hD, hcj]
    simp only [mul_assoc, JBt', BJ1']

end OD4.TwoQ.Z
