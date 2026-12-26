import OD4.TwoP.Main
import OD4.TwoQ.ZCases

/-!
# Ten integer matrices of order `32 k`, `k` odd, three weights divisible by an odd prime

`three_int_a`, `three_int_b`: exactly three of the ten numbers `c l` are divisible by the odd prime `p`. If they are `p r`, `p s`,
`p² t` with `r`, `s`, `t` not divisible by `p`, then `- r s` is a square modulo `p`; if they are `p r`, `p² s`, `p² t`, then
`- s t` is a square modulo `p`.
-/

open Matrix

namespace OD4.TwoQ

open OD4.TwoP

/-- the six skew matrices and the three symmetric matrices of ten matrices whose special weights have the places 7, 8, 9 -/
lemma six_three {n : ℕ} (p : ℕ) [hp : Fact p.Prime] (c : Fin 10 → ℤ) (X : Fin 10 → Matrix (Fin n) (Fin n) ℤ)
    (horth : ∀ l, X l * (X l)ᵀ = c l • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hanti : ∀ l m, l ≠ m → X l * (X m)ᵀ + X m * (X l)ᵀ = 0)
    (hl : ∀ l, l ≠ 7 → l ≠ 8 → l ≠ 9 → ¬ (p : ℤ) ∣ c l) :
    ∃ (M : Fin 6 → Matrix (Fin n) (Fin n) ℤ) (a : Fin 6 → ℤ) (P1 P2 P3 : Matrix (Fin n) (Fin n) ℤ) (e : ℤ),
      (∀ i, (a i : ZMod p) ≠ 0) ∧ (e : ZMod p) ≠ 0 ∧ (∀ i, M i * M i = (-(a i)) • (1 : Matrix (Fin n) (Fin n) ℤ)) ∧
      (∀ i, (M i)ᵀ = -M i) ∧ (∀ i j, i ≠ j → AC (M i) (M j)) ∧ P1ᵀ = P1 ∧ P2ᵀ = P2 ∧ P3ᵀ = P3 ∧
      (∀ i, Commute P1 (M i)) ∧ (∀ i, Commute P2 (M i)) ∧ (∀ i, Commute P3 (M i)) ∧ AC P1 P2 ∧ AC P1 P3 ∧ AC P2 P3 ∧
      P1 * P1 = (e * c 7) • (1 : Matrix (Fin n) (Fin n) ℤ) ∧ P2 * P2 = (e * c 8) • (1 : Matrix (Fin n) (Fin n) ℤ) ∧
      P3 * P3 = (e * c 9) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  have nz : ∀ z : ℤ, ¬ (p : ℤ) ∣ z → (z : ZMod p) ≠ 0 := fun z hz h =>
    hz ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).1 h)
  have d0 := hl 0 (by decide) (by decide) (by decide)
  have n0 := nz _ d0
  have h0 : c 0 ≠ 0 := by
    intro h
    exact d0 (h ▸ dvd_zero _)
  obtain ⟨N, sk, sq, ac⟩ := normal c X horth hanti h0
  obtain ⟨M, hM⟩ : ∃ M : Fin 6 → Matrix (Fin n) (Fin n) ℤ, ∀ i, M i = N (Fin.castLE (by decide) i) := ⟨_, fun _ => rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin 6 → ℤ, ∀ i, a i = c 0 * c (Fin.castLE (by decide : 6 ≤ 9) i).succ :=
    ⟨_, fun _ => rfl⟩
  have an : ∀ i, (a i : ZMod p) ≠ 0 := by
    intro i
    rw [ha, Int.cast_mul]
    refine mul_ne_zero n0 (nz _ (hl _ ?_ ?_ ?_))
    · revert i; decide
    · revert i; decide
    · revert i; decide
  have Msk : ∀ i, (M i)ᵀ = -M i := fun i => by rw [hM, sk]
  have Msq : ∀ i, M i * M i = (-(a i)) • (1 : Matrix (Fin n) (Fin n) ℤ) := fun i => by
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
  have tr : ∀ R : Matrix (Fin n) (Fin n) ℤ, Rᵀ = -R → Commute w R → (w * R)ᵀ = w * R := by
    intro R hR h
    have h' : w * R = R * w := h
    rw [transpose_mul, hR, wt, neg_mul_neg, h']
  have pr : ∀ R R' : Matrix (Fin n) (Fin n) ℤ, Commute w R → (w * R) * (w * R') = (w * w) * (R * R') := by
    intro R R' h
    have h' : w * R = R * w := h
    calc (w * R) * (w * R') = w * (R * w) * R' := by simp only [mul_assoc]
      _ = (w * w) * (R * R') := by rw [← h']; simp only [mul_assoc]
  have prac : ∀ R R' : Matrix (Fin n) (Fin n) ℤ, Commute w R → Commute w R' → AC R R' →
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
      (w * N j) * (w * N j) = (m * c 0 * c j.succ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    intro j h
    rw [pr _ _ h, w2, sq, smul_mul_assoc, one_mul, smul_smul]
    congr 1
    ring
  refine ⟨M, a, w * N 6, w * N 7, w * N 8, m * c 0, an, ?_, Msq, Msk, Mac, tr _ (sk 6) w6, tr _ (sk 7) w7,
    tr _ (sk 8) w8, cm 6 (by decide), cm 7 (by decide), cm 8 (by decide), prac _ _ w6 w7 (ac 6 7 (by decide)),
    prac _ _ w6 w8 (ac 6 8 (by decide)), prac _ _ w7 w8 (ac 7 8 (by decide)), sq' 6 w6, sq' 7 w7, sq' 8 w8⟩
  rw [Int.cast_mul]
  exact mul_ne_zero mn n0

/-- a square factor is removed -/
lemma isSquare_of_mul {p : ℕ} [Fact p.Prime] {e r s : ℤ} (he : (e : ZMod p) ≠ 0)
    (h : IsSquare ((-(e * r * (e * s)) : ℤ) : ZMod p)) : IsSquare ((-(r * s) : ℤ) : ZMod p) := by
  obtain ⟨y, hy⟩ := h
  refine ⟨(e : ZMod p)⁻¹ * y, ?_⟩
  have h2 : (e : ZMod p)⁻¹ * (e : ZMod p) = 1 := inv_mul_cancel₀ he
  push_cast at hy ⊢
  have h3 : (e : ZMod p)⁻¹ * y * ((e : ZMod p)⁻¹ * y) = -(((e : ZMod p)⁻¹ * (e : ZMod p)) ^ 2 * (r * s)) := by
    linear_combination (-((e : ZMod p)⁻¹ ^ 2)) * hy
  rw [h3, h2]
  ring

/-- a permutation that moves the places 7, 8, 9 to three given places -/
lemma exists_perm {i j m : Fin 10} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) :
    ∃ σ : Equiv.Perm (Fin 10), σ 7 = i ∧ σ 8 = j ∧ σ 9 = m := by
  obtain ⟨f, hf⟩ : ∃ f : Fin 3 → Fin 10, f = ![7, 8, 9] := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin 3 → Fin 10, g = ![i, j, m] := ⟨_, rfl⟩
  have fi : Function.Injective f := by rw [hf]; decide
  have gi : Function.Injective g := by
    rw [hg]
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 10), ∀ x, σ (f x) = g x := by
    refine ⟨((Equiv.ofInjective f fi).symm.trans (Equiv.ofInjective g gi)).extendSubtype, fun x => ?_⟩
    rw [Equiv.extendSubtype_apply_of_mem _ _ (Set.mem_range_self x)]
    have e : (Equiv.ofInjective f fi).symm ⟨f x, Set.mem_range_self x⟩ = x := by
      rw [Equiv.symm_apply_eq]
      rfl
    rw [Equiv.trans_apply, e]
    rfl
  have h0 := hσ 0
  have h1 := hσ 1
  have h2 := hσ 2
  rw [hf, hg] at h0 h1 h2
  exact ⟨σ, h0, h1, h2⟩

theorem three_int_a {k : ℕ} (hk : Odd k) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (c : Fin 10 → ℤ)
    (X : Fin 10 → Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ)
    (horth : ∀ l, X l * (X l)ᵀ = c l • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ))
    (hanti : ∀ l m, l ≠ m → X l * (X m)ᵀ + X m * (X l)ᵀ = 0)
    (i j m : Fin 10) (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) (r s t : ℤ)
    (hi : c i = p * r) (hj : c j = p * s) (hm : c m = p ^ 2 * t)
    (hr : ¬ (p : ℤ) ∣ r) (ht : ¬ (p : ℤ) ∣ t)
    (hl : ∀ l, l ≠ i → l ≠ j → l ≠ m → ¬ (p : ℤ) ∣ c l) :
    IsSquare ((-(r * s) : ℤ) : ZMod p) := by
  have nz : ∀ z : ℤ, ¬ (p : ℤ) ∣ z → (z : ZMod p) ≠ 0 := fun z hz h =>
    hz ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).1 h)
  obtain ⟨σ, h7, h8, h9⟩ := exists_perm hij him hjm
  obtain ⟨M, a, P1, P2, P3, e, an, en, Msq, Msk, Mac, t1, t2, t3, c1, c2, c3, h12, h13, h23, s1, s2, s3⟩ :=
    six_three p (fun l => c (σ l)) (fun l => X (σ l)) (fun l => horth _)
      (fun l m hlm => hanti _ _ fun h => hlm (σ.injective h))
      (fun l h h' h'' => hl _ (fun e => h (σ.injective (e.trans h7.symm))) (fun e => h' (σ.injective (e.trans h8.symm)))
        (fun e => h'' (σ.injective (e.trans h9.symm))))
  rw [h7, hi, show e * ((p : ℤ) * r) = (p : ℤ) * (e * r) by ring] at s1
  rw [h8, hj, show e * ((p : ℤ) * s) = (p : ℤ) * (e * s) by ring] at s2
  rw [h9, hm, show e * ((p : ℤ) ^ 2 * t) = (p : ℤ) ^ 2 * (e * t) by ring] at s3
  refine isSquare_of_mul en (Z.case_a p hp2 hk M a an Msq Msk Mac P1 P2 P3 t1 t2 t3 c1 c2 c3 h12 h13 h23 (e * r) (e * s)
    (e * t) ?_ ?_ s1 s2 s3)
  · rw [Int.cast_mul]
    exact mul_ne_zero en (nz r hr)
  · rw [Int.cast_mul]
    exact mul_ne_zero en (nz t ht)

theorem three_int_b {k : ℕ} (hk : Odd k) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (c : Fin 10 → ℤ)
    (X : Fin 10 → Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ)
    (horth : ∀ l, X l * (X l)ᵀ = c l • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ))
    (hanti : ∀ l m, l ≠ m → X l * (X m)ᵀ + X m * (X l)ᵀ = 0)
    (i j m : Fin 10) (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) (r s t : ℤ)
    (hi : c i = p * r) (hj : c j = p ^ 2 * s) (hm : c m = p ^ 2 * t)
    (hr : ¬ (p : ℤ) ∣ r) (hs : ¬ (p : ℤ) ∣ s)
    (hl : ∀ l, l ≠ i → l ≠ j → l ≠ m → ¬ (p : ℤ) ∣ c l) :
    IsSquare ((-(s * t) : ℤ) : ZMod p) := by
  have nz : ∀ z : ℤ, ¬ (p : ℤ) ∣ z → (z : ZMod p) ≠ 0 := fun z hz h =>
    hz ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).1 h)
  obtain ⟨σ, h7, h8, h9⟩ := exists_perm hij him hjm
  obtain ⟨M, a, P1, P2, P3, e, an, en, Msq, Msk, Mac, t1, t2, t3, c1, c2, c3, h12, h13, h23, s1, s2, s3⟩ :=
    six_three p (fun l => c (σ l)) (fun l => X (σ l)) (fun l => horth _)
      (fun l m hlm => hanti _ _ fun h => hlm (σ.injective h))
      (fun l h h' h'' => hl _ (fun e => h (σ.injective (e.trans h7.symm))) (fun e => h' (σ.injective (e.trans h8.symm)))
        (fun e => h'' (σ.injective (e.trans h9.symm))))
  rw [h7, hi, show e * ((p : ℤ) * r) = (p : ℤ) * (e * r) by ring] at s1
  rw [h8, hj, show e * ((p : ℤ) ^ 2 * s) = (p : ℤ) ^ 2 * (e * s) by ring] at s2
  rw [h9, hm, show e * ((p : ℤ) ^ 2 * t) = (p : ℤ) ^ 2 * (e * t) by ring] at s3
  refine isSquare_of_mul en (Z.case_b p hp2 hk M a an Msq Msk Mac P1 P2 P3 t1 t2 t3 c1 c2 c3 h12 h13 h23 (e * r) (e * s)
    (e * t) ?_ ?_ s1 s2 s3)
  · rw [Int.cast_mul]
    exact mul_ne_zero en (nz r hr)
  · rw [Int.cast_mul]
    exact mul_ne_zero en (nz s hs)

end OD4.TwoQ
