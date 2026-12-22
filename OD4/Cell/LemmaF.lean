import OD4.Cell.F2
import OD4.Cell.F3

/-!
# Lemma F: there is no `m`-list of order `d`

Two orbits: `C = M + Y`, where `M` has the entries of `C` between coordinates of one orbit. Then
`M ^ 2 = -1`, `Y ^ 2 = -2`, `M Y = -Y M`, and `B` anticommutes with `M` and with `Y`. So
`t = (1/2) B Y` commutes with `M` and with the `A i`, and `t ^ 2 = -1`. All these matrices respect the
space of one orbit, of dimension `d / 2`, against Lemma A(c).
-/

open Matrix Finset ODs

set_option linter.unusedSectionVars false

namespace OD4.Cell

namespace MList

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} {F : MList ι r}

/-- a skew matrix with entries `0, 1, -1` and one nonzero entry in each row has the square `-1` -/
lemma sq_of_card_one {M : Matrix ι ι ℤ} (hE : Ent M) (hs : Mᵀ = -M)
    (h1 : ∀ j, (rowS M j).card = 1) : M * M = -1 := by
  have h2 : M * Mᵀ = 1 := by
    ext j k
    by_cases hjk : j = k
    · subst hjk
      rw [mul_transpose_diag hE, h1, one_apply_eq]; rfl
    · rw [one_apply_ne hjk, mul_apply]
      apply Finset.sum_eq_zero
      intro m _
      rw [transpose_apply]
      by_contra h
      have hj : j ∈ rowS M m := mem_rowS.2 ((skew_ne_zero_iff hs j m).2 (left_ne_zero_of_mul h))
      have hk : k ∈ rowS M m := mem_rowS.2 ((skew_ne_zero_iff hs k m).2 (right_ne_zero_of_mul h))
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (h1 m)
      rw [hx, Finset.mem_singleton] at hj hk
      exact hjk (hj.trans hk.symm)
  rw [hs, Matrix.mul_neg] at h2
  rw [← h2, neg_neg]

lemma two_smul_cancel {X : Matrix ι ι ℤ} (h : (2 : ℤ) • X = 0) : X = 0 :=
  (smul_eq_zero.1 h).resolve_left (by norm_num)

theorem two_orbits (hr : r % 8 = 3 ∨ r % 8 = 5) (hd : Fintype.card ι = dd r) (o : ι)
    (hdo : ∀ i, 2 * (F.orb i).card = dd r) : False := by
  set O := F.orb o with hO
  -- the orbit of `i` consists of the coordinates on the same side of `O`
  have same : ∀ i x, x ∈ F.orb i ↔ (x ∈ O ↔ i ∈ O) := by
    intro i x
    by_cases hi : i ∈ O
    · have h1 : F.orb i = O := by
        obtain ⟨g, hg, rfl⟩ := F.mem_orb.1 hi
        ext y
        constructor
        · intro hy
          obtain ⟨t, ht, rfl⟩ := F.mem_orb.1 hy
          exact (F.g_mem_orb ht).2 hi
        · intro hy
          obtain ⟨t, ht, rfl⟩ := F.mem_orb.1 hy
          refine F.mem_orb.2 ⟨t * g, mul_mem ht hg, ?_⟩
          rw [Equiv.Perm.mul_apply, g_g hg]
      rw [h1]; simp [hi]
    · rw [orb_compl hr hd (hdo o) hi, Finset.mem_compl, ← hO]
      simp [hi]
  let Sm : ι → ι → Prop := fun j k => j ∈ O ↔ k ∈ O
  have hSm : ∀ l j k, Sm (F.pi l j) (F.pi l k) ↔ Sm j k := by
    intro l j k
    show (F.pi l j ∈ O ↔ F.pi l k ∈ O) ↔ (j ∈ O ↔ k ∈ O)
    rw [hO, F.pi_mem_orb, F.pi_mem_orb]
  have h5 := (col_facts hr hd o (hdo o)).1
  have hB : ∀ j k, Sm j k → F.B j k = 0 := by
    intro j k hjk
    have h1 := (col_facts hr hd k (hdo k)).2.2
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1
    have h2 := h1 ((same k j).2 hjk)
    simpa using h2
  set M := mask Sm F.C with hM
  set Y := F.C - M with hY
  have hCMY : F.C = M + Y := by rw [hY]; abel
  have hYz : ∀ j k, Sm j k → Y j k = 0 := by
    intro j k hjk
    rw [hY, Matrix.sub_apply, hM, mask_pos hjk, sub_self]
  have Mac : F.AC M := AC.mask F.acAC hSm
  have Yac : F.AC Y := AC.sub F.acAC Mac
  have Msk : Mᵀ = -M := mask_skew F.skC fun j k => Iff.comm
  have Ment : Ent M := by
    intro j k
    by_cases h : Sm j k
    · rw [hM, mask_pos h]; exact F.entC j k
    · left; rw [hM, mask_neg h]
  have MM : M * M = -1 := by
    apply sq_of_card_one Ment Msk
    intro i
    rw [← (col_facts hr hd i (hdo i)).2.1]
    congr 1
    ext x
    rw [mem_rowS, Finset.mem_filter, same, skew_ne_zero_iff F.skC i x, hM, mask_ne_zero]
    exact and_congr_left fun _ => Iff.comm
  -- the signs of the two orbits
  let ε : ι → ℤ := fun j => if j ∈ O then 1 else -1
  let E : Matrix ι ι ℤ := diagonal ε
  have hεε : ∀ j k, Sm j k → ε j * ε k = 1 := by
    intro j k h
    by_cases hj : j ∈ O
    · have hk : k ∈ O := h.1 hj
      simp [ε, hj, hk]
    · have hk : k ∉ O := fun hk => hj (h.2 hk)
      simp [ε, hj, hk]
  have hεn : ∀ j k, ¬ Sm j k → ε j * ε k = -1 := by
    intro j k h
    by_cases hj : j ∈ O
    · have hk : k ∉ O := fun hk => h ⟨fun _ => hk, fun _ => hj⟩
      simp [ε, hj, hk]
    · have hk : k ∈ O := by
        by_contra hk; exact h ⟨fun h1 => absurd h1 hj, fun h1 => absurd h1 hk⟩
      simp [ε, hj, hk]
  have hE : E * E = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    exact hεε j j Iff.rfl
  have conj : ∀ X : Matrix ι ι ℤ, ∀ j k, (E * X * E) j k = ε j * ε k * X j k := by
    intro X j k
    rw [mul_diagonal, diagonal_mul]
    ring
  have conjC : E * F.C * E = M - Y := by
    ext j k
    rw [conj, Matrix.sub_apply]
    by_cases h : Sm j k
    · rw [hεε j k h, hYz j k h, hM, mask_pos h]; ring
    · rw [hεn j k h, hY, Matrix.sub_apply, hM, mask_neg h]; ring
  have conjB : E * F.B * E = -F.B := by
    ext j k
    rw [conj, Matrix.neg_apply]
    by_cases h : Sm j k
    · rw [hB j k h]; ring
    · rw [hεn j k h]; ring
  have conjmul : ∀ X Z : Matrix ι ι ℤ, E * (X * Z) * E = (E * X * E) * (E * Z * E) := by
    intro X Z
    calc E * (X * Z) * E = E * X * 1 * Z * E := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (E * X * E) * (E * Z * E) := by rw [← hE]; simp only [Matrix.mul_assoc]
  have c1 : (M + Y) * (M + Y) = (-3 : ℤ) • (1 : Matrix ι ι ℤ) := by rw [← hCMY, F.sqC]
  have c2 : (M - Y) * (M - Y) = (-3 : ℤ) • (1 : Matrix ι ι ℤ) := by
    rw [← conjC, ← conjmul, F.sqC, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hE]
  have b1 : F.B * (M + Y) + (M + Y) * F.B = 0 := by rw [← hCMY, F.acBC, neg_add_cancel]
  have b2 : F.B * (M - Y) + (M - Y) * F.B = 0 := by
    have h1 : E * (F.B * F.C + F.C * F.B) * E = 0 := by
      rw [F.acBC, neg_add_cancel, Matrix.mul_zero, Matrix.zero_mul]
    rw [Matrix.mul_add, Matrix.add_mul, conjmul, conjmul, conjC, conjB, Matrix.neg_mul,
      Matrix.mul_neg, ← neg_add] at h1
    exact neg_eq_zero.1 h1
  have MY : M * Y + Y * M = 0 := by
    apply two_smul_cancel
    have : (2 : ℤ) • (M * Y + Y * M) = (M + Y) * (M + Y) - (M - Y) * (M - Y) := by noncomm_ring
    rw [this, c1, c2, sub_self]
  have YY : Y * Y = (-2 : ℤ) • (1 : Matrix ι ι ℤ) := by
    have h1 : (M + Y) * (M + Y) = M * M + Y * Y + (M * Y + Y * M) := by noncomm_ring
    rw [c1, MM, MY, add_zero] at h1
    have h2 : Y * Y = (-3 : ℤ) • (1 : Matrix ι ι ℤ) + 1 := by rw [h1]; abel
    rw [h2]
    module
  have BM : F.B * M + M * F.B = 0 := by
    apply two_smul_cancel
    have : (2 : ℤ) • (F.B * M + M * F.B) = (F.B * (M + Y) + (M + Y) * F.B) +
        (F.B * (M - Y) + (M - Y) * F.B) := by noncomm_ring
    rw [this, b1, b2, add_zero]
  have BY : F.B * Y + Y * F.B = 0 := by
    apply two_smul_cancel
    have : (2 : ℤ) • (F.B * Y + Y * F.B) = (F.B * (M + Y) + (M + Y) * F.B) -
        (F.B * (M - Y) + (M - Y) * F.B) := by noncomm_ring
    rw [this, b1, b2, sub_zero]
  have MY' : Y * M = -(M * Y) := eq_neg_of_add_eq_zero_right MY
  have BM' : F.B * M = -(M * F.B) := eq_neg_of_add_eq_zero_left BM
  have BY' : Y * F.B = -(F.B * Y) := eq_neg_of_add_eq_zero_right BY
  have TT : (F.B * Y) * (F.B * Y) = (-4 : ℤ) • (1 : Matrix ι ι ℤ) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y, BY', Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc F.B Y Y, YY, ← Matrix.mul_assoc, F.sqB]
    simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul]
    rw [← neg_smul]
    norm_num
  have TM : (F.B * Y) * M = M * (F.B * Y) := by
    rw [Matrix.mul_assoc, MY', Matrix.mul_neg, ← Matrix.mul_assoc, BM', Matrix.neg_mul, neg_neg,
      Matrix.mul_assoc]
  have Tco : F.CO (F.B * Y) := AC.neg_mul F.acAB Yac
  have key := dvd_of_pair (U := supSp O) hr F.acl_cl
    (F.stab_supSp fun l j => F.pi_mem_orb l) (M := L M) (t := (1 / 2 : ℚ) • L (F.B * Y))
    (L_supSp fun j hj k hk => by
      rw [hM]; exact mask_neg fun h => hj (h.2 hk))
    Mac.acl (by rw [← L_mul, MM, L_neg, L_one])
    (fun v hv => by
      rw [LinearMap.smul_apply]
      apply Submodule.smul_mem
      refine L_supSp (fun j hj k hk => ?_) v hv
      rw [mul_apply]
      apply Finset.sum_eq_zero
      intro m _
      by_cases hm : m ∈ O
      · rw [hYz m k ⟨fun _ => hk, fun _ => hm⟩, mul_zero]
      · rw [hB j m ⟨fun h => absurd h hj, fun h => absurd h hm⟩, zero_mul])
    (fun i hi => by rw [smul_mul_assoc, Tco.acl i hi, mul_smul_comm])
    (by rw [smul_mul_assoc, L_comm TM, mul_smul_comm])
    (by
      rw [smul_mul_smul_comm, ← L_mul, TT, L_smul, L_one, smul_smul]
      norm_num)
  rw [finrank_supSp] at key
  have h1 : 2 * O.card = dd r := hdo o
  have h2 := dd_pos r
  have h3 := Nat.le_of_dvd (by omega) key
  omega

/-- Lemma F: there is no `m`-list of order `d`. -/
theorem card_ne_dd (F : MList ι r) (hr : r % 8 = 3 ∨ r % 8 = 5) : Fintype.card ι ≠ dd r := by
  intro hd
  by_cases htr : ∀ j k : ι, ∃ g ∈ F.GG, g j = k
  · exact one_orbit hr hd htr
  have hpos : 0 < Fintype.card ι := by rw [hd]; exact dd_pos r
  obtain ⟨o⟩ := Fintype.card_pos_iff.1 hpos
  refine two_orbits (F := F) hr hd o fun i => ?_
  have h1 := F.dd_dvd_card_two (S := F.orb i) hr fun l j => F.pi_mem_orb l
  have h2 : 0 < (F.orb i).card := Finset.card_pos.2 ⟨i, F.self_mem_orb i⟩
  have h3 : (F.orb i).card ≤ Fintype.card ι := Finset.card_le_univ _
  have h4 : (F.orb i).card ≠ Fintype.card ι := by
    intro h
    apply htr
    have hu := Finset.eq_univ_of_card _ h
    intro j k
    have hj : j ∈ F.orb i := by rw [hu]; exact Finset.mem_univ _
    have hk : k ∈ F.orb i := by rw [hu]; exact Finset.mem_univ _
    obtain ⟨g, hg, rfl⟩ := F.mem_orb.1 hj
    obtain ⟨t, ht, rfl⟩ := F.mem_orb.1 hk
    refine ⟨t * g, mul_mem ht hg, ?_⟩
    rw [Equiv.Perm.mul_apply, g_g hg]
  obtain ⟨m, hm⟩ := h1
  have hm1 : m = 1 := by
    have h5 : m < 2 := by
      by_contra h6
      push Not at h6
      have : dd r * 2 ≤ dd r * m := Nat.mul_le_mul_left _ h6
      omega
    have h7 : m ≠ 0 := by
      rintro rfl
      omega
    omega
  rw [hm, hm1, mul_one]

end

end MList

end OD4.Cell
