import OD4.FiveQ.Radon

/-!
# The free positions in an orbit of the smallest size

`F` is a list of `r = 8q+4` anticommuting skew signed permutation matrices, `O` an orbit with exactly
`8 * 16^q` elements. For `h` in the group let `D_h` be the set of the positions `(p, h p)`, `p ∈ O`. If a
skew matrix `X` with entries 0, 1, -1 anticommutes with all `A i`, then so does its part in `D_h`
(`part_isPart`). Two parts for different `h` anticommute (`IsPart.anti`), and the trace bound shows that
there are no four parts for four different `h` (`no_four_parts`).
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace OD4.FiveQ

open OD3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Y` is a skew signed permutation matrix on the set `O` that anticommutes with all `A i` and has
its nonzero entries exactly at the positions `(p, h p)`, `p ∈ O`. -/
structure IsPart {r : ℕ} (F : AFam ι r) (O : Finset ι) (h : Equiv.Perm ι) (Y : Matrix ι ι ℤ) :
    Prop where
  mem : h ∈ F.G
  ent : ∀ p q, Y p q = 0 ∨ Y p q = 1 ∨ Y p q = -1
  skew : Yᵀ = -Y
  anti : ∀ i, F.A i * Y = -(Y * F.A i)
  supp : ∀ p q, Y p q ≠ 0 ↔ p ∈ O ∧ q = h p

/-- the part of `X` at the positions `(p, h p)`, `p ∈ O` -/
def part (X : Matrix ι ι ℤ) (O : Finset ι) (h : Equiv.Perm ι) : Matrix ι ι ℤ :=
  Matrix.of fun p q => if p ∈ O ∧ q = h p then X p q else 0

lemma part_apply (X : Matrix ι ι ℤ) (O : Finset ι) (h : Equiv.Perm ι) (p q : ι) :
    part X O h p q = if p ∈ O ∧ q = h p then X p q else 0 := rfl

lemma part_isPart {r : ℕ} (F : AFam ι r) {X : Matrix ι ι ℤ}
    (ent : ∀ p q, X p q = 0 ∨ X p q = 1 ∨ X p q = -1) (skew : Xᵀ = -X)
    (anti : ∀ i, F.A i * X = -(X * F.A i)) {h : Equiv.Perm ι} (hh : h ∈ F.G) (j : ι)
    (hj : X j (h j) ≠ 0) : IsPart F (F.orb j) h (part X (F.orb j) h) where
  mem := hh
  ent p q := by
    rw [part_apply]
    split_ifs
    · exact ent p q
    · exact Or.inl rfl
  skew := by
    ext p q
    rw [transpose_apply, neg_apply, part_apply, part_apply]
    have e : (q ∈ F.orb j ∧ p = h q) ↔ (p ∈ F.orb j ∧ q = h p) := by
      constructor
      · rintro ⟨h1, rfl⟩
        exact ⟨(F.act_mem_orb_iff hh _ _).2 h1, (F.G_app_app hh q).symm⟩
      · rintro ⟨h1, rfl⟩
        exact ⟨(F.act_mem_orb_iff hh _ _).2 h1, (F.G_app_app hh p).symm⟩
    by_cases hc : p ∈ F.orb j ∧ q = h p
    · rw [if_pos hc, if_pos (e.2 hc)]
      exact OD2.skew_apply skew p q
    · rw [if_neg hc, if_neg (fun hd => hc (e.1 hd)), neg_zero]
  anti i := by
    apply F.anti_of_apply
    intro p q
    rw [part_apply, part_apply]
    have e : (F.pi i p ∈ F.orb j ∧ F.pi i q = h (F.pi i p)) ↔ (p ∈ F.orb j ∧ q = h p) := by
      rw [F.pi_mem_orb_iff, F.G_pi_comm hh]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have := congrArg (F.pi i) h2
        rwa [F.pi_pi, F.pi_pi] at this
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]⟩
    by_cases hc : p ∈ F.orb j ∧ q = h p
    · rw [if_pos hc, if_pos (e.2 hc)]
      exact F.anti_apply (anti i) p q
    · rw [if_neg hc, if_neg (fun hd => hc (e.1 hd)), mul_zero, neg_zero]
  supp p q := by
    rw [part_apply]
    constructor
    · intro hne
      by_contra hc
      rw [if_neg hc] at hne
      exact hne rfl
    · rintro ⟨h1, rfl⟩
      rw [if_pos ⟨h1, rfl⟩]
      obtain ⟨g, hg, rfl⟩ := F.mem_orb.1 h1
      rw [F.G_app_comm hh hg]
      exact (F.supp_act anti hg _ _).2 hj

namespace IsPart

variable {r : ℕ} {F : AFam ι r} {O : Finset ι} {a b : Equiv.Perm ι} {Y Z : Matrix ι ι ℤ}

lemma mem_iff (hY : IsPart F O a Y) {j : ι} (hO : O = F.orb j) (p : ι) : a p ∈ O ↔ p ∈ O := by
  rw [hO]; exact F.act_mem_orb_iff hY.mem j p

lemma zero_of_notMem (hY : IsPart F O a Y) {p q : ι} (hp : p ∉ O) : Y p q = 0 := by
  by_contra h
  exact hp ((hY.supp p q).1 h).1

/-- `(Y X) p q` for a part `Y` and any matrix `X`. -/
lemma mul_apply' (hY : IsPart F O a Y) (X : Matrix ι ι ℤ) (p q : ι) :
    (Y * X) p q = Y p (a p) * X (a p) q := by
  rw [mul_apply, Finset.sum_eq_single (a p)]
  · intro m _ hm
    have : Y p m = 0 := by
      by_contra h
      exact hm ((hY.supp p m).1 h).2
    rw [this, zero_mul]
  · simp

lemma PO_mul (hY : IsPart F O a Y) : PO O * Y = Y := by
  ext p q
  rw [PO_mul_apply]
  split_ifs with h
  · rfl
  · exact (hY.zero_of_notMem h).symm

lemma mul_PO (hY : IsPart F O a Y) : Y * PO O = Y := by
  have h := congrArg transpose hY.PO_mul
  rw [transpose_mul, PO_transpose, hY.skew, Matrix.neg_mul] at h
  exact neg_injective h

lemma sq (hY : IsPart F O a Y) : Y * Y = -PO O := by
  have hYt : Y * Yᵀ = PO O := by
    ext p q
    rw [hY.mul_apply', transpose_apply]
    unfold PO
    by_cases hp : p ∈ O
    · by_cases hpq : p = q
      · subst hpq
        rw [diagonal_apply_eq, if_pos hp]
        have h := OD2.sq_ent (hY.ent p (a p))
        rwa [if_neg ((hY.supp p (a p)).2 ⟨hp, rfl⟩)] at h
      · rw [diagonal_apply_ne _ hpq]
        have : Y q (a p) = 0 := by
          by_contra h
          exact hpq (a.injective ((hY.supp q (a p)).1 h).2)
        rw [this, mul_zero]
    · rw [hY.zero_of_notMem hp, zero_mul]
      by_cases hpq : p = q
      · subst hpq
        rw [diagonal_apply_eq, if_neg hp]
      · rw [diagonal_apply_ne _ hpq]
  rw [hY.skew, Matrix.mul_neg] at hYt
  rw [← hYt, neg_neg]

lemma mul_comm_A (hY : IsPart F O a Y) (hZ : IsPart F O b Z) (i : Fin r) :
    F.A i * (Y * Z) = Y * Z * F.A i := by
  rw [← Matrix.mul_assoc, hY.anti i, Matrix.neg_mul, Matrix.mul_assoc, hZ.anti i, Matrix.mul_neg,
    neg_neg, Matrix.mul_assoc]

lemma transpose_mul' (hY : IsPart F O a Y) (hZ : IsPart F O b Z) : (Y * Z)ᵀ = Z * Y := by
  rw [transpose_mul, hY.skew, hZ.skew, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- The nonzero entries of `Y Z`. -/
lemma mul_supp {j : ι} (hO : O = F.orb j) (hY : IsPart F O a Y) (hZ : IsPart F O b Z) (p q : ι) :
    (Y * Z) p q ≠ 0 ↔ p ∈ O ∧ q = b (a p) := by
  rw [hY.mul_apply', mul_ne_zero_iff, hY.supp, hZ.supp, hY.mem_iff hO]
  tauto

lemma mul_ent (hY : IsPart F O a Y) (hZ : IsPart F O b Z) (p q : ι) :
    (Y * Z) p q = 0 ∨ (Y * Z) p q = 1 ∨ (Y * Z) p q = -1 := by
  rw [hY.mul_apply']
  rcases hY.ent p (a p) with h | h | h <;> rcases hZ.ent (a p) q with h' | h' | h' <;>
    rw [h, h'] <;> norm_num

/-- For two parts `Y, Z` on one orbit, `Y Z = Z Y` or `Y Z = -(Z Y)`. -/
lemma comm_or_anti {j : ι} (hO : O = F.orb j) (hY : IsPart F O a Y) (hZ : IsPart F O b Z) :
    Y * Z = Z * Y ∨ Y * Z = -(Z * Y) := by
  -- the set of the coordinates p at which the two products agree is invariant
  let S : ι → Prop := fun p => (Y * Z) p (b (a p)) = (Z * Y) p (b (a p))
  have hS : ∀ i p, S p → S (F.pi i p) := by
    intro i p hp
    show (Y * Z) (F.pi i p) (b (a (F.pi i p))) = (Z * Y) (F.pi i p) (b (a (F.pi i p)))
    rw [F.G_pi_comm hY.mem, F.G_pi_comm hZ.mem, F.comm_apply (hY.mul_comm_A hZ i),
      F.comm_apply (hZ.mul_comm_A hY i)]
    rw [show (Y * Z) p (b (a p)) = (Z * Y) p (b (a p)) from hp]
  have hall : ∀ p ∈ O, (S p ↔ S j) := by
    intro p hp
    rw [hO] at hp
    obtain ⟨g, hg, rfl⟩ := F.mem_orb.1 hp
    exact F.G_inv hS hg j
  have hab : ∀ p, a (b p) = b (a p) := F.G_app_comm hY.mem hZ.mem
  -- away from the positions `(p, b (a p))`, `p ∈ O`, both products are zero
  have hz : ∀ p q, ¬(p ∈ O ∧ q = b (a p)) → (Y * Z) p q = 0 ∧ (Z * Y) p q = 0 := by
    intro p q h
    refine ⟨?_, ?_⟩
    · by_contra h'
      exact h ((mul_supp hO hY hZ p q).1 h')
    · by_contra h'
      have := (mul_supp hO hZ hY p q).1 h'
      rw [hab] at this
      exact h this
  by_cases hSj : S j
  · left
    ext p q
    by_cases h : p ∈ O ∧ q = b (a p)
    · obtain ⟨hp, rfl⟩ := h
      exact (hall p hp).2 hSj
    · rw [(hz p q h).1, (hz p q h).2]
  · right
    ext p q
    rw [neg_apply]
    by_cases h : p ∈ O ∧ q = b (a p)
    · obtain ⟨hp, rfl⟩ := h
      have hne : ¬(Y * Z) p (b (a p)) = (Z * Y) p (b (a p)) := fun h => hSj ((hall p hp).1 h)
      have h1 := (mul_supp hO hY hZ p (b (a p))).2 ⟨hp, rfl⟩
      have h2 := (mul_supp hO hZ hY p (b (a p))).2 ⟨hp, (hab p).symm⟩
      have e1 := hY.mul_ent hZ p (b (a p))
      have e2 := hZ.mul_ent hY p (b (a p))
      omega
    · rw [(hz p q h).1, (hz p q h).2, neg_zero]

/-- Two parts for different `a, b` on an orbit with `8 * 16^q` elements anticommute. -/
theorem anti' {q : ℕ} {F : AFam ι (8 * q + 4)} {O : Finset ι} {a b : Equiv.Perm ι}
    {Y Z : Matrix ι ι ℤ} {j : ι} (hO : O = F.orb j) (hc : O.card = 8 * 16 ^ q)
    (hY : IsPart F O a Y) (hZ : IsPart F O b Z) (hab : a j ≠ b j) : Y * Z = -(Z * Y) := by
  rcases comm_or_anti hO hY hZ with h | h
  swap
  · exact h
  exfalso
  -- the matrix (1/2)(P + Y Z), P the projection onto O, is a symmetric idempotent of trace |O|/2
  have hW : (Y * Z)ᵀ = Y * Z := by rw [hY.transpose_mul' hZ, h]
  have hW2 : (Y * Z) * (Y * Z) = PO O := by
    calc (Y * Z) * (Y * Z) = (Y * Z) * (Z * Y) := by rw [← h]
      _ = Y * (Z * Z) * Y := by simp only [Matrix.mul_assoc]
      _ = PO O := by
        rw [hZ.sq, Matrix.mul_neg, hY.mul_PO, Matrix.neg_mul, hY.sq, neg_neg]
  have hPW : PO O * (Y * Z) = Y * Z := by rw [← Matrix.mul_assoc, hY.PO_mul]
  have hWP : (Y * Z) * PO O = Y * Z := by rw [Matrix.mul_assoc, hZ.mul_PO]
  have hdiag : ∀ p, (Y * Z) p p = 0 := by
    intro p
    by_contra h0
    obtain ⟨hp, hpp⟩ := (mul_supp hO hY hZ p p).1 h0
    -- p = b (a p) gives a p = b p, and so a j = b j
    rw [hO] at hp
    obtain ⟨g, hg, rfl⟩ := F.mem_orb.1 hp
    have h1 := congrArg b hpp
    rw [F.G_app_app hZ.mem, F.G_app_comm hZ.mem hg, F.G_app_comm hY.mem hg] at h1
    exact hab (g.injective h1).symm
  let E : Matrix ι ι ℚ := (1 / 2 : ℚ) • (toQ (PO O) + toQ (Y * Z))
  have hEt : Eᵀ = E := by
    show ((1 / 2 : ℚ) • (toQ (PO O) + toQ (Y * Z)))ᵀ = _
    rw [transpose_smul, transpose_add, toQ_transpose, toQ_transpose, PO_transpose, hW]
  have hE2 : E * E = E := by
    show ((1 / 2 : ℚ) • (toQ (PO O) + toQ (Y * Z))) * ((1 / 2 : ℚ) • (toQ (PO O) + toQ (Y * Z))) =
      (1 / 2 : ℚ) • (toQ (PO O) + toQ (Y * Z))
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, ← map_mul, ← map_mul, ← map_mul, ← map_mul, PO_sq, hPW, hWP, hW2,
      add_comm (toQ (Y * Z)) (toQ (PO O)), ← two_smul ℚ (toQ (PO O) + toQ (Y * Z)), smul_smul]
    norm_num
  have hEtr : E.trace = (O.card : ℚ) / 2 := by
    show ((1 / 2 : ℚ) • (toQ (PO O) + toQ (Y * Z))).trace = _
    have h0 : (toQ (Y * Z)).trace = 0 := by
      simp only [trace, diag_apply, toQ_apply, hdiag]
      simp
    have h1 : (toQ (PO O)).trace = (O.card : ℚ) := EO_trace O
    rw [trace_smul, trace_add, h0, h1, smul_eq_mul]
    ring
  have hEQ : ∀ i, 1 ≤ i → i ≤ 8 * q + 4 → E * F.Q i = F.Q i * E := by
    intro i h1 h2
    show ((1 / 2 : ℚ) • (toQ (PO O) + toQ (Y * Z))) * F.Q i = _
    rw [Matrix.smul_mul, Matrix.add_mul, F.comm_Q (fun l => by rw [hO]; exact F.PO_comm_A j l) i h1 h2,
      F.comm_Q (fun l => (hY.mul_comm_A hZ l).symm) i h1 h2, ← Matrix.mul_add, ← Matrix.mul_smul]
  have h16 : (0 : ℚ) < 16 ^ q := by positivity
  have hcQ : (O.card : ℚ) = 8 * 16 ^ q := by rw [hc]; push_cast; ring
  have key := trace_bound q F.Q F.Q_cliff E hEt hE2 (by rw [hEtr, hcQ]; positivity) hEQ
    (κ := Fin 0) (fun a => a.elim0) (fun a => a.elim0) (fun a => a.elim0) (fun a => a.elim0)
    (fun a => a.elim0) (fun a => a.elim0)
  rw [hEtr, hcQ, Fintype.card_fin, le_div_iff₀ h16] at key
  norm_num at key
  linarith

end IsPart

/-- On an orbit with `8 * 16^q` elements there are no four parts for four different `h`. -/
theorem no_four_parts {q : ℕ} (F : AFam ι (8 * q + 4)) (j : ι)
    (hc : (F.orb j).card = 8 * 16 ^ q) (h : Fin 4 → Equiv.Perm ι) (Y : Fin 4 → Matrix ι ι ℤ)
    (hY : ∀ a, IsPart F (F.orb j) (h a) (Y a)) (hne : ∀ a b, a ≠ b → h a j ≠ h b j) : False := by
  have h16 : (0 : ℚ) < 16 ^ q := by positivity
  have hcQ : ((F.orb j).card : ℚ) = 8 * 16 ^ q := by rw [hc]; push_cast; ring
  have key := trace_bound q F.Q F.Q_cliff (EO (F.orb j)) (EO_transpose _) (EO_sq _)
    (by rw [EO_trace, hcQ]; positivity)
    (fun i h1 h2 => F.comm_Q (F.PO_comm_A j) i h1 h2)
    (fun a => toQ (Y a)) (fun a => toQ_skew (hY a).skew)
    (fun a => by
      show toQ (Y a) * toQ (Y a) * toQ (PO (F.orb j)) = -toQ (PO (F.orb j))
      rw [← map_mul, ← map_mul, (hY a).sq, Matrix.neg_mul, PO_sq, map_neg])
    (fun a b hab => toQ_anti (IsPart.anti' rfl hc (hY a) (hY b) (hne a b hab)))
    (fun a => by
      show toQ (Y a) * toQ (PO (F.orb j)) = toQ (PO (F.orb j)) * toQ (Y a)
      rw [← map_mul, ← map_mul, (hY a).mul_PO, (hY a).PO_mul])
    (fun a i h1 h2 => F.anti_Q (hY a).anti i h1 h2)
  rw [EO_trace, hcQ, Fintype.card_fin, le_div_iff₀ h16] at key
  norm_num at key

/-- The form in which the statement on the free positions is used. Let `X, X'` be skew matrices with
entries 0, 1, -1 that anticommute with all `A i`, and let the orbit of `j` have `8 * 16^q` elements.
Then at most three columns `l` of this orbit have `X j l ≠ 0` or `X' j l ≠ 0`. -/
theorem free_le_three {q : ℕ} (F : AFam ι (8 * q + 4)) (j : ι)
    (hc : (F.orb j).card = 8 * 16 ^ q) {X X' : Matrix ι ι ℤ}
    (ent : ∀ p q, X p q = 0 ∨ X p q = 1 ∨ X p q = -1) (skew : Xᵀ = -X)
    (anti : ∀ i, F.A i * X = -(X * F.A i))
    (ent' : ∀ p q, X' p q = 0 ∨ X' p q = 1 ∨ X' p q = -1) (skew' : X'ᵀ = -X')
    (anti' : ∀ i, F.A i * X' = -(X' * F.A i)) :
    ((F.orb j).filter fun l => X j l ≠ 0 ∨ X' j l ≠ 0).card ≤ 3 := by
  by_contra hlt
  obtain ⟨T, hT, hT4⟩ := Finset.exists_subset_card_eq
    (show 4 ≤ ((F.orb j).filter fun l => X j l ≠ 0 ∨ X' j l ≠ 0).card by omega)
  let e : Fin 4 ≃ T := (T.equivFinOfCardEq hT4).symm
  have hl : ∀ a, ((e a : T) : ι) ∈ F.orb j ∧ (X j (e a) ≠ 0 ∨ X' j (e a) ≠ 0) := fun a =>
    Finset.mem_filter.1 (hT (e a).2)
  choose h hG hh using fun a => F.mem_orb.1 (hl a).1
  have hex : ∀ a, ∃ Y, IsPart F (F.orb j) (h a) Y := by
    intro a
    rcases (hl a).2 with h1 | h1
    · exact ⟨_, part_isPart F ent skew anti (hG a) j (by rw [hh a]; exact h1)⟩
    · exact ⟨_, part_isPart F ent' skew' anti' (hG a) j (by rw [hh a]; exact h1)⟩
  choose Y hY using hex
  refine no_four_parts F j hc h Y hY (fun a b hab hEq => ?_)
  rw [hh a, hh b] at hEq
  exact hab (e.injective (Subtype.ext hEq))

end OD4.FiveQ
