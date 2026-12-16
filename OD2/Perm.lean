import OD2.Family

/-!
# The permutations π_i, the group ℰ and the orbits

The group ℰ of the subsets of {1,2,3,4} is represented by `Fin 4 → ZMod 2`. The element `g`
acts by the permutation `act g = σ 0 ^ g 0 * σ 1 ^ g 1 * σ 2 ^ g 2 * σ 3 ^ g 3`, where `σ i` is
the involution `π_i` (the column of the nonzero entry of the row `j` of `A i` is `π_i j`).
We prove the fixed point and invariance lemma (in the form needed: a set with 1 or 2 elements fixes
no coordinate, and the supports of `B` and `C` are invariant), and the orbit lemma, part (a): every
orbit has 8 or 16 elements.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace OD2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma mul_apply_single {M X : Matrix ι ι ℤ} {j p : ι} (h : ∀ k, M j k ≠ 0 ↔ k = p) (m : ι) :
    (M * X) j m = M j p * X p m := by
  rw [mul_apply, Finset.sum_eq_single p]
  · intro k _ hk
    have : M j k = 0 := by
      by_contra h'; exact hk ((h k).1 h')
    simp [this]
  · simp

/-- Rearranging a product of eight elements of a monoid (used for `act (g + h)`). -/
lemma rearr4 {M : Type*} [Monoid M] {a0 a1 a2 a3 b0 b1 b2 b3 : M}
    (h10 : Commute a1 b0) (h20 : Commute a2 b0) (h30 : Commute a3 b0)
    (h21 : Commute a2 b1) (h31 : Commute a3 b1) (h32 : Commute a3 b2) :
    a0 * b0 * (a1 * b1) * (a2 * b2) * (a3 * b3) = a0 * a1 * a2 * a3 * (b0 * b1 * b2 * b3) := by
  simp only [mul_assoc]
  rw [h30.left_comm, h20.left_comm, h10.left_comm, h31.left_comm, h21.left_comm, h32.left_comm]

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

/-- the number of elements of the set `g` -/
def wt (g : Fin 4 → ZMod 2) : ℕ := (g 0).val + (g 1).val + (g 2).val + (g 3).val

lemma wt_comb : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : ZMod 2,
    3 ≤ a0.val + a1.val + a2.val + a3.val → 3 ≤ b0.val + b1.val + b2.val + b3.val →
    (a0 ≠ b0 ∨ a1 ≠ b1 ∨ a2 ≠ b2 ∨ a3 ≠ b3) →
    ((a0 + b0).val + (a1 + b1).val + (a2 + b2).val + (a3 + b3).val = 1 ∨
     (a0 + b0).val + (a1 + b1).val + (a2 + b2).val + (a3 + b3).val = 2) := by
  decide

/-- Two different sets with at least three elements have a product with one or two elements. -/
lemma wt_add {g h : Fin 4 → ZMod 2} (hg : 3 ≤ wt g) (hh : 3 ≤ wt h) (hne : g ≠ h) :
    wt (g + h) = 1 ∨ wt (g + h) = 2 := by
  have : g 0 ≠ h 0 ∨ g 1 ≠ h 1 ∨ g 2 ≠ h 2 ∨ g 3 ≠ h 3 := by
    by_contra hc
    push Not at hc
    apply hne
    funext i
    fin_cases i
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2.1
    · exact hc.2.2.2
  have := wt_comb (g 0) (g 1) (g 2) (g 3) (h 0) (h 1) (h 2) (h 3) hg hh this
  simpa [wt] using this

lemma wt_eq_zero {g : Fin 4 → ZMod 2} (h : wt g = 0) : g = 0 := by
  have h0 := zmod2_cases (g 0); have h1 := zmod2_cases (g 1)
  have h2 := zmod2_cases (g 2); have h3 := zmod2_cases (g 3)
  funext i
  fin_cases i <;>
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;> simp_all [wt, ZMod.val_one]

lemma add_eq_zero_iff' {g h : Fin 4 → ZMod 2} : g + h = 0 ↔ h = g := by
  have key : ∀ a b : ZMod 2, a + b = 0 ↔ b = a := by decide
  constructor
  · intro e; funext i; exact (key (g i) (h i)).1 (congrFun e i)
  · intro e; funext i; exact (key (g i) (h i)).2 (congrFun e i)

lemma add_eq_iff' {g h s : Fin 4 → ZMod 2} : h + g = s ↔ h = g + s := by
  have key : ∀ a b c : ZMod 2, b + a = c ↔ b = a + c := by decide
  constructor
  · intro e; funext i; exact (key (g i) (h i) (s i)).1 (congrFun e i)
  · intro e; funext i; exact (key (g i) (h i) (s i)).2 (congrFun e i)

lemma add_self' (g : Fin 4 → ZMod 2) : g + g = 0 := by
  have key : ∀ a : ZMod 2, a + a = 0 := by decide
  funext i; exact key (g i)

namespace Fam

variable {t : ℕ} (F : Fam ι t)

/-- `π i j`: the column of the nonzero entry of the row `j` of `A i`. -/
noncomputable def pi (i : Fin 4) (j : ι) : ι :=
  (Finset.card_eq_one.mp (F.card_row_A i j)).choose

lemma A_ne_zero_iff (i : Fin 4) (j k : ι) : F.A i j k ≠ 0 ↔ k = F.pi i j := by
  have h := (Finset.card_eq_one.mp (F.card_row_A i j)).choose_spec
  have := Finset.ext_iff.mp h k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at this
  exact this

lemma A_pi_ne (i : Fin 4) (j : ι) : F.A i j (F.pi i j) ≠ 0 := (F.A_ne_zero_iff i j _).2 rfl

lemma pi_pi (i : Fin 4) (j : ι) : F.pi i (F.pi i j) = j := by
  have h : F.A i (F.pi i j) j ≠ 0 := by
    rw [skew_ne_zero (F.skewA i)]; exact F.A_pi_ne i j
  exact ((F.A_ne_zero_iff i _ _).1 h).symm

lemma pi_ne (i : Fin 4) (j : ι) : F.pi i j ≠ j := by
  intro h
  have := F.A_pi_ne i j
  rw [h, diag_zero_of_skew (F.skewA i)] at this
  exact this rfl

lemma pi_ne_pi {i l : Fin 4} (h : i ≠ l) (j : ι) : F.pi i j ≠ F.pi l j := by
  intro e
  rcases F.disjAA i l h j (F.pi i j) with h1 | h1
  · exact F.A_pi_ne i j h1
  · rw [e] at h1; exact F.A_pi_ne l j h1

lemma pi_pi_ne {i l : Fin 4} (h : i ≠ l) (j : ι) : F.pi i (F.pi l j) ≠ j := by
  intro e
  have := congrArg (F.pi i) e
  rw [F.pi_pi] at this
  exact F.pi_ne_pi h j this.symm

lemma pi_comm (i l : Fin 4) (j : ι) : F.pi i (F.pi l j) = F.pi l (F.pi i j) := by
  by_cases hil : i = l
  · subst hil; rfl
  have e1 : ∀ m, (F.A l * F.A i) j m = F.A l j (F.pi l j) * F.A i (F.pi l j) m :=
    mul_apply_single (F.A_ne_zero_iff l j)
  have e2 : ∀ m, (F.A i * F.A l) j m = F.A i j (F.pi i j) * F.A l (F.pi i j) m :=
    mul_apply_single (F.A_ne_zero_iff i j)
  have h := F.antiAA l i (Ne.symm hil)
  have hm := congrFun (congrFun h j) (F.pi i (F.pi l j))
  rw [neg_apply, e1, e2] at hm
  have hL : F.A l j (F.pi l j) * F.A i (F.pi l j) (F.pi i (F.pi l j)) ≠ 0 :=
    mul_ne_zero (F.A_pi_ne _ _) (F.A_pi_ne _ _)
  rw [hm] at hL
  have : F.A l (F.pi i j) (F.pi i (F.pi l j)) ≠ 0 := by
    intro h0; apply hL; rw [h0]; simp
  exact (F.A_ne_zero_iff l _ _).1 this

/-- `(A X Aᵀ) p q` for the signed permutation matrix `A = A i`. -/
lemma conj_apply (i : Fin 4) (X : Matrix ι ι ℤ) (p q : ι) :
    (F.A i * X * (F.A i)ᵀ) p q =
      F.A i p (F.pi i p) * X (F.pi i p) (F.pi i q) * F.A i q (F.pi i q) := by
  rw [mul_apply, Finset.sum_eq_single (F.pi i q)]
  · rw [mul_apply_single (F.A_ne_zero_iff i p), transpose_apply]
  · intro m _ hm
    rw [transpose_apply]
    have : F.A i q m = 0 := by
      by_contra h'; exact hm ((F.A_ne_zero_iff i q m).1 h')
    simp [this]
  · simp

/-- The fixed point and invariance lemma, part (b) for one generator: the support of a matrix that
anticommutes with `A i` is invariant under `π_i`. -/
lemma supp_pi {X : Matrix ι ι ℤ} (hX : ∀ i, F.A i * X = -(X * F.A i)) (i : Fin 4) (p q : ι) :
    X (F.pi i p) (F.pi i q) ≠ 0 ↔ X p q ≠ 0 := by
  have hc : F.A i * X * (F.A i)ᵀ = -X := by
    rw [hX i, Matrix.neg_mul, Matrix.mul_assoc, F.A_mul_transpose, Matrix.mul_one]
  have h := congrFun (congrFun hc p) q
  rw [F.conj_apply, neg_apply] at h
  constructor
  · intro hx hpq
    apply mul_ne_zero (mul_ne_zero (F.A_pi_ne i p) hx) (F.A_pi_ne i q)
    rw [h, hpq, neg_zero]
  · intro hx hpq
    apply hx
    have h2 : -X p q = 0 := by rw [← h, hpq]; ring
    exact neg_eq_zero.mp h2

lemma pi_involutive (i : Fin 4) : Function.Involutive (F.pi i) := F.pi_pi i

/-- `σ i`: the permutation `π_i` -/
noncomputable def sig (i : Fin 4) : Equiv.Perm ι := Function.Involutive.toPerm (F.pi i) (F.pi_involutive i)

lemma sig_apply (i : Fin 4) (j : ι) : F.sig i j = F.pi i j := rfl

lemma sig_sq (i : Fin 4) : F.sig i ^ 2 = 1 := by
  ext j; simp [sq, Equiv.Perm.mul_apply, sig_apply, F.pi_pi]

lemma sig_comm (i l : Fin 4) : Commute (F.sig i) (F.sig l) := by
  ext j; simp [Equiv.Perm.mul_apply, sig_apply, F.pi_comm]

lemma sig_pow_add (i : Fin 4) (a b : ZMod 2) :
    F.sig i ^ (a + b).val = F.sig i ^ a.val * F.sig i ^ b.val := by
  rw [← pow_add, pow_eq_pow_mod (a + b).val (F.sig_sq i),
    pow_eq_pow_mod (a.val + b.val) (F.sig_sq i), ZMod.val_add, Nat.mod_mod]

/-- the action of the group ℰ = (ZMod 2)^4 -/
noncomputable def act (g : Fin 4 → ZMod 2) : Equiv.Perm ι :=
  F.sig 0 ^ (g 0).val * F.sig 1 ^ (g 1).val * F.sig 2 ^ (g 2).val * F.sig 3 ^ (g 3).val

lemma act_add (g h : Fin 4 → ZMod 2) : F.act (g + h) = F.act g * F.act h := by
  simp only [act, Pi.add_apply, sig_pow_add]
  exact rearr4 ((F.sig_comm 1 0).pow_pow _ _) ((F.sig_comm 2 0).pow_pow _ _)
    ((F.sig_comm 3 0).pow_pow _ _) ((F.sig_comm 2 1).pow_pow _ _)
    ((F.sig_comm 3 1).pow_pow _ _) ((F.sig_comm 3 2).pow_pow _ _)

lemma act_zero : F.act 0 = 1 := by
  simp [act]

lemma act_act (g h : Fin 4 → ZMod 2) (j : ι) : F.act g (F.act h j) = F.act (g + h) j := by
  rw [F.act_add, Equiv.Perm.mul_apply]

lemma act_act_self (g : Fin 4 → ZMod 2) (j : ι) : F.act g (F.act g j) = j := by
  rw [F.act_act, add_self', F.act_zero, Equiv.Perm.one_apply]

/-- The fixed point and invariance lemma, part (a) in the form needed: a set with one or two
elements fixes no coordinate. -/
lemma act_ne {g : Fin 4 → ZMod 2} (hw : wt g = 1 ∨ wt g = 2) (j : ι) : F.act g j ≠ j := by
  have h0 := zmod2_cases (g 0); have h1 := zmod2_cases (g 1)
  have h2 := zmod2_cases (g 2); have h3 := zmod2_cases (g 3)
  have v0 : (0 : ZMod 2).val = 0 := rfl
  have v1 : (1 : ZMod 2).val = 1 := rfl
  simp only [wt] at hw
  simp only [act]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;>
    simp only [h0, h1, h2, h3, v0, v1, pow_zero, pow_one, one_mul, mul_one,
      Equiv.Perm.mul_apply, Equiv.Perm.one_apply, sig_apply] at hw ⊢ <;>
    first
    | omega
    | exact F.pi_ne _ _
    | exact F.pi_pi_ne (by decide) _

lemma act_single (i : Fin 4) (j : ι) : ∃ g : Fin 4 → ZMod 2, F.act g j = F.pi i j := by
  have v0 : (0 : ZMod 2).val = 0 := rfl
  have v1 : (1 : ZMod 2).val = 1 := rfl
  fin_cases i
  · exact ⟨![1, 0, 0, 0], by simp [act, v0, v1, sig_apply]⟩
  · exact ⟨![0, 1, 0, 0], by simp [act, v0, v1, sig_apply]⟩
  · exact ⟨![0, 0, 1, 0], by simp [act, v0, v1, sig_apply]⟩
  · exact ⟨![0, 0, 0, 1], by simp [act, v0, v1, sig_apply]⟩

/-- The stabilizer of a coordinate has at most two elements. -/
lemma stab_small {g h : Fin 4 → ZMod 2} {j : ι} (hg : F.act g j = j) (hh : F.act h j = j)
    (hg0 : g ≠ 0) (hh0 : h ≠ 0) : g = h := by
  by_contra hne
  have big : ∀ s : Fin 4 → ZMod 2, s ≠ 0 → F.act s j = j → 3 ≤ wt s := by
    intro s hs hsj
    by_contra hlt
    have : wt s = 0 ∨ wt s = 1 ∨ wt s = 2 := by omega
    rcases this with h0 | h12
    · exact hs (wt_eq_zero h0)
    · exact F.act_ne h12 j hsj
  have hgh : F.act (g + h) j = j := by rw [← F.act_act, hh, hg]
  exact F.act_ne (wt_add (big g hg0 hg) (big h hh0 hh) hne) j hgh

/-! ## Orbits -/

/-- the orbit of `j` -/
noncomputable def orb (j : ι) : Finset ι := univ.image fun g : Fin 4 → ZMod 2 => F.act g j

lemma mem_orb {j l : ι} : l ∈ F.orb j ↔ ∃ g, F.act g j = l := by
  simp [orb]

lemma self_mem_orb (j : ι) : j ∈ F.orb j :=
  F.mem_orb.2 ⟨0, by rw [F.act_zero, Equiv.Perm.one_apply]⟩

lemma act_mem_orb (g : Fin 4 → ZMod 2) (j : ι) : F.act g j ∈ F.orb j := F.mem_orb.2 ⟨g, rfl⟩

lemma pi_mem_orb (i : Fin 4) (j : ι) : F.pi i j ∈ F.orb j := by
  obtain ⟨g, hg⟩ := F.act_single i j
  exact F.mem_orb.2 ⟨g, hg⟩

lemma orb_eq_of_mem {j l : ι} (h : l ∈ F.orb j) : F.orb l = F.orb j := by
  obtain ⟨g, rfl⟩ := F.mem_orb.1 h
  ext x
  rw [F.mem_orb, F.mem_orb]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k + g, by rw [F.act_act]⟩
  · rintro ⟨k, rfl⟩; exact ⟨k + g, by rw [F.act_act, add_assoc, add_self', add_zero]⟩

lemma mem_orb_comm {j l : ι} : l ∈ F.orb j ↔ j ∈ F.orb l := by
  constructor
  · intro h; rw [F.orb_eq_of_mem h]; exact F.self_mem_orb j
  · intro h; rw [F.orb_eq_of_mem h]; exact F.self_mem_orb l

lemma act_mem_orb_iff (g : Fin 4 → ZMod 2) (j l : ι) : F.act g l ∈ F.orb j ↔ l ∈ F.orb j := by
  constructor
  · intro h
    have h1 : F.orb (F.act g l) = F.orb j := F.orb_eq_of_mem h
    have h2 : F.orb (F.act g l) = F.orb l := F.orb_eq_of_mem (F.act_mem_orb g l)
    rw [← h1, h2]; exact F.self_mem_orb l
  · intro h
    rw [← F.orb_eq_of_mem h]; exact F.act_mem_orb g l

lemma card_G : Fintype.card (Fin 4 → ZMod 2) = 16 := by
  simp [Fintype.card_pi, ZMod.card]

/-- The orbit lemma, part (a), first statement: every orbit has 8 or 16 elements. -/
lemma card_orb (j : ι) : (F.orb j).card = 8 ∨ (F.orb j).card = 16 := by
  by_cases hs : ∃ s : Fin 4 → ZMod 2, s ≠ 0 ∧ F.act s j = j
  · obtain ⟨s, hs0, hsj⟩ := hs
    left
    have key : ∀ g h : Fin 4 → ZMod 2, F.act h j = F.act g j ↔ h = g ∨ h = g + s := by
      intro g h
      constructor
      · intro e
        have hhg : F.act (h + g) j = j := by
          rw [← F.act_act, ← e, F.act_act_self]
        by_cases h0 : h + g = 0
        · left; exact (add_eq_zero_iff'.1 h0).symm
        · right; exact add_eq_iff'.1 (F.stab_small hhg hsj h0 hs0)
      · rintro (rfl | rfl)
        · rfl
        · rw [← F.act_act, hsj]
    have hcount := Finset.card_eq_sum_card_image (fun g : Fin 4 → ZMod 2 => F.act g j) univ
    rw [card_univ, card_G] at hcount
    have hfib : ∀ y ∈ univ.image (fun g : Fin 4 → ZMod 2 => F.act g j),
        (univ.filter fun g : Fin 4 → ZMod 2 => F.act g j = y).card = 2 := by
      intro y hy
      obtain ⟨g, _, rfl⟩ := mem_image.1 hy
      have : (univ.filter fun h : Fin 4 → ZMod 2 => F.act h j = F.act g j) = {g, g + s} := by
        ext h
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        exact key g h
      rw [this, card_pair]
      intro e
      exact hs0 (add_left_cancel (e.symm.trans (add_zero g).symm))
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul] at hcount
    have : (univ.image fun g : Fin 4 → ZMod 2 => F.act g j).card = (F.orb j).card := rfl
    omega
  · push Not at hs
    right
    have inj : Function.Injective fun g : Fin 4 → ZMod 2 => F.act g j := by
      intro g h e
      simp only at e
      have hhg : F.act (h + g) j = j := by
        rw [← F.act_act, e, F.act_act_self]
      by_contra hne
      exact hs (h + g) (fun h0 => hne (add_eq_zero_iff'.1 h0)) hhg
    rw [orb, card_image_of_injective _ inj, card_univ, card_G]

lemma eight_le_card_orb (j : ι) : 8 ≤ (F.orb j).card := by
  rcases F.card_orb j with h | h <;> omega

/-! ## Invariance of the supports of `B` and `C` under the group -/

lemma supp_act {X : Matrix ι ι ℤ} (hX : ∀ i, F.A i * X = -(X * F.A i))
    (g : Fin 4 → ZMod 2) (p q : ι) :
    X (F.act g p) (F.act g q) ≠ 0 ↔ X p q ≠ 0 := by
  let P : Equiv.Perm ι → Prop := fun τ => ∀ p q, X (τ p) (τ q) ≠ 0 ↔ X p q ≠ 0
  have hmul : ∀ τ τ', P τ → P τ' → P (τ * τ') := by
    intro τ τ' h h' p q
    simp only [Equiv.Perm.mul_apply]
    rw [h, h']
  have hpow : ∀ τ, P τ → ∀ k : ℕ, P (τ ^ k) := by
    intro τ h k
    induction k with
    | zero => intro p q; simp
    | succ k ih => rw [pow_succ]; exact hmul _ _ ih h
  have hsig : ∀ i, P (F.sig i) := fun i p q => F.supp_pi hX i p q
  have : P (F.act g) :=
    hmul _ _ (hmul _ _ (hmul _ _ (hpow _ (hsig 0) _) (hpow _ (hsig 1) _)) (hpow _ (hsig 2) _))
      (hpow _ (hsig 3) _)
  exact this p q

end Fam

end OD2
