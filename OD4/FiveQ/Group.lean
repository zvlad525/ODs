import OD2.Perm
import OD4.FiveQ.Trace

/-!
# Anticommuting skew signed permutation matrices: the permutations, the group and the orbits

`AFam ι r` is a list of `r` pairwise anticommuting skew matrices `A i` of square `-1` with entries in
{0,1,-1}. `pi i j` is the column of the nonzero entry of the row `j` of `A i`, and `al i j` is this
entry. The involutions `pi i` commute; `G` is the group of permutations that they generate, and
`orb j` is the orbit of `j`. Every orbit has a number of elements that is a power of 2, because every
element of `G` has the square 1.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace OD4.FiveQ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma perm_inv (a : Equiv.Perm ι) (p : ι) : a (a⁻¹ p) = p := a.apply_symm_apply p

/-- `r` pairwise anticommuting skew signed permutation matrices. -/
structure AFam (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℕ) where
  A : Fin r → Matrix ι ι ℤ
  entA : ∀ i j k, A i j k = 0 ∨ A i j k = 1 ∨ A i j k = -1
  skewA : ∀ i, (A i)ᵀ = -A i
  sqA : ∀ i, A i * A i = -1
  antiAA : ∀ i i', i ≠ i' → A i * A i' = -(A i' * A i)

namespace AFam

variable {r : ℕ} (F : AFam ι r)

lemma A_mul_transpose (i : Fin r) : F.A i * (F.A i)ᵀ = 1 := by
  rw [F.skewA i, Matrix.mul_neg, F.sqA i, neg_neg]

lemma card_row_A (i : Fin r) (j : ι) : (univ.filter fun k => F.A i j k ≠ 0).card = 1 := by
  have h := OD2.diag_mul_transpose (F.A i) (F.entA i) j
  rw [F.A_mul_transpose i, one_apply_eq] at h
  exact_mod_cast h.symm

/-- `pi i j`: the column of the nonzero entry of the row `j` of `A i`. -/
noncomputable def pi (i : Fin r) (j : ι) : ι :=
  (Finset.card_eq_one.mp (F.card_row_A i j)).choose

lemma A_ne_zero_iff (i : Fin r) (j k : ι) : F.A i j k ≠ 0 ↔ k = F.pi i j := by
  have h := (Finset.card_eq_one.mp (F.card_row_A i j)).choose_spec
  have := Finset.ext_iff.mp h k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at this
  exact this

/-- the nonzero entry of the row `j` of `A i` -/
noncomputable def al (i : Fin r) (j : ι) : ℤ := F.A i j (F.pi i j)

lemma al_ne (i : Fin r) (j : ι) : F.al i j ≠ 0 := (F.A_ne_zero_iff i j _).2 rfl

lemma al_sq (i : Fin r) (j : ι) : F.al i j * F.al i j = 1 := by
  have h := OD2.sq_ent (F.entA i j (F.pi i j))
  rwa [if_neg (show ¬F.A i j (F.pi i j) = 0 from F.al_ne i j)] at h

lemma pi_pi (i : Fin r) (j : ι) : F.pi i (F.pi i j) = j := by
  have h : F.A i (F.pi i j) j ≠ 0 := by
    rw [OD2.skew_ne_zero (F.skewA i)]; exact F.al_ne i j
  exact ((F.A_ne_zero_iff i _ _).1 h).symm

lemma pi_ne (i : Fin r) (j : ι) : F.pi i j ≠ j := by
  intro h
  have := F.al_ne i j
  rw [al, h, OD2.diag_zero_of_skew (F.skewA i)] at this
  exact this rfl

/-- `(A i X) p q` -/
lemma A_mul_apply (i : Fin r) (X : Matrix ι ι ℤ) (p q : ι) :
    (F.A i * X) p q = F.al i p * X (F.pi i p) q :=
  OD2.mul_apply_single (F.A_ne_zero_iff i p) q

/-- `(X A i) p (pi i q)` -/
lemma mul_A_apply (i : Fin r) (X : Matrix ι ι ℤ) (p q : ι) :
    (X * F.A i) p (F.pi i q) = X p q * F.al i q := by
  rw [mul_apply, Finset.sum_eq_single q]
  · rfl
  · intro m _ hm
    have : F.A i m (F.pi i q) = 0 := by
      by_contra h
      have h1 := (F.A_ne_zero_iff i m _).1 h
      have h2 := congrArg (F.pi i) h1
      rw [F.pi_pi, F.pi_pi] at h2
      exact hm h2.symm
    rw [this, mul_zero]
  · simp

/-- A matrix that anticommutes with `A i`: how the entries at `(p,q)` and `(pi i p, pi i q)` are
related. -/
lemma anti_apply {X : Matrix ι ι ℤ} {i : Fin r} (hX : F.A i * X = -(X * F.A i)) (p q : ι) :
    X (F.pi i p) (F.pi i q) = -(F.al i p * F.al i q * X p q) := by
  have h := congrFun (congrFun hX p) (F.pi i q)
  rw [neg_apply, F.A_mul_apply, F.mul_A_apply] at h
  have h2 : F.al i p * (F.al i p * X (F.pi i p) (F.pi i q)) =
      F.al i p * -(X p q * F.al i q) := by rw [h]
  rw [← mul_assoc, F.al_sq, one_mul] at h2
  rw [h2]; ring

/-- A matrix that commutes with `A i`. -/
lemma comm_apply {X : Matrix ι ι ℤ} {i : Fin r} (hX : F.A i * X = X * F.A i) (p q : ι) :
    X (F.pi i p) (F.pi i q) = F.al i p * F.al i q * X p q := by
  have h := congrFun (congrFun hX p) (F.pi i q)
  rw [F.A_mul_apply, F.mul_A_apply] at h
  have h2 : F.al i p * (F.al i p * X (F.pi i p) (F.pi i q)) =
      F.al i p * (X p q * F.al i q) := by rw [h]
  rw [← mul_assoc, F.al_sq, one_mul] at h2
  rw [h2]; ring

/-- The converse of `anti_apply`. -/
lemma anti_of_apply {X : Matrix ι ι ℤ} {i : Fin r}
    (hX : ∀ p q, X (F.pi i p) (F.pi i q) = -(F.al i p * F.al i q * X p q)) :
    F.A i * X = -(X * F.A i) := by
  ext p q'
  obtain ⟨q, rfl⟩ : ∃ q, q' = F.pi i q := ⟨F.pi i q', (F.pi_pi i q').symm⟩
  rw [neg_apply, F.A_mul_apply, F.mul_A_apply, hX p q]
  have h := F.al_sq i p
  linear_combination (-(F.al i q * X p q)) * h

lemma supp_pi {X : Matrix ι ι ℤ} (hX : ∀ i, F.A i * X = -(X * F.A i)) (i : Fin r) (p q : ι) :
    X (F.pi i p) (F.pi i q) ≠ 0 ↔ X p q ≠ 0 := by
  rw [F.anti_apply (hX i), neg_ne_zero]
  constructor
  · intro h h0; exact h (by rw [h0, mul_zero])
  · intro h; exact mul_ne_zero (mul_ne_zero (F.al_ne i p) (F.al_ne i q)) h

lemma pi_comm (i l : Fin r) (j : ι) : F.pi i (F.pi l j) = F.pi l (F.pi i j) := by
  by_cases hil : i = l
  · subst hil; rfl
  -- the entry of `A l` at `(pi i j, pi i (pi l j))` is not zero
  have h : F.A l (F.pi i j) (F.pi i (F.pi l j)) ≠ 0 := by
    rw [F.anti_apply (F.antiAA i l hil), neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero (F.al_ne _ _) (F.al_ne _ _)) (F.al_ne l j)
  exact (F.A_ne_zero_iff l _ _).1 h

/-- the permutation `pi i` -/
noncomputable def sig (i : Fin r) : Equiv.Perm ι :=
  Function.Involutive.toPerm (F.pi i) (F.pi_pi i)

lemma sig_apply (i : Fin r) (j : ι) : F.sig i j = F.pi i j := rfl

lemma sig_sq (i : Fin r) : F.sig i * F.sig i = 1 := by
  ext j; simp [Equiv.Perm.mul_apply, sig_apply, F.pi_pi]

lemma sig_comm (i l : Fin r) : Commute (F.sig i) (F.sig l) := by
  ext j; simp [Equiv.Perm.mul_apply, sig_apply, F.pi_comm i l]

/-! ## The group -/

/-- the group of permutations generated by the `pi i` -/
noncomputable def G : Subgroup (Equiv.Perm ι) := Subgroup.closure (Set.range F.sig)

lemma sig_mem (i : Fin r) : F.sig i ∈ F.G := Subgroup.subset_closure ⟨i, rfl⟩

/-- Induction over the group. -/
lemma G_ind {P : Equiv.Perm ι → Prop} (h1 : P 1) (hs : ∀ i, P (F.sig i))
    (hm : ∀ a b, P a → P b → P (a * b)) (hi : ∀ a, P a → P a⁻¹) {g : Equiv.Perm ι}
    (hg : g ∈ F.G) : P g := by
  unfold G at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hs i
  | one => exact h1
  | mul x y _ _ hx hy => exact hm x y hx hy
  | inv x _ hx => exact hi x hx

lemma G_comm {g h : Equiv.Perm ι} (hg : g ∈ F.G) (hh : h ∈ F.G) : Commute g h := by
  have h1 : ∀ i, Commute g (F.sig i) := by
    intro i
    refine F.G_ind (P := fun g => Commute g (F.sig i)) (Commute.one_left _)
      (fun l => F.sig_comm l i) (fun a b ha hb => ha.mul_left hb) (fun a ha => ha.inv_left) hg
  exact F.G_ind (P := fun h => Commute g h) (Commute.one_right _) h1
    (fun a b ha hb => ha.mul_right hb) (fun a ha => ha.inv_right) hh

lemma G_sq {g : Equiv.Perm ι} (hg : g ∈ F.G) : g * g = 1 := by
  have h := hg
  unfold G at h
  induction h using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact F.sig_sq i
  | one => exact one_mul 1
  | mul x y hx hy h1 h2 =>
    have hx' : x ∈ F.G := hx
    have hy' : y ∈ F.G := hy
    rw [(F.G_comm hy' hx').mul_mul_mul_comm, h1 hx', h2 hy', one_mul]
  | inv x hx h1 =>
    have hx' : x ∈ F.G := hx
    rw [← _root_.mul_inv_rev, h1 hx', inv_one]

lemma G_app_app {g : Equiv.Perm ι} (hg : g ∈ F.G) (j : ι) : g (g j) = j := by
  rw [← Equiv.Perm.mul_apply, F.G_sq hg, Equiv.Perm.one_apply]

lemma G_app_comm {g h : Equiv.Perm ι} (hg : g ∈ F.G) (hh : h ∈ F.G) (j : ι) :
    g (h j) = h (g j) := by
  rw [← Equiv.Perm.mul_apply, (F.G_comm hg hh).eq, Equiv.Perm.mul_apply]

lemma G_pi_comm {g : Equiv.Perm ι} (hg : g ∈ F.G) (i : Fin r) (j : ι) :
    g (F.pi i j) = F.pi i (g j) := F.G_app_comm hg (F.sig_mem i) j

/-- A property of coordinates that is kept by every `pi i` is kept by the group. -/
lemma G_inv {S : ι → Prop} (hS : ∀ i p, S p → S (F.pi i p)) {g : Equiv.Perm ι} (hg : g ∈ F.G)
    (p : ι) : S (g p) ↔ S p := by
  refine F.G_ind (P := fun g => ∀ p, S (g p) ↔ S p) (fun p => Iff.rfl) ?_ ?_ ?_ hg p
  · intro i p
    refine ⟨fun h => ?_, hS i p⟩
    have := hS i _ h
    rwa [F.sig_apply, F.pi_pi] at this
  · intro a b ha hb p
    rw [Equiv.Perm.mul_apply, ha, hb]
  · intro a ha p
    rw [← ha (a⁻¹ p), perm_inv]

/-- The support of a matrix that anticommutes with all `A i` is invariant under the group. -/
lemma supp_act {X : Matrix ι ι ℤ} (hX : ∀ i, F.A i * X = -(X * F.A i)) {g : Equiv.Perm ι}
    (hg : g ∈ F.G) (p q : ι) : X (g p) (g q) ≠ 0 ↔ X p q ≠ 0 := by
  refine F.G_ind (P := fun g => ∀ p q, X (g p) (g q) ≠ 0 ↔ X p q ≠ 0) (fun p q => Iff.rfl)
    (fun i p q => F.supp_pi hX i p q) ?_ ?_ hg p q
  · intro a b ha hb p q
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha, hb]
  · intro a ha p q
    rw [← ha (a⁻¹ p) (a⁻¹ q), perm_inv, perm_inv]

/-! ## The orbits -/

open Classical in
/-- the orbit of `j` -/
noncomputable def orb (j : ι) : Finset ι := univ.filter fun l => ∃ g ∈ F.G, g j = l

lemma mem_orb {j l : ι} : l ∈ F.orb j ↔ ∃ g ∈ F.G, g j = l := by
  simp [orb]

lemma self_mem_orb (j : ι) : j ∈ F.orb j :=
  F.mem_orb.2 ⟨1, F.G.one_mem, Equiv.Perm.one_apply j⟩

lemma act_mem_orb {g : Equiv.Perm ι} (hg : g ∈ F.G) (j : ι) : g j ∈ F.orb j :=
  F.mem_orb.2 ⟨g, hg, rfl⟩

lemma orb_eq_of_mem {j l : ι} (h : l ∈ F.orb j) : F.orb l = F.orb j := by
  obtain ⟨g, hg, rfl⟩ := F.mem_orb.1 h
  ext x
  rw [F.mem_orb, F.mem_orb]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k * g, F.G.mul_mem hk hg, Equiv.Perm.mul_apply _ _ _⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k * g, F.G.mul_mem hk hg, by rw [Equiv.Perm.mul_apply, F.G_app_app hg]⟩

lemma act_mem_orb_iff {g : Equiv.Perm ι} (hg : g ∈ F.G) (j l : ι) :
    g l ∈ F.orb j ↔ l ∈ F.orb j := by
  constructor
  · intro h
    have h2 := F.act_mem_orb hg (g l)
    rw [F.G_app_app hg, F.orb_eq_of_mem h] at h2
    exact h2
  · intro h
    rw [← F.orb_eq_of_mem h]; exact F.act_mem_orb hg l

lemma pi_mem_orb_iff (i : Fin r) (j l : ι) : F.pi i l ∈ F.orb j ↔ l ∈ F.orb j :=
  F.act_mem_orb_iff (F.sig_mem i) j l

/-- The number of the elements of an orbit is a power of 2. -/
lemma card_orb_pow (j : ι) : ∃ a : ℕ, (F.orb j).card = 2 ^ a := by
  have hG : IsPGroup 2 F.G := by
    intro g
    refine ⟨1, ?_⟩
    apply Subtype.ext
    rw [pow_one, pow_two]
    exact F.G_sq g.2
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha⟩ := hG.card_orbit j
  refine ⟨a, ?_⟩
  rw [← ha]
  have e : MulAction.orbit F.G j = (F.orb j : Set ι) := by
    ext x
    rw [Finset.mem_coe, F.mem_orb, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, hg⟩; exact ⟨g, g.2, hg⟩
    · rintro ⟨g, hg, h⟩; exact ⟨⟨g, hg⟩, h⟩
  rw [e]
  simp

end AFam

end OD4.FiveQ
