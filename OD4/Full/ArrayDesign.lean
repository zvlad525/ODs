import OD4.Full.Array

/-!
# The design of the array, and the counting criterion for full designs
-/

open Matrix OD3.Statement AddMonoidAlgebra

namespace OD4.Full

/-! ## Functions that are `0`, a variable or the negative of a variable -/

section Coord

variable {u : ℕ} {y : (Fin u → ℤ) → ℤ}

/-- the values of the variables: `x_j = 1` and the others `0` -/
def ev (j : Fin u) : Fin u → ℤ := fun i => if i = j then 1 else 0

lemma IsCoord.add (h : IsCoord y) (x x' : Fin u → ℤ) : y (x + x') = y x + y x' := by
  rcases h with h | ⟨p, h | h⟩ <;> simp only [h, Pi.add_apply] <;> ring

lemma IsCoord.entry (h : IsCoord y) (j : Fin u) : y (ev j) = 0 ∨ y (ev j) = 1 ∨ y (ev j) = -1 := by
  rcases h with h | ⟨p, h | h⟩ <;> simp only [h, ev]
  · simp
  · split_ifs <;> simp
  · split_ifs <;> simp

lemma IsCoord.disj (h : IsCoord y) {i j : Fin u} (hij : i ≠ j) : y (ev i) = 0 ∨ y (ev j) = 0 := by
  rcases h with h | ⟨p, h | h⟩
  · exact Or.inl (h _)
  all_goals
    simp only [h, ev]
    by_cases hp : p = i
    · right; simp [show p ≠ j from fun e => hij (hp.symm.trans e)]
    · left; simp [hp]

lemma IsCoord.exists_ne (h : IsCoord y) : (∃ x, y x ≠ 0) ↔ ∃ j, y (ev j) ≠ 0 := by
  constructor
  · rintro ⟨x, hx⟩
    rcases h with h | ⟨p, h | h⟩
    · exact absurd (h x) hx
    · exact ⟨p, by rw [h]; simp [ev]⟩
    · exact ⟨p, by rw [h]; simp [ev]⟩
  · rintro ⟨j, hj⟩
    exact ⟨_, hj⟩

end Coord

/-! ## The array -/

theorem array_exists {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {u : ℕ} (s : Fin u → ℕ)
    (z : Fin 4 → G → (Fin u → ℤ) → GaussianInt)
    (hre : ∀ a g, IsCoord fun x => (z a g x).re) (him : ∀ a g, IsCoord fun x => (z a g x).im)
    (hz : ∀ (x : Fin u → ℤ) (h : G), ∑ a, ∑ g, z a (g + h) x * star (z a g x) =
      if h = 0 then ((∑ j, (s j : ℤ) * x j ^ 2 : ℤ) : GaussianInt) else 0) :
    ∃ M : Fin u → Matrix (Fin (8 * Fintype.card G)) (Fin (8 * Fintype.card G)) ℤ,
      IsOD (8 * Fintype.card G) u s M ∧
      (IsFull M ↔ ∀ a g, (∃ x, (z a g x).re ≠ 0) ∧ ∃ x, (z a g x).im ≠ 0) := by
  have hpart : ∀ a g e, IsCoord fun x => part e (z a g x) := by
    intro a g e
    fin_cases e
    · exact hre a g
    · exact him a g
  -- the four elements for given values of the variables
  let Z : (Fin u → ℤ) → Fin 4 → GR G := fun x a => ofFun fun g => z a g x
  have hZc : ∀ x a g, (Z x a).coeff g = z a g x := fun x a g => coeff_ofFun _ _
  have hZadd : ∀ x x', Z (x + x') = Z x + Z x' := by
    intro x x'
    funext a
    refine gr_ext fun g => ?_
    show (Z (x + x') a).coeff g = (Z x a + Z x' a).coeff g
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hZc, hZc, hZc]
    exact Zsqrtd.ext ((hre a g).add x x') ((him a g).add x x')
  have hN : ∀ x, ∑ a, Z x a * sig (Z x a) = single 0 ((∑ j, (s j : ℤ) * x j ^ 2 : ℤ) : GaussianInt) := by
    intro x
    refine gr_ext fun h => ?_
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff_single, Finsupp.single_apply]
    simp only [coeff_mul_sig, hZc]
    rw [hz x h]
    simp only [eq_comm]
  -- the bilinear form
  have hself : ∀ x, nrm sig (Z x) (Z x) =
      single 0 ((2 * ∑ j, (s j : ℤ) * x j ^ 2 : ℤ) : GaussianInt) := by
    intro x
    unfold nrm
    rw [Finset.sum_add_distrib, hN x, ← AddMonoidAlgebra.single_add]
    congr 1
    push_cast
    ring
  have hval : ∀ i, ∑ j, (s j : ℤ) * (ev i j) ^ 2 = s i := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [ev]
    · intro b _ hb; simp [ev, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcross : ∀ i j, i ≠ j → nrm sig (Z (ev i)) (Z (ev j)) = single 0 ((2 * 0 : ℤ) : GaussianInt) := by
    intro i j hij
    have h1 := hN (ev i + ev j)
    have h2 : ∑ a, Z (ev i + ev j) a * sig (Z (ev i + ev j) a) =
        ∑ a, Z (ev i) a * sig (Z (ev i) a) + ∑ a, Z (ev j) a * sig (Z (ev j) a) +
          nrm sig (Z (ev i)) (Z (ev j)) := by
      unfold nrm
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hZadd, Pi.add_apply, map_add]
      ring
    have h3 : ∑ k, (s k : ℤ) * (ev i + ev j) k ^ 2 =
        ∑ k, (s k : ℤ) * ev i k ^ 2 + ∑ k, (s k : ℤ) * ev j k ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : ev i k = 0 ∨ ev j k = 0 := by
        unfold ev
        by_cases hk : k = i
        · right; rw [if_neg (fun e => hij (hk.symm.trans e))]
        · left; rw [if_neg hk]
      rw [Pi.add_apply]
      rcases this with e | e <;> rw [e] <;> ring
    rw [h2, hN, hN, h3, Int.cast_add, AddMonoidAlgebra.single_add] at h1
    rw [mul_zero, Int.cast_zero, AddMonoidAlgebra.single_zero]
    exact add_eq_left.1 h1
  -- the coefficient matrices
  let M0 : Fin u → Matrix (Fin 4 × Fin 2 × G) (Fin 4 × Fin 2 × G) ℤ := fun j => arrM (Z (ev j))
  have hent : ∀ p q, ∃ a e g, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ j, M0 j p q = ε * part e (z a g (ev j)) := by
    intro p q
    obtain ⟨a, e, g, ε, hε, h⟩ := arrM_entry p q
    exact ⟨a, e, g, ε, hε, fun j => by rw [← hZc]; exact h _⟩
  let f : Fin 4 × Fin 2 × G ≃ Fin (8 * Fintype.card G) :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_prod, Fintype.card_fin]; ring)
  refine ⟨_, FiveQ.isOD_of_index f M0 ?_ ?_ ?_ ?_, ?_⟩
  · intro j p q
    obtain ⟨a, e, g, ε, hε, h⟩ := hent p q
    rw [h]
    have h1 : part e (z a g (ev j)) = 0 ∨ part e (z a g (ev j)) = 1 ∨ part e (z a g (ev j)) = -1 :=
      (hpart a g e).entry j
    rcases hε with rfl | rfl <;> rcases h1 with h1 | h1 | h1 <;> rw [h1] <;> simp
  · intro i j hij p q
    obtain ⟨a, e, g, ε, hε, h⟩ := hent p q
    rw [h, h]
    have h1 : part e (z a g (ev i)) = 0 ∨ part e (z a g (ev j)) = 0 := (hpart a g e).disj hij
    rcases h1 with h1 | h1 <;> rw [h1] <;> simp
  · intro i
    have h1 := arrM_orth (Z (ev i)) (Z (ev i)) (s i) (by rw [hself, hval])
    ext p q
    have h2 := congrFun (congrFun h1 p) q
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h2
    rw [Matrix.smul_apply, smul_eq_mul]
    linarith
  · intro i j hij
    have h1 := arrM_orth _ _ 0 (hcross i j hij)
    rw [mul_zero, zero_smul] at h1
    exact h1
  · constructor
    · intro hF a g
      have h1 : ∀ e, ∃ x, part e (z a g x) ≠ 0 := by
        intro e
        obtain ⟨j, hj⟩ := hF (f (0, 0, 0)) (f (a, e, g))
        refine ⟨ev j, ?_⟩
        have hj : M0 j (f.symm (f (0, 0, 0))) (f.symm (f (a, e, g))) ≠ 0 := hj
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hj
        rw [← hZc, ← arrM_first]
        exact hj
      exact ⟨h1 0, h1 1⟩
    · intro hF p q
      obtain ⟨a, e, g, ε, hε, h⟩ := hent (f.symm p) (f.symm q)
      have h1 : ∃ x, part e (z a g x) ≠ 0 := by
        fin_cases e
        · exact (hF a g).1
        · exact (hF a g).2
      obtain ⟨j, hj⟩ := (hpart a g e).exists_ne.1 h1
      refine ⟨j, ?_⟩
      show M0 j (f.symm p) (f.symm q) ≠ 0
      rw [h]
      refine mul_ne_zero ?_ hj
      rcases hε with rfl | rfl <;> decide

/-! ## Full designs and the sum of the weights -/

theorem isFull_iff_sum {n u : ℕ} {s : Fin u → ℕ} {M : Fin u → Matrix (Fin n) (Fin n) ℤ} (h : IsOD n u s M)
    (hn : 0 < n) : IsFull M ↔ ∑ i, s i = n := by
  -- the number of nonzero coefficients at a position is 0 or 1
  have h01 : ∀ a b, ∑ i, M i a b * M i a b ≤ 1 ∧ ((∑ i, M i a b * M i a b = 1) ↔ ∃ i, M i a b ≠ 0) := by
    intro a b
    by_cases hc : ∃ i, M i a b ≠ 0
    · obtain ⟨i, hi⟩ := hc
      have h1 : ∑ i, M i a b * M i a b = 1 := by
        rw [Finset.sum_eq_single i]
        · rcases h.entries i a b with e | e | e
          · exact absurd e hi
          · rw [e]; rfl
          · rw [e]; rfl
        · intro j _ hj
          rw [(h.disjoint j i hj a b).resolve_right hi, mul_zero]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      exact ⟨h1.le, fun _ => ⟨i, hi⟩, fun _ => h1⟩
    · have h1 : ∑ i, M i a b * M i a b = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [not_not.1 (fun e => hc ⟨i, e⟩), mul_zero]
      rw [h1]
      exact ⟨by norm_num, fun e => absurd e (by norm_num), fun e => absurd e hc⟩
  have hrow : ∀ a, ∑ b, ∑ i, M i a b * M i a b = ((∑ i, s i : ℕ) : ℤ) := by
    intro a
    rw [Finset.sum_comm, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := congrFun (congrFun (h.orth i) a) a
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
    exact h1
  have hcount : ∑ _b : Fin n, (1 : ℤ) = n := by simp
  constructor
  · intro hF
    have h1 := hrow ⟨0, hn⟩
    rw [Finset.sum_congr rfl (fun b _ => (h01 ⟨0, hn⟩ b).2.2 (hF _ b)), hcount] at h1
    exact_mod_cast h1.symm
  · intro hs a b
    rw [← (h01 a b).2]
    refine (Finset.sum_eq_sum_iff_of_le (fun b _ => (h01 a b).1)).1 ?_ b (Finset.mem_univ b)
    rw [hrow a, hs, hcount]

end OD4.Full
