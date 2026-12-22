import OD4.Full.Layers

/-!
# Quaternary Golay pairs

* `golay_ring`: the autocorrelation condition as an equation in the group ring.
* `IsGolay.double`: from the length `g` to the length `2g`.
* `golay_one`, `golay_three`: pairs of the lengths 1 and 3.
-/

open Finset AddMonoidAlgebra

namespace OD4.Full

/-- a double sum over all pairs, sorted by the difference of the two indices -/
lemma sum_by_diff {R : Type*} [AddCommMonoid R] (f : ℕ → ℕ → R) (g : ℕ) :
    ∑ i ∈ range g, ∑ j ∈ range g, f i j = ∑ i ∈ range g, f i i +
      ∑ t ∈ range g, ∑ j ∈ range (g - (t + 1)), (f j (j + (t + 1)) + f (j + (t + 1)) j) := by
  induction g with
  | zero => simp
  | succ g ih =>
    have h1 : ∑ i ∈ range (g + 1), ∑ j ∈ range (g + 1), f i j =
        ∑ i ∈ range g, ∑ j ∈ range g, f i j + ∑ i ∈ range g, (f i g + f g i) + f g g := by
      rw [sum_range_succ, sum_range_succ, sum_congr rfl (fun i _ => sum_range_succ (f i) g),
        sum_add_distrib, sum_add_distrib]
      abel
    have h2 : ∑ t ∈ range (g + 1), ∑ j ∈ range (g + 1 - (t + 1)), (f j (j + (t + 1)) + f (j + (t + 1)) j) =
        ∑ t ∈ range g, ∑ j ∈ range (g - (t + 1)), (f j (j + (t + 1)) + f (j + (t + 1)) j) +
          ∑ i ∈ range g, (f i g + f g i) := by
      rw [sum_range_succ, Nat.sub_self, range_zero, sum_empty, add_zero,
        ← sum_range_reflect (fun i => f i g + f g i), ← sum_add_distrib]
      refine sum_congr rfl fun t ht => ?_
      have ht := mem_range.1 ht
      have e1 : g + 1 - (t + 1) = (g - (t + 1)) + 1 := by omega
      have e2 : g - 1 - t = g - (t + 1) := by omega
      have e3 : g - (t + 1) + (t + 1) = g := by omega
      rw [e1, sum_range_succ, e2, e3]
    rw [h1, h2, ih, sum_range_succ (fun i => f i i)]
    abel

lemma IsQuarter.mul_star {c : GaussianInt} (h : IsQuarter c) : c * star c = 1 := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

lemma IsQuarter.neg {c : GaussianInt} (h : IsQuarter c) : IsQuarter (-c) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (neg_neg _)
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inl rfl))

lemma IsQuarter.star {c : GaussianInt} (h : IsQuarter c) : IsQuarter (star c) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inl rfl))

variable {k : ℕ}

/-- the element `c_0 + c_1 x + ... + c_(g-1) x^(g-1)` -/
noncomputable def seqEl (g : ℕ) (c : ℕ → GaussianInt) : GR (ZMod k) :=
  ∑ j ∈ range g, CC (c j) * X (j : ℤ)

lemma sig_seqEl (g : ℕ) (c : ℕ → GaussianInt) :
    sig (seqEl g c : GR (ZMod k)) = ∑ j ∈ range g, CC (star (c j)) * X (-(j : ℤ)) := by
  unfold seqEl
  rw [map_sum]
  exact sum_congr rfl fun j _ => by rw [map_mul, sig_CC, sig_X]

/-- The autocorrelation condition in the group ring. -/
theorem golay_ring {g : ℕ} {A B : ℕ → GaussianInt} (h : IsGolay g A B) :
    (seqEl g A * sig (seqEl g A) + seqEl g B * sig (seqEl g B) : GR (ZMod k)) = CC ((2 * g : ℕ) : GaussianInt) := by
  let T : ℕ → ℕ → GaussianInt := fun i j => A i * star (A j) + B i * star (B j)
  have h1 : (seqEl g A * sig (seqEl g A) + seqEl g B * sig (seqEl g B) : GR (ZMod k)) =
      ∑ i ∈ range g, ∑ j ∈ range g, CC (T i j) * X ((i : ℤ) - j) := by
    rw [sig_seqEl, sig_seqEl]
    unfold seqEl
    rw [sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [sub_eq_add_neg, X_add]
    simp only [T, map_add, map_mul]
    ring
  rw [h1, sum_by_diff]
  have h2 : ∀ t ∈ range g, ∑ j ∈ range (g - (t + 1)),
      ((CC (T j (j + (t + 1))) * X ((j : ℤ) - (j + (t + 1) : ℕ)) : GR (ZMod k)) +
        CC (T (j + (t + 1)) j) * X (((j + (t + 1) : ℕ) : ℤ) - j)) = 0 := by
    intro t _
    have c1 := h.corr (t + 1) (Nat.succ_pos t)
    have c2 : ∑ j ∈ range (g - (t + 1)), T (j + (t + 1)) j = 0 := by
      have c3 := congrArg star c1
      rw [star_zero, star_sum] at c3
      rw [← c3]
      refine sum_congr rfl fun j _ => ?_
      simp only [T, star_add, star_mul, star_star]
    have e1 : ∀ j : ℕ, ((j : ℤ) - (j + (t + 1) : ℕ)) = -(t + 1 : ℕ) := fun j => by push_cast; ring
    have e2 : ∀ j : ℕ, (((j + (t + 1) : ℕ) : ℤ) - j) = (t + 1 : ℕ) := fun j => by push_cast; ring
    simp only [e1, e2]
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← map_sum, ← map_sum, c2]
    have c4 : ∑ j ∈ range (g - (t + 1)), T j (j + (t + 1)) = 0 := c1
    rw [c4, map_zero, zero_mul, zero_mul, add_zero]
  rw [sum_eq_zero h2, add_zero]
  have h3 : ∀ i ∈ range g, (CC (T i i) * X ((i : ℤ) - i) : GR (ZMod k)) = CC 2 := by
    intro i hi
    have hi := mem_range.1 hi
    rw [sub_self, X_zero, mul_one]
    congr 1
    show A i * star (A i) + B i * star (B i) = 2
    rw [(h.entryA i hi).mul_star, (h.entryB i hi).mul_star]
    rfl
  rw [sum_congr rfl h3, ← map_sum]
  congr 1
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

/-! ## Doubling -/

/-- the sequence `A`, then the sequence `B` -/
def join (g : ℕ) (A B : ℕ → GaussianInt) : ℕ → GaussianInt := fun j => if j < g then A j else B (j - g)

/-- From a pair `A, B` of length `g` to the pair `(A | B), (A | -B)` of length `2g`. -/
theorem IsGolay.double {g : ℕ} {A B : ℕ → GaussianInt} (h : IsGolay g A B) :
    IsGolay (2 * g) (join g A B) (join g A fun j => -B j) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun s hs => ?_⟩
  · unfold join
    split_ifs with hc
    · exact h.entryA j hc
    · exact h.entryB _ (by omega)
  · unfold join
    split_ifs with hc
    · exact h.entryA j hc
    · exact (h.entryB _ (by omega)).neg
  · by_cases hsg : g ≤ s
    · -- the two factors are always in different halves
      refine sum_eq_zero fun j hj => ?_
      have hj := mem_range.1 hj
      have h1 : j < g := by omega
      have h2 : ¬j + s < g := by omega
      simp only [join, if_pos h1, if_neg h2, star_neg]
      ring
    · have e : 2 * g - s = (g - s) + (s + (g - s)) := by omega
      rw [e, sum_range_add, sum_range_add]
      have h2 : ∑ x ∈ range s, (join g A B (g - s + x) * star (join g A B (g - s + x + s)) +
          join g A (fun j => -B j) (g - s + x) * star (join g A (fun j => -B j) (g - s + x + s))) = 0 := by
        refine sum_eq_zero fun j hj => ?_
        have hj := mem_range.1 hj
        have h1 : g - s + j < g := by omega
        have h2 : ¬g - s + j + s < g := by omega
        simp only [join, if_pos h1, if_neg h2, star_neg]
        ring
      rw [h2, zero_add, ← sum_add_distrib]
      have h3 := h.corr s hs
      have h4 : ∀ j ∈ range (g - s), (join g A B j * star (join g A B (j + s)) +
          join g A (fun j => -B j) j * star (join g A (fun j => -B j) (j + s)) +
          (join g A B (g - s + (s + j)) * star (join g A B (g - s + (s + j) + s)) +
          join g A (fun j => -B j) (g - s + (s + j)) *
            star (join g A (fun j => -B j) (g - s + (s + j) + s)))) =
          2 * (A j * star (A (j + s)) + B j * star (B (j + s))) := by
        intro j hj
        have hj := mem_range.1 hj
        have c1 : j < g := by omega
        have c2 : j + s < g := by omega
        have c3 : ¬g - s + (s + j) < g := by omega
        have c4 : ¬g - s + (s + j) + s < g := by omega
        have c5 : g - s + (s + j) - g = j := by omega
        have c6 : g - s + (s + j) + s - g = j + s := by omega
        simp only [join, if_pos c1, if_pos c2, if_neg c3, if_neg c4, c5, c6, star_neg]
        ring
      rw [sum_congr rfl h4, ← mul_sum, h3, mul_zero]

/-! ## The lengths 1 and 3 -/

theorem golay_one : IsGolay 1 (fun _ => 1) (fun _ => 1) :=
  ⟨fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun s hs => by
    rw [show 1 - s = 0 by omega]; rfl⟩

/-- the sequence `1, 1, -1` -/
def A3 : ℕ → GaussianInt := fun j => if j = 2 then -1 else 1

/-- the sequence `1, i, 1` -/
def B3 : ℕ → GaussianInt := fun j => if j = 1 then ⟨0, 1⟩ else 1

theorem golay_three : IsGolay 3 A3 B3 := by
  refine ⟨fun j _ => ?_, fun j _ => ?_, fun s hs => ?_⟩
  · unfold A3
    split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · unfold B3
    split_ifs
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl rfl
  · by_cases h3 : 3 ≤ s
    · rw [show 3 - s = 0 by omega]; rfl
    · obtain rfl | rfl : s = 1 ∨ s = 2 := by omega
      all_goals decide

theorem golay_double_exists {g : ℕ} (h : ∃ A B, IsGolay g A B) (a : ℕ) : ∃ A B, IsGolay (g * 2 ^ a) A B := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    obtain ⟨A, B, hAB⟩ := ih
    have h2 := hAB.double
    rw [show 2 * (g * 2 ^ a) = g * 2 ^ (a + 1) by ring] at h2
    exact ⟨_, _, h2⟩

end OD4.Full
