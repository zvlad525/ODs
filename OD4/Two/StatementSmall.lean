import OD4.Two.SmallCover

/-!
# Two weights with small sum

`small_sum`: for all positive `s`, `t` with `s + t ≤ 85` and `s t` a sum of three squares there is
an `OD(4n; s, t)` for all large `n`.
-/

namespace OD4.Two

/-- **All pairs of weights with sum at most 85.** -/
theorem small_sum (s t : ℕ) (hs : 0 < s) (ht : 0 < t) (hL : s + t ≤ 85)
    (h : ∃ x y z : ℕ, s * t = x ^ 2 + y ^ 2 + z ^ 2) :
    ∃ N, ∀ n, N ≤ n → OD4.HasOD (4 * n) ![s, t] := by
  obtain ⟨g, a, b, m1, m2, hd, sfa, sfb, sfab, e1, e2⟩ := two_parts s t hs ht
  have hm2 : 0 < m2 := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hd
    exact lt_irrefl 0 hd
  have hgm1 : 0 < g * m1 := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hd
    exact lt_irrefl 0 hd
  have hg : 0 < g := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hgm1
    exact lt_irrefl 0 hgm1
  have hm1 : 0 < m1 := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hgm1
    exact lt_irrefl 0 hgm1
  have ha : 0 < a := Nat.pos_of_ne_zero sfa.ne_zero
  have hb : 0 < b := Nat.pos_of_ne_zero sfb.ne_zero
  have has : a ≤ s := by
    have : a ≤ g * m1 ^ 2 * a := Nat.le_mul_of_pos_left a (Nat.mul_pos hg (pow_pos hm1 2))
    calc a ≤ g * m1 ^ 2 * a := this
      _ = s := by rw [e1]; ring
  have hbt : b ≤ t := by
    have : b ≤ g * m2 ^ 2 * b := Nat.le_mul_of_pos_left b (Nat.mul_pos hg (pow_pos hm2 2))
    calc b ≤ g * m2 ^ 2 * b := this
      _ = t := by rw [e2]; ring
  have h8 : a * b % 8 ≠ 7 := by
    intro h7
    obtain ⟨x, y, z, h⟩ := h
    refine not_three (a * b) h7 (g * m1 * m2) hd x y z ?_
    rw [← h, e1, e2]
    ring
  have hp : ∀ p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47],
      ¬ p * p ∣ a * b := by
    intro p hp hdvd
    have := Nat.isUnit_iff.1 (sfab p hdvd)
    subst this
    revert hp
    decide
  have key : Settled a b := by
    rcases le_total a b with hab | hab
    · exact all_small _ (cover a b ha hab (by omega) h8 hp)
    · refine settled_swap (all_small _ (cover b a hb hab (by omega) (by rwa [mul_comm]) ?_))
      intro p hpm
      rw [mul_comm b a]
      exact hp p hpm
  have := key g m1 m2 hg hm1 hm2
  rwa [← e1, ← e2] at this

/-- The hypotheses can be met: `(10, 31)`. -/
example : ∃ N, ∀ n, N ≤ n → OD4.HasOD (4 * n) ![10, 31] :=
  small_sum 10 31 (by omega) (by omega) (by omega) ⟨2, 9, 15, by norm_num⟩

end OD4.Two
