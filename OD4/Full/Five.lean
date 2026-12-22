import OD4.Full.Statement

/-!
# The length 5, and full designs of all orders `8k`, `k` odd, `3 ≤ k ≤ 27`

* `golay_five`, `golay_five_pow2`: quaternary Golay pairs of the lengths `5` and `5 * 2^a`.
* `full_small_orders`: for every odd `k` with `3 ≤ k ≤ 27` there is a full orthogonal design of order `8k` with eight
  variables, and all its weights are at least 2.
-/

open OD3.Statement

namespace OD4.Full

/-- the sequence `1, 1, 1, i, -i` -/
def A5 : ℕ → GaussianInt :=
  fun j => if j = 0 then 1 else if j = 1 then 1 else if j = 2 then 1 else if j = 3 then ⟨0, 1⟩ else ⟨0, -1⟩

/-- the sequence `1, i, -i, -1, i` -/
def B5 : ℕ → GaussianInt :=
  fun j => if j = 0 then 1 else if j = 1 then ⟨0, 1⟩ else if j = 2 then ⟨0, -1⟩ else if j = 3 then -1 else ⟨0, 1⟩

theorem golay_five : IsGolay 5 A5 B5 := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun s hs => ?_⟩
  · unfold A5 IsQuarter
    interval_cases j <;> decide
  · unfold B5 IsQuarter
    interval_cases j <;> decide
  · by_cases h5 : 5 ≤ s
    · rw [show 5 - s = 0 by omega]; rfl
    · obtain rfl | rfl | rfl | rfl : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
      all_goals decide

/-- There is a quaternary Golay pair of the length `5 * 2^a`, for every `a`. -/
theorem golay_five_pow2 (a : ℕ) : ∃ A B, IsGolay (5 * 2 ^ a) A B :=
  golay_double_exists ⟨_, _, golay_five⟩ a

/-- For every odd `k` with `3 ≤ k ≤ 27` there is a full orthogonal design of order `8k` with eight variables, and all its
weights are at least 2. -/
theorem full_small_orders (k : ℕ) (hodd : Odd k) (h3 : 3 ≤ k) (h27 : k ≤ 27) :
    ∃ s : Fin 8 → ℕ, (∀ i, 2 ≤ s i) ∧ HasFullOD (8 * k) s := by
  have hG : ∀ g, 1 ≤ g → g ≤ 6 → ∃ A B, IsGolay g A B := by
    intro g h1 h6
    interval_cases g
    · exact golay_pow2 0
    · exact golay_pow2 1
    · exact golay_three_pow2 0
    · exact golay_pow2 2
    · exact golay_five_pow2 0
    · exact golay_three_pow2 1
  obtain ⟨l, rfl⟩ := hodd
  rcases Nat.even_or_odd l with ⟨g, rfl⟩ | ⟨g, rfl⟩
  · obtain ⟨A, B, h⟩ := hG g (by omega) (by omega)
    have h1 := golay_a h
    rw [show 4 * g + 1 = 2 * (g + g) + 1 by ring] at h1
    refine ⟨_, fun i => ?_, h1⟩
    fin_cases i <;> simp <;> omega
  · rcases Nat.eq_zero_or_pos g with rfl | hg
    · exact ⟨_, by decide, full_24⟩
    · obtain ⟨A, B, h⟩ := hG g hg (by omega)
      have h1 := golay_b h
      rw [show 4 * g + 3 = 2 * (2 * g + 1) + 1 by ring] at h1
      refine ⟨_, fun i => ?_, h1⟩
      fin_cases i <;> simp <;> omega

end OD4.Full
