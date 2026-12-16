import Mathlib

/-!
# The lemma on symmetric `Y` over `F_2` with `Y^2 = 0` (in a form that covers both parities of t)

The lemma: a symmetric matrix `Y` over `F_2` with `Y^2 = 0` has a number of
ones divisible by 4. In the proof of the theorem it is applied to `Φ` (when `t` is even) and to
`Φ + I` (when `t` is odd). We prove instead, for a symmetric 0/1 matrix `y` (indexed by a finset
`s`) such that `y^2 ≡ e I (mod 2)` with `e ∈ {0,1}`, that the number of ones of `y` is
`≡ e * |s| (mod 4)`. For `e = 0` this is the lemma; for `e = 1` it replaces the step
with `Φ + I`. The proof uses the row sums `r_k`: the
sum of all entries of `y^2` is `Σ r_k^2 ≡ e |s| (mod 4)`, while it is also
`Σ_k (y^2)_kk + 2 Σ_{k<l} (y^2)_kl ≡ Σ_k r_k (mod 4)`.
-/

open Finset

namespace OD2

/-- For a function `f` that is symmetric on a finset `s`, the double sum over `s × s` minus the
diagonal sum is even. -/
lemma two_dvd_sum_sub_diag {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α → ℤ)
    (hf : ∀ i ∈ s, ∀ j ∈ s, f i j = f j i) :
    (2 : ℤ) ∣ (∑ i ∈ s, ∑ j ∈ s, f i j) - ∑ i ∈ s, f i i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, ∀ j ∈ s, f i j = f j i := fun i hi j hj =>
      hf i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    obtain ⟨k, hk⟩ := ih hf'
    have hsym : ∑ i ∈ s, f i a = ∑ j ∈ s, f a j :=
      sum_congr rfl fun i hi => hf i (mem_insert_of_mem hi) a (mem_insert_self a s)
    refine ⟨∑ j ∈ s, f a j + k, ?_⟩
    simp only [sum_insert ha, sum_add_distrib]
    rw [hsym]
    linarith

/-- Lemma W (generalized). -/
theorem lemmaW {α : Type*} [DecidableEq α] (s : Finset α) (y : α → α → ℤ) (e : ℤ)
    (h01 : ∀ i ∈ s, ∀ j ∈ s, y i j = 0 ∨ y i j = 1)
    (hsym : ∀ i ∈ s, ∀ j ∈ s, y i j = y j i)
    (hoff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (2 : ℤ) ∣ ∑ k ∈ s, y i k * y k j)
    (hdiag : ∀ i ∈ s, (2 : ℤ) ∣ (∑ k ∈ s, y i k * y k i) - e)
    (he : e = 0 ∨ e = 1) :
    (4 : ℤ) ∣ (∑ i ∈ s, ∑ j ∈ s, y i j) - e * s.card := by
  -- the diagonal entries of y^2 are the row sums
  have hzii : ∀ i ∈ s, ∑ k ∈ s, y i k * y k i = ∑ j ∈ s, y i j := by
    intro i hi
    refine sum_congr rfl fun k hk => ?_
    rw [← hsym i hi k hk]
    rcases h01 i hi k hk with h | h <;> rw [h] <;> norm_num
  -- the sum of all entries of y^2 is the sum of the squares of the row sums
  have htot : ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, y i k * y k j =
      ∑ k ∈ s, (∑ j ∈ s, y k j) ^ 2 := by
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
    rw [hsym i hi k hk]
  -- the square of a row sum is e modulo 4
  have hrsq : ∀ k ∈ s, (4 : ℤ) ∣ (∑ j ∈ s, y k j) ^ 2 - e := by
    intro k hk
    have h2 := hdiag k hk
    rw [hzii k hk] at h2
    obtain ⟨m, hm⟩ := h2
    have : ∑ j ∈ s, y k j = 2 * m + e := by linarith
    rw [this]
    rcases he with rfl | rfl
    · exact ⟨m ^ 2, by ring⟩
    · exact ⟨m ^ 2 + m, by ring⟩
  have hA : (4 : ℤ) ∣ ∑ k ∈ s, (∑ j ∈ s, y k j) ^ 2 - e * s.card := by
    have : ∑ k ∈ s, (∑ j ∈ s, y k j) ^ 2 - e * s.card =
        ∑ k ∈ s, ((∑ j ∈ s, y k j) ^ 2 - e) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
    rw [this]
    exact dvd_sum hrsq
  -- the off-diagonal part of y^2 is 0 modulo 4
  have hzsym : ∀ i ∈ s, ∀ j ∈ s,
      ∑ k ∈ s, y i k * y k j = ∑ k ∈ s, y j k * y k i := by
    intro i hi j hj
    refine sum_congr rfl fun k hk => ?_
    rw [hsym i hi k hk, hsym k hk j hj, mul_comm]
  let w : α → α → ℤ := fun i j => if i = j then 0 else (∑ k ∈ s, y i k * y k j) / 2
  have hwsym : ∀ i ∈ s, ∀ j ∈ s, w i j = w j i := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [w, if_neg hij, if_neg (Ne.symm hij), hzsym i hi j hj]
  have hwd := two_dvd_sum_sub_diag s w hwsym
  have hwdiag : ∑ i ∈ s, w i i = 0 := by simp [w]
  rw [hwdiag, sub_zero] at hwd
  have hzw : ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, y i k * y k j - ∑ i ∈ s, ∑ k ∈ s, y i k * y k i =
      2 * ∑ i ∈ s, ∑ j ∈ s, w i j := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have h1 : ∀ j ∈ s, (∑ k ∈ s, y i k * y k j) -
        (if i = j then ∑ k ∈ s, y i k * y k j else 0) = 2 * w i j := by
      intro j hj
      by_cases hij : i = j
      · simp [w, hij]
      · simp only [w, if_neg hij, sub_zero]
        exact (Int.mul_ediv_cancel' (hoff i hi j hj hij)).symm
    rw [mul_sum, ← sum_congr rfl h1, sum_sub_distrib, sum_ite_eq]
    simp [hi]
  have hB : (4 : ℤ) ∣ ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, y i k * y k j -
      ∑ i ∈ s, ∑ k ∈ s, y i k * y k i := by
    rw [hzw]
    obtain ⟨q, hq⟩ := hwd
    exact ⟨q, by rw [hq]; ring⟩
  have hC : ∑ i ∈ s, ∑ k ∈ s, y i k * y k i = ∑ i ∈ s, ∑ j ∈ s, y i j :=
    sum_congr rfl hzii
  rw [htot, hC] at hB
  have := dvd_sub hA hB
  have e2 : ∑ k ∈ s, (∑ j ∈ s, y k j) ^ 2 - e * s.card -
      (∑ k ∈ s, (∑ j ∈ s, y k j) ^ 2 - ∑ i ∈ s, ∑ j ∈ s, y i j) =
      ∑ i ∈ s, ∑ j ∈ s, y i j - e * s.card := by ring
  rwa [e2] at this

end OD2
