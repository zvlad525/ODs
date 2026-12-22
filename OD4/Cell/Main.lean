import OD4.Cell.PropD
import OD4.Cell.Exist

/-!
# The order of an m-list, `m = 4, 5, 6 (mod 8)`

`MList.two_dd_dvd`: `2 d` divides the order of an `m`-list with `m = 4` or `6 (mod 8)`.
`MList.ladder_dvd`: `2 ^ (m / 2 + 2)` divides the order of an `m`-list with `m = 4, 5, 6 (mod 8)`.
-/

open Matrix Finset ODs

set_option linter.unusedSectionVars false

namespace OD4.Cell
namespace MList

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (F : MList ι r)

omit [DecidableEq ι] in
lemma restr_mul {S : Finset ι} {X : Matrix ι ι ℤ} (hX : ∀ j ∈ S, ∀ m ∉ S, X j m = 0)
    (Y : Matrix ι ι ℤ) : sub (X * Y) S S = sub X S S * sub Y S S :=
  sub_mul_eq X Y S S S fun j hj _ _ m hm => by rw [hX j hj m hm, zero_mul]

/-- the restriction of an `m`-list to a set `S` that no nonzero entry leaves -/
def restr (S : Finset ι) (hS : F.Closed S) (hB : ∀ j ∈ S, ∀ k ∉ S, F.B j k = 0) : MList S r where
  A i := sub (F.A i) S S
  B := sub F.B S S
  C := sub F.C S S
  entA i _ _ := F.entA i _ _
  entB _ _ := F.entB _ _
  entC _ _ := F.entC _ _
  skA i := sub_transpose_of_skew (F.skA i) S S
  skB := sub_transpose_of_skew F.skB S S
  skC := sub_transpose_of_skew F.skC S S
  acAA i l h := by
    have hA := fun i => fun j hj m hm => F.A_cross ((F.closed_iff S).mp hS).1 i (j := j) (k := m) hj hm
    rw [← restr_mul (hA i), ← restr_mul (hA l), F.acAA i l h, sub_neg]
  acAB i := by
    have hA := fun i => fun j hj m hm => F.A_cross ((F.closed_iff S).mp hS).1 i (j := j) (k := m) hj hm
    rw [← restr_mul (hA i), ← restr_mul hB, F.acAB i, sub_neg]
  acAC i := by
    have hA := fun i => fun j hj m hm => F.A_cross ((F.closed_iff S).mp hS).1 i (j := j) (k := m) hj hm
    have hC : ∀ j ∈ S, ∀ k ∉ S, F.C j k = 0 := fun j hj k hk => by
      by_contra h; exact hk (hS j hj k (Or.inr h))
    rw [← restr_mul (hA i), ← restr_mul hC, F.acAC i, sub_neg]
  acBC := by
    have hC : ∀ j ∈ S, ∀ k ∉ S, F.C j k = 0 := fun j hj k hk => by
      by_contra h; exact hk (hS j hj k (Or.inr h))
    rw [← restr_mul hB, ← restr_mul hC, F.acBC, sub_neg]
  sqA i := by
    have hA := fun i => fun j hj m hm => F.A_cross ((F.closed_iff S).mp hS).1 i (j := j) (k := m) hj hm
    rw [← restr_mul (hA i), F.sqA i, sub_neg, sub_one]
  sqB := by rw [← restr_mul hB, F.sqB, sub_smul_one]
  sqC := by
    have hC : ∀ j ∈ S, ∀ k ∉ S, F.C j k = 0 := fun j hj k hk => by
      by_contra h; exact hk (hS j hj k (Or.inr h))
    rw [← restr_mul hC, F.sqC, sub_smul_one]
  dAA i l h _ _ := F.dAA i l h _ _
  dAB i _ _ := F.dAB i _ _
  dAC i _ _ := F.dAC i _ _
  dBC _ _ := F.dBC _ _

/-- a power of 2 that is divisible by `d` and different from `d` is divisible by `2 d` -/
lemma two_dd_dvd_pow {a : ℕ} (h : dd r ∣ 2 ^ a) (hne : 2 ^ a ≠ dd r) : 2 * dd r ∣ 2 ^ a := by
  unfold dd at *
  have h1 : (r + 3) / 2 ≤ a := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h
  have h2 : (r + 3) / 2 ≠ a := fun e => hne (by rw [e])
  rw [← pow_succ']
  exact pow_dvd_pow 2 (by omega)

include F in
/-- `2 d` divides the order of an `m`-list, `m = r + 1 = 4` or `6 (mod 8)` -/
theorem two_dd_dvd (hr : r % 8 = 3 ∨ r % 8 = 5) : 2 * dd r ∣ Fintype.card ι := by
  refine F.two_dd_dvd_of_cells hr fun j h => ?_
  by_cases hne : ∃ i ∈ F.cell j, F.cnt i (F.cell j) ≠ 2
  · exact F.four_dd_dvd_nb hr h hne
  · have hall : ∀ i ∈ F.cell j, F.cnt i (F.cell j) = 2 := fun i hi => by
      by_contra h'; exact hne ⟨i, hi, h'⟩
    have hnb : F.nb (F.cell j) (F.cell j) = 2 * (F.cell j).card := by
      unfold nb
      rw [Finset.sum_congr rfl hall, Finset.sum_const, smul_eq_mul, mul_comm]
    have hB : ∀ i ∈ F.cell j, ∀ k ∉ F.cell j, F.B i k = 0 := by
      intro i hi k hk
      by_contra h'
      have h2 := hall i hi
      rw [F.cnt_eq (F.mem_N.mpr h'), if_neg hk] at h2
      split_ifs at h2 <;> omega
    obtain ⟨a, ha⟩ := F.card_cell j
    have hdvd := F.dd_dvd_closed hr (F.cell_closed j)
    have hcard := (F.restr (F.cell j) (F.cell_closed j) hB).card_ne_dd hr
    rw [Fintype.card_coe] at hcard
    rw [ha] at hdvd hcard
    rw [hnb, ha, show 4 * dd r = 2 * (2 * dd r) by ring]
    exact Nat.mul_dvd_mul_left 2 (two_dd_dvd_pow hdvd hcard)

include F in
/-- `2 ^ (m / 2 + 2)` divides the order of an `m`-list, `m = r + 1 = 4, 5, 6 (mod 8)` -/
theorem ladder_dvd (hr : r % 8 = 3 ∨ r % 8 = 4 ∨ r % 8 = 5) :
    2 ^ ((r + 1) / 2 + 2) ∣ Fintype.card ι := by
  by_cases h4 : r % 8 = 4
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have h := (pull F Fin.castSucc (Fin.castSucc_injective s)).two_dd_dvd (Or.inl (by omega))
    unfold dd at h
    rw [← pow_succ'] at h
    rwa [show (s + 1 + 1) / 2 + 2 = (s + 3) / 2 + 1 by omega]
  · have h := F.two_dd_dvd (by omega)
    unfold dd at h
    rw [← pow_succ'] at h
    rwa [show (r + 1) / 2 + 2 = (r + 3) / 2 + 1 by omega]

end MList
end OD4.Cell
