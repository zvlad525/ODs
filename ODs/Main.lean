import ODs.Parity
import ODs.Restrict
import ODs.One

/-!
# The main theorem for `Fam` (proof of the theorem that `OD(n; 1, 1, 1, 1, 2, 3)` forces `16 ∣ n`)

Strong induction on the order in place of the smallest counterexample: if a block `T` of
dimension `8` has `d_T = 1`, the closed set lemma for `d_T = 1` gives a closed set of `16` or `32`
coordinates, and the complement carries a smaller (3,3)-family; otherwise the count of the parity
lemma applies.
-/

open Finset

namespace ODs
namespace Fam

universe u

theorem sixteen_dvd_aux (n : ℕ) : ∀ {ι : Type u} [Fintype ι] [DecidableEq ι],
    Fintype.card ι = n → Fam ι → 16 ∣ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ι _ _ hn F
  by_cases h : ∃ t, (F.blk t).card = 8 ∧ F.wt t (F.blk t) = 1
  · obtain ⟨t, ht8, ht1⟩ := h
    obtain ⟨S, hSU, hSC, hScard⟩ := F.a_one ht8 ht1
    have hU' : F.IsUnion Sᶜ := F.isUnion_compl hSU
    have hC' : ∀ j ∈ Sᶜ, ∀ k ∉ Sᶜ, F.C j k = 0 := by
      intro j hj k hk
      rw [Finset.mem_compl, not_not] at hk
      rw [Finset.mem_compl] at hj
      rw [skew_apply F.skC k j, hSC k hk j hj, neg_zero]
    have hcard : Fintype.card (Sᶜ : Finset ι) = n - S.card := by
      rw [Fintype.card_coe, Finset.card_compl, hn]
    have hS16 : 16 ∣ S.card := by rcases hScard with h | h <;> rw [h]; norm_num
    have hle : S.card ≤ n := by rw [← hn]; exact Finset.card_le_univ S
    have hpos : 0 < S.card := by rcases hScard with h | h <;> omega
    have := ih (n - S.card) (by omega) hcard (F.restrict Sᶜ hU' hC')
    omega
  · rw [← hn]
    exact F.sixteen_dvd_of_no_one (fun t ht8 ht1 => h ⟨t, ht8, ht1⟩)

/-- the order of a (3,3)-family is divisible by `16` -/
theorem sixteen_dvd {ι : Type u} [Fintype ι] [DecidableEq ι] (F : Fam ι) :
    16 ∣ Fintype.card ι :=
  sixteen_dvd_aux _ rfl F

end Fam
end ODs
