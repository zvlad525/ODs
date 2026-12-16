import ODs.Main
import ODs.Six.End

/-!
# (5,3)-families: the order is divisible by `32`

Strong induction on the order in place of the smallest counterexample: the five matrices
`A_1, A_2, A_3, B, C` are a (3,3)-family, so `16 ∣ n` (the theorem that `OD(n; 1, 1, 1, 1, 2, 3)`
forces `16 ∣ n`); a nonempty proper closed union of blocks splits the family into two smaller ones;
otherwise, if `32 ∤ n`, the family is a `Set53` and `Set53.core` gives a contradiction.
-/

open Finset

namespace ODs
namespace FamR

universe u

/-- the (3,3)-family `A_1, A_2, A_3, B, C` of a (5,3)-family -/
def toFam3 {ι : Type*} [Fintype ι] [DecidableEq ι] (F : FamR 5 ι) : Fam ι where
  A i := F.A (Fin.castLE (by decide) i)
  B := F.B
  C := F.C
  entA i := F.entA _
  entB := F.entB
  entC := F.entC
  skA i := F.skA _
  skB := F.skB
  skC := F.skC
  acAA i l h := F.acAA _ _ (fun h' => h (Fin.castLE_injective _ h'))
  acAB i := F.acAB _
  acAC i := F.acAC _
  acBC := F.acBC
  sqA i := F.sqA _
  sqB := F.sqB
  sqC := F.sqC
  dAA i l h := F.dAA _ _ (fun h' => h (Fin.castLE_injective _ h'))
  dAB i := F.dAB _
  dAC i := F.dAC _
  dBC := F.dBC

theorem thirtytwo_dvd_aux (n : ℕ) : ∀ {ι : Type u} [Fintype ι] [DecidableEq ι],
    Fintype.card ι = n → FamR 5 ι → 32 ∣ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ι _ _ hn F
  have h16 : 16 ∣ n := hn ▸ F.toFam3.sixteen_dvd
  by_cases hsplit : ∃ P : Finset ι, F.IsUnion P ∧ (∀ j ∈ P, ∀ k ∉ P, F.C j k = 0) ∧
      P.Nonempty ∧ P ≠ Finset.univ
  · obtain ⟨P, hU, hC, hne, hP⟩ := hsplit
    have hU' : F.IsUnion Pᶜ := F.isUnion_compl hU
    have hC' : ∀ j ∈ Pᶜ, ∀ k ∉ Pᶜ, F.C j k = 0 := by
      intro j hj k hk
      rw [Finset.mem_compl, not_not] at hk
      rw [Finset.mem_compl] at hj
      rw [skew_apply F.skC k j, hC k hk j hj, neg_zero]
    have hlt1 : P.card < n := by
      rw [← hn, ← Finset.card_univ]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ P, hP⟩)
    have hcompl : Pᶜ.card = n - P.card := by rw [Finset.card_compl, hn]
    have hpos : 0 < P.card := Finset.card_pos.mpr hne
    have h1 := ih P.card hlt1 (Fintype.card_coe P) (F.restrict P hU hC)
    have h2 := ih Pᶜ.card (by omega) (Fintype.card_coe Pᶜ) (F.restrict Pᶜ hU' hC')
    have hle : P.card ≤ n := hlt1.le
    omega
  · by_contra h32
    have hmod : Fintype.card ι % 32 = 16 := by omega
    let S : Set53 ι :=
      { toFamR := F
        h16 := hmod
        hmin := fun P hU hC hne => by
          by_contra hne'
          exact hsplit ⟨P, hU, hC, hne, hne'⟩ }
    exact S.core

/-- the order of a (5,3)-family is divisible by `32` -/
theorem thirtytwo_dvd {ι : Type u} [Fintype ι] [DecidableEq ι] (F : FamR 5 ι) :
    32 ∣ Fintype.card ι :=
  thirtytwo_dvd_aux _ rfl F

end FamR
end ODs
