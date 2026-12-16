import ODs.Norm

/-!
# Counting modulo 2

With `C̄ = C mod 2` we have `C̄^2 = I`.  For finsets `S, S'` of coordinates: if every row `m` of
`C` has `wt m S ≡ [m ∈ S']` (that is, `C̄ 1_S = 1_{S'}`), then every row `i` has
`wt i S' ≡ [i ∈ S]` (that is, `C̄ 1_{S'} = 1_S`).
-/

open Matrix Finset

namespace ODs
namespace Fam

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Fam ι)

lemma zmod_ent {x : ℤ} (hx : x = 0 ∨ x = 1 ∨ x = -1) :
    ((x : ℤ) : ZMod 2) = if x ≠ 0 then 1 else 0 := by
  rcases hx with rfl | rfl | rfl <;> decide

lemma wt_zmod (j : ι) (S : Finset ι) :
    (F.wt j S : ZMod 2) = ∑ k ∈ S, ((F.C j k : ℤ) : ZMod 2) := by
  rw [wt, Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl (fun k _ => (zmod_ent (F.entC j k)).symm)

lemma CC_zmod (i m : ι) :
    ∑ k, ((F.C i k : ℤ) : ZMod 2) * ((F.C k m : ℤ) : ZMod 2) = if i = m then 1 else 0 := by
  have h := congrFun (congrFun F.sqC i) m
  rw [mul_apply, Matrix.smul_apply, one_apply, smul_eq_mul] at h
  have h2 := congrArg (Int.cast : ℤ → ZMod 2) h
  push_cast at h2
  rw [h2]
  split_ifs <;> decide

/-- the step `C̄ 1_S = 1_{S'}` implies `C̄ 1_{S'} = 1_S` -/
theorem mod2_step (S S' : Finset ι) (h : ∀ m, (F.wt m S : ZMod 2) = if m ∈ S' then 1 else 0)
    (i : ι) : (F.wt i S' : ZMod 2) = if i ∈ S then 1 else 0 := by
  calc (F.wt i S' : ZMod 2)
      = ∑ k, ((F.C i k : ℤ) : ZMod 2) * (if k ∈ S' then 1 else 0) := by
        rw [F.wt_zmod]
        simp only [mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ k, ((F.C i k : ℤ) : ZMod 2) * (F.wt k S : ZMod 2) := by
        exact Finset.sum_congr rfl (fun k _ => by rw [h k])
    _ = ∑ k, ∑ m ∈ S, ((F.C i k : ℤ) : ZMod 2) * ((F.C k m : ℤ) : ZMod 2) := by
        exact Finset.sum_congr rfl (fun k _ => by rw [F.wt_zmod, Finset.mul_sum])
    _ = ∑ m ∈ S, ∑ k, ((F.C i k : ℤ) : ZMod 2) * ((F.C k m : ℤ) : ZMod 2) := Finset.sum_comm
    _ = ∑ m ∈ S, if i = m then 1 else 0 :=
        Finset.sum_congr rfl (fun m _ => F.CC_zmod i m)
    _ = if i ∈ S then 1 else 0 := Finset.sum_ite_eq S i (fun _ => 1)

lemma zmod_one_iff {a : ℕ} : (a : ZMod 2) = 1 ↔ a % 2 = 1 := by
  rw [ZMod.natCast_eq_one_iff_odd, Nat.odd_iff]

lemma zmod_zero_iff {a : ℕ} : (a : ZMod 2) = 0 ↔ a % 2 = 0 := by
  rw [ZMod.natCast_eq_zero_iff_even, Nat.even_iff]

end

end Fam
end ODs
