import OD4.Cell.A3

/-!
# Lemma A for matrices

* `MList.dd_dvd_finrank` (part (b)): a rational space that the `A i` and `C` map into itself has a
  dimension divisible by `d`.
* `dd_dvd_card` (part (c)).
-/

open Matrix Finset ODs

namespace OD4.Cell

section Ext

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {r : ℕ}

/-- the matrices `A 0, ..., A (r-1)` as linear maps, numbered by natural numbers -/
noncomputable def extA (A : Fin r → Matrix κ κ ℚ) : ℕ → Module.End ℚ (κ → ℚ) :=
  fun i => if h : i < r then toLinAlgEquiv' (A ⟨i, h⟩) else 0

lemma extA_forall {A : Fin r → Matrix κ κ ℚ} {P : Module.End ℚ (κ → ℚ) → Prop}
    (h : ∀ i, P (toLinAlgEquiv' (A i))) : ∀ i < r, P (extA A i) := by
  intro i hi
  simp only [extA, dif_pos hi]
  exact h _

lemma extA_cl {A : Fin r → Matrix κ κ ℚ} (hsq : ∀ i, A i * A i = -1)
    (hac : ∀ i l, i ≠ l → A i * A l = -(A l * A i)) : Cl (extA A) r := by
  refine ⟨extA_forall (P := fun X => X * X = -1) fun i => ?_, ?_⟩
  · rw [← map_mul, hsq, map_neg, map_one]
  · intro i hi j hj hij
    simp only [extA, dif_pos hi, dif_pos hj]
    rw [← map_mul, ← map_mul, ← map_neg, hac]
    intro h
    exact hij (congrArg Fin.val h)

lemma extA_anti {A : Fin r → Matrix κ κ ℚ} {X : Matrix κ κ ℚ} (h : ∀ i, A i * X = -(X * A i)) :
    ∀ i < r, toLinAlgEquiv' X * extA A i = -(extA A i * toLinAlgEquiv' X) :=
  extA_forall (P := fun Y => toLinAlgEquiv' X * Y = -(Y * toLinAlgEquiv' X)) fun i => by
    rw [← map_mul, ← map_mul, ← map_neg, h, neg_neg]

lemma extA_comm {A : Fin r → Matrix κ κ ℚ} {X : Matrix κ κ ℚ} (h : ∀ i, A i * X = X * A i) :
    ∀ i < r, toLinAlgEquiv' X * extA A i = extA A i * toLinAlgEquiv' X :=
  extA_forall (P := fun Y => toLinAlgEquiv' X * Y = Y * toLinAlgEquiv' X) fun i => by
    rw [← map_mul, ← map_mul, h]

omit [DecidableEq κ] in
lemma toQ_anti {X Y : Matrix κ κ ℤ} (h : X * Y = -(Y * X)) : toQ X * toQ Y = -(toQ Y * toQ X) := by
  rw [← toQ_mul, h, toQ_neg, toQ_mul]

end Ext

/-- Lemma A(b): a rational space that the `A i` and `C` map into itself has a dimension divisible
by `d`. -/
theorem MList.dd_dvd_finrank {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (F : MList ι r)
    (hr : r % 8 = 3 ∨ r % 8 = 5) (U : Submodule ℚ (ι → ℚ))
    (hA : ∀ i, ∀ v ∈ U, toQ (F.A i) *ᵥ v ∈ U) (hC : ∀ v ∈ U, toQ F.C *ᵥ v ∈ U) :
    dd r ∣ Module.finrank ℚ U := by
  have hcl : Cl (extA fun i => toQ (F.A i)) r :=
    extA_cl (fun i => by rw [← toQ_mul, F.sqA i, toQ_neg, toQ_one])
      fun i l h => toQ_anti (F.acAA i l h)
  refine dvd_of_three hr hcl (X := toLinAlgEquiv' (toQ F.C))
    (extA_forall (P := fun X => Stab U X) fun i v hv => ?_) (fun v hv => ?_)
    (extA_anti fun i => toQ_anti (F.acAC i)) ?_
  · rw [toLinAlgEquiv'_apply]; exact hA i v hv
  · rw [toLinAlgEquiv'_apply]; exact hC v hv
  · rw [← map_mul, ← toQ_mul, F.sqC, toQ_smul, toQ_one, map_smul, map_one]
    norm_num

/-- Lemma A(c): rational matrices `A 0, ..., A (r-1), M, t` of order `|κ|`; the `A i` and `M`
anticommute and have square `-1`; `t` commutes with all of them and `t ^ 2 = -1`. Then `d` divides
the order. -/
theorem dd_dvd_card {κ : Type*} [Fintype κ] [DecidableEq κ] {r : ℕ}
    (hr : r % 8 = 3 ∨ r % 8 = 5) (A : Fin r → Matrix κ κ ℚ) (M t : Matrix κ κ ℚ)
    (hsq : ∀ i, A i * A i = -1) (hac : ∀ i l, i ≠ l → A i * A l = -(A l * A i))
    (hAM : ∀ i, A i * M = -(M * A i)) (hAt : ∀ i, A i * t = t * A i) (hMt : M * t = t * M)
    (hM : M * M = -1) (ht : t * t = -1) :
    dd r ∣ Fintype.card κ := by
  have h := dvd_of_pair (U := ⊤) hr (extA_cl hsq hac) (fun i _ => Stab.top _)
    (M := toLinAlgEquiv' M) (t := toLinAlgEquiv' t) (Stab.top _) (extA_anti hAM)
    (by rw [← map_mul, hM, map_neg, map_one]) (Stab.top _) (extA_comm hAt)
    (by rw [← map_mul, ← map_mul, hMt]) (by rw [← map_mul, ht, map_neg, map_one])
  rwa [finrank_top, Module.finrank_fintype_fun_eq_card] at h

end OD4.Cell
