import OD4.Weak.Defs
import OD4.Pairs.Blocks

/-!
# The weak block lemma: the array of the blocks of one variable
-/

open Matrix Finset
open scoped Kronecker

namespace OD4.Weak

open OD3 OD3.Statement OD4.FiveQ OD4.Pairs

section

variable {κ : Type} [Fintype κ] [DecidableEq κ] {u : ℕ} {s : Fin u → ℕ} (S : WeakSol κ s)

/-- Every entry of the array is, up to sign, an entry of one of the four blocks. -/
lemma gs_entry' (ρ : Equiv.Perm κ) (hρ : ∀ x, ρ (ρ x) = x) (a b : Fin 4) (x y : κ) :
    ∃ (σ : ℤ) (j : Fin 4) (x' y' : κ), (σ = 1 ∨ σ = -1) ∧
      ∀ A : Fin 4 → Matrix κ κ ℤ, gs (Rm ρ) A a b x y = σ * A j x' y' := by
  have hR := mul_Rm ρ hρ
  fin_cases a <;> fin_cases b
  · exact ⟨1, 0, x, y, Or.inl rfl, fun A => by rw [one_mul]; rfl⟩
  · exact ⟨1, 1, x, ρ y, Or.inl rfl, fun A => by rw [one_mul]; exact hR _ _ _⟩
  · exact ⟨1, 2, x, ρ y, Or.inl rfl, fun A => by rw [one_mul]; exact hR _ _ _⟩
  · exact ⟨1, 3, x, ρ y, Or.inl rfl, fun A => by rw [one_mul]; exact hR _ _ _⟩
  · exact ⟨-1, 1, x, ρ y, Or.inr rfl,
      fun A => by rw [neg_one_mul]; exact congrArg Neg.neg (hR _ _ _)⟩
  · exact ⟨1, 0, x, y, Or.inl rfl, fun A => by rw [one_mul]; rfl⟩
  · exact ⟨1, 3, ρ y, x, Or.inl rfl, fun A => by rw [one_mul]; exact hR _ _ _⟩
  · exact ⟨-1, 2, ρ y, x, Or.inr rfl,
      fun A => by rw [neg_one_mul]; exact congrArg Neg.neg (hR _ _ _)⟩
  · exact ⟨-1, 2, x, ρ y, Or.inr rfl,
      fun A => by rw [neg_one_mul]; exact congrArg Neg.neg (hR _ _ _)⟩
  · exact ⟨-1, 3, ρ y, x, Or.inr rfl,
      fun A => by rw [neg_one_mul]; exact congrArg Neg.neg (hR _ _ _)⟩
  · exact ⟨1, 0, x, y, Or.inl rfl, fun A => by rw [one_mul]; rfl⟩
  · exact ⟨1, 1, ρ y, x, Or.inl rfl, fun A => by rw [one_mul]; exact hR _ _ _⟩
  · exact ⟨-1, 3, x, ρ y, Or.inr rfl,
      fun A => by rw [neg_one_mul]; exact congrArg Neg.neg (hR _ _ _)⟩
  · exact ⟨1, 2, ρ y, x, Or.inl rfl, fun A => by rw [one_mul]; exact hR _ _ _⟩
  · exact ⟨-1, 1, ρ y, x, Or.inr rfl,
      fun A => by rw [neg_one_mul]; exact congrArg Neg.neg (hR _ _ _)⟩
  · exact ⟨1, 0, x, y, Or.inl rfl, fun A => by rw [one_mul]; rfl⟩

lemma good (i : Fin u) : Good (Rm S.ρ) (S.Y i) :=
  ⟨Rm_transpose _ S.inv, Rm_sq _ S.inv, fun j k => S.comm i j i k, fun j k => S.commT i j i k,
    fun j => Rm_refl _ S.inv _ (S.refl i j)⟩

lemma good_add (i l : Fin u) : Good (Rm S.ρ) (fun j => S.Y i j + S.Y l j) := by
  refine ⟨Rm_transpose _ S.inv, Rm_sq _ S.inv, fun j k => ?_, fun j k => ?_, fun j => ?_⟩
  · simp only [Matrix.add_mul, Matrix.mul_add, S.comm _ j _ k]
    abel
  · simp only [transpose_add, Matrix.add_mul, Matrix.mul_add, S.commT _ j _ k]
    abel
  · simp only [transpose_add, Matrix.add_mul, Matrix.mul_add, Rm_refl _ S.inv _ (S.refl _ _)]

/-- the coefficient matrices -/
def Dw (i : Fin u) : Matrix (Fin 4 × κ) (Fin 4 × κ) ℤ :=
  Matrix.of fun a b => gs (Rm S.ρ) (S.Y i) a.1 b.1 a.2 b.2

lemma Dw_mul (i l : Fin u) (a b : Fin 4 × κ) : (Dw S i * (Dw S l)ᵀ) a b
    = (∑ c, gs (Rm S.ρ) (S.Y i) a.1 c * (gs (Rm S.ρ) (S.Y l) b.1 c)ᵀ) a.2 b.2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  rfl

include S in
theorem design : HasOD (4 * Fintype.card κ) s := by
  have hcard : Fintype.card (Fin 4 × κ) = 4 * Fintype.card κ := by
    rw [Fintype.card_prod, Fintype.card_fin]
  rw [← hcard]
  refine ⟨_, isOD_of_index (Fintype.equivFin (Fin 4 × κ)) (Dw S) ?_ ?_ ?_ ?_⟩
  · intro i a b
    obtain ⟨σ, j, x', y', hσ, h⟩ := gs_entry' S.ρ S.inv a.1 b.1 a.2 b.2
    have e : Dw S i a b = σ * S.Y i j x' y' := h _
    rw [e]
    exact E01_mul (Or.inr hσ) (S.ent i j x' y')
  · intro i l hil a b
    obtain ⟨σ, j, x', y', -, h⟩ := gs_entry' S.ρ S.inv a.1 b.1 a.2 b.2
    have e : ∀ i, Dw S i a b = σ * S.Y i j x' y' := fun i => h _
    rw [e, e]
    rcases S.disj i l j hil x' y' with h | h
    · exact Or.inl (by rw [h, mul_zero])
    · exact Or.inr (by rw [h, mul_zero])
  · intro i
    ext a b
    rw [Dw_mul, gs_mul (good S i)]
    have e : (1 : Matrix (Fin 4 × κ) (Fin 4 × κ) ℤ) a b
        = if a.1 = b.1 then (1 : Matrix κ κ ℤ) a.2 b.2 else 0 := by
      by_cases h : a.1 = b.1 <;> simp [Matrix.one_apply, Prod.ext_iff, h]
    rw [Matrix.smul_apply, e, S.sq]
    split_ifs
    · rfl
    · exact (smul_zero _).symm
  · intro i l hil
    ext a b
    have full := gs_mul (good_add S i l) a.1 b.1
    have own_i := gs_mul (good S i) a.1 b.1
    have own_l := gs_mul (good S l) a.1 b.1
    simp only [gs_add, transpose_add, Matrix.add_mul, Matrix.mul_add, sum_add_distrib] at full
    rw [own_i, own_l] at full
    rw [Matrix.add_apply, Dw_mul, Dw_mul, Matrix.zero_apply]
    have cross : ∑ c, gs (Rm S.ρ) (S.Y i) a.1 c * (gs (Rm S.ρ) (S.Y l) b.1 c)ᵀ
        + ∑ c, gs (Rm S.ρ) (S.Y l) a.1 c * (gs (Rm S.ρ) (S.Y i) b.1 c)ᵀ = 0 := by
      have z := S.anti i l hil
      split_ifs at full with hab
      · have full' : ∑ c, gs (Rm S.ρ) (S.Y i) a.1 c * (gs (Rm S.ρ) (S.Y l) b.1 c)ᵀ
            + ∑ c, gs (Rm S.ρ) (S.Y l) a.1 c * (gs (Rm S.ρ) (S.Y i) b.1 c)ᵀ
            = ∑ j, S.Y i j * (S.Y l j)ᵀ + ∑ j, S.Y l j * (S.Y i j)ᵀ := by
          linear_combination (norm := abel) full
        rw [full', z]
      · linear_combination (norm := abel) full
    rw [← Matrix.add_apply, cross, Matrix.zero_apply]

end

end OD4.Weak
