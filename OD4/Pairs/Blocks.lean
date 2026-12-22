import OD4.Pairs.Array
import OD4.Pairs.Shift
import OD4.FiveQ.Large
import OD4.Merge

/-!
# The designs from a `4 × 4` array of blocks

`blocks_design`: let the `V i j` be `0, 1, -1` matrices on an index set `κ` that commute among each
other and with their transposes, whose entries are reversed by an involution `ρ` of `κ`
(`V i j (ρ x) (ρ y) = V i j y x`; for symmetric matrices take `ρ = 1`), and with
`∑ j, V i j (V l j)ᵀ = δ_il s_i I`. Then there is an `OD(4 · 5 · |κ|; s)`.
`blocks_large`: if `|κ|` is odd, there is an `OD(4n; s)` for all large `n`.
-/

open Matrix Finset
open scoped Kronecker

namespace OD4.Pairs

open OD3 OD3.Statement OD4.FiveQ

section

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- the blocks of the variable `i`: the shift by `i` times the row `i` of `V` -/
def Xb (V : Fin 4 → Fin 4 → Matrix κ κ ℤ) (i j : Fin 4) : Matrix (G × κ) (G × κ) ℤ :=
  Sh ((i : ℕ) : G) ⊗ₖ V i j

/-- the reversal on `G × κ` -/
def rv (ρ : Equiv.Perm κ) : Equiv.Perm (G × κ) := Equiv.prodCongr (Equiv.neg G) ρ

lemma rv_rv {ρ : Equiv.Perm κ} (hρ : ∀ x, ρ (ρ x) = x) (x : G × κ) : rv ρ (rv ρ x) = x := by
  obtain ⟨p, a⟩ := x
  simp [rv, hρ]

/-- the coefficient matrices -/
def Db (V : Fin 4 → Fin 4 → Matrix κ κ ℤ) (ρ : Equiv.Perm κ) (i : Fin 4) :
    Matrix (Fin 4 × (G × κ)) (Fin 4 × (G × κ)) ℤ :=
  Matrix.of fun a b => gs (Rm (rv ρ)) (Xb V i) a.1 b.1 a.2 b.2

/-- Every entry of the array is, up to sign, an entry of one of the four blocks, at a place that
does not depend on the blocks. -/
lemma gs_entry (ρ : Equiv.Perm (G × κ)) (hρ : ∀ x, ρ (ρ x) = x) (a b : Fin 4) (x y : G × κ) :
    ∃ (σ : ℤ) (j : Fin 4) (x' y' : G × κ), (σ = 1 ∨ σ = -1) ∧
      ∀ A : Fin 4 → Matrix (G × κ) (G × κ) ℤ, gs (Rm ρ) A a b x y = σ * A j x' y' := by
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

/-- **The array of blocks.** -/
theorem blocks_design (V : Fin 4 → Fin 4 → Matrix κ κ ℤ) (s : Fin 4 → ℕ) (ρ : Equiv.Perm κ)
    (hρ : ∀ x, ρ (ρ x) = x)
    (ent : ∀ i j a b, V i j a b = 0 ∨ V i j a b = 1 ∨ V i j a b = -1)
    (comm : ∀ i j k l, V i j * V k l = V k l * V i j)
    (commT : ∀ i j k l, V i j * (V k l)ᵀ = (V k l)ᵀ * V i j)
    (refl : ∀ i j x y, V i j (ρ x) (ρ y) = V i j y x)
    (orth : ∀ i l, ∑ j, V i j * (V l j)ᵀ = (if i = l then ((s i : ℕ) : ℤ) else 0) • 1) :
    HasOD (4 * (5 * Fintype.card κ)) s := by
  have hr := rv_rv (κ := κ) hρ
  have Xcomm : ∀ i j k l, Xb V i j * Xb V k l = Xb V k l * Xb V i j := by
    intro i j k l
    simp only [Xb, ← mul_kronecker_mul, Sh_mul]
    rw [add_comm, comm]
  have XcommT : ∀ i j k l, Xb V i j * (Xb V k l)ᵀ = (Xb V k l)ᵀ * Xb V i j := by
    intro i j k l
    simp only [Xb, ← kroneckerMap_transpose, Sh_transpose, ← mul_kronecker_mul, Sh_mul]
    rw [add_comm, commT]
  have Xrefl : ∀ i j, Rm (rv ρ) * Xb V i j = (Xb V i j)ᵀ * Rm (rv ρ) := by
    intro i j
    refine Rm_refl _ hr _ fun x y => ?_
    have e : ((rv ρ y).1 = (rv ρ x).1 + ((i : ℕ) : G)) ↔ (x.1 = y.1 + ((i : ℕ) : G)) := by
      show (-y.1 = -x.1 + ((i : ℕ) : G)) ↔ _
      constructor
      · intro h
        linear_combination (norm := abel) h
      · intro h
        linear_combination (norm := abel) h
    have h2 : V i j (rv ρ x).2 (rv ρ y).2 = V i j y.2 x.2 := refl i j x.2 y.2
    simp only [Xb, kroneckerMap_apply, Sh, of_apply, e, h2]
  have good : ∀ i, Good (Rm (rv ρ)) (Xb V i) := fun i =>
    ⟨Rm_transpose _ hr, Rm_sq _ hr, fun j k => Xcomm i j i k, fun j k => XcommT i j i k,
      fun j => Xrefl i j⟩
  have good_add : ∀ i l, Good (Rm (rv ρ)) (fun j => Xb V i j + Xb V l j) := by
    intro i l
    refine ⟨Rm_transpose _ hr, Rm_sq _ hr, fun j k => ?_, fun j k => ?_, fun j => ?_⟩
    · simp only [Matrix.add_mul, Matrix.mul_add, Xcomm _ j _ k]
      abel
    · simp only [transpose_add, Matrix.add_mul, Matrix.mul_add, XcommT _ j _ k]
      abel
    · simp only [transpose_add, Matrix.add_mul, Matrix.mul_add, Xrefl]
  have ho : ∀ i l, ∑ j, Xb V i j * (Xb V l j)ᵀ =
      (if i = l then ((s i : ℕ) : ℤ) else 0) • 1 := by
    intro i l
    have e : ∑ j, Xb V i j * (Xb V l j)ᵀ
        = Sh (((i : ℕ) : G) + -((l : ℕ) : G)) ⊗ₖ ∑ j, V i j * (V l j)ᵀ := by
      simp only [Xb, ← kroneckerMap_transpose, Sh_transpose, ← mul_kronecker_mul, Sh_mul]
      ext a b
      simp only [Matrix.sum_apply, kroneckerMap_apply, mul_sum]
    rw [e, orth]
    by_cases h : i = l
    · subst h
      rw [add_neg_cancel, Sh_zero, kronecker_smul, one_kronecker_one]
    · rw [if_neg h, zero_smul, kronecker_zero, zero_smul]
  have D_mul : ∀ (i l : Fin 4) (a b : Fin 4 × (G × κ)), (Db V ρ i * (Db V ρ l)ᵀ) a b
      = (∑ c, gs (Rm (rv ρ)) (Xb V i) a.1 c * (gs (Rm (rv ρ)) (Xb V l) b.1 c)ᵀ) a.2 b.2 := by
    intro i l a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
    rfl
  have h5 : ∀ a b : Fin 4, ((a : ℕ) : G) = ((b : ℕ) : G) → a = b := by decide
  have Xent : ∀ i j x y, Xb V i j x y = 0 ∨ Xb V i j x y = 1 ∨ Xb V i j x y = -1 := by
    intro i j x y
    simp only [Xb, kroneckerMap_apply, Sh, of_apply]
    split_ifs
    · rw [one_mul]; exact ent _ _ _ _
    · exact Or.inl (zero_mul _)
  have Xdisj : ∀ i l j, i ≠ l → ∀ x y, Xb V i j x y = 0 ∨ Xb V l j x y = 0 := by
    intro i l j hil x y
    simp only [Xb, kroneckerMap_apply, Sh, of_apply]
    by_cases h : y.1 = x.1 + ((i : ℕ) : G)
    · refine Or.inr ?_
      rw [if_neg, zero_mul]
      intro h'
      exact hil (h5 _ _ (add_left_cancel (h.symm.trans h')))
    · exact Or.inl (by rw [if_neg h, zero_mul])
  have hcard : Fintype.card (Fin 4 × (G × κ)) = 4 * (5 * Fintype.card κ) := by
    simp only [G, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  rw [← hcard]
  refine ⟨_, isOD_of_index (Fintype.equivFin (Fin 4 × (G × κ))) (Db V ρ) ?_ ?_ ?_ ?_⟩
  · intro i a b
    obtain ⟨σ, j, x', y', hσ, h⟩ := gs_entry (rv ρ) hr a.1 b.1 a.2 b.2
    have e : Db V ρ i a b = σ * Xb V i j x' y' := h _
    rw [e]
    exact E01_mul (Or.inr hσ) (Xent i j x' y')
  · intro i l hil a b
    obtain ⟨σ, j, x', y', -, h⟩ := gs_entry (rv ρ) hr a.1 b.1 a.2 b.2
    have e : ∀ i, Db V ρ i a b = σ * Xb V i j x' y' := fun i => h _
    rw [e, e]
    rcases Xdisj i l j hil x' y' with h | h
    · exact Or.inl (by rw [h, mul_zero])
    · exact Or.inr (by rw [h, mul_zero])
  · intro i
    ext a b
    rw [D_mul, gs_mul (good i)]
    have e : (1 : Matrix (Fin 4 × (G × κ)) (Fin 4 × (G × κ)) ℤ) a b
        = if a.1 = b.1 then (1 : Matrix (G × κ) (G × κ) ℤ) a.2 b.2 else 0 := by
      by_cases h : a.1 = b.1 <;> simp [Matrix.one_apply, Prod.ext_iff, h]
    rw [Matrix.smul_apply, e, ho, if_pos rfl]
    split_ifs
    · rfl
    · exact (smul_zero _).symm
  · intro i l hil
    ext a b
    have gadd : ∀ a c, gs (Rm (rv ρ)) (fun j => Xb V i j + Xb V l j) a c
        = gs (Rm (rv ρ)) (Xb V i) a c + gs (Rm (rv ρ)) (Xb V l) a c :=
      fun a c => gs_add _ _ _ a c
    have full := gs_mul (good_add i l) a.1 b.1
    have own_i := gs_mul (good i) a.1 b.1
    have own_l := gs_mul (good l) a.1 b.1
    simp only [gadd, transpose_add, Matrix.add_mul, Matrix.mul_add, sum_add_distrib] at full
    rw [own_i, own_l] at full
    rw [Matrix.add_apply, D_mul, D_mul, Matrix.zero_apply]
    have zero1 : ∑ j, Xb V i j * (Xb V l j)ᵀ = 0 := by
      rw [ho, if_neg hil, zero_smul]
    have zero2 : ∑ j, Xb V l j * (Xb V i j)ᵀ = 0 := by
      rw [ho, if_neg (Ne.symm hil), zero_smul]
    have cross : ∑ c, gs (Rm (rv ρ)) (Xb V i) a.1 c * (gs (Rm (rv ρ)) (Xb V l) b.1 c)ᵀ
        + ∑ c, gs (Rm (rv ρ)) (Xb V l) a.1 c * (gs (Rm (rv ρ)) (Xb V i) b.1 c)ᵀ = 0 := by
      split_ifs at full with hab
      · simp only [zero1, zero2, add_zero, zero_add] at full
        linear_combination (norm := abel) full
      · simp only [add_zero, zero_add] at full
        linear_combination (norm := abel) full
    rw [← Matrix.add_apply, cross, Matrix.zero_apply]

/-- With `|κ|` odd: designs of the type `s` in all large orders `4 n`. -/
theorem blocks_large (V : Fin 4 → Fin 4 → Matrix κ κ ℤ) (s : Fin 4 → ℕ) (ρ : Equiv.Perm κ)
    (hρ : ∀ x, ρ (ρ x) = x)
    (ent : ∀ i j a b, V i j a b = 0 ∨ V i j a b = 1 ∨ V i j a b = -1)
    (comm : ∀ i j k l, V i j * V k l = V k l * V i j)
    (commT : ∀ i j k l, V i j * (V k l)ᵀ = (V k l)ᵀ * V i j)
    (refl : ∀ i j x y, V i j (ρ x) (ρ y) = V i j y x)
    (orth : ∀ i l, ∑ j, V i j * (V l j)ᵀ = (if i = l then ((s i : ℕ) : ℤ) else 0) • 1)
    (hodd : Odd (Fintype.card κ)) : ∃ N, ∀ n, N ≤ n → HasOD (4 * n) s := by
  have h := blocks_design V s ρ hρ ent comm commT refl orth
  have e : 4 * (5 * Fintype.card κ) = 2 ^ 2 * (5 * Fintype.card κ) := by norm_num
  rw [e] at h
  obtain ⟨N, hN⟩ := exists_large ((by decide : Odd 5).mul hodd) h
  exact ⟨N, fun n hn => hN n hn⟩

end

end OD4.Pairs
