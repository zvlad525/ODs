import OD2.Orbits

/-!
# The trace argument in the proof of the pairing lemma

Let `S, T` be sets of coordinates such that all neighbours (in the support graph of `B`) of the
elements of `S` lie in `T`, and all neighbours of the elements of `T` lie in `S`. With
`β = B_{ST}` we get `β βᵀ = 2 I`, `βᵀ β = 2 I` and `-2 C_S = β C_T βᵀ` (the identity
`B C Bᵀ = -2 C`), and the trace of `(2 C_S)(2 C_S)ᵀ` gives that `C_S` and `C_T` have the same number
of nonzero entries. (The pairing lemma uses `S = O` and `T = N(O)`.)
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace OD2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the sum of the squares of the entries of a matrix -/
lemma trace_mul_transpose_self {m : Type*} [Fintype m] (X : Matrix m m ℤ) :
    trace (X * Xᵀ) = ∑ i, ∑ j, X i j * X i j := by
  simp [trace, mul_apply, transpose_apply]

namespace Fam

variable {t : ℕ} (F : Fam ι t)

lemma sum_sq_C (S : Finset ι) :
    ∑ j : S, ∑ l : S, F.C.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι) j l *
      F.C.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι) j l = (F.D S S : ℤ) := by
  simp only [submatrix_apply]
  unfold D
  rw [sum_coe_sort S (fun j => ∑ l : S, F.C j l * F.C j l)]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  rw [sum_coe_sort S (fun l => F.C j l * F.C j l), cnt_eq_sum]
  push_cast
  refine sum_congr rfl fun l _ => ?_
  rw [sq_ent (F.entC j l)]
  by_cases h : F.C j l = 0 <;> simp [h]

theorem D_eq_of_nb (S T : Finset ι) (hST : ∀ j ∈ S, F.Nb j ⊆ T) (hTS : ∀ k ∈ T, F.Nb k ⊆ S) :
    F.D S S = F.D T T := by
  let β : Matrix S T ℤ := F.B.submatrix Subtype.val Subtype.val
  let Cs : Matrix S S ℤ := F.C.submatrix Subtype.val Subtype.val
  let Ct : Matrix T T ℤ := F.C.submatrix Subtype.val Subtype.val
  -- B j k ≠ 0 with j ∈ S gives k ∈ T, and with k ∈ T gives j ∈ S
  have hBS : ∀ j ∈ S, ∀ k, k ∉ T → F.B j k = 0 := by
    intro j hj k hk
    by_contra h
    exact hk (hST j hj (F.mem_Nb.2 h))
  have hBT : ∀ k ∈ T, ∀ j, j ∉ S → F.B j k = 0 := by
    intro k hk j hj
    by_contra h
    exact hj (hTS k hk (F.mem_Nb_comm.1 (F.mem_Nb.2 h)))
  have h1 : β * βᵀ = (2 : ℤ) • (1 : Matrix S S ℤ) := by
    ext j j'
    rw [mul_apply]
    simp only [transpose_apply, β, submatrix_apply]
    rw [sum_coe_sort T (fun k => F.B j k * F.B j' k)]
    have hfull := congrFun (congrFun F.B_mul_transpose j) j'
    rw [mul_apply] at hfull
    simp only [transpose_apply] at hfull
    rw [sum_subset (subset_univ T) (fun k _ hk => by rw [hBS j j.2 k hk, zero_mul]), hfull]
    by_cases h : j = j'
    · subst h; simp
    · have h' : (j : ι) ≠ j' := fun e => h (Subtype.ext e)
      simp [Matrix.smul_apply, one_apply_ne h, one_apply_ne h']
  have h2 : βᵀ * β = (2 : ℤ) • (1 : Matrix T T ℤ) := by
    ext k k'
    rw [mul_apply]
    simp only [transpose_apply, β, submatrix_apply]
    rw [sum_coe_sort S (fun j => F.B j k * F.B j k')]
    have hfull := congrFun (congrFun F.B_transpose_mul k) k'
    rw [mul_apply] at hfull
    simp only [transpose_apply] at hfull
    rw [sum_subset (subset_univ S) (fun j _ hj => by rw [hBT k k.2 j hj, zero_mul]), hfull]
    by_cases h : k = k'
    · subst h; simp
    · have h' : (k : ι) ≠ k' := fun e => h (Subtype.ext e)
      simp [Matrix.smul_apply, one_apply_ne h, one_apply_ne h']
  have h3 : β * Ct * βᵀ = (-2 : ℤ) • Cs := by
    ext j l
    have hb := F.bcb j l
    rw [Matrix.smul_apply, smul_eq_mul]
    simp only [Cs, submatrix_apply]
    rw [hb]
    simp only [mul_apply, transpose_apply, β, Ct, submatrix_apply, sum_mul]
    rw [sum_coe_sort T (fun m => ∑ k : T, F.B j k * F.C k m * F.B l m), sum_comm]
    rw [sum_coe_sort T (fun k => ∑ m ∈ T, F.B j k * F.C k m * F.B l m)]
    rw [sum_subset (hST j j.2) (fun k _ hk => ?_)]
    · refine sum_congr rfl fun k _ => ?_
      exact (sum_subset (hST l l.2)
        (fun m _ hm => by rw [F.B_eq_zero_of_not_mem hm, mul_zero])).symm
    · refine sum_eq_zero fun m _ => ?_
      rw [F.B_eq_zero_of_not_mem hk, zero_mul, zero_mul]
  -- the trace computation
  have hX : (β * Ct * βᵀ) * (β * Ct * βᵀ)ᵀ = (2 : ℤ) • (β * (Ct * Ctᵀ) * βᵀ) := by
    have ht : (β * Ct * βᵀ)ᵀ = β * Ctᵀ * βᵀ := by
      rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [ht]
    calc β * Ct * βᵀ * (β * Ctᵀ * βᵀ) = β * Ct * (βᵀ * β) * Ctᵀ * βᵀ := by
          simp only [Matrix.mul_assoc]
      _ = (2 : ℤ) • (β * (Ct * Ctᵀ) * βᵀ) := by
          rw [h2]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hY : trace (β * (Ct * Ctᵀ) * βᵀ) = 2 * trace (Ct * Ctᵀ) := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.smul_mul, Matrix.one_mul, trace_smul,
      smul_eq_mul]
  have hZ : trace ((β * Ct * βᵀ) * (β * Ct * βᵀ)ᵀ) = 4 * trace (Cs * Csᵀ) := by
    rw [h3, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
      smul_eq_mul]
    norm_num
  rw [hX, trace_smul, smul_eq_mul, hY] at hZ
  have hfin : trace (Cs * Csᵀ) = trace (Ct * Ctᵀ) := by linarith
  rw [trace_mul_transpose_self, trace_mul_transpose_self] at hfin
  have eS := F.sum_sq_C S
  have eT := F.sum_sq_C T
  have : (F.D S S : ℤ) = F.D T T := by
    rw [← eS, ← eT]
    exact hfin
  exact_mod_cast this

end Fam

end OD2
