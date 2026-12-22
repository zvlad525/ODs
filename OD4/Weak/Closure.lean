import OD4.Weak.Defs
import OD4.Pairs.Construct

/-!
# Closure of the weak solutions under `g` and under squares

`closure`: with `g` a sum of four squares, `Y' i k = ∑ j, Sh j ⊗ Y i j ⊗ V j k`, where `Sh j` is the
shift by `j` on `Z_5` and `V` the array of the four squares in new Kronecker factors.
`times_squares`: `Y i j ⊗ S_{m i}` with symmetric weighing matrices `S_{m i}` of odd order.
-/

open Matrix Finset
open scoped Kronecker

namespace OD4.Weak

open OD3 OD3.Statement OD4.FiveQ OD4.Pairs

section Squares

variable {κ : Type} [Fintype κ] [DecidableEq κ] {u v : ℕ} {s : Fin u → ℕ}

/-- `Y i j ⊗ U i` for commuting symmetric weighing matrices `U i` of weight `m i²`. -/
def mulSq (S : WeakSol κ s) (U : Fin u → Matrix (Fin v) (Fin v) ℤ) (m : Fin u → ℕ)
    (hent : ∀ i a b, U i a b = 0 ∨ U i a b = 1 ∨ U i a b = -1) (hsym : ∀ i, (U i)ᵀ = U i)
    (hcomm : ∀ i j, U i * U j = U j * U i) (hsq : ∀ i, U i * U i = ((m i ^ 2 : ℕ) : ℤ) • 1) :
    WeakSol (κ × Fin v) (fun i => s i * m i ^ 2) where
  Y i j := S.Y i j ⊗ₖ U i
  ρ := Equiv.prodCongr S.ρ (Equiv.refl _)
  inv x := Prod.ext (S.inv x.1) rfl
  ent i j a b := E01_mul (S.ent i j _ _) (hent i _ _)
  comm i j k l := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, S.comm i j k l, hcomm i k]
  commT i j k l := by
    rw [← kroneckerMap_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul, S.commT i j k l,
      hsym k, hcomm i k]
  refl i j x y := by
    have h1 : U i x.2 y.2 = U i y.2 x.2 := congrFun (congrFun (hsym i) y.2) x.2
    show S.Y i j (S.ρ x.1) (S.ρ y.1) * U i x.2 y.2 = S.Y i j y.1 x.1 * U i y.2 x.2
    rw [S.refl, h1]
  disj i l j hil a b := by
    rcases S.disj i l j hil a.1 b.1 with h | h
    · exact Or.inl (by rw [kroneckerMap_apply, h, zero_mul])
    · exact Or.inr (by rw [kroneckerMap_apply, h, zero_mul])
  sq i := by
    have e : ∑ j, (S.Y i j ⊗ₖ U i) * (S.Y i j ⊗ₖ U i)ᵀ
        = (∑ j, S.Y i j * (S.Y i j)ᵀ) ⊗ₖ (U i * U i) := by
      simp only [← kroneckerMap_transpose, ← mul_kronecker_mul, hsym]
      ext a b
      simp only [Matrix.sum_apply, kroneckerMap_apply, sum_mul]
    rw [e, S.sq, hsq, smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul]
    push_cast
    rfl
  anti i l hil := by
    have e : ∀ i l, ∑ j, (S.Y i j ⊗ₖ U i) * (S.Y l j ⊗ₖ U l)ᵀ
        = (∑ j, S.Y i j * (S.Y l j)ᵀ) ⊗ₖ (U i * U l) := by
      intro i l
      simp only [← kroneckerMap_transpose, ← mul_kronecker_mul, hsym]
      ext a b
      simp only [Matrix.sum_apply, kroneckerMap_apply, sum_mul]
    rw [e, e, hcomm l i, ← add_kronecker, S.anti i l hil, zero_kronecker]

end Squares

theorem times_squares {u : ℕ} {s : Fin u → ℕ} (h : HasWeak s) (m : Fin u → ℕ) :
    HasWeak (fun i => s i * m i ^ 2) := by
  obtain ⟨κ, _, _, hodd, ⟨S⟩⟩ := h
  obtain ⟨v, U, hv, h1, h2, h3, h4⟩ := exists_family u m
  refine ⟨κ × Fin v, inferInstance, inferInstance, ?_, ⟨mulSq S U m h1 h2 h3 h4⟩⟩
  rw [Fintype.card_prod, Fintype.card_fin]
  exact hodd.mul hv

section Closure

variable {κ : Type} [Fintype κ] [DecidableEq κ] {u v : ℕ} {s : Fin u → ℕ}
  (S : WeakSol κ s) (P : Fin 4 → Matrix (Fin v) (Fin v) ℤ)

/-- the new blocks -/
def Yc (i : Fin u) (k : Fin 4) : Matrix (G × (κ × Fin v)) (G × (κ × Fin v)) ℤ :=
  ∑ j : Fin 4, Sh ((j : ℕ) : G) ⊗ₖ (S.Y i j ⊗ₖ Vm P j k)

variable {S P} {z : Fin 4 → ℕ} (hP : Fam P z)
include hP

lemma Vm_sym (j k : Fin 4) : (Vm P j k)ᵀ = Vm P j k := by
  rw [Vm, transpose_smul, hP.sym]

lemma Vm_comm (j k j' k' : Fin 4) : Vm P j k * Vm P j' k' = Vm P j' k' * Vm P j k := by
  simp only [Vm, Matrix.smul_mul, Matrix.mul_smul, hP.comm (iQ j k) (iQ j' k'),
    smul_comm (sQ j k)]

lemma Vm_ent (j k : Fin 4) (a b : Fin v) :
    Vm P j k a b = 0 ∨ Vm P j k a b = 1 ∨ Vm P j k a b = -1 := by
  have hs : ∀ i l, sQ i l = 0 ∨ sQ i l = 1 ∨ sQ i l = -1 := by decide
  rw [Vm, Matrix.smul_apply, smul_eq_mul]
  exact E01_mul (hs _ _) (hP.ent _ _ _)

lemma Yc_comm (i : Fin u) (k : Fin 4) (l : Fin u) (m : Fin 4) :
    Yc S P i k * Yc S P l m = Yc S P l m * Yc S P i k := by
  simp only [Yc, sum_mul_sum, ← mul_kronecker_mul, Sh_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
  rw [add_comm, S.comm, Vm_comm hP]

lemma Yc_transpose (i : Fin u) (k : Fin 4) : (Yc S P i k)ᵀ
    = ∑ j : Fin 4, Sh (-((j : ℕ) : G)) ⊗ₖ ((S.Y i j)ᵀ ⊗ₖ Vm P j k) := by
  simp only [Yc, transpose_sum, ← kroneckerMap_transpose, Sh_transpose, Vm_sym hP]

lemma Yc_commT (i : Fin u) (k : Fin 4) (l : Fin u) (m : Fin 4) :
    Yc S P i k * (Yc S P l m)ᵀ = (Yc S P l m)ᵀ * Yc S P i k := by
  rw [Yc_transpose hP]
  simp only [Yc, sum_mul_sum, ← mul_kronecker_mul, Sh_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
  rw [add_comm, S.commT, Vm_comm hP]

/-- only the term `j` with `q = p + j` is there -/
lemma Yc_entry (i : Fin u) (k : Fin 4) (x y : G × (κ × Fin v)) (j : Fin 4)
    (hj : y.1 = x.1 + ((j : ℕ) : G)) :
    Yc S P i k x y = S.Y i j x.2.1 y.2.1 * Vm P j k x.2.2 y.2.2 := by
  have h5 : ∀ a b : Fin 4, ((a : ℕ) : G) = ((b : ℕ) : G) → a = b := by decide
  simp only [Yc, Matrix.sum_apply, kroneckerMap_apply, Sh, of_apply]
  rw [sum_eq_single j, if_pos hj, one_mul]
  · intro j' _ hj'
    rw [if_neg, zero_mul]
    intro h
    exact hj' (h5 _ _ (add_left_cancel (h.symm.trans hj)))
  · simp

omit hP in
lemma Yc_zero (i : Fin u) (k : Fin 4) (x y : G × (κ × Fin v))
    (h : ¬ ∃ j : Fin 4, y.1 = x.1 + ((j : ℕ) : G)) : Yc S P i k x y = 0 := by
  simp only [Yc, Matrix.sum_apply, kroneckerMap_apply, Sh, of_apply]
  exact sum_eq_zero fun j _ => by rw [if_neg (fun hj => h ⟨j, hj⟩), zero_mul]

/-- the sums of the new blocks are `g` times the old ones -/
lemma Yc_gram (hV : ∀ j m : Fin 4, ∑ k, Vm P j k * Vm P m k
      = (if j = m then ((∑ t, z t ^ 2 : ℕ) : ℤ) else 0) • 1) (i l : Fin u) :
    ∑ k, Yc S P i k * (Yc S P l k)ᵀ = ((∑ t, z t ^ 2 : ℕ) : ℤ) •
      ((1 : Matrix G G ℤ) ⊗ₖ ((∑ j, S.Y i j * (S.Y l j)ᵀ) ⊗ₖ (1 : Matrix (Fin v) (Fin v) ℤ))) := by
  set g : ℤ := ((∑ t, z t ^ 2 : ℕ) : ℤ)
  have exp : ∀ k, Yc S P i k * (Yc S P l k)ᵀ = ∑ j : Fin 4, ∑ m : Fin 4,
      Sh (((j : ℕ) : G) + -((m : ℕ) : G)) ⊗ₖ
        ((S.Y i j * (S.Y l m)ᵀ) ⊗ₖ (Vm P j k * Vm P m k)) := by
    intro k
    rw [Yc_transpose hP]
    simp only [Yc, sum_mul_sum, ← mul_kronecker_mul, Sh_mul]
  have swap : ∀ j m : Fin 4, ∑ k, Sh (((j : ℕ) : G) + -((m : ℕ) : G)) ⊗ₖ
        ((S.Y i j * (S.Y l m)ᵀ) ⊗ₖ (Vm P j k * Vm P m k))
      = Sh (((j : ℕ) : G) + -((m : ℕ) : G)) ⊗ₖ
        ((S.Y i j * (S.Y l m)ᵀ) ⊗ₖ ∑ k, Vm P j k * Vm P m k) := by
    intro j m
    ext a b
    simp only [Matrix.sum_apply, kroneckerMap_apply, mul_sum]
  have one : ∀ j : Fin 4, ∑ m : Fin 4, Sh (((j : ℕ) : G) + -((m : ℕ) : G)) ⊗ₖ
        ((S.Y i j * (S.Y l m)ᵀ) ⊗ₖ
          ((if j = m then g else 0) • (1 : Matrix (Fin v) (Fin v) ℤ)))
      = g • ((1 : Matrix G G ℤ) ⊗ₖ
        ((S.Y i j * (S.Y l j)ᵀ) ⊗ₖ (1 : Matrix (Fin v) (Fin v) ℤ))) := by
    intro j
    rw [sum_eq_single j]
    · rw [if_pos rfl, add_neg_cancel, Sh_zero, kronecker_smul, kronecker_smul]
    · intro m _ hm
      rw [if_neg (Ne.symm hm), zero_smul, kronecker_zero, kronecker_zero]
    · simp
  rw [sum_congr rfl fun k _ => exp k, sum_comm]
  rw [sum_congr rfl fun j _ => (sum_comm.trans (sum_congr rfl fun m _ => swap j m))]
  simp only [hV]
  rw [sum_congr rfl fun j _ => one j, ← smul_sum]
  congr 1
  ext a b
  simp only [Matrix.sum_apply, kroneckerMap_apply, sum_mul, mul_sum]

end Closure

/-- **Theorem A.** -/
theorem closure {u : ℕ} {s : Fin u → ℕ} (h : HasWeak s) (g : ℕ) :
    HasWeak (fun i => g * s i) := by
  obtain ⟨κ, _, _, hodd, ⟨S⟩⟩ := h
  obtain ⟨g1, g2, g3, g4, hg⟩ := Nat.sum_four_squares g
  obtain ⟨v, P, hv, e1, s1, c1, q1⟩ := exists_family 4 ![g1, g2, g3, g4]
  have hP : Fam P ![g1, g2, g3, g4] := ⟨e1, s1, c1, q1⟩
  have hsum : ∑ i, (![g1, g2, g3, g4] : Fin 4 → ℕ) i ^ 2 = g := by
    rw [Fin.sum_univ_four]; exact hg
  have h5 : ∀ a b : Fin 4, ((a : ℕ) : G) = ((b : ℕ) : G) → a = b := by decide
  refine ⟨G × (κ × Fin v), inferInstance, inferInstance, ?_, ⟨{
    Y := Yc S P
    ρ := Equiv.prodCongr (Equiv.neg G) (Equiv.prodCongr S.ρ (Equiv.refl _))
    inv := fun x => Prod.ext (neg_neg x.1) (Prod.ext (S.inv x.2.1) rfl)
    ent := ?_
    comm := fun i j k l => Yc_comm hP i j k l
    commT := fun i j k l => Yc_commT hP i j k l
    refl := ?_
    disj := ?_
    sq := ?_
    anti := ?_ }⟩⟩
  · have hc : Fintype.card (G × (κ × Fin v)) = 5 * (Fintype.card κ * v) := by
      simp only [G, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    rw [hc]
    exact (by decide : Odd 5).mul (hodd.mul hv)
  · intro i k a b
    by_cases h : ∃ j : Fin 4, b.1 = a.1 + ((j : ℕ) : G)
    · obtain ⟨j, hj⟩ := h
      rw [Yc_entry hP i k a b j hj]
      exact E01_mul (S.ent _ _ _ _) (Vm_ent hP _ _ _ _)
    · exact Or.inl (Yc_zero i k a b h)
  · intro i k x y
    show Yc S P i k (-x.1, (S.ρ x.2.1, x.2.2)) (-y.1, (S.ρ y.2.1, y.2.2)) = Yc S P i k y x
    simp only [Yc, Matrix.sum_apply, kroneckerMap_apply]
    refine sum_congr rfl fun j _ => ?_
    have e : (-y.1 = -x.1 + ((j : ℕ) : G)) ↔ (x.1 = y.1 + ((j : ℕ) : G)) := by
      constructor
      · intro h
        linear_combination (norm := abel) h
      · intro h
        linear_combination (norm := abel) h
    have hv' : Vm P j k x.2.2 y.2.2 = Vm P j k y.2.2 x.2.2 :=
      congrFun (congrFun (Vm_sym hP j k) y.2.2) x.2.2
    simp only [Sh, of_apply, e, S.refl, hv']
  · intro i l k hil a b
    by_cases h : ∃ j : Fin 4, b.1 = a.1 + ((j : ℕ) : G)
    · obtain ⟨j, hj⟩ := h
      rw [Yc_entry hP i k a b j hj, Yc_entry hP l k a b j hj]
      rcases S.disj i l j hil a.2.1 b.2.1 with h | h
      · exact Or.inl (by rw [h, zero_mul])
      · exact Or.inr (by rw [h, zero_mul])
    · exact Or.inl (Yc_zero i k a b h)
  · intro i
    rw [Yc_gram hP (Vm_orth hP), hsum, S.sq]
    simp only [smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul]
    push_cast
    rfl
  · intro i l hil
    rw [Yc_gram hP (Vm_orth hP), Yc_gram hP (Vm_orth hP), ← smul_add, ← kronecker_add,
      ← add_kronecker, S.anti i l hil, zero_kronecker, kronecker_zero, smul_zero]

end OD4.Weak
