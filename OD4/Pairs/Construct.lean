import OD4.Pairs.Blocks
import OD4.Pairs.Family

/-!
# The designs of the types `(g r x², g r y², g r' z², g r' w²)`

The blocks are `V i j = ∑ k, Sh k ⊗ (M i k ⊗ V' k j ⊗ S_i)`, where `M` is the `4 × 4` array of the
two sums of two squares, `V'` the array of the four squares of `g`, and `S_i` is a symmetric
weighing matrix of weight `x_i²`. All factors are commuting symmetric matrices. Then
`blocks_large` of `Blocks.lean` is used.
-/

open Matrix Finset
open scoped Kronecker

namespace OD4.Pairs

open OD3 OD3.Statement OD4.FiveQ

/-! ## The arrays of signs -/

def sM : Fin 4 → Fin 4 → ℤ := ![![1, 1, 0, 0], ![-1, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, -1, 1]]
def iM : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 2, 3], ![0, 0, 3, 2]]
def sQ : Fin 4 → Fin 4 → ℤ := ![![1, 1, 1, 1], ![-1, 1, -1, 1], ![-1, 1, 1, -1], ![-1, -1, 1, 1]]
def iQ : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

/-! ## The blocks -/

section Blocks

variable {v1 v2 v3 : ℕ}

abbrev K (v1 v2 v3 : ℕ) := Fin v1 × (Fin v2 × Fin v3)

variable (P1 : Fin 4 → Matrix (Fin v1) (Fin v1) ℤ) (P2 : Fin 4 → Matrix (Fin v2) (Fin v2) ℤ)
  (P3 : Fin 4 → Matrix (Fin v3) (Fin v3) ℤ)

/-- an entry of the array `M` -/
def Mm (i k : Fin 4) : Matrix (Fin v1) (Fin v1) ℤ := sM i k • P1 (iM i k)

/-- an entry of the array of the four squares -/
def Vm (k j : Fin 4) : Matrix (Fin v2) (Fin v2) ℤ := sQ k j • P2 (iQ k j)

def W (i k j : Fin 4) : Matrix (K v1 v2 v3) (K v1 v2 v3) ℤ :=
  Mm P1 i k ⊗ₖ (Vm P2 k j ⊗ₖ P3 i)

def V (i j : Fin 4) : Matrix (G × K v1 v2 v3) (G × K v1 v2 v3) ℤ :=
  ∑ k : Fin 4, Sh ((k : ℕ) : G) ⊗ₖ W P1 P2 P3 i k j

end Blocks

/-- the hypotheses on a family of the three factors -/
structure Fam {v : ℕ} (P : Fin 4 → Matrix (Fin v) (Fin v) ℤ) (z : Fin 4 → ℕ) : Prop where
  ent : ∀ i a b, P i a b = 0 ∨ P i a b = 1 ∨ P i a b = -1
  sym : ∀ i, (P i)ᵀ = P i
  comm : ∀ i j, P i * P j = P j * P i
  sq : ∀ i, P i * P i = ((z i ^ 2 : ℕ) : ℤ) • 1

section Rows

variable {v : ℕ} {P : Fin 4 → Matrix (Fin v) (Fin v) ℤ} {z : Fin 4 → ℕ} (h : Fam P z)
include h

lemma Mm_orth (i l : Fin 4) : ∑ k, Mm P i k * Mm P l k =
    (if i = l then ((z 0 ^ 2 + z 1 ^ 2 : ℕ) : ℤ) * (if (i : ℕ) < 2 then 1 else 0)
        + ((z 2 ^ 2 + z 3 ^ 2 : ℕ) : ℤ) * (if (i : ℕ) < 2 then 0 else 1) else 0) • 1 := by
  have c10 := h.comm 1 0
  have c32 := h.comm 3 2
  fin_cases i <;> fin_cases l <;>
    simp [Mm, sM, iM, Fin.sum_univ_four, h.sq, c10, c32, add_smul] <;> abel

lemma Vm_orth (k k' : Fin 4) : ∑ j, Vm P k j * Vm P k' j =
    (if k = k' then ((∑ t, z t ^ 2 : ℕ) : ℤ) else 0) • 1 := by
  have c10 := h.comm 1 0
  have c20 := h.comm 2 0
  have c30 := h.comm 3 0
  have c21 := h.comm 2 1
  have c31 := h.comm 3 1
  have c32 := h.comm 3 2
  fin_cases k <;> fin_cases k' <;>
    simp [Vm, sQ, iQ, Fin.sum_univ_four, h.sq, c10, c20, c30, c21, c31, c32, add_smul] <;> abel

end Rows

section Props

variable {v1 v2 v3 : ℕ} {P1 : Fin 4 → Matrix (Fin v1) (Fin v1) ℤ}
  {P2 : Fin 4 → Matrix (Fin v2) (Fin v2) ℤ} {P3 : Fin 4 → Matrix (Fin v3) (Fin v3) ℤ}
  {z1 z2 z3 : Fin 4 → ℕ} (h1 : Fam P1 z1) (h2 : Fam P2 z2) (h3 : Fam P3 z3)

include h1 h2 h3

lemma W_sym (i k j : Fin 4) : (W P1 P2 P3 i k j)ᵀ = W P1 P2 P3 i k j := by
  simp only [W, Mm, Vm, ← kroneckerMap_transpose, transpose_smul, h1.sym, h2.sym, h3.sym]

lemma W_comm (i k j i' k' j' : Fin 4) :
    W P1 P2 P3 i k j * W P1 P2 P3 i' k' j' = W P1 P2 P3 i' k' j' * W P1 P2 P3 i k j := by
  have c1 : Mm P1 i k * Mm P1 i' k' = Mm P1 i' k' * Mm P1 i k := by
    simp only [Mm, Matrix.smul_mul, Matrix.mul_smul, h1.comm (iM i k) (iM i' k'), smul_comm (sM i k)]
  have c2 : Vm P2 k j * Vm P2 k' j' = Vm P2 k' j' * Vm P2 k j := by
    simp only [Vm, Matrix.smul_mul, Matrix.mul_smul, h2.comm (iQ k j) (iQ k' j'),
      smul_comm (sQ k j)]
  simp only [W, ← mul_kronecker_mul, c1, c2, h3.comm i i']

lemma VV (i j i' j' : Fin 4) : V P1 P2 P3 i j * V P1 P2 P3 i' j' =
    ∑ k : Fin 4, ∑ k' : Fin 4, Sh (((k : ℕ) : G) + ((k' : ℕ) : G)) ⊗ₖ
      (W P1 P2 P3 i k j * W P1 P2 P3 i' k' j') := by
  simp only [V, sum_mul_sum, ← mul_kronecker_mul, Sh_mul]

lemma V_comm (i j i' j' : Fin 4) :
    V P1 P2 P3 i j * V P1 P2 P3 i' j' = V P1 P2 P3 i' j' * V P1 P2 P3 i j := by
  rw [VV h1 h2 h3, VV h1 h2 h3, sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
  rw [add_comm, W_comm h1 h2 h3]

lemma V_transpose (i j : Fin 4) :
    (V P1 P2 P3 i j)ᵀ = ∑ k : Fin 4, Sh (-((k : ℕ) : G)) ⊗ₖ W P1 P2 P3 i k j := by
  simp only [V, transpose_sum, ← kroneckerMap_transpose, Sh_transpose, W_sym h1 h2 h3]

lemma V_commT (i j i' j' : Fin 4) :
    V P1 P2 P3 i j * (V P1 P2 P3 i' j')ᵀ = (V P1 P2 P3 i' j')ᵀ * V P1 P2 P3 i j := by
  rw [V_transpose h1 h2 h3]
  simp only [V, sum_mul_sum, ← mul_kronecker_mul, Sh_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
  rw [add_comm, W_comm h1 h2 h3]

/-- the reversal of `Z_5` reverses the entries of the blocks -/
lemma V_refl (i j : Fin 4) (x y : G × K v1 v2 v3) :
    V P1 P2 P3 i j (-x.1, x.2) (-y.1, y.2) = V P1 P2 P3 i j y x := by
  simp only [V, Matrix.sum_apply, kroneckerMap_apply]
  refine sum_congr rfl fun k _ => ?_
  have e : (-y.1 = -x.1 + ((k : ℕ) : G)) ↔ (x.1 = y.1 + ((k : ℕ) : G)) := by
    constructor
    · intro h
      linear_combination (norm := abel) h
    · intro h
      linear_combination (norm := abel) h
  have s : W P1 P2 P3 i k j x.2 y.2 = W P1 P2 P3 i k j y.2 x.2 :=
    congrFun (congrFun (W_sym h1 h2 h3 i k j) y.2) x.2
  simp only [Sh, of_apply, e, s]

lemma W_ent (i k j : Fin 4) (a b : K v1 v2 v3) :
    W P1 P2 P3 i k j a b = 0 ∨ W P1 P2 P3 i k j a b = 1 ∨ W P1 P2 P3 i k j a b = -1 := by
  have sign : ∀ (s x : ℤ), (s = 0 ∨ s = 1 ∨ s = -1) → (x = 0 ∨ x = 1 ∨ x = -1) →
      s • x = 0 ∨ s • x = 1 ∨ s • x = -1 := fun s x hs hx => by
    rw [smul_eq_mul]; exact E01_mul hs hx
  have hsM : ∀ i k, sM i k = 0 ∨ sM i k = 1 ∨ sM i k = -1 := by decide
  have hsQ : ∀ i k, sQ i k = 0 ∨ sQ i k = 1 ∨ sQ i k = -1 := by decide
  simp only [W, kroneckerMap_apply]
  exact E01_mul (sign _ _ (hsM _ _) (h1.ent _ _ _))
    (E01_mul (sign _ _ (hsQ _ _) (h2.ent _ _ _)) (h3.ent _ _ _))

lemma V_ent (i j : Fin 4) (x y : G × K v1 v2 v3) :
    V P1 P2 P3 i j x y = 0 ∨ V P1 P2 P3 i j x y = 1 ∨ V P1 P2 P3 i j x y = -1 := by
  have hV : V P1 P2 P3 i j x y
      = ∑ k : Fin 4, if y.1 = x.1 + ((k : ℕ) : G) then W P1 P2 P3 i k j x.2 y.2 else 0 := by
    simp only [V, Matrix.sum_apply, kroneckerMap_apply, Sh, of_apply, ite_mul, one_mul, zero_mul]
  by_cases h : ∃ k : Fin 4, y.1 = x.1 + ((k : ℕ) : G)
  · obtain ⟨k, hk⟩ := h
    have h5 : ∀ a b : Fin 4, ((a : ℕ) : G) = ((b : ℕ) : G) → a = b := by decide
    rw [hV, sum_eq_single k, if_pos hk]
    · exact W_ent h1 h2 h3 i k j _ _
    · intro k' _ hk'
      rw [if_neg]
      intro h'
      exact hk' (h5 _ _ (add_left_cancel (h'.symm.trans hk)))
    · simp
  · refine Or.inl ?_
    rw [hV]
    exact sum_eq_zero fun k _ => if_neg fun hk => h ⟨k, hk⟩

/-- the orthogonality of the rows of blocks -/
lemma V_orth (hM : ∀ i l, ∑ k, Mm P1 i k * Mm P1 l k =
      (if i = l then ((z1 0 ^ 2 + z1 1 ^ 2 : ℕ) : ℤ) * (if (i : ℕ) < 2 then 1 else 0)
          + ((z1 2 ^ 2 + z1 3 ^ 2 : ℕ) : ℤ) * (if (i : ℕ) < 2 then 0 else 1) else 0) • 1)
    (hV : ∀ k k', ∑ j, Vm P2 k j * Vm P2 k' j =
      (if k = k' then ((∑ t, z2 t ^ 2 : ℕ) : ℤ) else 0) • 1)
    (i l : Fin 4) :
    ∑ j, V P1 P2 P3 i j * (V P1 P2 P3 l j)ᵀ =
      (if i = l then (((∑ t, z2 t ^ 2) * (if (i : ℕ) < 2 then z1 0 ^ 2 + z1 1 ^ 2
          else z1 2 ^ 2 + z1 3 ^ 2) * z3 i ^ 2 : ℕ) : ℤ) else 0) • 1 := by
  set g : ℤ := ((∑ t, z2 t ^ 2 : ℕ) : ℤ) with hg
  have inner : ∀ k k', ∑ j, W P1 P2 P3 i k j * W P1 P2 P3 l k' j =
      if k = k' then g • ((Mm P1 i k * Mm P1 l k) ⊗ₖ ((1 : Matrix (Fin v2) (Fin v2) ℤ) ⊗ₖ
        (P3 i * P3 l))) else 0 := by
    intro k k'
    have : ∑ j, W P1 P2 P3 i k j * W P1 P2 P3 l k' j =
        (Mm P1 i k * Mm P1 l k') ⊗ₖ ((∑ j, Vm P2 k j * Vm P2 k' j) ⊗ₖ (P3 i * P3 l)) := by
      simp only [W, ← mul_kronecker_mul]
      ext a b
      simp only [Matrix.sum_apply, kroneckerMap_apply, sum_mul, mul_sum]
    rw [this, hV]
    split_ifs with h
    · subst h
      rw [smul_kronecker, kronecker_smul]
    · rw [zero_smul, zero_kronecker, kronecker_zero]
  have step : ∑ j, V P1 P2 P3 i j * (V P1 P2 P3 l j)ᵀ =
      (1 : Matrix G G ℤ) ⊗ₖ
        (g • ((∑ k, Mm P1 i k * Mm P1 l k) ⊗ₖ ((1 : Matrix (Fin v2) (Fin v2) ℤ) ⊗ₖ
          (P3 i * P3 l)))) := by
    have exp : ∀ j, V P1 P2 P3 i j * (V P1 P2 P3 l j)ᵀ =
        ∑ k : Fin 4, ∑ k' : Fin 4, Sh (((k : ℕ) : G) + -((k' : ℕ) : G)) ⊗ₖ
          (W P1 P2 P3 i k j * W P1 P2 P3 l k' j) := by
      intro j
      rw [V_transpose h1 h2 h3]
      simp only [V, sum_mul_sum, ← mul_kronecker_mul, Sh_mul]
    have swap : ∀ k k' : Fin 4, ∑ j, Sh (((k : ℕ) : G) + -((k' : ℕ) : G)) ⊗ₖ
        (W P1 P2 P3 i k j * W P1 P2 P3 l k' j)
        = Sh (((k : ℕ) : G) + -((k' : ℕ) : G)) ⊗ₖ (∑ j, W P1 P2 P3 i k j * W P1 P2 P3 l k' j) := by
      intro k k'
      ext a b
      simp only [Matrix.sum_apply, kroneckerMap_apply, mul_sum]
    rw [sum_congr rfl fun j _ => exp j, sum_comm]
    rw [sum_congr rfl fun k _ => (sum_comm.trans (sum_congr rfl fun k' _ => swap k k'))]
    simp only [inner]
    have one : ∀ k : Fin 4, ∑ k' : Fin 4, Sh (((k : ℕ) : G) + -((k' : ℕ) : G)) ⊗ₖ (if k = k' then
        g • ((Mm P1 i k * Mm P1 l k) ⊗ₖ ((1 : Matrix (Fin v2) (Fin v2) ℤ) ⊗ₖ (P3 i * P3 l)))
          else 0)
        = (1 : Matrix G G ℤ) ⊗ₖ
          (g • ((Mm P1 i k * Mm P1 l k) ⊗ₖ ((1 : Matrix (Fin v2) (Fin v2) ℤ) ⊗ₖ
            (P3 i * P3 l)))) := by
      intro k
      rw [sum_eq_single k]
      · rw [if_pos rfl, add_neg_cancel, Sh_zero]
      · intro k' _ hk
        rw [if_neg (Ne.symm hk), kronecker_zero]
      · simp
    rw [sum_congr rfl fun k _ => one k]
    ext a b
    simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_sum,
      sum_mul]
  rw [step, hM]
  by_cases hil : i = l
  · subst hil
    rw [if_pos rfl, if_pos rfl, h3.sq]
    simp only [smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul]
    congr 1
    simp only [hg]
    split_ifs <;> push_cast <;> ring
  · rw [if_neg hil, if_neg hil, zero_smul, zero_kronecker, smul_zero, kronecker_zero, zero_smul]

end Props

/-- **The explicit construction.** -/
theorem explicit (g r r' x y z w : ℕ) (hr : ∃ a b : ℕ, r = a ^ 2 + b ^ 2)
    (hr' : ∃ c d : ℕ, r' = c ^ 2 + d ^ 2) :
    ∃ N, ∀ n, N ≤ n →
      HasOD (4 * n) ![g * r * x ^ 2, g * r * y ^ 2, g * r' * z ^ 2, g * r' * w ^ 2] := by
  obtain ⟨a, b, rfl⟩ := hr
  obtain ⟨c, d, rfl⟩ := hr'
  obtain ⟨g1, g2, g3, g4, hg⟩ := Nat.sum_four_squares g
  obtain ⟨v1, P1, hv1, e1, s1, c1, q1⟩ := exists_family 4 ![a, b, c, d]
  obtain ⟨v2, P2, hv2, e2, s2, c2, q2⟩ := exists_family 4 ![g1, g2, g3, g4]
  obtain ⟨v3, P3, hv3, e3, s3, c3, q3⟩ := exists_family 4 ![x, y, z, w]
  have h1 : Fam P1 ![a, b, c, d] := ⟨e1, s1, c1, q1⟩
  have h2 : Fam P2 ![g1, g2, g3, g4] := ⟨e2, s2, c2, q2⟩
  have h3 : Fam P3 ![x, y, z, w] := ⟨e3, s3, c3, q3⟩
  set t : Fin 4 → ℕ := ![g * (a ^ 2 + b ^ 2) * x ^ 2, g * (a ^ 2 + b ^ 2) * y ^ 2,
    g * (c ^ 2 + d ^ 2) * z ^ 2, g * (c ^ 2 + d ^ 2) * w ^ 2] with ht
  have hsum : ∑ i, (![g1, g2, g3, g4] : Fin 4 → ℕ) i ^ 2 = g := by
    rw [Fin.sum_univ_four]; exact hg
  let ρ : Equiv.Perm (G × K v1 v2 v3) := Equiv.prodCongr (Equiv.neg G) (Equiv.refl _)
  refine blocks_large (V P1 P2 P3) t ρ (fun p => Prod.ext (neg_neg p.1) rfl) (V_ent h1 h2 h3)
    (fun i j k l => V_comm h1 h2 h3 i j k l) (fun i j k l => V_commT h1 h2 h3 i j k l)
    (fun i j x y => V_refl h1 h2 h3 i j x y) (fun i l => ?_) ?_
  · rw [V_orth h1 h2 h3 (Mm_orth h1) (Vm_orth h2), hsum]
    congr 1
    split_ifs with h h' <;> try rfl
    all_goals
      subst h
      fin_cases i <;> simp [ht] at * <;> push_cast <;> ring
  · have hcard : Fintype.card (G × K v1 v2 v3) = 5 * (v1 * (v2 * v3)) := by
      simp only [G, K, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    rw [hcard]
    exact (by decide : Odd 5).mul (hv1.mul (hv2.mul hv3))

end OD4.Pairs
