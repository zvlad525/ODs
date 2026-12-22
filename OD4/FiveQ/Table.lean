import OD3.Statement

/-!
# A test for explicit designs

A design is written as a table of natural numbers (a list of rows): `0` is an empty position, `2k+2` stands for the
variable `x_k` and `2k+3` for `-x_k`. `tabOK n u D w` tests the equations of the coefficient matrices for all pairs of
rows `i ≤ j` and all pairs of variables `k ≤ l`; the rest follows by symmetry (`isOD_of_tab`).
-/

open Matrix OD3.Statement

namespace OD4.FiveQ

/-- the coefficient of the variable `x_k` in the entry with the code `x` -/
def cf (k x : ℕ) : ℤ := bif x == 2 * k + 2 then 1 else bif x == 2 * k + 3 then -1 else 0

/-- one column of the product of two rows -/
def tm (k l x y : ℕ) : ℤ := cf k x * cf l y + cf l x * cf k y

/-- the coefficient of `x_k x_l` in the product of two rows (twice the coefficient for `k = l`) -/
def rowdot (k l : ℕ) (r r' : List ℕ) : ℤ := (List.zipWith (tm k l) r r').sum

/-- the test -/
def tabOK (n u : ℕ) (D : List (List ℕ)) (w : Fin u → ℕ) : Bool :=
  D.length == n && D.all (fun r => r.length == n) &&
    (List.finRange n).all fun i => (List.finRange n).all fun j =>
      (List.finRange u).all fun k => (List.finRange u).all fun l =>
        !(Nat.ble i j && Nat.ble k l) || decide (rowdot k l (D.getD i []) (D.getD j []) =
          if i = j ∧ k = l then 2 * ((w k : ℕ) : ℤ) else 0)

lemma rowdot_symm (k l : ℕ) (r r' : List ℕ) : rowdot k l r r' = rowdot k l r' r := by
  unfold rowdot
  rw [List.zipWith_comm]
  congr 2
  funext x y
  unfold tm; ring

lemma rowdot_symm' (k l : ℕ) (r r' : List ℕ) : rowdot k l r r' = rowdot l k r r' := by
  unfold rowdot
  congr 2
  funext x y
  unfold tm; ring

lemma sum_zip24 (f : ℕ → ℕ → ℤ) : ∀ (n : ℕ) (r r' : List ℕ), r.length = n → r'.length = n →
    ∑ c : Fin n, f (r.getD c 0) (r'.getD c 0) = (List.zipWith f r r').sum := by
  intro n
  induction n with
  | zero =>
    intro r r' h h'
    rw [List.length_eq_zero_iff] at h h'
    subst h; subst h'; simp
  | succ n ih =>
    intro r r' h h'
    obtain ⟨x, r, rfl⟩ := List.exists_cons_of_length_eq_add_one h
    obtain ⟨y, r', rfl⟩ := List.exists_cons_of_length_eq_add_one h'
    rw [Fin.sum_univ_succ, List.zipWith_cons_cons, List.sum_cons,
      ← ih r r' (by simpa using h) (by simpa using h')]
    simp

lemma cf_cases (k x : ℕ) : cf k x = 0 ∨ cf k x = 1 ∨ cf k x = -1 := by
  unfold cf
  cases x == 2 * k + 2 <;> cases x == 2 * k + 3 <;> simp

lemma cf_ne {k x : ℕ} (h : cf k x ≠ 0) : x = 2 * k + 2 ∨ x = 2 * k + 3 := by
  by_contra hc
  push Not at hc
  apply h
  have e1 : (x == 2 * k + 2) = false := by simpa using hc.1
  have e2 : (x == 2 * k + 3) = false := by simpa using hc.2
  simp [cf, e1, e2]

/-- the coefficient matrices of a table -/
def tabM (n u : ℕ) (D : List (List ℕ)) (k : Fin u) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => cf k ((D.getD i []).getD j 0)

/-- A table that passes the test is an orthogonal design. -/
theorem isOD_of_tab {n u : ℕ} {D : List (List ℕ)} {w : Fin u → ℕ} (h : tabOK n u D w = true) :
    IsOD n u w (tabM n u D) := by
  simp only [tabOK, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h
  obtain ⟨⟨hD, hlen⟩, hdot0⟩ := h
  have hdot1 : ∀ (i j : Fin n) (k l : Fin u), i ≤ j → k ≤ l →
      rowdot k l (D.getD i []) (D.getD j []) =
        if i = j ∧ k = l then 2 * ((w k : ℕ) : ℤ) else 0 := by
    intro i j k l hij hkl
    rcases hdot0 i j k l with (h | h) | h
    · exact absurd (Nat.ble_eq_true_of_le hij) (by rw [h]; decide)
    · exact absurd (Nat.ble_eq_true_of_le hkl) (by rw [h]; decide)
    · exact h
  have hdot : ∀ (i j : Fin n) (k l : Fin u), rowdot k l (D.getD i []) (D.getD j []) =
      if i = j ∧ k = l then 2 * ((w k : ℕ) : ℤ) else 0 := by
    have h1 : ∀ (i j : Fin n) (k l : Fin u), k ≤ l → rowdot k l (D.getD i []) (D.getD j []) =
        if i = j ∧ k = l then 2 * ((w k : ℕ) : ℤ) else 0 := by
      intro i j k l hkl
      rcases le_total i j with hij | hij
      · exact hdot1 i j k l hij hkl
      · rw [rowdot_symm, hdot1 j i k l hij hkl]
        simp only [eq_comm]
    intro i j k l
    rcases le_total k l with hkl | hkl
    · exact h1 i j k l hkl
    · rw [rowdot_symm', h1 i j l k hkl]
      by_cases hk : k = l
      · subst hk; rfl
      · rw [if_neg (fun h => hk h.2.symm), if_neg (fun h => hk h.2)]
  have hl : ∀ i : Fin n, (D.getD i []).length = n := fun i => by
    apply hlen
    have hi : (i : ℕ) < D.length := lt_of_lt_of_eq i.2 hD.symm
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have key : ∀ k l, tabM n u D k * (tabM n u D l)ᵀ + tabM n u D l * (tabM n u D k)ᵀ =
      (if k = l then 2 * ((w k : ℕ) : ℤ) else 0) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    intro k l
    ext i j
    have h1 := sum_zip24 (tm k l) n _ _ (hl i) (hl j)
    have h2 := hdot i j k l
    unfold rowdot at h2
    rw [h2] at h1
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib]
    refine Eq.trans ?_ (h1.trans ?_)
    · rfl
    · by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl]
  refine ⟨fun k i j => cf_cases _ _, fun k l hkl i j => ?_, fun k => ?_, fun k l hkl => ?_⟩
  · by_contra hc
    push Not at hc
    have h1 := cf_ne hc.1
    have h2 := cf_ne hc.2
    exact hkl (Fin.ext (by omega))
  · have h1 := key k k
    rw [if_pos rfl] at h1
    ext i j
    have h2 := congrFun (congrFun h1 i) j
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h2
    rw [Matrix.smul_apply, smul_eq_mul]
    linarith
  · rw [key k l, if_neg hkl, zero_smul]

end OD4.FiveQ
