import ODs.StatementSix
import ODs.Example

/-!
# Non-vacuity check for `OD(n; 1, 1, 1, 1, 1, 1, 2, 3)`: a (5,3)-family of order 32

The hypotheses of the theorems of `StatementSix.lean` are satisfiable in the order `32`.  The
family is built in three steps:

* the 3-list `ω₁, ω₂, ω₃ + ω₅, ω₄ + ω₆ + ω₇` of order 8 (the classical designs `OD(8; 1_8)` and
  `OD(16; 1_9)`), with the matrix `R = L ⊗ I₂ ⊗ Δ₁ - K ⊗ L ⊗ Δ₂`, given by tables and checked by
  `decide`;
* the doubling lemma (the doubling `X ↦ X ⊗ K`, new matrices `I ⊗ L` and `R ⊗ G`, new `R ⊗ I₂`),
  proved for any list (`isList_dbl`, `isR_dbl`), applied twice;
* seven of the eight matrices of order 32 (one matrix of weight one is left out), reindexed to
  `Fin 32`.

This file is not needed for the theorems.
-/

open Matrix Kronecker

namespace ODs
namespace ExampleSix

/-! ### Lists and the doubling lemma -/

section Double

variable {κ τ : Type*} [Fintype κ] [DecidableEq κ]

/-- matrices with the rules of a family: entries in `{0, 1, -1}`, skew, pairwise anticommuting,
the squares `-s p`, pairwise disjoint supports -/
structure IsList (L : τ → Matrix κ κ ℤ) (s : τ → ℤ) : Prop where
  ent : ∀ p i j, L p i j = 0 ∨ L p i j = 1 ∨ L p i j = -1
  sk : ∀ p, (L p)ᵀ = -L p
  ac : ∀ p q, p ≠ q → L p * L q = -(L q * L p)
  sq : ∀ p, L p * L p = -(s p • (1 : Matrix κ κ ℤ))
  dd : ∀ p q, p ≠ q → ∀ i j, L p i j = 0 ∨ L q i j = 0

/-- the matrix `R` of the doubling lemma: a skew signed permutation matrix commuting with the
list -/
structure IsR (L : τ → Matrix κ κ ℤ) (R : Matrix κ κ ℤ) : Prop where
  ent : ∀ i j, R i j = 0 ∨ R i j = 1 ∨ R i j = -1
  sk : Rᵀ = -R
  sq : R * R = -1
  comm : ∀ p, R * L p = L p * R

/-- the matrix `G` -/
def Gm : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
/-- the matrix `K` -/
def Km : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]
/-- the matrix `L` -/
def Lm : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

lemma Gm_sq : Gm * Gm = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Gm, Matrix.mul_apply, Fin.sum_univ_two]
lemma Km_sq : Km * Km = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Km, Matrix.mul_apply, Fin.sum_univ_two]
lemma Lm_sq : Lm * Lm = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Lm, Matrix.mul_apply, Fin.sum_univ_two]
lemma KL : Km * Lm = -(Lm * Km) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Km, Lm, Matrix.mul_apply, Fin.sum_univ_two]
lemma KG : Km * Gm = -(Gm * Km) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Km, Gm, Matrix.mul_apply, Fin.sum_univ_two]
lemma LG : Lm * Gm = -(Gm * Lm) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Lm, Gm, Matrix.mul_apply, Fin.sum_univ_two]
lemma Gm_tr : Gmᵀ = Gm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Gm]
lemma Km_tr : Kmᵀ = Km := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Km]
lemma Lm_tr : Lmᵀ = -Lm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Lm]

lemma Gm_ent : ∀ a b, Gm a b = 0 ∨ Gm a b = 1 ∨ Gm a b = -1 := by
  intro a b; fin_cases a <;> fin_cases b <;> simp [Gm]
lemma Km_ent : ∀ a b, Km a b = 0 ∨ Km a b = 1 ∨ Km a b = -1 := by
  intro a b; fin_cases a <;> fin_cases b <;> simp [Km]
lemma Lm_ent : ∀ a b, Lm a b = 0 ∨ Lm a b = 1 ∨ Lm a b = -1 := by
  intro a b; fin_cases a <;> fin_cases b <;> simp [Lm]
lemma one2_ent : ∀ a b, (1 : Matrix (Fin 2) (Fin 2) ℤ) a b = 0 ∨
    (1 : Matrix (Fin 2) (Fin 2) ℤ) a b = 1 ∨ (1 : Matrix (Fin 2) (Fin 2) ℤ) a b = -1 := by
  intro a b; fin_cases a <;> fin_cases b <;> simp
lemma KL_disj : ∀ a b, Km a b = 0 ∨ Lm a b = 0 := by
  intro a b; fin_cases a <;> fin_cases b <;> simp [Km, Lm]
lemma KG_disj : ∀ a b, Km a b = 0 ∨ Gm a b = 0 := by
  intro a b; fin_cases a <;> fin_cases b <;> simp [Km, Gm]

lemma ent_mul {x y : ℤ} (hx : x = 0 ∨ x = 1 ∨ x = -1) (hy : y = 0 ∨ y = 1 ∨ y = -1) :
    x * y = 0 ∨ x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp

lemma one_ent : ∀ i j : κ, (1 : Matrix κ κ ℤ) i j = 0 ∨ (1 : Matrix κ κ ℤ) i j = 1 ∨
    (1 : Matrix κ κ ℤ) i j = -1 := by
  intro i j
  by_cases h : i = j
  · subst h; right; left; rw [one_apply_eq]
  · left; rw [one_apply_ne h]

lemma diag_zero {X : Matrix κ κ ℤ} (h : Xᵀ = -X) (i : κ) : X i i = 0 := by
  have := congrFun (congrFun h i) i
  rw [transpose_apply, Matrix.neg_apply] at this
  omega

lemma one_disj {X : Matrix κ κ ℤ} (h : Xᵀ = -X) :
    ∀ i j, (1 : Matrix κ κ ℤ) i j = 0 ∨ X i j = 0 := by
  intro i j
  by_cases hij : i = j
  · subst hij; right; exact diag_zero h i
  · left; rw [one_apply_ne hij]

lemma kron_neg_left (X : Matrix κ κ ℤ) (Y : Matrix (Fin 2) (Fin 2) ℤ) :
    (-X) ⊗ₖ Y = -(X ⊗ₖ Y) := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp

lemma kron_neg_right (X : Matrix κ κ ℤ) (Y : Matrix (Fin 2) (Fin 2) ℤ) :
    X ⊗ₖ (-Y) = -(X ⊗ₖ Y) := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp

lemma kron_tr (X : Matrix κ κ ℤ) (Y : Matrix (Fin 2) (Fin 2) ℤ) : (X ⊗ₖ Y)ᵀ = Xᵀ ⊗ₖ Yᵀ :=
  (kroneckerMap_transpose _ _ _).symm

lemma kron_mul (X X' : Matrix κ κ ℤ) (Y Y' : Matrix (Fin 2) (Fin 2) ℤ) :
    (X ⊗ₖ Y) * (X' ⊗ₖ Y') = (X * X') ⊗ₖ (Y * Y') := (mul_kronecker_mul X X' Y Y').symm

lemma kron_ent {X : Matrix κ κ ℤ} {Y : Matrix (Fin 2) (Fin 2) ℤ}
    (hX : ∀ i j, X i j = 0 ∨ X i j = 1 ∨ X i j = -1) (hY : ∀ a b, Y a b = 0 ∨ Y a b = 1 ∨ Y a b = -1) :
    ∀ x y, (X ⊗ₖ Y) x y = 0 ∨ (X ⊗ₖ Y) x y = 1 ∨ (X ⊗ₖ Y) x y = -1 := by
  rintro ⟨i, a⟩ ⟨j, b⟩
  rw [kronecker_apply]
  exact ent_mul (hX i j) (hY a b)

lemma kron_disj {X X' : Matrix κ κ ℤ} {Y Y' : Matrix (Fin 2) (Fin 2) ℤ}
    (h : (∀ i j, X i j = 0 ∨ X' i j = 0) ∨ (∀ a b, Y a b = 0 ∨ Y' a b = 0)) :
    ∀ x y, (X ⊗ₖ Y) x y = 0 ∨ (X' ⊗ₖ Y') x y = 0 := by
  rintro ⟨i, a⟩ ⟨j, b⟩
  rw [kronecker_apply, kronecker_apply]
  rcases h with h | h
  · rcases h i j with h' | h' <;> simp [h']
  · rcases h a b with h' | h' <;> simp [h']

/-- the doubled list of the doubling lemma -/
def dbl (L : τ → Matrix κ κ ℤ) (R : Matrix κ κ ℤ) :
    Option (Option τ) → Matrix (κ × Fin 2) (κ × Fin 2) ℤ
  | none => R ⊗ₖ Gm
  | some none => (1 : Matrix κ κ ℤ) ⊗ₖ Lm
  | some (some p) => L p ⊗ₖ Km

/-- the weights of the doubled list -/
def dblw (s : τ → ℤ) : Option (Option τ) → ℤ
  | none => 1
  | some none => 1
  | some (some p) => s p

theorem isList_dbl {L : τ → Matrix κ κ ℤ} {s : τ → ℤ} {R : Matrix κ κ ℤ} (hL : IsList L s)
    (hR : IsR L R) : IsList (dbl L R) (dblw s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _ | p)
    · exact kron_ent hR.ent Gm_ent
    · exact kron_ent one_ent Lm_ent
    · exact kron_ent (hL.ent p) Km_ent
  · rintro (_ | _ | p)
    · show (R ⊗ₖ Gm)ᵀ = -(R ⊗ₖ Gm)
      rw [kron_tr, hR.sk, Gm_tr, kron_neg_left]
    · show ((1 : Matrix κ κ ℤ) ⊗ₖ Lm)ᵀ = -((1 : Matrix κ κ ℤ) ⊗ₖ Lm)
      rw [kron_tr, transpose_one, Lm_tr, kron_neg_right]
    · show (L p ⊗ₖ Km)ᵀ = -(L p ⊗ₖ Km)
      rw [kron_tr, hL.sk p, Km_tr, kron_neg_left]
  · rintro (_ | _ | p) (_ | _ | q) hpq
    · exact absurd rfl hpq
    · show (R ⊗ₖ Gm) * ((1 : Matrix κ κ ℤ) ⊗ₖ Lm) = -(((1 : Matrix κ κ ℤ) ⊗ₖ Lm) * (R ⊗ₖ Gm))
      rw [kron_mul, kron_mul, Matrix.mul_one, Matrix.one_mul, LG, kron_neg_right, neg_neg]
    · show (R ⊗ₖ Gm) * (L q ⊗ₖ Km) = -((L q ⊗ₖ Km) * (R ⊗ₖ Gm))
      rw [kron_mul, kron_mul, hR.comm q, KG, kron_neg_right, neg_neg]
    · show ((1 : Matrix κ κ ℤ) ⊗ₖ Lm) * (R ⊗ₖ Gm) = -((R ⊗ₖ Gm) * ((1 : Matrix κ κ ℤ) ⊗ₖ Lm))
      rw [kron_mul, kron_mul, Matrix.mul_one, Matrix.one_mul, LG, kron_neg_right]
    · exact absurd rfl hpq
    · show ((1 : Matrix κ κ ℤ) ⊗ₖ Lm) * (L q ⊗ₖ Km) = -((L q ⊗ₖ Km) * ((1 : Matrix κ κ ℤ) ⊗ₖ Lm))
      rw [kron_mul, kron_mul, Matrix.mul_one, Matrix.one_mul, KL, kron_neg_right, neg_neg]
    · show (L p ⊗ₖ Km) * (R ⊗ₖ Gm) = -((R ⊗ₖ Gm) * (L p ⊗ₖ Km))
      rw [kron_mul, kron_mul, hR.comm p, KG, kron_neg_right]
    · show (L p ⊗ₖ Km) * ((1 : Matrix κ κ ℤ) ⊗ₖ Lm) = -(((1 : Matrix κ κ ℤ) ⊗ₖ Lm) * (L p ⊗ₖ Km))
      rw [kron_mul, kron_mul, Matrix.mul_one, Matrix.one_mul, KL, kron_neg_right]
    · have hpq' : p ≠ q := fun h => hpq (by rw [h])
      show (L p ⊗ₖ Km) * (L q ⊗ₖ Km) = -((L q ⊗ₖ Km) * (L p ⊗ₖ Km))
      rw [kron_mul, kron_mul, hL.ac p q hpq', kron_neg_left]
  · rintro (_ | _ | p)
    · show (R ⊗ₖ Gm) * (R ⊗ₖ Gm) = -((1 : ℤ) • (1 : Matrix (κ × Fin 2) (κ × Fin 2) ℤ))
      rw [kron_mul, hR.sq, Gm_sq, kron_neg_left, one_kronecker_one, one_smul]
    · show ((1 : Matrix κ κ ℤ) ⊗ₖ Lm) * ((1 : Matrix κ κ ℤ) ⊗ₖ Lm) =
        -((1 : ℤ) • (1 : Matrix (κ × Fin 2) (κ × Fin 2) ℤ))
      rw [kron_mul, Lm_sq, Matrix.mul_one, kron_neg_right, one_kronecker_one, one_smul]
    · show (L p ⊗ₖ Km) * (L p ⊗ₖ Km) = -(s p • (1 : Matrix (κ × Fin 2) (κ × Fin 2) ℤ))
      rw [kron_mul, hL.sq p, Km_sq, kron_neg_left, smul_kronecker, one_kronecker_one]
  · rintro (_ | _ | p) (_ | _ | q) hpq
    · exact absurd rfl hpq
    · exact kron_disj (Or.inl (fun i j => (one_disj hR.sk i j).symm))
    · exact kron_disj (Or.inr (fun a b => (KG_disj a b).symm))
    · exact kron_disj (Or.inl (one_disj hR.sk))
    · exact absurd rfl hpq
    · exact kron_disj (Or.inr (fun a b => (KL_disj a b).symm))
    · exact kron_disj (Or.inr KG_disj)
    · exact kron_disj (Or.inr KL_disj)
    · have hpq' : p ≠ q := fun h => hpq (by rw [h])
      exact kron_disj (Or.inl (hL.dd p q hpq'))

theorem isR_dbl {L : τ → Matrix κ κ ℤ} {R : Matrix κ κ ℤ} (hR : IsR L R) :
    IsR (dbl L R) (R ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ)) := by
  refine ⟨kron_ent hR.ent one2_ent, ?_, ?_, ?_⟩
  · rw [kron_tr, hR.sk, transpose_one, kron_neg_left]
  · rw [kron_mul, hR.sq, Matrix.mul_one, kron_neg_left, one_kronecker_one]
  · rintro (_ | _ | p)
    · show (R ⊗ₖ 1) * (R ⊗ₖ Gm) = (R ⊗ₖ Gm) * (R ⊗ₖ 1)
      rw [kron_mul, kron_mul, Matrix.mul_one, Matrix.one_mul]
    · show (R ⊗ₖ 1) * ((1 : Matrix κ κ ℤ) ⊗ₖ Lm) = ((1 : Matrix κ κ ℤ) ⊗ₖ Lm) * (R ⊗ₖ 1)
      rw [kron_mul, kron_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    · show (R ⊗ₖ 1) * (L p ⊗ₖ Km) = (L p ⊗ₖ Km) * (R ⊗ₖ 1)
      rw [kron_mul, kron_mul, hR.comm p, Matrix.mul_one, Matrix.one_mul]

end Double

/-! ### From a list to `IsFamily53` -/

section Assemble

variable {κ τ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ} (e : κ ≃ Fin n)

lemma ri_apply (X : Matrix κ κ ℤ) (i j : Fin n) : reindex e e X i j = X (e.symm i) (e.symm j) :=
  rfl

lemma ri_mul (X Y : Matrix κ κ ℤ) : reindex e e X * reindex e e Y = reindex e e (X * Y) := by
  simp only [reindex_apply]
  exact submatrix_mul_equiv X Y e.symm e.symm e.symm

lemma ri_neg (X : Matrix κ κ ℤ) : reindex e e (-X) = -reindex e e X := by
  ext i j; simp [ri_apply]

lemma ri_smul (c : ℤ) (X : Matrix κ κ ℤ) : reindex e e (c • X) = c • reindex e e X := by
  ext i j; rw [ri_apply, Matrix.smul_apply, Matrix.smul_apply, ri_apply]

lemma ri_one : reindex e e (1 : Matrix κ κ ℤ) = 1 := by
  simp [reindex_apply]

lemma ri_tr (X : Matrix κ κ ℤ) : (reindex e e X)ᵀ = reindex e e Xᵀ := transpose_reindex _ _ _

theorem isFamily53_of_list {L : τ → Matrix κ κ ℤ} {s : τ → ℤ} (hL : IsList L s)
    (f : Fin 7 → τ) (hf : ∀ p q, p ≠ q → f p ≠ f q)
    (hs : ∀ p, s (f p) = (![1, 1, 1, 1, 1, 1, 2, 3] : Fin 8 → ℤ) p.succ) :
    IsFamily53 (reindex e e (L (f 0))) (reindex e e (L (f 1))) (reindex e e (L (f 2)))
      (reindex e e (L (f 3))) (reindex e e (L (f 4))) (reindex e e (L (f 5)))
      (reindex e e (L (f 6))) := by
  let N : Fin 8 → Matrix (Fin n) (Fin n) ℤ := Fin.cons 1 (fun p => reindex e e (L (f p)))
  have hN : ∀ p : Fin 7, N p.succ = reindex e e (L (f p)) := fun p => Fin.cons_succ _ _ _
  have hN0 : N 0 = 1 := Fin.cons_zero _ _
  have h := isFamily53_of_normal N ?_ ?_ hN0 ?_ ?_ ?_
  · exact h
  · intro p i j
    induction p using Fin.cases with
    | zero => rw [hN0]; exact one_ent i j
    | succ p => rw [hN, ri_apply]; exact hL.ent _ _ _
  · intro p q hpq i j
    induction p using Fin.cases with
    | zero =>
      induction q using Fin.cases with
      | zero => exact absurd rfl hpq
      | succ q =>
        rw [hN0, hN]
        exact one_disj (by rw [ri_tr, hL.sk, ri_neg]) i j
    | succ p =>
      induction q using Fin.cases with
      | zero =>
        rw [hN0, hN]
        exact (one_disj (by rw [ri_tr, hL.sk, ri_neg]) i j).symm
      | succ q =>
        rw [hN, hN, ri_apply, ri_apply]
        exact hL.dd _ _ (hf p q (fun h => hpq (by rw [h]))) _ _
  · intro p hp
    induction p using Fin.cases with
    | zero => exact absurd rfl hp
    | succ p => rw [hN, ri_tr, hL.sk, ri_neg]
  · intro p q hp hq hpq
    induction p using Fin.cases with
    | zero => exact absurd rfl hp
    | succ p =>
      induction q using Fin.cases with
      | zero => exact absurd rfl hq
      | succ q =>
        rw [hN, hN, ri_mul, ri_mul, hL.ac _ _ (hf p q (fun h => hpq (by rw [h]))), ri_neg]
  · intro p hp
    induction p using Fin.cases with
    | zero => exact absurd rfl hp
    | succ p => rw [hN, ri_mul, hL.sq, ri_neg, ri_smul, ri_one, hs p]

end Assemble

/-! ### The 3-list of order 8 and the matrix `R` -/

/-- the signed permutation matrix of order 8 with row `j` equal to `s j` times the unit row
`p j` -/
def spm (p : Fin 8 → Fin 8) (s : Fin 8 → ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun j k => if k = p j then s j else 0

lemma spm_apply (p : Fin 8 → Fin 8) (s : Fin 8 → ℤ) (j k : Fin 8) :
    spm p s j k = if k = p j then s j else 0 := rfl

lemma spm_mul (p q : Fin 8 → Fin 8) (s t : Fin 8 → ℤ) :
    spm p s * spm q t = spm (fun j => q (p j)) (fun j => s j * t (p j)) := by
  ext j k
  rw [mul_apply, Finset.sum_eq_single (p j)]
  · simp only [spm_apply, if_true]
    split_ifs <;> simp
  · intro m _ hm
    rw [spm_apply, if_neg hm, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma spm_neg (p : Fin 8 → Fin 8) (s : Fin 8 → ℤ) : -spm p s = spm p (fun j => -s j) := by
  ext j k
  simp only [Matrix.neg_apply, spm_apply]
  split_ifs <;> simp

lemma spm_one : (1 : Matrix (Fin 8) (Fin 8) ℤ) = spm (fun j => j) (fun _ => 1) := by
  ext j k
  rw [one_apply, spm_apply]
  by_cases h : j = k
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma spm_transpose (p : Fin 8 → Fin 8) (s : Fin 8 → ℤ) (hp : ∀ j, p (p j) = j) :
    (spm p s)ᵀ = spm p (fun j => s (p j)) := by
  ext j k
  rw [transpose_apply, spm_apply, spm_apply]
  by_cases h : k = p j
  · subst h; rw [if_pos (hp j).symm, if_pos rfl]
  · have h' : j ≠ p k := fun h' => h (by rw [h', hp])
    rw [if_neg h', if_neg h]

lemma spm_congr {p p' : Fin 8 → Fin 8} {s s' : Fin 8 → ℤ} (hp : ∀ j, p j = p' j)
    (hs : ∀ j, s j = s' j) : spm p s = spm p' s' := by
  rw [funext hp, funext hs]

/-- the permutations of `ω₁, ..., ω₇` (`ω₁ = L ⊗ G ⊗ I₂`, ..., `ω₇ = L ⊗ L ⊗ L`) -/
def P : Fin 7 → Fin 8 → Fin 8 :=
  ![![6, 7, 4, 5, 2, 3, 0, 1],
    ![4, 5, 6, 7, 0, 1, 2, 3],
    ![3, 2, 1, 0, 7, 6, 5, 4],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![5, 4, 7, 6, 1, 0, 3, 2],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![7, 6, 5, 4, 3, 2, 1, 0]]

/-- the signs of `ω₁, ..., ω₇` -/
def S : Fin 7 → Fin 8 → ℤ :=
  ![![1, 1, 1, 1, -1, -1, -1, -1],
    ![1, 1, -1, -1, -1, -1, 1, 1],
    ![1, 1, -1, -1, 1, 1, -1, -1],
    ![1, -1, -1, 1, 1, -1, -1, 1],
    ![1, -1, 1, -1, 1, -1, 1, -1],
    ![1, -1, 1, -1, -1, 1, -1, 1],
    ![1, -1, -1, 1, -1, 1, 1, -1]]

/-- the permutation of `R = L ⊗ I₂ ⊗ Δ₁ - K ⊗ L ⊗ Δ₂` -/
def PR : Fin 8 → Fin 8 := ![4, 3, 6, 1, 0, 7, 2, 5]

/-- the signs of `R` -/
def SR : Fin 8 → ℤ := ![1, -1, 1, 1, -1, 1, -1, -1]

lemma P_inv : ∀ a j, P a (P a j) = j := by decide
lemma S_skew : ∀ a j, S a (P a j) = -S a j := by decide
lemma S_sq : ∀ a j, S a j * S a (P a j) = -1 := by decide
lemma P_comm : ∀ a b j, P b (P a j) = P a (P b j) := by decide
lemma S_anti : ∀ a b, a ≠ b → ∀ j, S a j * S b (P a j) = -(S b j * S a (P b j)) := by decide
lemma S_pm : ∀ a j, S a j = 1 ∨ S a j = -1 := by decide
lemma PR_inv : ∀ j, PR (PR j) = j := by decide
lemma SR_skew : ∀ j, SR (PR j) = -SR j := by decide
lemma SR_sq : ∀ j, SR j * SR (PR j) = -1 := by decide
lemma SR_pm : ∀ j, SR j = 1 ∨ SR j = -1 := by decide

/-- `R ω_a = ω_b R` -/
lemma R_conj : ∀ ab ∈ ([(0, 0), (1, 1), (2, 4), (4, 2), (3, 3), (5, 6), (6, 5)] : List (Fin 7 × Fin 7)),
    ∀ j, P ab.1 (PR j) = PR (P ab.2 j) ∧ SR j * S ab.1 (PR j) = S ab.2 j * SR (P ab.2 j) := by
  decide

/-- `ω_{a+1}` -/
def Om (a : Fin 7) : Matrix (Fin 8) (Fin 8) ℤ := spm (P a) (S a)

/-- `R` -/
def Rm : Matrix (Fin 8) (Fin 8) ℤ := spm PR SR

lemma Om_skew (a : Fin 7) : (Om a)ᵀ = -Om a := by
  unfold Om
  rw [spm_transpose _ _ (P_inv a), spm_neg]
  exact spm_congr (fun _ => rfl) (fun j => S_skew a j)

lemma Om_sq (a : Fin 7) : Om a * Om a = -1 := by
  unfold Om
  rw [spm_mul, spm_one, spm_neg]
  exact spm_congr (fun j => P_inv a j) (fun j => S_sq a j)

lemma Om_anti (a b : Fin 7) (h : a ≠ b) : Om a * Om b = -(Om b * Om a) := by
  unfold Om
  rw [spm_mul, spm_mul, spm_neg]
  exact spm_congr (fun j => P_comm a b j) (fun j => S_anti a b h j)

lemma R_comm (a b : Fin 7) (h : (a, b) ∈ ([(0, 0), (1, 1), (2, 4), (4, 2), (3, 3), (5, 6), (6, 5)] :
    List (Fin 7 × Fin 7))) : Rm * Om a = Om b * Rm := by
  unfold Rm Om
  rw [spm_mul, spm_mul]
  exact spm_congr (fun j => (R_conj _ h j).1) (fun j => (R_conj _ h j).2)

lemma spm_ent {p : Fin 8 → Fin 8} {s : Fin 8 → ℤ} (hs : ∀ j, s j = 1 ∨ s j = -1) (i j : Fin 8) :
    spm p s i j = 0 ∨ spm p s i j = 1 ∨ spm p s i j = -1 := by
  rw [spm_apply]
  split_ifs
  · rcases hs i with h | h <;> simp [h]
  · left; rfl

/-- the column maps: the identity and the seven permutations -/
def col : Fin 8 → Fin 8 → Fin 8 := Fin.cons (fun j => j) P

lemma col_ne : ∀ c c', c ≠ c' → ∀ j, col c j ≠ col c' j := by decide

lemma Om_supp (a : Fin 7) {i j : Fin 8} (h : Om a i j ≠ 0) : j = col a.succ i := by
  unfold Om at h
  rw [spm_apply] at h
  split_ifs at h with hj
  · exact hj
  · exact absurd rfl h

lemma disj_of_cols {X Y : Matrix (Fin 8) (Fin 8) ℤ} {GX GY : Finset (Fin 8)}
    (hX : ∀ i j, X i j ≠ 0 → ∃ c ∈ GX, j = col c i) (hY : ∀ i j, Y i j ≠ 0 → ∃ c ∈ GY, j = col c i)
    (hG : Disjoint GX GY) : ∀ i j, X i j = 0 ∨ Y i j = 0 := by
  intro i j
  by_contra h
  rw [not_or] at h
  obtain ⟨c, hc, hcj⟩ := hX i j h.1
  obtain ⟨c', hc', hc'j⟩ := hY i j h.2
  have hne : c ≠ c' := fun he => Finset.disjoint_left.mp hG hc (he ▸ hc')
  exact col_ne c c' hne i (hcj ▸ hc'j)

lemma suppA (a : Fin 7) : ∀ i j, Om a i j ≠ 0 → ∃ c ∈ ({a.succ} : Finset (Fin 8)),
    j = col c i :=
  fun _ _ h => ⟨a.succ, Finset.mem_singleton_self _, Om_supp a h⟩

/-- `B = ω₃ + ω₅` -/
def Bm : Matrix (Fin 8) (Fin 8) ℤ := Om 2 + Om 4
/-- `C = ω₄ + ω₆ + ω₇` -/
def Cm : Matrix (Fin 8) (Fin 8) ℤ := Om 3 + Om 5 + Om 6

lemma suppB : ∀ i j, Bm i j ≠ 0 → ∃ c ∈ ({3, 5} : Finset (Fin 8)), j = col c i := by
  intro i j h
  rw [Bm, Matrix.add_apply] at h
  by_cases h3 : Om 2 i j = 0
  · rw [h3, zero_add] at h
    exact ⟨5, by decide, Om_supp 4 h⟩
  · exact ⟨3, by decide, Om_supp 2 h3⟩

lemma suppC : ∀ i j, Cm i j ≠ 0 → ∃ c ∈ ({4, 6, 7} : Finset (Fin 8)), j = col c i := by
  intro i j h
  rw [Cm, Matrix.add_apply, Matrix.add_apply] at h
  by_cases h4 : Om 3 i j = 0
  · by_cases h6 : Om 5 i j = 0
    · rw [h4, h6, zero_add, zero_add] at h
      exact ⟨7, by decide, Om_supp 6 h⟩
    · exact ⟨6, by decide, Om_supp 5 h6⟩
  · exact ⟨4, by decide, Om_supp 3 h4⟩

lemma Om_ent (a : Fin 7) (i j : Fin 8) : Om a i j = 0 ∨ Om a i j = 1 ∨ Om a i j = -1 :=
  spm_ent (S_pm a) i j

lemma Bm_ent (i j : Fin 8) : Bm i j = 0 ∨ Bm i j = 1 ∨ Bm i j = -1 := by
  rw [Bm, Matrix.add_apply]
  exact Example.ent_add2 (Om_ent 2 i j) (Om_ent 4 i j)
    (disj_of_cols (suppA 2) (suppA 4) (by decide) i j)

lemma Cm_ent (i j : Fin 8) : Cm i j = 0 ∨ Cm i j = 1 ∨ Cm i j = -1 := by
  rw [Cm, Matrix.add_apply, Matrix.add_apply]
  refine Example.ent_add2 (Example.ent_add2 (Om_ent 3 i j) (Om_ent 5 i j)
    (disj_of_cols (suppA 3) (suppA 5) (by decide) i j)) (Om_ent 6 i j) ?_
  have h46 := disj_of_cols (suppA 3) (suppA 6) (by decide) i j
  have h56 := disj_of_cols (suppA 5) (suppA 6) (by decide) i j
  rcases h46 with h | h
  · rcases h56 with h' | h'
    · left; rw [h, h', add_zero]
    · right; exact h'
  · right; exact h

lemma Bm_skew : Bmᵀ = -Bm := by rw [Bm, transpose_add, Om_skew, Om_skew, neg_add]
lemma Cm_skew : Cmᵀ = -Cm := by
  rw [Cm, transpose_add, transpose_add, Om_skew, Om_skew, Om_skew, neg_add, neg_add]

lemma anti_iB (i : Fin 7) (h2 : i ≠ 2) (h4 : i ≠ 4) : Om i * Bm = -(Bm * Om i) :=
  Example.anti_add2 (Om_anti i 2 h2) (Om_anti i 4 h4)

lemma anti_iC (i : Fin 7) (h3 : i ≠ 3) (h5 : i ≠ 5) (h6 : i ≠ 6) : Om i * Cm = -(Cm * Om i) :=
  Example.anti_add3 (Om_anti i 3 h3) (Om_anti i 5 h5) (Om_anti i 6 h6)

lemma anti_BC : Bm * Cm = -(Cm * Bm) :=
  Example.anti_add_left (anti_iC 2 (by decide) (by decide) (by decide))
    (anti_iC 4 (by decide) (by decide) (by decide))

lemma sqB : Bm * Bm = -((2 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)) :=
  Example.sq_add2 (Om_sq 2) (Om_sq 4) (Om_anti 2 4 (by decide))

lemma sqC : Cm * Cm = -((3 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)) :=
  Example.sq_add3 (Om_sq 3) (Om_sq 5) (Om_sq 6) (Om_anti 3 5 (by decide)) (Om_anti 3 6 (by decide))
    (Om_anti 5 6 (by decide))

/-- the 3-list `ω₁, ω₂, B, C` of order 8 -/
def L0 : Fin 4 → Matrix (Fin 8) (Fin 8) ℤ := ![Om 0, Om 1, Bm, Cm]

/-- its weights -/
def s0 : Fin 4 → ℤ := ![1, 1, 2, 3]

lemma sq1 (a : Fin 7) : Om a * Om a = -((1 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)) := by
  rw [Om_sq, one_smul]

theorem isList_L0 : IsList L0 s0 := by
  have r : ∀ {X Y : Matrix (Fin 8) (Fin 8) ℤ}, X * Y = -(Y * X) → Y * X = -(X * Y) :=
    fun h => Example.anti_symm' h
  have sw : ∀ {X Y : Matrix (Fin 8) (Fin 8) ℤ}, (∀ i j, X i j = 0 ∨ Y i j = 0) →
      ∀ i j, Y i j = 0 ∨ X i j = 0 := fun h i j => (h i j).symm
  have a01 := Om_anti 0 1 (by decide)
  have a0B := anti_iB 0 (by decide) (by decide)
  have a0C := anti_iC 0 (by decide) (by decide) (by decide)
  have a1B := anti_iB 1 (by decide) (by decide)
  have a1C := anti_iC 1 (by decide) (by decide) (by decide)
  have d01 := disj_of_cols (suppA 0) (suppA 1) (by decide)
  have d0B := disj_of_cols (suppA 0) suppB (by decide)
  have d0C := disj_of_cols (suppA 0) suppC (by decide)
  have d1B := disj_of_cols (suppA 1) suppB (by decide)
  have d1C := disj_of_cols (suppA 1) suppC (by decide)
  have dBC := disj_of_cols suppB suppC (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p; fin_cases p
    · exact Om_ent 0
    · exact Om_ent 1
    · exact Bm_ent
    · exact Cm_ent
  · intro p; fin_cases p
    · exact Om_skew 0
    · exact Om_skew 1
    · exact Bm_skew
    · exact Cm_skew
  · intro p q hpq
    fin_cases p <;> fin_cases q
    · exact absurd rfl hpq
    · exact a01
    · exact a0B
    · exact a0C
    · exact r a01
    · exact absurd rfl hpq
    · exact a1B
    · exact a1C
    · exact r a0B
    · exact r a1B
    · exact absurd rfl hpq
    · exact anti_BC
    · exact r a0C
    · exact r a1C
    · exact r anti_BC
    · exact absurd rfl hpq
  · intro p; fin_cases p
    · exact sq1 0
    · exact sq1 1
    · exact sqB
    · exact sqC
  · intro p q hpq
    fin_cases p <;> fin_cases q
    · exact absurd rfl hpq
    · exact d01
    · exact d0B
    · exact d0C
    · exact sw d01
    · exact absurd rfl hpq
    · exact d1B
    · exact d1C
    · exact sw d0B
    · exact sw d1B
    · exact absurd rfl hpq
    · exact dBC
    · exact sw d0C
    · exact sw d1C
    · exact sw dBC
    · exact absurd rfl hpq

theorem isR_L0 : IsR L0 Rm := by
  refine ⟨spm_ent SR_pm, ?_, ?_, ?_⟩
  · unfold Rm
    rw [spm_transpose _ _ PR_inv, spm_neg]
    exact spm_congr (fun _ => rfl) SR_skew
  · unfold Rm
    rw [spm_mul, spm_one, spm_neg]
    exact spm_congr PR_inv SR_sq
  · intro p; fin_cases p
    · exact R_comm 0 0 (by decide)
    · exact R_comm 1 1 (by decide)
    · show Rm * (Om 2 + Om 4) = (Om 2 + Om 4) * Rm
      rw [Matrix.mul_add, Matrix.add_mul, R_comm 2 4 (by decide), R_comm 4 2 (by decide), add_comm]
    · show Rm * (Om 3 + Om 5 + Om 6) = (Om 3 + Om 5 + Om 6) * Rm
      rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, R_comm 3 3 (by decide),
        R_comm 5 6 (by decide), R_comm 6 5 (by decide)]
      abel

/-! ### The (5,3)-family of order 32 -/

/-- the 5-list of order 16 -/
def L1 := dbl L0 Rm
/-- the 7-list of order 32 -/
def L2 := dbl L1 (Rm ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ))

theorem isList_L2 : IsList L2 (dblw (dblw s0)) :=
  isList_dbl (isList_dbl isList_L0 isR_L0) (isR_dbl isR_L0)

/-- the coordinates `(Fin 8 × Fin 2) × Fin 2` as `Fin 32` -/
def e32 : (Fin 8 × Fin 2) × Fin 2 ≃ Fin 32 :=
  ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin 2))).trans finProdFinEquiv).trans
    (finCongr (by norm_num))

/-- the chosen matrices: `A₁ = ω₁ ⊗ K ⊗ K`, `A₂ = ω₂ ⊗ K ⊗ K`, `A₃ = I ⊗ L ⊗ K`,
`A₄ = R ⊗ G ⊗ K`, `A₅ = I ⊗ L`, `B = B₀ ⊗ K ⊗ K`, `C = C₀ ⊗ K ⊗ K` -/
def sel : Fin 7 → Option (Option (Option (Option (Fin 4)))) :=
  ![some (some (some (some 0))), some (some (some (some 1))), some (some (some none)),
    some (some none), some none, some (some (some (some 2))), some (some (some (some 3)))]

lemma sel_inj : ∀ p q, p ≠ q → sel p ≠ sel q := by decide

lemma sel_w : ∀ p, dblw (dblw s0) (sel p) = (![1, 1, 1, 1, 1, 1, 2, 3] : Fin 8 → ℤ) p.succ := by
  decide

/-- a (5,3)-family of order 32 -/
theorem isFamily53_example :
    IsFamily53 (reindex e32 e32 (L2 (sel 0))) (reindex e32 e32 (L2 (sel 1)))
      (reindex e32 e32 (L2 (sel 2))) (reindex e32 e32 (L2 (sel 3)))
      (reindex e32 e32 (L2 (sel 4))) (reindex e32 e32 (L2 (sel 5)))
      (reindex e32 e32 (L2 (sel 6))) :=
  isFamily53_of_list e32 isList_L2 sel sel_inj sel_w

theorem family53_nonvacuous :
    ∃ A₁ A₂ A₃ A₄ A₅ B C : Matrix (Fin 32) (Fin 32) ℤ, IsFamily53 A₁ A₂ A₃ A₄ A₅ B C :=
  ⟨_, _, _, _, _, _, _, isFamily53_example⟩

theorem od11111123_nonvacuous :
    ∃ M : Fin 8 → Matrix (Fin 32) (Fin 32) ℤ, IsCoeffOD11111123 M :=
  od_iff_family53.mpr family53_nonvacuous

end ExampleSix
end ODs
