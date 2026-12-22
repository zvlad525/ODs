import OD4.Cell.Bridge
import OD3.Rational.Kron

/-!
# Existence of `m`-lists of order `2 ^ (m / 2 + 2)`

* `base`: a 3-list of order 8 and the matrix `baseR` that commutes with it.
* `dbl`: the step from an `m`-list of order `n` with a commuting skew signed permutation matrix `R`
  to an `(m+2)`-list of order `2 n` with the commuting matrix `R ⊗ I`.
* `pull` (leave out some `A i`), `copies` (block diagonal copies), `reindex`.
* `exists_mlist`: an `m`-list on `Fin n`, `m = r + 1 ≥ 2`, for every `n` divisible by
  `2 ^ (m / 2 + 2)`.
-/

open Matrix Finset ODs
open scoped Kronecker

set_option linter.unusedSectionVars false

namespace OD4.Cell

/-! ## The list of order 8 -/

/-- the tables of the matrices `A 0`, `A 1` -/
def tA : Fin 2 → Fin 8 → Fin 8 → ℤ :=
  ![![![0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, -1, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 0, 0]],
   ![![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, -1, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1],
    ![-1, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0]]]

/-- the table of the matrix `B` -/
def tB : Fin 8 → Fin 8 → ℤ :=
  ![![0, 0, 0, 1, 0, 1, 0, 0],
    ![0, 0, 1, 0, -1, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 0, 1],
    ![-1, 0, 0, 0, 0, 0, -1, 0],
    ![0, 1, 0, 0, 0, 0, 0, 1],
    ![-1, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 0, -1, 0, 0],
    ![0, 0, -1, 0, -1, 0, 0, 0]]

/-- the table of the matrix `C` -/
def tC : Fin 8 → Fin 8 → ℤ :=
  ![![0, 1, 1, 0, 0, 0, 0, 1],
    ![-1, 0, 0, -1, 0, 0, -1, 0],
    ![-1, 0, 0, 1, 0, -1, 0, 0],
    ![0, 1, -1, 0, 1, 0, 0, 0],
    ![0, 0, 0, -1, 0, -1, 1, 0],
    ![0, 0, 1, 0, 1, 0, 0, -1],
    ![0, 1, 0, 0, -1, 0, 0, -1],
    ![-1, 0, 0, 0, 0, 1, 1, 0]]

/-- the table of the matrix `R` -/
def tR : Fin 8 → Fin 8 → ℤ :=
  ![![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, -1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -1, 0, 0]]

def baseA (i : Fin 2) : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of (tA i)
def baseB : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of tB
def baseC : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of tC
def baseR : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of tR

/-- a 3-list of order 8 -/
def base : MList (Fin 8) 2 where
  A := baseA
  B := baseB
  C := baseC
  entA := (by decide +kernel : ∀ i j k, tA i j k = 0 ∨ tA i j k = 1 ∨ tA i j k = -1)
  entB := (by decide +kernel : ∀ j k, tB j k = 0 ∨ tB j k = 1 ∨ tB j k = -1)
  entC := (by decide +kernel : ∀ j k, tC j k = 0 ∨ tC j k = 1 ∨ tC j k = -1)
  skA := by decide +kernel
  skB := by decide +kernel
  skC := by decide +kernel
  acAA := by decide +kernel
  acAB := by decide +kernel
  acAC := by decide +kernel
  acBC := by decide +kernel
  sqA := by decide +kernel
  sqB := by decide +kernel
  sqC := by decide +kernel
  dAA := (by decide +kernel : ∀ i l, i ≠ l → ∀ j k, tA i j k = 0 ∨ tA l j k = 0)
  dAB := (by decide +kernel : ∀ i j k, tA i j k = 0 ∨ tB j k = 0)
  dAC := (by decide +kernel : ∀ i j k, tA i j k = 0 ∨ tC j k = 0)
  dBC := (by decide +kernel : ∀ j k, tB j k = 0 ∨ tC j k = 0)

/-- `R` is a skew signed permutation matrix that commutes with the matrices of the list -/
structure IsDbl {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (F : MList ι r)
    (R : Matrix ι ι ℤ) : Prop where
  ent : Ent R
  skew : Rᵀ = -R
  sq : R * R = -1
  cA : ∀ i, R * F.A i = F.A i * R
  cB : R * F.B = F.B * R
  cC : R * F.C = F.C * R

lemma base_isDbl : IsDbl base baseR where
  ent := (by decide +kernel : ∀ j k, tR j k = 0 ∨ tR j k = 1 ∨ tR j k = -1)
  skew := by decide +kernel
  sq := by decide +kernel
  cA := (by decide +kernel : ∀ i, baseR * baseA i = baseA i * baseR)
  cB := (by decide +kernel : baseR * baseB = baseB * baseR)
  cC := (by decide +kernel : baseR * baseC = baseC * baseR)

/-! ## The step from `m` to `m + 2` -/

def tmG : Fin 2 → Fin 2 → ℤ := ![![0, 1], ![1, 0]]
def mG : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of tmG
def tmK : Fin 2 → Fin 2 → ℤ := ![![1, 0], ![0, -1]]
def mK : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of tmK
def tmL : Fin 2 → Fin 2 → ℤ := ![![0, 1], ![-1, 0]]
def mL : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of tmL

lemma mG_t : mGᵀ = mG := by decide
lemma mK_t : mKᵀ = mK := by decide
lemma mL_t : mLᵀ = -mL := by decide
lemma mG_sq : mG * mG = 1 := by decide
lemma mK_sq : mK * mK = 1 := by decide
lemma mL_sq : mL * mL = -1 := by decide
lemma mLK : mL * mK = -(mK * mL) := by decide
lemma mGK : mG * mK = -(mK * mG) := by decide
lemma mLG : mL * mG = -(mG * mL) := by decide
lemma mG_ent : Ent mG :=
  (by decide : ∀ j k, tmG j k = 0 ∨ tmG j k = 1 ∨ tmG j k = -1)
lemma mK_ent : Ent mK :=
  (by decide : ∀ j k, tmK j k = 0 ∨ tmK j k = 1 ∨ tmK j k = -1)
lemma mL_ent : Ent mL :=
  (by decide : ∀ j k, tmL j k = 0 ∨ tmL j k = 1 ∨ tmL j k = -1)
lemma mLK_disj : ∀ a b, mL a b = 0 ∨ mK a b = 0 :=
  (by decide : ∀ a b, tmL a b = 0 ∨ tmK a b = 0)
lemma mGK_disj : ∀ a b, mG a b = 0 ∨ mK a b = 0 :=
  (by decide : ∀ a b, tmG a b = 0 ∨ tmK a b = 0)

section Kr

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {X Y : Matrix ι ι ℤ} {U V : Matrix κ κ ℤ}

lemma kr_ent (hX : Ent X) (hU : Ent U) : Ent (X ⊗ₖ U) := fun p q => by
  rw [kroneckerMap_apply]; exact ent_mul (hX _ _) (hU _ _)

lemma kr_skew_left (hX : Xᵀ = -X) (hU : Uᵀ = U) : (X ⊗ₖ U)ᵀ = -(X ⊗ₖ U) := by
  rw [← kroneckerMap_transpose, hX, hU, OD3.neg_kron]

lemma kr_skew_right (hX : Xᵀ = X) (hU : Uᵀ = -U) : (X ⊗ₖ U)ᵀ = -(X ⊗ₖ U) := by
  rw [← kroneckerMap_transpose, hX, hU, OD3.kron_neg]

lemma kr_anti_left (hX : X * Y = -(Y * X)) (hU : U * V = V * U) :
    (X ⊗ₖ U) * (Y ⊗ₖ V) = -((Y ⊗ₖ V) * (X ⊗ₖ U)) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hX, hU, OD3.neg_kron]

lemma kr_anti_right (hX : X * Y = Y * X) (hU : U * V = -(V * U)) :
    (X ⊗ₖ U) * (Y ⊗ₖ V) = -((Y ⊗ₖ V) * (X ⊗ₖ U)) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hX, hU, OD3.kron_neg]

lemma kr_comm (hX : X * Y = Y * X) (hU : U * V = V * U) :
    (X ⊗ₖ U) * (Y ⊗ₖ V) = (Y ⊗ₖ V) * (X ⊗ₖ U) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hX, hU]

lemma kr_sq_one {c : ℤ} (hX : X * X = c • 1) (hU : U * U = 1) :
    (X ⊗ₖ U) * (X ⊗ₖ U) = c • 1 := by
  rw [← mul_kronecker_mul, hX, hU, smul_kronecker, one_kronecker_one]

lemma kr_disj_left (h : ∀ j k, X j k = 0 ∨ Y j k = 0) (p q : ι × κ) :
    (X ⊗ₖ U) p q = 0 ∨ (Y ⊗ₖ V) p q = 0 := by
  rw [kroneckerMap_apply, kroneckerMap_apply]
  rcases h p.1 q.1 with h | h
  · left; rw [h, zero_mul]
  · right; rw [h, zero_mul]

lemma kr_disj_right (h : ∀ j k, U j k = 0 ∨ V j k = 0) (p q : ι × κ) :
    (X ⊗ₖ U) p q = 0 ∨ (Y ⊗ₖ V) p q = 0 := by
  rw [kroneckerMap_apply, kroneckerMap_apply]
  rcases h p.2 q.2 with h | h
  · left; rw [h, mul_zero]
  · right; rw [h, mul_zero]

end Kr

section Dbl

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

lemma ent_one : Ent (1 : Matrix ι ι ℤ) := by
  intro j k; rw [one_apply]; split_ifs <;> simp

lemma smul_neg_one : (-1 : ℤ) • (1 : Matrix ι ι ℤ) = -1 := by simp

lemma anti_swap {X Y : Matrix ι ι ℤ} (h : X * Y = -(Y * X)) : Y * X = -(X * Y) := by
  rw [h, neg_neg]

/-- the matrices `I ⊗ L`, `R ⊗ G`, `A i ⊗ K` -/
def dblA (F : MList ι r) (R : Matrix ι ι ℤ) :
    Fin (r + 2) → Matrix (ι × Fin 2) (ι × Fin 2) ℤ :=
  Fin.cons ((1 : Matrix ι ι ℤ) ⊗ₖ mL)
    (Fin.cons (R ⊗ₖ mG) (fun i => F.A i ⊗ₖ mK) :
      Fin (r + 1) → Matrix (ι × Fin 2) (ι × Fin 2) ℤ)

lemma dblA_zero (F : MList ι r) (R : Matrix ι ι ℤ) : dblA F R 0 = (1 : Matrix ι ι ℤ) ⊗ₖ mL := rfl
lemma dblA_one (F : MList ι r) (R : Matrix ι ι ℤ) : dblA F R (Fin.succ 0) = R ⊗ₖ mG := rfl
lemma dblA_succ (F : MList ι r) (R : Matrix ι ι ℤ) (i : Fin r) :
    dblA F R i.succ.succ = F.A i ⊗ₖ mK := rfl

/-- a statement about all matrices `dblA F R p` -/
lemma dblA_forall {F : MList ι r} {R : Matrix ι ι ℤ}
    {P : Matrix (ι × Fin 2) (ι × Fin 2) ℤ → Prop} (h0 : P ((1 : Matrix ι ι ℤ) ⊗ₖ mL))
    (h1 : P (R ⊗ₖ mG)) (h2 : ∀ i, P (F.A i ⊗ₖ mK)) (p : Fin (r + 2)) : P (dblA F R p) := by
  refine Fin.cases ?_ (fun p => Fin.cases ?_ (fun i => ?_) p) p
  · exact h0
  · exact h1
  · exact h2 i

/-- a symmetric statement about all pairs of different matrices `dblA F R p`, `dblA F R q` -/
lemma dblA_pairs {F : MList ι r} {R : Matrix ι ι ℤ}
    {P : Matrix (ι × Fin 2) (ι × Fin 2) ℤ → Matrix (ι × Fin 2) (ι × Fin 2) ℤ → Prop}
    (hs : ∀ X Y, P X Y → P Y X) (h01 : P ((1 : Matrix ι ι ℤ) ⊗ₖ mL) (R ⊗ₖ mG))
    (h02 : ∀ i, P ((1 : Matrix ι ι ℤ) ⊗ₖ mL) (F.A i ⊗ₖ mK))
    (h12 : ∀ i, P (R ⊗ₖ mG) (F.A i ⊗ₖ mK))
    (h22 : ∀ i l, i ≠ l → P (F.A i ⊗ₖ mK) (F.A l ⊗ₖ mK)) (p q : Fin (r + 2)) (hpq : p ≠ q) :
    P (dblA F R p) (dblA F R q) := by
  revert hpq
  refine Fin.cases ?_ (fun p => Fin.cases ?_ (fun i => ?_) p) p <;>
    refine Fin.cases ?_ (fun q => Fin.cases ?_ (fun l => ?_) q) q <;> intro hpq
  · exact absurd rfl hpq
  · exact h01
  · exact h02 l
  · exact hs _ _ h01
  · exact absurd rfl hpq
  · exact h12 l
  · exact hs _ _ (h02 i)
  · exact hs _ _ (h12 i)
  · exact h22 i l (fun e => hpq (by rw [e]))

/-- the step from `m` to `m + 2` -/
def dbl (F : MList ι r) (R : Matrix ι ι ℤ) (h : IsDbl F R) : MList (ι × Fin 2) (r + 2) where
  A := dblA F R
  B := F.B ⊗ₖ mK
  C := F.C ⊗ₖ mK
  entA := dblA_forall (kr_ent ent_one mL_ent) (kr_ent h.ent mG_ent)
    (fun i => kr_ent (F.entA i) mK_ent)
  entB := kr_ent F.entB mK_ent
  entC := kr_ent F.entC mK_ent
  skA := dblA_forall (P := fun X => Xᵀ = -X) (kr_skew_right transpose_one mL_t)
    (kr_skew_left h.skew mG_t) (fun i => kr_skew_left (F.skA i) mK_t)
  skB := kr_skew_left F.skB mK_t
  skC := kr_skew_left F.skC mK_t
  acAA := dblA_pairs (P := fun X Y => X * Y = -(Y * X)) (fun _ _ => anti_swap)
    (kr_anti_right (by rw [Matrix.one_mul, Matrix.mul_one]) mLG)
    (fun i => kr_anti_right (by rw [Matrix.one_mul, Matrix.mul_one]) mLK)
    (fun i => kr_anti_right (h.cA i) mGK) (fun i l hil => kr_anti_left (F.acAA i l hil) rfl)
  acAB := dblA_forall (P := fun X => X * (F.B ⊗ₖ mK) = -((F.B ⊗ₖ mK) * X))
    (kr_anti_right (by rw [Matrix.one_mul, Matrix.mul_one]) mLK) (kr_anti_right h.cB mGK)
    (fun i => kr_anti_left (F.acAB i) rfl)
  acAC := dblA_forall (P := fun X => X * (F.C ⊗ₖ mK) = -((F.C ⊗ₖ mK) * X))
    (kr_anti_right (by rw [Matrix.one_mul, Matrix.mul_one]) mLK) (kr_anti_right h.cC mGK)
    (fun i => kr_anti_left (F.acAC i) rfl)
  acBC := kr_anti_left F.acBC rfl
  sqA := dblA_forall (P := fun X => X * X = -1)
    (by rw [← mul_kronecker_mul, mL_sq, Matrix.one_mul, OD3.kron_neg, one_kronecker_one])
    (by rw [← mul_kronecker_mul, h.sq, mG_sq, OD3.neg_kron, one_kronecker_one])
    (fun i => by rw [← mul_kronecker_mul, F.sqA i, mK_sq, OD3.neg_kron, one_kronecker_one])
  sqB := kr_sq_one F.sqB mK_sq
  sqC := kr_sq_one F.sqC mK_sq
  dAA := dblA_pairs (P := fun X Y => ∀ j k, X j k = 0 ∨ Y j k = 0)
    (fun _ _ hXY j k => (hXY j k).symm)
    (kr_disj_left fun j k => by
      by_cases hjk : j = k
      · subst hjk; exact Or.inr (skew_diag h.skew j)
      · exact Or.inl (one_apply_ne hjk))
    (fun i => kr_disj_right mLK_disj) (fun i => kr_disj_right mGK_disj)
    (fun i l hil => kr_disj_left (F.dAA i l hil))
  dAB := dblA_forall (P := fun X => ∀ j k, X j k = 0 ∨ (F.B ⊗ₖ mK) j k = 0)
    (kr_disj_right mLK_disj) (kr_disj_right mGK_disj) (fun i => kr_disj_left (F.dAB i))
  dAC := dblA_forall (P := fun X => ∀ j k, X j k = 0 ∨ (F.C ⊗ₖ mK) j k = 0)
    (kr_disj_right mLK_disj) (kr_disj_right mGK_disj) (fun i => kr_disj_left (F.dAC i))
  dBC := kr_disj_left F.dBC

lemma dbl_isDbl (F : MList ι r) (R : Matrix ι ι ℤ) (h : IsDbl F R) :
    IsDbl (dbl F R h) (R ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ)) where
  ent := kr_ent h.ent ent_one
  skew := kr_skew_left h.skew transpose_one
  sq := by rw [← mul_kronecker_mul, h.sq, Matrix.one_mul, OD3.neg_kron, one_kronecker_one]
  cA := dblA_forall
    (P := fun X => (R ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ)) * X =
      X * (R ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ)))
    (kr_comm (by rw [Matrix.one_mul, Matrix.mul_one]) (by rw [Matrix.one_mul, Matrix.mul_one]))
    (kr_comm rfl (by rw [Matrix.one_mul, Matrix.mul_one]))
    (fun i => kr_comm (h.cA i) (by rw [Matrix.one_mul, Matrix.mul_one]))
  cB := kr_comm h.cB (by rw [Matrix.one_mul, Matrix.mul_one])
  cC := kr_comm h.cC (by rw [Matrix.one_mul, Matrix.mul_one])

/-! ## Leaving out matrices, copies, renumbering -/

/-- leave out some of the matrices `A i` -/
def pull (F : MList ι r) {r' : ℕ} (f : Fin r' → Fin r) (hf : Function.Injective f) :
    MList ι r' where
  A i := F.A (f i)
  B := F.B
  C := F.C
  entA _ := F.entA _
  entB := F.entB
  entC := F.entC
  skA _ := F.skA _
  skB := F.skB
  skC := F.skC
  acAA _ _ h := F.acAA _ _ (hf.ne h)
  acAB _ := F.acAB _
  acAC _ := F.acAC _
  acBC := F.acBC
  sqA _ := F.sqA _
  sqB := F.sqB
  sqC := F.sqC
  dAA _ _ h := F.dAA _ _ (hf.ne h)
  dAB _ := F.dAB _
  dAC _ := F.dAC _
  dBC := F.dBC

/-- block diagonal matrices made of `k` copies -/
def copies (F : MList ι r) (k : ℕ) : MList (ι × Fin k) r where
  A i := F.A i ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℤ)
  B := F.B ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℤ)
  C := F.C ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℤ)
  entA i := kr_ent (F.entA i) ent_one
  entB := kr_ent F.entB ent_one
  entC := kr_ent F.entC ent_one
  skA i := kr_skew_left (F.skA i) transpose_one
  skB := kr_skew_left F.skB transpose_one
  skC := kr_skew_left F.skC transpose_one
  acAA i l h := kr_anti_left (F.acAA i l h) rfl
  acAB i := kr_anti_left (F.acAB i) rfl
  acAC i := kr_anti_left (F.acAC i) rfl
  acBC := kr_anti_left F.acBC rfl
  sqA i := by rw [← mul_kronecker_mul, F.sqA i, Matrix.one_mul, OD3.neg_kron, one_kronecker_one]
  sqB := kr_sq_one F.sqB (Matrix.one_mul 1)
  sqC := kr_sq_one F.sqC (Matrix.one_mul 1)
  dAA i l h := kr_disj_left (F.dAA i l h)
  dAB i := kr_disj_left (F.dAB i)
  dAC i := kr_disj_left (F.dAC i)
  dBC := kr_disj_left F.dBC

/-- renumber the coordinates -/
def reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (F : MList ι r) (e : κ ≃ ι) : MList κ r where
  A i := (F.A i).submatrix e e
  B := F.B.submatrix e e
  C := F.C.submatrix e e
  entA i j k := F.entA i _ _
  entB j k := F.entB _ _
  entC j k := F.entC _ _
  skA i := by rw [transpose_submatrix, F.skA i]; rfl
  skB := by rw [transpose_submatrix, F.skB]; rfl
  skC := by rw [transpose_submatrix, F.skC]; rfl
  acAA i l h := by rw [submatrix_mul_equiv, submatrix_mul_equiv, F.acAA i l h]; rfl
  acAB i := by rw [submatrix_mul_equiv, submatrix_mul_equiv, F.acAB i]; rfl
  acAC i := by rw [submatrix_mul_equiv, submatrix_mul_equiv, F.acAC i]; rfl
  acBC := by rw [submatrix_mul_equiv, submatrix_mul_equiv, F.acBC]; rfl
  sqA i := by
    rw [submatrix_mul_equiv, F.sqA i, ← submatrix_one_equiv e]; rfl
  sqB := by
    rw [submatrix_mul_equiv, F.sqB, ← submatrix_one_equiv e]; rfl
  sqC := by
    rw [submatrix_mul_equiv, F.sqC, ← submatrix_one_equiv e]; rfl
  dAA i l h j k := F.dAA i l h _ _
  dAB i j k := F.dAB i _ _
  dAC i j k := F.dAC i _ _
  dBC j k := F.dBC _ _

end Dbl

/-! ## The lists -/

/-- for `m = 2 s + 3` an `m`-list of order `2 ^ (s + 3)` with a commuting matrix `R` -/
theorem exists_odd (s : ℕ) : ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (F : MList κ (2 * s + 2)) (R : Matrix κ κ ℤ), IsDbl F R ∧ Fintype.card κ = 2 ^ (s + 3) := by
  induction s with
  | zero => exact ⟨Fin 8, inferInstance, inferInstance, base, baseR, base_isDbl, by simp⟩
  | succ s ih =>
    obtain ⟨κ, i1, i2, F, R, h, hc⟩ := ih
    refine ⟨κ × Fin 2, inferInstance, inferInstance, dbl F R h, _, dbl_isDbl F R h, ?_⟩
    rw [Fintype.card_prod, hc, Fintype.card_fin]
    ring

/-- an `m`-list on `Fin n`, `m = r + 1 ≥ 2`, for every `n` divisible by `2 ^ (m / 2 + 2)` -/
theorem exists_mlist {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ^ ((r + 1) / 2 + 2) ∣ n) :
    Nonempty (MList (Fin n) r) := by
  obtain ⟨s, hs⟩ : ∃ s, r = 2 * s + 1 ∨ r = 2 * s + 2 := ⟨(r - 1) / 2, by omega⟩
  obtain ⟨k, rfl⟩ := hn
  obtain ⟨κ, i1, i2, F, R, -, hc⟩ := exists_odd s
  have hexp : (r + 1) / 2 + 2 = s + 3 := by omega
  have F' : MList κ r := pull F (fun i : Fin r => (⟨i, by omega⟩ : Fin (2 * s + 2)))
    (fun i j h => Fin.ext (by simpa using h))
  have hcard : Fintype.card (κ × Fin k) = 2 ^ ((r + 1) / 2 + 2) * k := by
    rw [Fintype.card_prod, hc, Fintype.card_fin, hexp]
  exact ⟨reindex (copies F' k) (Fintype.equivFinOfCardEq hcard).symm⟩

end OD4.Cell
