import OD4.EightTwo.Facts
import OD4.EightTwo.Double8
import OD3.Rational.OD
import OD4.EightTwo.Defs

/-!
# The design of order `96 v` from six frames and two commuting symmetric matrices of order `v`
-/

open Matrix OD3 OD3.Statement
open scoped Kronecker

namespace OD4.EightTwo

open OD4.FiveQ

/-! ## Block diagonal matrices -/

def bd (M : Fin 6 → Matrix (Fin 8) (Fin 8) ℤ) : Matrix Ix Ix ℤ :=
  Matrix.of fun x y => if x.1 = y.1 then M x.1 x.2 y.2 else 0

lemma diagF_eq (F : Fin 6 → Fin 7 → Matrix (Fin 8) (Fin 8) ℤ) (i : Fin 7) :
    diagF F i = bd (fun r => F r i) := rfl

lemma bd_transpose (M : Fin 6 → Matrix (Fin 8) (Fin 8) ℤ) : (bd M)ᵀ = bd (fun r => (M r)ᵀ) := by
  ext ⟨r, a⟩ ⟨t, b⟩
  show (if t = r then M t b a else 0) = if r = t then M r b a else 0
  by_cases h : r = t
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma bd_mul (M N : Fin 6 → Matrix (Fin 8) (Fin 8) ℤ) : bd M * bd N = bd (fun r => M r * N r) := by
  ext ⟨r, a⟩ ⟨t, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  show ∑ s, ∑ x, (if r = s then M r a x else 0) * (if s = t then N s x b else 0) =
    if r = t then (M r * N r) a b else 0
  rw [Finset.sum_eq_single r]
  · by_cases h : r = t
    · simp [h, Matrix.mul_apply]
    · simp [h]
  · intro s _ hs
    simp [Ne.symm hs]
  · simp

lemma bd_neg (M : Fin 6 → Matrix (Fin 8) (Fin 8) ℤ) : bd (fun r => -M r) = -bd M := by
  ext ⟨r, a⟩ ⟨t, b⟩
  show (if r = t then -M r a b else 0) = -(if r = t then M r a b else 0)
  split_ifs <;> simp

lemma bd_add (M N : Fin 6 → Matrix (Fin 8) (Fin 8) ℤ) : bd (fun r => M r + N r) = bd M + bd N := by
  ext ⟨r, a⟩ ⟨t, b⟩
  show (if r = t then M r a b + N r a b else 0) = (if r = t then M r a b else 0) + (if r = t then N r a b else 0)
  split_ifs <;> simp

lemma bd_one : bd (fun _ => 1) = 1 := by
  ext ⟨r, a⟩ ⟨t, b⟩
  show (if r = t then (1 : Matrix (Fin 8) (Fin 8) ℤ) a b else 0) = (1 : Matrix Ix Ix ℤ) (r, a) (t, b)
  by_cases h : r = t
  · subst h
    simp [one_apply, Prod.ext_iff]
  · rw [if_neg h, one_apply_ne (fun hc => h (congrArg Prod.fst hc))]

lemma bd_zero : bd (fun _ => 0) = 0 := by
  ext ⟨r, a⟩ ⟨t, b⟩
  show (if r = t then (0 : ℤ) else 0) = 0
  simp

/-! ## The general construction -/

/-- what the cells and the frames have to satisfy -/
structure Cells (H : Fin 6 → Fin 6 → Matrix (Fin 8) (Fin 8) ℤ) (c : Fin 6 → Fin 6 → Fin 6 → ℤ)
    (F : Fin 6 → Fin 7 → Matrix (Fin 8) (Fin 8) ℤ) : Prop where
  mul : ∀ r s t, H r s * (H t s)ᵀ = c r s t • H r t
  self : ∀ r, H r r = 1
  ent : ∀ r s a b, H r s a b = 0 ∨ H r s a b = 1 ∨ H r s a b = -1
  frame : ∀ r, GoodFrame (F r)
  comm : ∀ i r s, F r i * H r s = H r s * F s i

theorem glue {H c F} (C : Cells H c F) (α1 β1 α2 β2 : ℤ)
    (p11 : comp c pA1 pA1 = α1 • 1) (p11b : comp c pB1 pB1 = β1 • 1)
    (p11x : comp c pA1 pB1 + comp c pB1 pA1 = 0)
    (p22 : comp c pA2 pA2 = α2 • 1) (p22b : comp c pB2 pB2 = β2 • 1)
    (p22x : comp c pA2 pB2 + comp c pB2 pA2 = 0)
    (p12 : comp c pA1 pA2 + comp c pA2 pA1 = 0) (p12b : comp c pB1 pB2 + comp c pB2 pB1 = 0)
    (p12x : comp c pA1 pB2 + comp c pB2 pA1 + (comp c pB1 pA2 + comp c pA2 pB1) = 0)
    (v : ℕ) (a b : Matrix (Fin v) (Fin v) ℤ)
    (ha : ∀ i j, a i j = 0 ∨ a i j = 1 ∨ a i j = -1) (hb : ∀ i j, b i j = 0 ∨ b i j = 1 ∨ b i j = -1)
    (ha' : aᵀ = a) (hb' : bᵀ = b) (hab : a * b = b * a) (x y : ℤ)
    (hx : a * a = x ^ 2 • 1) (hy : b * b = y ^ 2 • 1) (w1 w2 : ℕ)
    (hw1 : (w1 : ℤ) = α1 * x ^ 2 + β1 * y ^ 2) (hw2 : (w2 : ℤ) = α2 * x ^ 2 + β2 * y ^ 2) :
    ∃ M : Fin 10 → Matrix (Fin (6 * 8 * v + 6 * 8 * v)) (Fin (6 * 8 * v + 6 * 8 * v)) ℤ,
      IsOD (6 * 8 * v + 6 * 8 * v) 10 (ty 0 w1 w2) M := by
  let e : Ix × Fin v ≃ Fin (6 * 8 * v) :=
    (finProdFinEquiv.prodCongr (Equiv.refl (Fin v))).trans finProdFinEquiv
  let K : Fin 2 → Matrix (Ix × Fin v) (Ix × Fin v) ℤ := ![Gm a b H pA1 pB1, Gm a b H pA2 pB2]
  let E : Fin 7 → Matrix (Ix × Fin v) (Ix × Fin v) ℤ := fun i => diagF F i ⊗ₖ 1
  let w : Fin 2 → ℕ := ![w1, w2]
  have one01 : ∀ i j : Fin v, (1 : Matrix (Fin v) (Fin v) ℤ) i j = 0 ∨
      (1 : Matrix (Fin v) (Fin v) ℤ) i j = 1 ∨ (1 : Matrix (Fin v) (Fin v) ℤ) i j = -1 := by
    intro i j; rw [one_apply]; split_ifs <;> simp
  -- the two matrices with the weights w1, w2
  have Kent : ∀ k i j, K k i j = 0 ∨ K k i j = 1 ∨ K k i j = -1 := by
    have gen : ∀ p q : Matrix (Fin 6) (Fin 6) ℤ, (∀ r s, p r s = 0 ∨ p r s = 1 ∨ p r s = -1) →
        (∀ r s, q r s = 0 ∨ q r s = 1 ∨ q r s = -1) → (∀ r s, p r s = 0 ∨ q r s = 0) →
        ∀ i j, Gm a b H p q i j = 0 ∨ Gm a b H p q i j = 1 ∨ Gm a b H p q i j = -1 := by
      rintro p q hp hq hpq ⟨⟨r, m⟩, k⟩ ⟨⟨s, n⟩, l⟩
      show p r s * H r s m n * a k l + q r s * H r s m n * b k l = 0 ∨
        p r s * H r s m n * a k l + q r s * H r s m n * b k l = 1 ∨
        p r s * H r s m n * a k l + q r s * H r s m n * b k l = -1
      rcases hpq r s with h | h
      · rw [h, zero_mul, zero_mul, zero_add]
        exact E01_mul (E01_mul (hq _ _) (C.ent _ _ _ _)) (hb _ _)
      · rw [h, zero_mul, zero_mul, add_zero]
        exact E01_mul (E01_mul (hp _ _) (C.ent _ _ _ _)) (ha _ _)
    intro k
    fin_cases k
    · exact gen _ _ (fun r s => (patterns r s).1) (fun r s => (patterns r s).2.1)
        (fun r s => (patterns r s).2.2.2.2.1)
    · exact gen _ _ (fun r s => (patterns r s).2.2.1) (fun r s => (patterns r s).2.2.2.1)
        (fun r s => (patterns r s).2.2.2.2.2.1)
  have Kdis : ∀ i j, K 0 i j = 0 ∨ K 1 i j = 0 := by
    rintro ⟨⟨r, m⟩, k⟩ ⟨⟨s, n⟩, l⟩
    have z : ∀ p q : Matrix (Fin 6) (Fin 6) ℤ, p r s = 0 → q r s = 0 →
        Gm a b H p q ((r, m), k) ((s, n), l) = 0 := by
      intro p q hp hq
      show p r s * H r s m n * a k l + q r s * H r s m n * b k l = 0
      simp [hp, hq]
    rcases (patterns r s).2.2.2.2.2.2 with h | h
    · exact Or.inl (z _ _ h.1 h.2)
    · exact Or.inr (z _ _ h.1 h.2)
  have orth : ∀ (p q : Matrix (Fin 6) (Fin 6) ℤ) (α β : ℤ) (wt : ℕ), comp c p p = α • 1 →
      comp c q q = β • 1 → comp c p q + comp c q p = 0 → (wt : ℤ) = α * x ^ 2 + β * y ^ 2 →
      Gm a b H p q * (Gm a b H p q)ᵀ = (wt : ℤ) • 1 := by
    intro p q α β wt h1 h2 h3 h4
    rw [Gm_mul a b C.mul ha' hb', ← hab, h1, h2, blk_scalar C.self, blk_scalar C.self]
    have h5 : blk H (comp c p q) ⊗ₖ (a * b) + blk H (comp c q p) ⊗ₖ (a * b) = 0 := by
      rw [← add_kronecker, ← blk_add, h3, blk_zero, zero_kronecker]
    have hh : ∀ (m n : ℤ), (m • (1 : Matrix Ix Ix ℤ)) ⊗ₖ (n • (1 : Matrix (Fin v) (Fin v) ℤ)) =
        (m * n) • 1 := by
      intro m n
      rw [smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul]
    rw [hx, hy, hh, hh, h4, add_smul]
    rw [← sub_eq_zero]
    refine Eq.trans ?_ h5
    abel
  have anti : K 0 * (K 1)ᵀ + K 1 * (K 0)ᵀ = 0 := by
    show Gm a b H pA1 pB1 * (Gm a b H pA2 pB2)ᵀ + Gm a b H pA2 pB2 * (Gm a b H pA1 pB1)ᵀ = 0
    rw [Gm_sym a b C.mul ha' hb' hab, p12, p12b, p12x]
    simp only [blk_zero, zero_kronecker, add_zero]
  have hK : IsOD (6 * 8 * v) 2 w (fun k => (K k).submatrix e.symm e.symm) := by
    refine isOD_of_index e K Kent ?_ ?_ ?_
    · intro i j hij m n
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact Kdis m n
      · exact (Kdis m n).symm
      · exact absurd rfl hij
    · intro i
      fin_cases i
      · exact orth _ _ α1 β1 w1 p11 p11b p11x hw1
      · exact orth _ _ α2 β2 w2 p22 p22b p22x hw2
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact anti
      · show K 1 * (K 0)ᵀ + K 0 * (K 1)ᵀ = 0
        rw [add_comm]; exact anti
      · exact absurd rfl hij
  -- the seven matrices
  have Fsk : ∀ r i, (F r i)ᵀ = -F r i := fun r => (C.frame r).skew
  have Esk : ∀ i, (E i)ᵀ = -E i := by
    intro i
    show (diagF F i ⊗ₖ (1 : Matrix (Fin v) (Fin v) ℤ))ᵀ = -(diagF F i ⊗ₖ 1)
    rw [← kroneckerMap_transpose, transpose_one, diagF_eq, bd_transpose]
    have : (fun r => (F r i)ᵀ) = fun r => -F r i := funext fun r => Fsk r i
    rw [this, bd_neg]
    ext s t
    show -(bd (fun r => F r i) s.1 t.1) * _ = -(bd (fun r => F r i) s.1 t.1 * _)
    rw [neg_mul]
  have Emul : ∀ i j, E i * (E j)ᵀ = bd (fun r => F r i * (F r j)ᵀ) ⊗ₖ (1 : Matrix (Fin v) (Fin v) ℤ) := by
    intro i j
    show (diagF F i ⊗ₖ (1 : Matrix (Fin v) (Fin v) ℤ)) * (diagF F j ⊗ₖ 1)ᵀ = _
    rw [← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul, Matrix.one_mul, diagF_eq,
      diagF_eq, bd_transpose, bd_mul]
  have Eorth : ∀ i, E i * (E i)ᵀ = 1 := by
    intro i
    have : (fun r => F r i * (F r i)ᵀ) = fun _ => 1 := funext fun r => (C.frame r).orth i
    rw [Emul, this, bd_one, one_kronecker_one]
  have Eanti : ∀ i j, i ≠ j → E i * (E j)ᵀ + E j * (E i)ᵀ = 0 := by
    intro i j hij
    have : (fun r => F r i * (F r j)ᵀ + F r j * (F r i)ᵀ) = fun _ => 0 :=
      funext fun r => (C.frame r).anti i j hij
    rw [Emul, Emul, ← add_kronecker, ← bd_add, this, bd_zero, zero_kronecker]
  have Eent : ∀ i s t, E i s t = 0 ∨ E i s t = 1 ∨ E i s t = -1 := by
    intro i s t
    refine E01_mul ?_ (one01 _ _)
    have h : ∀ z : ℤ, z = (if s.1.1 = t.1.1 then F s.1.1 i s.1.2 t.1.2 else 0) → z = 0 ∨ z = 1 ∨ z = -1 := by
      intro z hz
      split_ifs at hz
      · rw [hz]; exact (C.frame _).entries _ _ _
      · exact Or.inl hz
    exact h _ rfl
  have Edis : ∀ i j, i ≠ j → ∀ s t, E i s t = 0 ∨ E j s t = 0 := by
    intro i j hij s t
    have h : diagF F i s.1 t.1 = 0 ∨ diagF F j s.1 t.1 = 0 := by
      show (if s.1.1 = t.1.1 then F s.1.1 i s.1.2 t.1.2 else 0) = 0 ∨
        (if s.1.1 = t.1.1 then F s.1.1 j s.1.2 t.1.2 else 0) = 0
      split_ifs
      · exact (C.frame _).disjoint i j hij _ _
      · exact Or.inl rfl
    rcases h with h | h
    · exact Or.inl (mul_eq_zero_of_left h _)
    · exact Or.inr (mul_eq_zero_of_left h _)
  have Ediag : ∀ i s, E i s s = 0 := by
    intro i s
    have h := congrFun (congrFun (Esk i) s) s
    rw [transpose_apply, Matrix.neg_apply] at h
    omega
  have Ecomm : ∀ i k, E i * K k = K k * E i := by
    intro i
    have gen : ∀ p q : Matrix (Fin 6) (Fin 6) ℤ, E i * Gm a b H p q = Gm a b H p q * E i := by
      intro p q
      show (diagF F i ⊗ₖ (1 : Matrix (Fin v) (Fin v) ℤ)) * (blk H p ⊗ₖ a + blk H q ⊗ₖ b) =
        (blk H p ⊗ₖ a + blk H q ⊗ₖ b) * (diagF F i ⊗ₖ 1)
      simp only [Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        diagF_mul_blk C.comm]
    intro k
    fin_cases k <;> exact gen _ _
  have Ecomm' : ∀ i k, E i * (K k)ᵀ = (K k)ᵀ * E i := by
    intro i k
    have h := congrArg transpose (Ecomm i k)
    rw [transpose_mul, transpose_mul, Esk, Matrix.mul_neg, Matrix.neg_mul, neg_inj] at h
    exact h.symm
  -- on the index set Fin
  let E' : Fin 7 → Matrix (Fin (6 * 8 * v)) (Fin (6 * 8 * v)) ℤ := fun i => (E i).submatrix e.symm e.symm
  let g : Fin 10 ≃ Fin 1 ⊕ Fin 7 ⊕ Fin 2 :=
    (finSumFinEquiv : Fin 1 ⊕ Fin 9 ≃ Fin 10).symm.trans
      (Equiv.sumCongr (Equiv.refl (Fin 1)) (finSumFinEquiv : Fin 7 ⊕ Fin 2 ≃ Fin 9).symm)
  refine double8 E' _ w hK (fun i s t => Eent i _ _) (fun i => ?_) (fun i => ?_) (fun i j hij => ?_)
    (fun i j hij s t => Edis i j hij _ _) (fun i s => Ediag i _) (fun i k => ?_) (fun i k => ?_) g _ ?_
  · show ((E i).submatrix e.symm e.symm)ᵀ = -(E i).submatrix e.symm e.symm
    rw [transpose_submatrix, Esk]; rfl
  · show (E i).submatrix e.symm e.symm * ((E i).submatrix e.symm e.symm)ᵀ = 1
    rw [transpose_submatrix, submatrix_mul_equiv, Eorth, submatrix_one_equiv]
  · show (E i).submatrix e.symm e.symm * ((E j).submatrix e.symm e.symm)ᵀ +
      (E j).submatrix e.symm e.symm * ((E i).submatrix e.symm e.symm)ᵀ = 0
    rw [transpose_submatrix, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
    ext s t
    exact congrFun (congrFun (Eanti i j hij) (e.symm s)) (e.symm t)
  · show (E i).submatrix e.symm e.symm * (K k).submatrix e.symm e.symm =
      (K k).submatrix e.symm e.symm * (E i).submatrix e.symm e.symm
    rw [submatrix_mul_equiv, submatrix_mul_equiv, Ecomm]
  · show (E i).submatrix e.symm e.symm * ((K k).submatrix e.symm e.symm)ᵀ =
      ((K k).submatrix e.symm e.symm)ᵀ * (E i).submatrix e.symm e.symm
    rw [transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, Ecomm']
  · intro i
    fin_cases i <;> rfl

/-! ## The two families of cells -/

lemma sixCells : Cells Hc cc frame :=
  ⟨Hc_mul, Hc_self, fun r s a b => Hc_entries r s (a, b), goodFrames, frame_Hc⟩

lemma oneCells : Cells (fun _ _ => 1) c1 (fun _ => frame 0) := by
  refine ⟨fun r s t => ?_, fun _ => rfl, fun _ _ a b => ?_, fun _ => goodFrames 0, fun i _ _ => ?_⟩
  · simp [c1]
  · rw [one_apply]; split_ifs <;> simp
  · rw [Matrix.mul_one, Matrix.one_mul]

end OD4.EightTwo
