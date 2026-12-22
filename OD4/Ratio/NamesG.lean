import OD4.Ratio.Names

/-!
# Weak solutions from a table with names, over any finite abelian group

As `Names.lean`, with a finite abelian group `H` of odd order in place of `Z_n`. The condition on
different rows is asked for `i < l` only.
-/

open Matrix Finset

namespace OD4.Ratio

open OD3 OD3.Statement OD4.Weak OD4.FiveQ OD4.Pairs

/-! ## Block circulants -/

section Blocks

variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {v : ℕ}

/-- the entry at `((a, p), (b, q))` is `f (b - a) p q` -/
def bcG (f : H → Matrix (Fin v) (Fin v) ℤ) : Matrix (H × Fin v) (H × Fin v) ℤ :=
  Matrix.of fun x y => f (y.1 - x.1) x.2 y.2

lemma bcG_mul (f g : H → Matrix (Fin v) (Fin v) ℤ) :
    bcG f * bcG g = bcG (fun d => ∑ h, f h * g (d - h)) := by
  ext ⟨a, p⟩ ⟨c, q⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [bcG, of_apply, Matrix.sum_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun b => ?_
  refine sum_congr rfl fun r _ => ?_
  simp only [Equiv.subRight_apply]
  rw [sub_sub_sub_cancel_right]

lemma bcG_transpose (f : H → Matrix (Fin v) (Fin v) ℤ) :
    (bcG f)ᵀ = bcG (fun d => (f (-d))ᵀ) := by
  ext x y
  simp [bcG, neg_sub]

lemma bcG_mul_transpose (f g : H → Matrix (Fin v) (Fin v) ℤ) :
    bcG f * (bcG g)ᵀ = bcG (fun d => ∑ h, f h * (g (h - d))ᵀ) := by
  rw [bcG_transpose, bcG_mul]
  simp only [neg_sub]

lemma bcG_comm (f g : H → Matrix (Fin v) (Fin v) ℤ) (hc : ∀ h k, f h * g k = g k * f h) :
    bcG f * bcG g = bcG g * bcG f := by
  rw [bcG_mul, bcG_mul]
  congr 1
  funext d
  refine Fintype.sum_equiv (Equiv.subLeft d) _ _ fun h => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  exact hc _ _

lemma sum_bcG {ι : Type*} (t : Finset ι) (f : ι → H → Matrix (Fin v) (Fin v) ℤ) :
    ∑ j ∈ t, bcG (f j) = bcG (fun d => ∑ j ∈ t, f j d) := by
  ext x y
  simp [bcG, Matrix.sum_apply]

lemma bcG_add (f g : H → Matrix (Fin v) (Fin v) ℤ) :
    bcG f + bcG g = bcG (fun d => f d + g d) := by
  ext x y
  simp [bcG]

lemma bcG_zero : bcG (fun _ : H => (0 : Matrix (Fin v) (Fin v) ℤ)) = 0 := by
  ext x y
  simp [bcG]

lemma bcG_scalar (c : ℤ) :
    bcG (fun d : H => if d = 0 then c • (1 : Matrix (Fin v) (Fin v) ℤ) else 0) = c • 1 := by
  ext ⟨a, p⟩ ⟨b, q⟩
  show (if b - a = 0 then c • (1 : Matrix (Fin v) (Fin v) ℤ) else 0) p q
    = c * (1 : Matrix (H × Fin v) (H × Fin v) ℤ) (a, p) (b, q)
  by_cases h : a = b
  · subst h
    rw [if_pos (sub_self a), Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.one_apply]
    simp
  · have h' : b - a ≠ 0 := fun e => h (sub_eq_zero.1 e).symm
    rw [if_neg h', Matrix.zero_apply, Matrix.one_apply_ne (fun e => h (congrArg Prod.fst e)),
      mul_zero]

end Blocks

/-! ## The constructor -/

variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ}

/-- the entries of the variable `i` -/
def ycG (code : Fin 4 → H → ℤ) (i j : Fin 4) (h : H) : ℤ :=
  if code j h = ((i : ℕ) : ℤ) + 1 then 1 else if code j h = -(((i : ℕ) : ℤ) + 1) then -1 else 0

/-- the coefficient of `S a * S b` at the group element `g` in `∑ j, Y i j (Y l j)ᵀ` -/
def coefG (code : Fin 4 → H → ℤ) (name : Fin 4 → H → Fin m) (i l : Fin 4) (g : H)
    (a b : Fin m) : ℤ :=
  ∑ j, ∑ h, if name j h = a ∧ name j (h - g) = b then
    ycG code i j h * ycG code l j (h - g) else 0

lemma ycG_ent (code : Fin 4 → H → ℤ) (i j : Fin 4) (g : H) :
    ycG code i j g = 0 ∨ ycG code i j g = 1 ∨ ycG code i j g = -1 := by
  unfold ycG
  split_ifs <;> simp

lemma ycG_disj (code : Fin 4 → H → ℤ) (i l j : Fin 4) (hil : i ≠ l) (g : H) :
    ycG code i j g = 0 ∨ ycG code l j g = 0 := by
  have hne : (i : ℕ) ≠ (l : ℕ) := fun e => hil (Fin.ext e)
  by_cases h1 : ycG code i j g = 0
  · exact Or.inl h1
  refine Or.inr ?_
  unfold ycG at h1 ⊢
  split_ifs at h1 ⊢ <;> omega

/-- The weak solution of a table with names. -/
theorem hasWeak_namesG (hodd : Odd (Fintype.card H)) (code : Fin 4 → H → ℤ) (name : Fin 4 → H → Fin m)
    (z : Fin m → ℕ) (e : Fin 4 → Fin m → ℤ) (s : Fin 4 → ℕ)
    (hs : ∀ i, (s i : ℤ) = ∑ a, e i a * ((z a ^ 2 : ℕ) : ℤ))
    (csq : ∀ i g a b, coefG code name i i g a b + coefG code name i i g b a
      = if a = b ∧ g = 0 then 2 * e i a else 0)
    (canti : ∀ i l, i < l → ∀ g a b, coefG code name i l g a b + coefG code name i l g b a
      + (coefG code name l i g a b + coefG code name l i g b a) = 0) : HasWeak s := by
  obtain ⟨v, S, hv, hent, hsym, hcomm, hsq⟩ := exists_family m z
  let f : Fin 4 → Fin 4 → H → Matrix (Fin v) (Fin v) ℤ :=
    fun i j h => ycG code i j h • S (name j h)
  have fT : ∀ i j h, (f i j h)ᵀ = f i j h := fun i j h => by
    simp only [f, transpose_smul, hsym]
  have fcomm : ∀ i j k l h h', f i j h * f k l h' = f k l h' * f i j h := by
    intro i j k l h h'
    simp only [f, Matrix.smul_mul, Matrix.mul_smul]
    rw [hcomm (name j h) (name l h'), smul_comm]
  have key : ∀ i l : Fin 4, ∑ j, bcG (f i j) * (bcG (f l j))ᵀ
      = bcG (fun d => ∑ a, ∑ b, coefG code name i l d a b • (S a * S b)) := by
    intro i l
    simp only [bcG_mul_transpose, fT]
    rw [sum_bcG]
    congr 1
    funext d
    have t : ∀ j h, f i j h * f l j (h - d)
        = (ycG code i j h * ycG code l j (h - d)) • (S (name j h) * S (name j (h - d))) := by
      intro j h
      simp only [f, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mul_comm (ycG code l j (h - d))]
    simp only [t]
    exact collect (fun j h => ycG code i j h * ycG code l j (h - d)) (fun j h => name j h)
      (fun j h => name j (h - d)) (fun a b => S a * S b)
  refine ⟨H × Fin v, inferInstance, inferInstance, ?_, ⟨{
    Y := fun i j => bcG (f i j)
    ρ := Equiv.prodCongr (Equiv.neg (H)) (Equiv.refl _)
    inv := fun x => Prod.ext (neg_neg x.1) rfl
    ent := ?_
    comm := fun i j k l => bcG_comm _ _ (fun h h' => fcomm i j k l h h')
    commT := ?_
    refl := ?_
    disj := ?_
    sq := ?_
    anti := ?_ }⟩⟩
  · rw [Fintype.card_prod, Fintype.card_fin]
    exact hodd.mul hv
  · intro i j a b
    exact E01_mul (ycG_ent code i j _) (hent _ _ _)
  · intro i j k l
    show bcG (f i j) * (bcG (f k l))ᵀ = (bcG (f k l))ᵀ * bcG (f i j)
    have e : (bcG (f k l))ᵀ = bcG (fun d => f k l (-d)) := by
      rw [bcG_transpose]
      simp only [fT]
    rw [e]
    exact bcG_comm _ _ (fun h h' => fcomm i j k l h (-h'))
  · intro i j x y
    have h1 : f i j (x.1 - y.1) x.2 y.2 = f i j (x.1 - y.1) y.2 x.2 :=
      congrFun (congrFun (fT i j (x.1 - y.1)) y.2) x.2
    show f i j (-y.1 - -x.1) x.2 y.2 = f i j (x.1 - y.1) y.2 x.2
    rw [neg_sub_neg]
    exact h1
  · intro i l j hil a b
    rcases ycG_disj code i l j hil (b.1 - a.1) with h | h
    · refine Or.inl ?_
      show (ycG code i j (b.1 - a.1) • S (name j (b.1 - a.1))) a.2 b.2 = 0
      simp [h]
    · refine Or.inr ?_
      show (ycG code l j (b.1 - a.1) • S (name j (b.1 - a.1))) a.2 b.2 = 0
      simp [h]
  · intro i
    show ∑ j, bcG (f i j) * (bcG (f i j))ᵀ = ((s i : ℕ) : ℤ) • 1
    rw [key, ← bcG_scalar (H := H) (v := v) ((s i : ℕ) : ℤ)]
    congr 1
    funext d
    have hT : ∀ a b, S a * S b = S b * S a := fun a b => hcomm a b
    rw [symm_sum (fun a b => coefG code name i i d a b)
      (fun a b => if a = b then (if d = 0 then e i a else 0) else 0) (fun a b => S a * S b) hT]
    · have inner : ∀ a, ∑ b, (if a = b then (if d = 0 then e i a else 0) else 0) • (S a * S b)
          = (if d = 0 then e i a else 0) • (S a * S a) := by
        intro a
        rw [sum_eq_single a]
        · rw [if_pos rfl]
        · intro b _ hb
          rw [if_neg (Ne.symm hb), zero_smul]
        · simp
      simp only [inner, hsq]
      by_cases hd : d = 0
      · simp only [if_pos hd, smul_smul]
        rw [← sum_smul, hs]
      · simp only [if_neg hd, zero_smul, sum_const_zero]
    · intro a b
      show coefG code name i i d a b + coefG code name i i d b a = _
      rw [csq]
      by_cases hab : a = b
      · subst hab
        by_cases hd : d = 0 <;> simp [hd, two_mul]
      · simp [hab, Ne.symm hab]
  · intro i l hil
    show ∑ j, bcG (f i j) * (bcG (f l j))ᵀ + ∑ j, bcG (f l j) * (bcG (f i j))ᵀ = 0
    rw [key, key, bcG_add, ← bcG_zero (H := H) (v := v)]
    congr 1
    funext d
    simp only [← sum_add_distrib, ← add_smul]
    have hT : ∀ a b, S a * S b = S b * S a := fun a b => hcomm a b
    rw [symm_sum (fun a b => coefG code name i l d a b + coefG code name l i d a b)
      (fun _ _ => 0) (fun a b => S a * S b) hT]
    · simp only [zero_smul, sum_const_zero]
    · intro a b
      rcases lt_or_gt_of_ne hil with h | h
      · have := canti i l h d a b
        omega
      · have := canti l i h d a b
        omega

end OD4.Ratio
