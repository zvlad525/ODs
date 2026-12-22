import OD4.Weak.Code
import OD4.Weak.Closure

/-!
# Weak solutions from a table of signed group elements with named weighing matrices

Over `Z_n`: `code j h` says which variable sits at the position `h` of the block `j`, with which
sign (as in `Code.lean`), and `name j h` says which of the commuting symmetric weighing matrices
`S a` (weight `z a²`) it is multiplied with. The two conditions of a weak solution become identities
between integers (`coef`), which `decide` checks.
-/

open Matrix Finset

namespace OD4.Ratio

open OD3 OD3.Statement OD4.Weak OD4.FiveQ OD4.Pairs

/-! ## Block circulants -/

section Blocks

variable {n v : ℕ} [NeZero n]

/-- the entry at `((a, p), (b, q))` is `f (b - a) p q` -/
def bc (f : ZMod n → Matrix (Fin v) (Fin v) ℤ) : Matrix (ZMod n × Fin v) (ZMod n × Fin v) ℤ :=
  Matrix.of fun x y => f (y.1 - x.1) x.2 y.2

lemma bc_mul (f g : ZMod n → Matrix (Fin v) (Fin v) ℤ) :
    bc f * bc g = bc (fun d => ∑ h, f h * g (d - h)) := by
  ext ⟨a, p⟩ ⟨c, q⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [bc, of_apply, Matrix.sum_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun b => ?_
  refine sum_congr rfl fun r _ => ?_
  simp only [Equiv.subRight_apply]
  rw [sub_sub_sub_cancel_right]

lemma bc_transpose (f : ZMod n → Matrix (Fin v) (Fin v) ℤ) :
    (bc f)ᵀ = bc (fun d => (f (-d))ᵀ) := by
  ext x y
  simp [bc, neg_sub]

lemma bc_mul_transpose (f g : ZMod n → Matrix (Fin v) (Fin v) ℤ) :
    bc f * (bc g)ᵀ = bc (fun d => ∑ h, f h * (g (h - d))ᵀ) := by
  rw [bc_transpose, bc_mul]
  simp only [neg_sub]

lemma bc_comm (f g : ZMod n → Matrix (Fin v) (Fin v) ℤ) (hc : ∀ h k, f h * g k = g k * f h) :
    bc f * bc g = bc g * bc f := by
  rw [bc_mul, bc_mul]
  congr 1
  funext d
  refine Fintype.sum_equiv (Equiv.subLeft d) _ _ fun h => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  exact hc _ _

lemma sum_bc {ι : Type*} (t : Finset ι) (f : ι → ZMod n → Matrix (Fin v) (Fin v) ℤ) :
    ∑ j ∈ t, bc (f j) = bc (fun d => ∑ j ∈ t, f j d) := by
  ext x y
  simp [bc, Matrix.sum_apply]

lemma bc_add (f g : ZMod n → Matrix (Fin v) (Fin v) ℤ) :
    bc f + bc g = bc (fun d => f d + g d) := by
  ext x y
  simp [bc]

lemma bc_zero : bc (fun _ : ZMod n => (0 : Matrix (Fin v) (Fin v) ℤ)) = 0 := by
  ext x y
  simp [bc]

lemma bc_scalar (c : ℤ) :
    bc (fun d : ZMod n => if d = 0 then c • (1 : Matrix (Fin v) (Fin v) ℤ) else 0) = c • 1 := by
  ext ⟨a, p⟩ ⟨b, q⟩
  show (if b - a = 0 then c • (1 : Matrix (Fin v) (Fin v) ℤ) else 0) p q
    = c * (1 : Matrix (ZMod n × Fin v) (ZMod n × Fin v) ℤ) (a, p) (b, q)
  by_cases h : a = b
  · subst h
    rw [if_pos (sub_self a), Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.one_apply]
    simp
  · have h' : b - a ≠ 0 := fun e => h (sub_eq_zero.1 e).symm
    rw [if_neg h', Matrix.zero_apply, Matrix.one_apply_ne (fun e => h (congrArg Prod.fst e)),
      mul_zero]

end Blocks

/-! ## Collecting the products of the names -/

lemma collect {ι κ α M : Type*} [Fintype ι] [Fintype κ] [Fintype α] [DecidableEq α]
    [AddCommGroup M] (c : ι → κ → ℤ) (p q : ι → κ → α) (T : α → α → M) :
    ∑ j, ∑ h, c j h • T (p j h) (q j h)
      = ∑ a, ∑ b, (∑ j, ∑ h, if p j h = a ∧ q j h = b then c j h else 0) • T a b := by
  have one : ∀ j h, c j h • T (p j h) (q j h)
      = ∑ a, ∑ b, (if p j h = a ∧ q j h = b then c j h else 0) • T a b := by
    intro j h
    rw [sum_eq_single (p j h), sum_eq_single (q j h)]
    · simp
    · intro b _ hb
      rw [if_neg (fun e => hb e.2.symm), zero_smul]
    · simp
    · intro a _ ha
      exact sum_eq_zero fun b _ => by rw [if_neg (fun e => ha e.1.symm), zero_smul]
    · simp
  simp only [one, sum_smul]
  calc _ = ∑ j, ∑ a, ∑ h, ∑ b, (if p j h = a ∧ q j h = b then c j h else 0) • T a b :=
        sum_congr rfl fun j _ => sum_comm
    _ = ∑ a, ∑ j, ∑ h, ∑ b, (if p j h = a ∧ q j h = b then c j h else 0) • T a b := sum_comm
    _ = ∑ a, ∑ j, ∑ b, ∑ h, (if p j h = a ∧ q j h = b then c j h else 0) • T a b :=
        sum_congr rfl fun a _ => sum_congr rfl fun j _ => sum_comm
    _ = _ := sum_congr rfl fun a _ => sum_comm

/-- Only the symmetric part of the coefficients counts. -/
lemma symm_sum {α : Type*} [Fintype α] {v : ℕ} (K L : α → α → ℤ)
    (T : α → α → Matrix (Fin v) (Fin v) ℤ) (hT : ∀ a b, T a b = T b a)
    (h : ∀ a b, K a b + K b a = L a b + L b a) :
    ∑ a, ∑ b, K a b • T a b = ∑ a, ∑ b, L a b • T a b := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have two : ∀ K : α → α → ℤ, 2 * ∑ a, ∑ b, K a b * T a b x y
      = ∑ a, ∑ b, (K a b + K b a) * T a b x y := by
    intro K
    have sw : ∑ a, ∑ b, K b a * T a b x y = ∑ a, ∑ b, K a b * T a b x y := by
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hT]
    simp only [add_mul, sum_add_distrib]
    rw [sw, two_mul]
  have e : ∑ a, ∑ b, (K a b + K b a) * T a b x y = ∑ a, ∑ b, (L a b + L b a) * T a b x y :=
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [h]
  rw [← two K, ← two L] at e
  omega

/-! ## The constructor -/

variable {n m : ℕ} [NeZero n]

/-- the coefficient of `S a * S b` at the group element `g` in `∑ j, Y i j (Y l j)ᵀ` -/
def coef (code : Fin 4 → ZMod n → ℤ) (name : Fin 4 → ZMod n → Fin m) (i l : Fin 4) (g : ZMod n)
    (a b : Fin m) : ℤ :=
  ∑ j, ∑ h, if name j h = a ∧ name j (h - g) = b then
    yc code i j h * yc code l j (h - g) else 0

lemma yc_ent (code : Fin 4 → ZMod n → ℤ) (i j : Fin 4) (g : ZMod n) :
    yc code i j g = 0 ∨ yc code i j g = 1 ∨ yc code i j g = -1 := by
  unfold yc
  split_ifs <;> simp

lemma yc_disj (code : Fin 4 → ZMod n → ℤ) (i l j : Fin 4) (hil : i ≠ l) (g : ZMod n) :
    yc code i j g = 0 ∨ yc code l j g = 0 := by
  have hne : (i : ℕ) ≠ (l : ℕ) := fun e => hil (Fin.ext e)
  by_cases h1 : yc code i j g = 0
  · exact Or.inl h1
  refine Or.inr ?_
  unfold yc at h1 ⊢
  split_ifs at h1 ⊢ <;> omega

/-- The weak solution of a table with names. -/
theorem hasWeak_names (hn : Odd n) (code : Fin 4 → ZMod n → ℤ) (name : Fin 4 → ZMod n → Fin m)
    (z : Fin m → ℕ) (e : Fin 4 → Fin m → ℤ) (s : Fin 4 → ℕ)
    (hs : ∀ i, (s i : ℤ) = ∑ a, e i a * ((z a ^ 2 : ℕ) : ℤ))
    (csq : ∀ i g a b, coef code name i i g a b + coef code name i i g b a
      = if a = b ∧ g = 0 then 2 * e i a else 0)
    (canti : ∀ i l, i ≠ l → ∀ g a b, coef code name i l g a b + coef code name i l g b a
      + (coef code name l i g a b + coef code name l i g b a) = 0) : HasWeak s := by
  obtain ⟨v, S, hv, hent, hsym, hcomm, hsq⟩ := exists_family m z
  let f : Fin 4 → Fin 4 → ZMod n → Matrix (Fin v) (Fin v) ℤ :=
    fun i j h => yc code i j h • S (name j h)
  have fT : ∀ i j h, (f i j h)ᵀ = f i j h := fun i j h => by
    simp only [f, transpose_smul, hsym]
  have fcomm : ∀ i j k l h h', f i j h * f k l h' = f k l h' * f i j h := by
    intro i j k l h h'
    simp only [f, Matrix.smul_mul, Matrix.mul_smul]
    rw [hcomm (name j h) (name l h'), smul_comm]
  have key : ∀ i l : Fin 4, ∑ j, bc (f i j) * (bc (f l j))ᵀ
      = bc (fun d => ∑ a, ∑ b, coef code name i l d a b • (S a * S b)) := by
    intro i l
    simp only [bc_mul_transpose, fT]
    rw [sum_bc]
    congr 1
    funext d
    have t : ∀ j h, f i j h * f l j (h - d)
        = (yc code i j h * yc code l j (h - d)) • (S (name j h) * S (name j (h - d))) := by
      intro j h
      simp only [f, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mul_comm (yc code l j (h - d))]
    simp only [t]
    exact collect (fun j h => yc code i j h * yc code l j (h - d)) (fun j h => name j h)
      (fun j h => name j (h - d)) (fun a b => S a * S b)
  refine ⟨ZMod n × Fin v, inferInstance, inferInstance, ?_, ⟨{
    Y := fun i j => bc (f i j)
    ρ := Equiv.prodCongr (Equiv.neg (ZMod n)) (Equiv.refl _)
    inv := fun x => Prod.ext (neg_neg x.1) rfl
    ent := ?_
    comm := fun i j k l => bc_comm _ _ (fun h h' => fcomm i j k l h h')
    commT := ?_
    refl := ?_
    disj := ?_
    sq := ?_
    anti := ?_ }⟩⟩
  · rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]
    exact hn.mul hv
  · intro i j a b
    exact E01_mul (yc_ent code i j _) (hent _ _ _)
  · intro i j k l
    show bc (f i j) * (bc (f k l))ᵀ = (bc (f k l))ᵀ * bc (f i j)
    have e : (bc (f k l))ᵀ = bc (fun d => f k l (-d)) := by
      rw [bc_transpose]
      simp only [fT]
    rw [e]
    exact bc_comm _ _ (fun h h' => fcomm i j k l h (-h'))
  · intro i j x y
    have h1 : f i j (x.1 - y.1) x.2 y.2 = f i j (x.1 - y.1) y.2 x.2 :=
      congrFun (congrFun (fT i j (x.1 - y.1)) y.2) x.2
    show f i j (-y.1 - -x.1) x.2 y.2 = f i j (x.1 - y.1) y.2 x.2
    rw [neg_sub_neg]
    exact h1
  · intro i l j hil a b
    rcases yc_disj code i l j hil (b.1 - a.1) with h | h
    · refine Or.inl ?_
      show (yc code i j (b.1 - a.1) • S (name j (b.1 - a.1))) a.2 b.2 = 0
      simp [h]
    · refine Or.inr ?_
      show (yc code l j (b.1 - a.1) • S (name j (b.1 - a.1))) a.2 b.2 = 0
      simp [h]
  · intro i
    show ∑ j, bc (f i j) * (bc (f i j))ᵀ = ((s i : ℕ) : ℤ) • 1
    rw [key, ← bc_scalar (n := n) (v := v) ((s i : ℕ) : ℤ)]
    congr 1
    funext d
    have hT : ∀ a b, S a * S b = S b * S a := fun a b => hcomm a b
    rw [symm_sum (fun a b => coef code name i i d a b)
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
      show coef code name i i d a b + coef code name i i d b a = _
      rw [csq]
      by_cases hab : a = b
      · subst hab
        by_cases hd : d = 0 <;> simp [hd, two_mul]
      · simp [hab, Ne.symm hab]
  · intro i l hil
    show ∑ j, bc (f i j) * (bc (f l j))ᵀ + ∑ j, bc (f l j) * (bc (f i j))ᵀ = 0
    rw [key, key, bc_add, ← bc_zero (n := n) (v := v)]
    congr 1
    funext d
    simp only [← sum_add_distrib, ← add_smul]
    have hT : ∀ a b, S a * S b = S b * S a := fun a b => hcomm a b
    rw [symm_sum (fun a b => coef code name i l d a b + coef code name l i d a b)
      (fun _ _ => 0) (fun a b => S a * S b) hT]
    · simp only [zero_smul, sum_const_zero]
    · intro a b
      have := canti i l hil d a b
      omega

end OD4.Ratio
