import OD4.Ratio.Quat

/-!
# Checking the norm condition with one multiplication of large numbers

The element `r_j` is given by the list `P j` of the group elements with coefficient `1` and the list
`N j` of those with coefficient `-1`. A list is encoded as the number `∑ B ^ x` with `B = 65536`.
Modulo `B ^ n - 1` the product of the number of `a` and the number of `-b` has, as its digits, the
correlations of `a` and `b`. So the norm condition for all group elements at once is one equality of
two numbers (`norm_of_enc`).
-/

open Finset

namespace OD4.Ratio

variable {n : ℕ} [NeZero n]

/-- the number of a list -/
def enc (l : List (ZMod n)) : ℕ := (l.map fun x => 65536 ^ x.val).sum

/-- the number of the list of the negatives -/
def renc (l : List (ZMod n)) : ℕ := (l.map fun x => 65536 ^ (-x).val).sum

/-- the element with coefficient `1` on `P j` and `-1` on `N j` -/
def rPN (P N : Fin 4 → List (ZMod n)) (j : Fin 4) (h : ZMod n) : ℤ :=
  ((P j).count h : ℤ) - ((N j).count h : ℤ)

/-- skewness from one comparison of lists -/
lemma skew_of_perm (P N : List (ZMod n)) (h : (P.map Neg.neg).Perm N) (g : ZMod n) :
    (P.count (-g) : ℤ) - (N.count (-g) : ℤ) = -((P.count g : ℤ) - (N.count g : ℤ)) := by
  have e1 : P.count (-g) = N.count g := by
    rw [← h.count_eq g, ← List.count_map_of_injective P Neg.neg neg_injective (-g), neg_neg]
  have e2 : N.count (-g) = P.count g := by
    rw [← h.count_eq (-g), List.count_map_of_injective P Neg.neg neg_injective g]
  omega

lemma skew3_of_perm (P N : Fin 4 → List (ZMod n))
    (h : ((P 1 ++ P 2 ++ P 3).map Neg.neg).Perm (N 1 ++ N 2 ++ N 3)) (g : ZMod n) :
    rPN P N 1 (-g) + rPN P N 2 (-g) + rPN P N 3 (-g)
      = -(rPN P N 1 g + rPN P N 2 g + rPN P N 3 g) := by
  have := skew_of_perm _ _ h g
  simp only [List.count_append, Nat.cast_add] at this
  unfold rPN
  omega

def cor (a b : List (ZMod n)) (g : ZMod n) : ℕ := ∑ h, a.count h * b.count (h - g)

lemma sum_map_count (l : List (ZMod n)) (f : ZMod n → ℕ) :
    (l.map f).sum = ∑ h, l.count h * f h := by
  rw [Finset.sum_list_map_count]
  refine (sum_subset (subset_univ _) fun h _ hh => ?_).trans (by simp only [smul_eq_mul])
  rw [List.count_eq_zero_of_not_mem (by simpa using hh), zero_smul]

lemma sum_count (l : List (ZMod n)) : ∑ h, l.count h = l.length := by
  have := sum_map_count l (fun _ => 1)
  simp only [mul_one] at this
  rw [← this]
  simp

lemma cor_le (a b : List (ZMod n)) (g : ZMod n) : cor a b g ≤ a.length * b.length := by
  rw [← sum_count a, sum_mul]
  exact sum_le_sum fun h _ => Nat.mul_le_mul_left _ List.count_le_length

lemma pow_modEq (B m : ℕ) (hB : 1 ≤ B) : B ^ m ≡ B ^ (m % n) [MOD B ^ n - 1] := by
  have h1 : B ^ n ≡ 1 [MOD B ^ n - 1] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hB)).2 dvd_rfl).symm
  have h2 := (h1.pow (m / n)).mul_right (B ^ (m % n))
  rwa [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at h2

lemma enc_mul (a b : List (ZMod n)) :
    enc a * renc b ≡ ∑ g : ZMod n, cor a b g * 65536 ^ g.val [MOD 65536 ^ n - 1] := by
  have ea : enc a = ∑ h, a.count h * 65536 ^ h.val := sum_map_count a _
  have eb : renc b = ∑ k, b.count k * 65536 ^ (-k).val := sum_map_count b _
  have rhs : ∑ g : ZMod n, cor a b g * 65536 ^ g.val
      = ∑ h, ∑ k, a.count h * b.count k * 65536 ^ (h - k).val := by
    simp only [cor, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    refine Fintype.sum_equiv (Equiv.subLeft h) _ _ fun g => ?_
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [ea, eb, sum_mul_sum, rhs]
  refine Nat.ModEq.sum fun h _ => Nat.ModEq.sum fun k _ => ?_
  have e : a.count h * 65536 ^ h.val * (b.count k * 65536 ^ (-k).val)
      = a.count h * b.count k * 65536 ^ (h.val + (-k).val) := by
    rw [pow_add]
    ring
  have v : (h - k).val = (h.val + (-k).val) % n := by
    rw [sub_eq_add_neg, ZMod.val_add]
  rw [e, v]
  exact Nat.ModEq.mul_left _ (pow_modEq _ _ (by norm_num))

/-- digits below `B - 1` give a number below `B ^ n - 1`, and the number determines them -/
lemma digits_unique (B : ℕ) (hB : 2 ≤ B) (f g : ZMod n → ℕ) (hf : ∀ h, f h < B - 1)
    (hg : ∀ h, g h < B - 1)
    (e : (∑ h, f h * B ^ h.val) % (B ^ n - 1) = (∑ h, g h * B ^ h.val) % (B ^ n - 1)) :
    f = g := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
  have val : ∀ d : Fin (k + 1) → Fin B,
      (finFunctionFinEquiv d : ℕ) = ∑ i : Fin (k + 1), (d i : ℕ) * B ^ (i : ℕ) :=
    fun d => finFunctionFinEquiv_apply d
  have small : ∀ d : ZMod (k + 1) → ℕ, (∀ h, d h < B - 1) →
      (∑ h, d h * B ^ h.val) < B ^ (k + 1) - 1 := by
    intro d hd
    let d' : Fin (k + 1) → Fin B := fun i => ⟨d i, by have := hd i; omega⟩
    let top : Fin (k + 1) → Fin B := fun _ => ⟨B - 1, by omega⟩
    have htop : ∑ i : Fin (k + 1), (top i : ℕ) * B ^ (i : ℕ) = B ^ (k + 1) - 1 := by
      have h1 : (finFunctionFinEquiv top : ℕ) < B ^ (k + 1) := (finFunctionFinEquiv top).isLt
      have h2 : ∀ m : ℕ, ∑ i : Fin m, (B - 1) * B ^ (i : ℕ) = B ^ m - 1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, ih]
          have h3 : 1 ≤ B ^ m := Nat.one_le_pow _ _ (by omega)
          have h4 : (B - 1) * B ^ m + B ^ m = B ^ (m + 1) := by
            rw [← Nat.succ_mul, pow_succ, mul_comm]
            congr 1
            omega
          omega
      exact h2 (k + 1)
    have hlt : ∑ i : Fin (k + 1), (d' i : ℕ) * B ^ (i : ℕ) < B ^ (k + 1) := by
      rw [← val]
      exact (finFunctionFinEquiv d').isLt
    have hne : ∑ i : Fin (k + 1), (d' i : ℕ) * B ^ (i : ℕ) ≠ B ^ (k + 1) - 1 := by
      intro h
      rw [← htop, ← val, ← val] at h
      have := finFunctionFinEquiv.injective (Fin.ext h)
      have h0 := congrArg Fin.val (congrFun this 0)
      have := hd 0
      change d 0 = B - 1 at h0
      omega
    change ∑ i : Fin (k + 1), (d' i : ℕ) * B ^ (i : ℕ) < B ^ (k + 1) - 1
    omega
  rw [Nat.mod_eq_of_lt (small f hf), Nat.mod_eq_of_lt (small g hg)] at e
  let f' : Fin (k + 1) → Fin B := fun i => ⟨f i, by
    have h : f i < B - 1 := hf i
    omega⟩
  let g' : Fin (k + 1) → Fin B := fun i => ⟨g i, by
    have h : g i < B - 1 := hg i
    omega⟩
  have e' : finFunctionFinEquiv f' = finFunctionFinEquiv g' := by
    apply Fin.ext
    rw [val, val]
    exact e
  have := finFunctionFinEquiv.injective e'
  funext h
  exact congrArg Fin.val (congrFun this h)

/-- **The norm condition from one equality of two numbers.** -/
theorem norm_of_enc (P N : Fin 4 → List (ZMod n)) (s : ℕ)
    (bound : (∑ j, ((P j).length + (N j).length) ^ 2) + s < 65535)
    (eq : (∑ j, (enc (P j) * renc (P j) + enc (N j) * renc (N j))) % (65536 ^ n - 1)
      = (∑ j, (enc (P j) * renc (N j) + enc (N j) * renc (P j)) + s) % (65536 ^ n - 1)) :
    ∀ g, ∑ j, ∑ h, rPN P N j h * rPN P N j (h - g) = if g = 0 then (s : ℤ) else 0 := by
  set plus : ZMod n → ℕ := fun g => ∑ j, (cor (P j) (P j) g + cor (N j) (N j) g) with hplus
  set minus : ZMod n → ℕ :=
    fun g => (∑ j, (cor (P j) (N j) g + cor (N j) (P j) g)) + if g = 0 then s else 0
    with hminus
  have sq : ∀ j g, cor (P j) (P j) g + cor (N j) (N j) g + (cor (P j) (N j) g
      + cor (N j) (P j) g) ≤ ((P j).length + (N j).length) ^ 2 := by
    intro j g
    have h1 := cor_le (P j) (P j) g
    have h2 := cor_le (N j) (N j) g
    have h3 := cor_le (P j) (N j) g
    have h4 := cor_le (N j) (P j) g
    have e : ((P j).length + (N j).length) ^ 2
        = (P j).length * (P j).length + (N j).length * (N j).length
          + ((P j).length * (N j).length + (N j).length * (P j).length) := by
      ring
    omega
  have total : ∀ g, plus g + ∑ j, (cor (P j) (N j) g + cor (N j) (P j) g)
      ≤ ∑ j, ((P j).length + (N j).length) ^ 2 := by
    intro g
    simp only [hplus]
    rw [← sum_add_distrib]
    exact sum_le_sum fun j _ => sq j g
  have bp : ∀ g, plus g < 65536 - 1 := by
    intro g
    have := total g
    omega
  have bm : ∀ g, minus g < 65536 - 1 := by
    intro g
    have := total g
    have h : (if g = 0 then s else 0) ≤ s := by split_ifs <;> omega
    simp only [hminus]
    omega
  have collectP : (∑ j, (enc (P j) * renc (P j) + enc (N j) * renc (N j)))
      ≡ ∑ g : ZMod n, plus g * 65536 ^ g.val [MOD 65536 ^ n - 1] := by
    have e : ∑ g : ZMod n, plus g * 65536 ^ g.val
        = ∑ j, (∑ g : ZMod n, cor (P j) (P j) g * 65536 ^ g.val
          + ∑ g : ZMod n, cor (N j) (N j) g * 65536 ^ g.val) := by
      simp only [hplus, sum_mul, ← sum_add_distrib, ← add_mul]
      exact sum_comm
    rw [e]
    exact Nat.ModEq.sum fun j _ => (enc_mul _ _).add (enc_mul _ _)
  have collectM : (∑ j, (enc (P j) * renc (N j) + enc (N j) * renc (P j)) + s)
      ≡ ∑ g : ZMod n, minus g * 65536 ^ g.val [MOD 65536 ^ n - 1] := by
    have e : ∑ g : ZMod n, minus g * 65536 ^ g.val
        = ∑ j, (∑ g : ZMod n, cor (P j) (N j) g * 65536 ^ g.val
          + ∑ g : ZMod n, cor (N j) (P j) g * 65536 ^ g.val) + s := by
      simp only [hminus, add_mul, sum_add_distrib]
      congr 1
      · simp only [sum_mul, ← sum_add_distrib, ← add_mul]
        exact sum_comm
      · simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, ZMod.val_zero, pow_zero,
          mul_one]
    rw [e]
    exact Nat.ModEq.add_right _ (Nat.ModEq.sum fun j _ => (enc_mul _ _).add (enc_mul _ _))
  have same : plus = minus := by
    refine digits_unique 65536 (by norm_num) plus minus bp bm ?_
    exact collectP.symm.trans (Nat.ModEq.trans eq collectM)
  intro g
  have h := congrFun same g
  have e : ∑ j, ∑ h, rPN P N j h * rPN P N j (h - g)
      = (plus g : ℤ) - ((∑ j, (cor (P j) (N j) g + cor (N j) (P j) g) : ℕ) : ℤ) := by
    simp only [hplus, cor, rPN]
    push_cast
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun h _ => ?_
    ring
  rw [e, h]
  simp only [hminus]
  split_ifs <;> push_cast <;> ring

end OD4.Ratio
