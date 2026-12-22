import OD3.Family
import OD4.FiveQ.Family

/-!
# From a design to a family

From the coefficient matrices `M 0, ..., M (8q+6)` of an `OD(n;1_{8q+5},2,t)` we get the family
`(M 0)ᵀ M i` for `i = 1, ..., 8q+6`. The equations are the lemmas `nfg_skew`, `nfg_sq`, `nfg_anti` of
`OD3/Family.lean`. Here we add that the entries stay in {0,1,-1} and that the supports stay disjoint.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace OD4.FiveQ

open OD3

section Entries

variable {n u : ℕ} (M : Fin (u + 1) → Matrix (Fin n) (Fin n) ℤ)
  (hent : ∀ i j k, M i j k = 0 ∨ M i j k = 1 ∨ M i j k = -1)
  (hP' : (M 0)ᵀ * M 0 = 1)

include hent hP' in
/-- the row of `M 0` that has its nonzero entry in the column `k` -/
lemma nf5_col (k : Fin n) : ∃ r, ∀ j, M 0 j k ≠ 0 ↔ j = r := by
  have h := OD2.diag_mul_transpose (M 0)ᵀ (fun a b => hent 0 b a) k
  rw [Matrix.transpose_transpose, hP', one_apply_eq] at h
  have h1 : (univ.filter fun j => (M 0)ᵀ k j ≠ 0).card = 1 := by exact_mod_cast h.symm
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h1
  refine ⟨r, fun j => ?_⟩
  have := Finset.ext_iff.mp hr j
  rw [Finset.mem_filter, Finset.mem_singleton] at this
  simpa [transpose_apply] using this

lemma nf5_entry (i : Fin (u + 1)) (k l r : Fin n) (hr : ∀ j, M 0 j k ≠ 0 ↔ j = r) :
    ((M 0)ᵀ * M i) k l = M 0 r k * M i r l := by
  rw [mul_apply, Finset.sum_eq_single r]
  · simp [transpose_apply]
  · intro j _ hj
    have : M 0 j k = 0 := by
      by_contra h; exact hj ((hr j).1 h)
    simp [transpose_apply, this]
  · simp

include hent hP' in
lemma nf5_ent (i : Fin (u + 1)) (k l : Fin n) :
    ((M 0)ᵀ * M i) k l = 0 ∨ ((M 0)ᵀ * M i) k l = 1 ∨ ((M 0)ᵀ * M i) k l = -1 := by
  obtain ⟨r, hr⟩ := nf5_col M hent hP' k
  rw [nf5_entry M i k l r hr]
  rcases hent 0 r k with h | h | h <;> rcases hent i r l with h' | h' | h' <;> rw [h, h'] <;>
    norm_num

include hent hP' in
lemma nf5_disj (hdisj : ∀ i i', i ≠ i' → ∀ j k, M i j k = 0 ∨ M i' j k = 0)
    (i i' : Fin (u + 1)) (h : i ≠ i') (k l : Fin n) :
    ((M 0)ᵀ * M i) k l = 0 ∨ ((M 0)ᵀ * M i') k l = 0 := by
  obtain ⟨r, hr⟩ := nf5_col M hent hP' k
  rw [nf5_entry M i k l r hr, nf5_entry M i' k l r hr]
  rcases hdisj i i' h r l with h | h <;> simp [h]

end Entries

/-- the weights `1_{8q+5}, 2, t` -/
def wt5 (q t : ℕ) (i : Fin (8 * q + 6 + 1)) : ℕ :=
  if (i : ℕ) < 8 * q + 5 then 1 else if (i : ℕ) = 8 * q + 5 then 2 else t

theorem normal_form5 {n q t : ℕ} (M : Fin (8 * q + 6 + 1) → Matrix (Fin n) (Fin n) ℤ)
    (hent : ∀ i j k, M i j k = 0 ∨ M i j k = 1 ∨ M i j k = -1)
    (hdisj : ∀ i i', i ≠ i' → ∀ j k, M i j k = 0 ∨ M i' j k = 0)
    (horth : ∀ i, M i * (M i)ᵀ = ((wt5 q t i : ℕ) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hanti : ∀ i i', i ≠ i' → M i * (M i')ᵀ + M i' * (M i)ᵀ = 0) :
    Nonempty (Fam5 (Fin n) q t) := by
  have hs0 : wt5 q t 0 = 1 := by simp [wt5]
  have hP' := nfg_P' (wt5 q t) M horth hs0
  let e : Fin (8 * q + 4) → Fin (8 * q + 6 + 1) := fun i => ⟨(i : ℕ) + 1, by omega⟩
  let b : Fin (8 * q + 6 + 1) := ⟨8 * q + 5, by omega⟩
  let c : Fin (8 * q + 6 + 1) := ⟨8 * q + 6, by omega⟩
  have hev : ∀ i, ((e i : Fin (8 * q + 6 + 1)) : ℕ) = (i : ℕ) + 1 := fun _ => rfl
  have hbv : (b : ℕ) = 8 * q + 5 := rfl
  have hcv : (c : ℕ) = 8 * q + 6 := rfl
  have h0v : ((0 : Fin (8 * q + 6 + 1)) : ℕ) = 0 := rfl
  have he0 : ∀ i, e i ≠ 0 := by
    intro i h
    have := congrArg Fin.val h
    rw [hev, h0v] at this
    omega
  have hb0 : b ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    rw [hbv, h0v] at this
    omega
  have hc0 : c ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    rw [hcv, h0v] at this
    omega
  have heb : ∀ i, e i ≠ b := by
    intro i h
    have := congrArg Fin.val h
    rw [hev, hbv] at this
    omega
  have hec : ∀ i, e i ≠ c := by
    intro i h
    have := congrArg Fin.val h
    rw [hev, hcv] at this
    omega
  have hbc : b ≠ c := by
    intro h
    have := congrArg Fin.val h
    rw [hbv, hcv] at this
    omega
  have hee : ∀ i i', i ≠ i' → e i ≠ e i' := by
    intro i i' hii h
    have := congrArg Fin.val h
    rw [hev, hev] at this
    exact hii (Fin.ext (by omega))
  have hwe : ∀ i, wt5 q t (e i) = 1 := by
    intro i
    unfold wt5
    rw [hev, if_pos (by omega)]
  have hwb : wt5 q t b = 2 := by
    unfold wt5
    rw [hbv, if_neg (by omega), if_pos rfl]
  have hwc : wt5 q t c = t := by
    unfold wt5
    rw [hcv, if_neg (by omega), if_neg (by omega)]
  exact ⟨{
    A := fun i => (M 0)ᵀ * M (e i)
    B := (M 0)ᵀ * M b
    C := (M 0)ᵀ * M c
    entA := fun i => nf5_ent M hent hP' (e i)
    entB := nf5_ent M hent hP' b
    entC := nf5_ent M hent hP' c
    skewA := fun i => nfg_skew (wt5 q t) M horth hanti hs0 (e i) (he0 i)
    skewB := nfg_skew (wt5 q t) M horth hanti hs0 b hb0
    skewC := nfg_skew (wt5 q t) M horth hanti hs0 c hc0
    sqA := fun i => by
      rw [nfg_sq (wt5 q t) M horth hanti hs0 (e i) (he0 i), hwe i, Nat.cast_one, one_smul]
    sqB := by
      rw [nfg_sq (wt5 q t) M horth hanti hs0 b hb0, hwb, ← neg_smul]
      norm_num
    sqC := by
      rw [nfg_sq (wt5 q t) M horth hanti hs0 c hc0, hwc, ← neg_smul]
    antiAA := fun i i' hii =>
      nfg_anti (wt5 q t) M horth hanti hs0 (e i) (e i') (he0 i) (he0 i') (hee i i' hii)
    antiAB := fun i => nfg_anti (wt5 q t) M horth hanti hs0 (e i) b (he0 i) hb0 (heb i)
    antiAC := fun i => nfg_anti (wt5 q t) M horth hanti hs0 (e i) c (he0 i) hc0 (hec i)
    antiBC := nfg_anti (wt5 q t) M horth hanti hs0 b c hb0 hc0 hbc
    disjAA := fun i i' hii => nf5_disj M hent hP' hdisj (e i) (e i') (hee i i' hii)
    disjAB := fun i => nf5_disj M hent hP' hdisj (e i) b (heb i)
    disjAC := fun i => nf5_disj M hent hP' hdisj (e i) c (hec i)
    disjBC := nf5_disj M hent hP' hdisj b c hbc }⟩

end OD4.FiveQ
