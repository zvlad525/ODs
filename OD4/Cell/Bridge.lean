import OD4.Cell.Defs
import ODs.Normal
import OD3.Statement

/-!
# Orthogonal designs and m-lists

The normal form lemma for the type `(1_m, 2, 3)`, `m = r + 1`: an `OD(n;1_m,2,3)` gives an `m`-list of
order `n` (`nonempty_mlist_of_isOD`), and an `m`-list on `Fin n` gives an `OD(n;1_m,2,3)`
(`MList.isOD`).
-/

open Matrix Finset ODs
open OD3.Statement (IsOD)

set_option linter.unusedSectionVars false

namespace OD4.Cell

/-- the weights of the type `(1_(r+1), 2, 3)` -/
abbrev wt (r : ℕ) : Fin (r + 1 + 2) → ℕ :=
  fun i => if (i : ℕ) < r + 1 then 1 else if (i : ℕ) = r + 1 then 2 else 3

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- from the matrices of the normal form to an `m`-list -/
def ofNormal (N : Fin (r + 1 + 2) → Matrix ι ι ℤ) (hent : ∀ p, Ent (N p))
    (hdisj : ∀ p q, p ≠ q → ∀ i j, N p i j = 0 ∨ N q i j = 0)
    (hsk : ∀ p, p ≠ 0 → (N p)ᵀ = -N p)
    (hac : ∀ p q, p ≠ 0 → q ≠ 0 → p ≠ q → N p * N q = -(N q * N p))
    (hsq : ∀ p, p ≠ 0 → N p * N p = -(((wt r p : ℕ) : ℤ) • (1 : Matrix ι ι ℤ))) : MList ι r where
  A i := N ⟨i + 1, by omega⟩
  B := N ⟨r + 1, by omega⟩
  C := N ⟨r + 2, by omega⟩
  entA _ := hent _
  entB := hent _
  entC := hent _
  skA _ := hsk _ (by simp [Fin.ext_iff])
  skB := hsk _ (by simp [Fin.ext_iff])
  skC := hsk _ (by simp [Fin.ext_iff])
  acAA i l h := hac _ _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (fun e => h (Fin.ext (by simpa using congrArg Fin.val e)))
  acAB i := hac _ _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (fun e => by have := congrArg Fin.val e; have := i.isLt; simp only at *; omega)
  acAC i := hac _ _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (fun e => by have := congrArg Fin.val e; have := i.isLt; simp only at *; omega)
  acBC := hac _ _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (fun e => by have := congrArg Fin.val e; simp only at *; omega)
  sqA i := by
    rw [hsq _ (by simp [Fin.ext_iff])]
    simp [wt]
  sqB := by
    rw [hsq _ (by simp [Fin.ext_iff])]
    simp [wt]
  sqC := by
    rw [hsq _ (by simp [Fin.ext_iff])]
    simp [wt]
  dAA i l h := hdisj _ _ (fun e => h (Fin.ext (by simpa using congrArg Fin.val e)))
  dAB i := hdisj _ _
    (fun e => by have := congrArg Fin.val e; have := i.isLt; simp only at *; omega)
  dAC i := hdisj _ _
    (fun e => by have := congrArg Fin.val e; have := i.isLt; simp only at *; omega)
  dBC := hdisj _ _ (fun e => by have := congrArg Fin.val e; simp only at *; omega)

/-- the normal form lemma, from a design to an `m`-list -/
theorem nonempty_mlist_of_isOD {n : ℕ} (M : Fin (r + 1 + 2) → Matrix (Fin n) (Fin n) ℤ)
    (h : IsOD n (r + 1 + 2) (wt r) M) : Nonempty (MList (Fin n) r) := by
  obtain ⟨h1, h2, -, h3, h4, h5⟩ := normal_form M (fun p => ((wt r p : ℕ) : ℤ)) 0 (by simp [wt])
    h.entries h.disjoint h.orth h.anti
  exact ⟨ofNormal (fun p => (M 0)ᵀ * M p) h1 h2 h3 h4 h5⟩

namespace MList

variable (F : MList ι r)

/-- the coefficient matrices `I, A 0, ..., A (r-1), B, C` -/
def coef : Fin (r + 1 + 2) → Matrix ι ι ℤ := fun p =>
  if h0 : (p : ℕ) = 0 then 1
  else if h : (p : ℕ) < r + 1 then F.A ⟨p - 1, by omega⟩
  else if (p : ℕ) = r + 1 then F.B else F.C

lemma coef_zero : F.coef 0 = 1 := by simp [coef]

lemma coef_cases (p : Fin (r + 1 + 2)) (hp : p ≠ 0) :
    (∃ i : Fin r, (p : ℕ) = i + 1 ∧ F.coef p = F.A i) ∨ ((p : ℕ) = r + 1 ∧ F.coef p = F.B) ∨
      ((p : ℕ) = r + 2 ∧ F.coef p = F.C) := by
  have hp0 : (p : ℕ) ≠ 0 := fun h => hp (Fin.ext h)
  have hlt := p.isLt
  by_cases h1 : (p : ℕ) < r + 1
  · refine Or.inl ⟨⟨p - 1, by omega⟩, ?_, ?_⟩
    · simp only; omega
    · simp only [coef, dif_neg hp0, dif_pos h1]
  · by_cases h2 : (p : ℕ) = r + 1
    · refine Or.inr (Or.inl ⟨h2, ?_⟩)
      simp only [coef, dif_neg hp0, dif_neg h1, if_pos h2]
    · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
      simp only [coef, dif_neg hp0, dif_neg h1, if_neg h2]

lemma coef_ent (p : Fin (r + 1 + 2)) : Ent (F.coef p) := by
  by_cases hp : p = 0
  · subst hp
    rw [coef_zero]
    intro j k
    rw [one_apply]
    split_ifs <;> simp
  · rcases F.coef_cases p hp with ⟨i, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
    · exact F.entA i
    · exact F.entB
    · exact F.entC

lemma coef_skew (p : Fin (r + 1 + 2)) (hp : p ≠ 0) : (F.coef p)ᵀ = -F.coef p := by
  rcases F.coef_cases p hp with ⟨i, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
  · exact F.skA i
  · exact F.skB
  · exact F.skC

lemma coef_disj (p q : Fin (r + 1 + 2)) (hpq : p ≠ q) (j k : ι) :
    F.coef p j k = 0 ∨ F.coef q j k = 0 := by
  have h0 : ∀ q : Fin (r + 1 + 2), q ≠ 0 → F.coef 0 j k = 0 ∨ F.coef q j k = 0 := by
    intro q hq
    rw [coef_zero]
    by_cases hjk : j = k
    · subst hjk; exact Or.inr (skew_diag (F.coef_skew q hq) j)
    · exact Or.inl (one_apply_ne hjk)
  by_cases hp : p = 0
  · subst hp; exact h0 q (Ne.symm hpq)
  by_cases hq : q = 0
  · subst hq; exact (h0 p hp).symm
  have hne : (p : ℕ) ≠ q := fun h => hpq (Fin.ext h)
  rcases F.coef_cases p hp with ⟨i, hi, h⟩ | ⟨hi, h⟩ | ⟨hi, h⟩ <;>
    rcases F.coef_cases q hq with ⟨l, hl, h'⟩ | ⟨hl, h'⟩ | ⟨hl, h'⟩ <;> rw [h, h']
  · exact F.dAA i l (fun e => hne (by rw [hi, hl, e])) j k
  · exact F.dAB i j k
  · exact F.dAC i j k
  · exact (F.dAB l j k).symm
  · omega
  · exact F.dBC j k
  · exact (F.dAC l j k).symm
  · exact (F.dBC j k).symm
  · omega

lemma coef_anti (p q : Fin (r + 1 + 2)) (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≠ q) :
    F.coef p * F.coef q = -(F.coef q * F.coef p) := by
  have hne : (p : ℕ) ≠ q := fun h => hpq (Fin.ext h)
  rcases F.coef_cases p hp with ⟨i, hi, h⟩ | ⟨hi, h⟩ | ⟨hi, h⟩ <;>
    rcases F.coef_cases q hq with ⟨l, hl, h'⟩ | ⟨hl, h'⟩ | ⟨hl, h'⟩ <;> rw [h, h']
  · exact F.acAA i l (fun e => hne (by rw [hi, hl, e]))
  · exact F.acAB i
  · exact F.acAC i
  · rw [F.acAB l, neg_neg]
  · omega
  · exact F.acBC
  · rw [F.acAC l, neg_neg]
  · rw [F.acBC, neg_neg]
  · omega

lemma coef_sq (p : Fin (r + 1 + 2)) (hp : p ≠ 0) :
    F.coef p * F.coef p = -(((wt r p : ℕ) : ℤ) • (1 : Matrix ι ι ℤ)) := by
  rcases F.coef_cases p hp with ⟨i, hi, h⟩ | ⟨hi, h⟩ | ⟨hi, h⟩ <;> rw [h]
  · have : (p : ℕ) < r + 1 := by have := i.isLt; omega
    rw [F.sqA i]; simp [wt, this]
  · rw [F.sqB]; simp [wt, hi]
  · rw [F.sqC]; simp [wt, hi]

/-- the normal form lemma, from an `m`-list on `Fin n` to a design -/
theorem isOD {n : ℕ} (F : MList (Fin n) r) : IsOD n (r + 1 + 2) (wt r) F.coef := by
  obtain ⟨h1, h2⟩ := coeff_of_normal F.coef (fun p => ((wt r p : ℕ) : ℤ)) 0 (by simp [wt])
    F.coef_zero F.coef_skew F.coef_anti F.coef_sq
  exact ⟨F.coef_ent, F.coef_disj, h1, h2⟩

end MList

end

end OD4.Cell
