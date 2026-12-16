import ODs.Normal
import ODs.Six.Bridge6
import ODs.Six.Main6

/-!
# `OD(n; 1, 1, 1, 1, 1, 1, 2, 3)` forces `32 ∣ n`: the statements

This file contains the two definitions and the theorems; everything else is in the files that
it imports.

(S1) `IsFamily53 A₁ A₂ A₃ A₄ A₅ B C`: a (5,3)-family of order `n` (an `(r, t)`-family with
`r = 5`, `t = 3`).  Theorem `family53_thirtytwo_dvd`: then `32 ∣ n`.

(S2) `IsCoeffOD11111123 M`: `M 0, ..., M 7` are the coefficient matrices of an
`OD(n; 1, 1, 1, 1, 1, 1, 2, 3)` (the coefficient matrix equations).  Theorem `od_iff_family53` is
the normal form lemma for this type, and theorem `od11111123_thirtytwo_dvd`: then `32 ∣ n`.
-/

open Matrix

namespace ODs

/-- (S1) A (5,3)-family of order `n`: the matrices `A₁, ..., A₅, B, C` have entries in
`{0, 1, -1}`, are skew, pairwise anticommute, have the squares `-I` (five times), `-2I`, `-3I`, and
the supports of `I, A₁, ..., A₅, B, C` are pairwise disjoint. -/
def IsFamily53 {n : ℕ} (A₁ A₂ A₃ A₄ A₅ B C : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  let L : Fin 7 → Matrix (Fin n) (Fin n) ℤ := ![A₁, A₂, A₃, A₄, A₅, B, C]
  let s : Fin 7 → ℤ := ![1, 1, 1, 1, 1, 2, 3]
  let S : Fin 8 → Matrix (Fin n) (Fin n) ℤ := ![1, A₁, A₂, A₃, A₄, A₅, B, C]
  (∀ p i j, L p i j = 0 ∨ L p i j = 1 ∨ L p i j = -1) ∧
  (∀ p, (L p)ᵀ = -L p) ∧
  (∀ p q, p ≠ q → L p * L q = -(L q * L p)) ∧
  (∀ p, L p * L p = -(s p • (1 : Matrix (Fin n) (Fin n) ℤ))) ∧
  (∀ p q, p ≠ q → ∀ i j, S p i j = 0 ∨ S q i j = 0)

/-- (S2) The coefficient matrices `M 0, ..., M 7` of an `OD(n; 1, 1, 1, 1, 1, 1, 2, 3)`: entries
in `{0, 1, -1}`, pairwise disjoint supports, `M p * (M p)ᵀ = w p • I` with the weights
`w = (1, 1, 1, 1, 1, 1, 2, 3)`, and `M p * (M q)ᵀ + M q * (M p)ᵀ = 0` for `p ≠ q`. -/
def IsCoeffOD11111123 {n : ℕ} (M : Fin 8 → Matrix (Fin n) (Fin n) ℤ) : Prop :=
  let w : Fin 8 → ℤ := ![1, 1, 1, 1, 1, 1, 2, 3]
  (∀ p i j, M p i j = 0 ∨ M p i j = 1 ∨ M p i j = -1) ∧
  (∀ p q, p ≠ q → ∀ i j, M p i j = 0 ∨ M q i j = 0) ∧
  (∀ p, M p * (M p)ᵀ = w p • (1 : Matrix (Fin n) (Fin n) ℤ)) ∧
  (∀ p q, p ≠ q → M p * (M q)ᵀ + M q * (M p)ᵀ = 0)

/-- (S1) The order of a (5,3)-family is divisible by `32`. -/
theorem family53_thirtytwo_dvd {n : ℕ} (A₁ A₂ A₃ A₄ A₅ B C : Matrix (Fin n) (Fin n) ℤ)
    (h : IsFamily53 A₁ A₂ A₃ A₄ A₅ B C) : 32 ∣ n := by
  obtain ⟨hent, hsk, hac, hsq, hdisj⟩ := h
  have hd : ∀ p q : Fin 7, p ≠ q → ∀ i j,
      (![A₁, A₂, A₃, A₄, A₅, B, C] : Fin 7 → Matrix (Fin n) (Fin n) ℤ) p i j = 0 ∨
      (![A₁, A₂, A₃, A₄, A₅, B, C] : Fin 7 → Matrix (Fin n) (Fin n) ℤ) q i j = 0 := by
    intro p q hpq i j
    have := hdisj p.succ q.succ (fun h' => hpq (Fin.succ_injective _ h')) i j
    simpa only [Matrix.cons_val_succ] using this
  have := (FamR.ofList7 _ hent hsk hac hsq hd).thirtytwo_dvd
  simpa using this

/-- the forward direction of the normal form lemma in the shape of `IsFamily53` -/
lemma isFamily53_of_normal {n : ℕ} (N : Fin 8 → Matrix (Fin n) (Fin n) ℤ)
    (hent : ∀ p i j, N p i j = 0 ∨ N p i j = 1 ∨ N p i j = -1)
    (hdisj : ∀ p q, p ≠ q → ∀ i j, N p i j = 0 ∨ N q i j = 0) (h0 : N 0 = 1)
    (hsk : ∀ p, p ≠ 0 → (N p)ᵀ = -N p)
    (hac : ∀ p q, p ≠ 0 → q ≠ 0 → p ≠ q → N p * N q = -(N q * N p))
    (hsq : ∀ p, p ≠ 0 → N p * N p =
      -((![1, 1, 1, 1, 1, 1, 2, 3] : Fin 8 → ℤ) p • (1 : Matrix (Fin n) (Fin n) ℤ))) :
    IsFamily53 (N 1) (N 2) (N 3) (N 4) (N 5) (N 6) (N 7) := by
  have hL : (![N 1, N 2, N 3, N 4, N 5, N 6, N 7] : Fin 7 → Matrix (Fin n) (Fin n) ℤ)
      = fun p => N p.succ := by
    funext p; fin_cases p <;> rfl
  have hS : (![1, N 1, N 2, N 3, N 4, N 5, N 6, N 7] : Fin 8 → Matrix (Fin n) (Fin n) ℤ) = N := by
    funext p; fin_cases p
    · exact h0.symm
    all_goals rfl
  have hs : ∀ p : Fin 7, (![1, 1, 1, 1, 1, 2, 3] : Fin 7 → ℤ) p =
      (![1, 1, 1, 1, 1, 1, 2, 3] : Fin 8 → ℤ) p.succ := by decide
  dsimp only [IsFamily53]
  rw [hS, hL]
  refine ⟨fun p => hent p.succ, fun p => hsk p.succ (Fin.succ_ne_zero p), ?_, ?_, hdisj⟩
  · intro p q hpq
    exact hac p.succ q.succ (Fin.succ_ne_zero p) (Fin.succ_ne_zero q)
      (fun h => hpq (Fin.succ_injective _ h))
  · intro p
    rw [hs p]
    exact hsq p.succ (Fin.succ_ne_zero p)

/-- The normal form lemma for the type `(1, 1, 1, 1, 1, 1, 2, 3)`: an
`OD(n; 1, 1, 1, 1, 1, 1, 2, 3)` exists if and only if a (5,3)-family of order `n` exists. -/
theorem od_iff_family53 {n : ℕ} :
    (∃ M : Fin 8 → Matrix (Fin n) (Fin n) ℤ, IsCoeffOD11111123 M) ↔
      ∃ A₁ A₂ A₃ A₄ A₅ B C : Matrix (Fin n) (Fin n) ℤ, IsFamily53 A₁ A₂ A₃ A₄ A₅ B C := by
  constructor
  · rintro ⟨M, hent, hdisj, hsq, hanti⟩
    obtain ⟨hNent, hNdisj, hN0, hNsk, hNac, hNsq⟩ :=
      normal_form M ![1, 1, 1, 1, 1, 1, 2, 3] 0 rfl hent hdisj hsq hanti
    exact ⟨_, _, _, _, _, _, _, isFamily53_of_normal (fun p => (M 0)ᵀ * M p) hNent hNdisj hN0
      hNsk hNac hNsq⟩
  · rintro ⟨A₁, A₂, A₃, A₄, A₅, B, C, hent, hsk, hac, hsq, hdisj⟩
    set M : Fin 8 → Matrix (Fin n) (Fin n) ℤ := ![1, A₁, A₂, A₃, A₄, A₅, B, C] with hM
    have hMs : ∀ p : Fin 7,
        M p.succ = (![A₁, A₂, A₃, A₄, A₅, B, C] : Fin 7 → Matrix (Fin n) (Fin n) ℤ) p := by
      intro p; rfl
    have hs : ∀ p : Fin 7, (![1, 1, 1, 1, 1, 2, 3] : Fin 7 → ℤ) p =
        (![1, 1, 1, 1, 1, 1, 2, 3] : Fin 8 → ℤ) p.succ := by decide
    have hcoef := coeff_of_normal M ![1, 1, 1, 1, 1, 1, 2, 3] 0 rfl rfl
      (fun p hp => by
        obtain ⟨q, rfl⟩ := Fin.exists_succ_eq.mpr hp
        rw [hMs]; exact hsk q)
      (fun p q hp hq hpq => by
        obtain ⟨p', rfl⟩ := Fin.exists_succ_eq.mpr hp
        obtain ⟨q', rfl⟩ := Fin.exists_succ_eq.mpr hq
        rw [hMs, hMs]
        exact hac p' q' (fun h => hpq (by rw [h])))
      (fun p hp => by
        obtain ⟨q, rfl⟩ := Fin.exists_succ_eq.mpr hp
        rw [hMs, ← hs q]; exact hsq q)
    refine ⟨M, ?_, hdisj, hcoef.1, hcoef.2⟩
    intro p i j
    by_cases hp : p = 0
    · subst hp
      have : M 0 = 1 := rfl
      rw [this, Matrix.one_apply]
      split_ifs <;> simp
    · obtain ⟨q, rfl⟩ := Fin.exists_succ_eq.mpr hp
      rw [hMs]; exact hent q i j

/-- (S2) If an `OD(n; 1, 1, 1, 1, 1, 1, 2, 3)` exists, then `32 ∣ n`. -/
theorem od11111123_thirtytwo_dvd {n : ℕ} (M : Fin 8 → Matrix (Fin n) (Fin n) ℤ)
    (h : IsCoeffOD11111123 M) : 32 ∣ n := by
  obtain ⟨A₁, A₂, A₃, A₄, A₅, B, C, hF⟩ := od_iff_family53.mp ⟨M, h⟩
  exact family53_thirtytwo_dvd A₁ A₂ A₃ A₄ A₅ B C hF

end ODs
