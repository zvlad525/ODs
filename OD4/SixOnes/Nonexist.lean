import OD3.Statement
import OD3.StatementRat
import OD3.StatementRat2
import OD4.SixOnes.Core
import OD4.SixOnes.Defs

/-!
# The conditions for designs

`normal`: the normal form of a design with the first weight 1, as a family of rational matrices with indices from 1.
The theorems for the lists of weights follow from `OD4/SixOnes/Core.lean`.
-/

open Matrix OD3 OD3.Statement

namespace OD4.SixOnes

/-- the normal form -/
lemma normal {n u : ℕ} {s : Fin (u + 1) → ℕ} {M : Fin (u + 1) → Matrix (Fin n) (Fin n) ℤ}
    (h : IsOD n (u + 1) s M) (h0 : s 0 = 1) (s' : ℕ → ℕ) (hs' : ∀ i : Fin (u + 1), s' i = s i) :
    ∃ N : ℕ → Matrix (Fin n) (Fin n) ℚ, RatFam N s' u := by
  obtain ⟨h1, h2, h3⟩ := OD3.StatementRat2.rat_normal_form n u s _ (OD3.StatementRat.isRatFamily_of_isOD h) h0
  let M' : Fin (u + 1) → Matrix (Fin n) (Fin n) ℚ := fun i => (M i).map (Int.cast : ℤ → ℚ)
  let N : ℕ → Matrix (Fin n) (Fin n) ℚ := fun i =>
    if hi : i - 1 < u then (M' 0)ᵀ * M' (Fin.succ ⟨i - 1, hi⟩) else 0
  have hN : ∀ i (hi : i - 1 < u), N i = (M' 0)ᵀ * M' (Fin.succ ⟨i - 1, hi⟩) := fun i hi => dif_pos hi
  refine ⟨N, ?_, ?_, ?_⟩
  · intro i hi1 hi2
    rw [hN i (by omega)]
    exact h1 _
  · intro i hi1 hi2
    rw [hN i (by omega)]
    refine (h2 ⟨i - 1, by omega⟩).trans ?_
    rw [← hs']
    simp only [Fin.val_succ]
    rw [Nat.sub_add_cancel hi1]
  · intro i j hi1 hi2 hj1 hj2 hij
    rw [hN i (by omega), hN j (by omega)]
    exact h3 _ _ (fun e => hij (by have := congrArg Fin.val e; simp only at this; omega))

/-- The matrices of the core for a design whose first `8q+6` weights are 1: every further matrix of the normal form gives
an `Ext`, and two of them anticommute. -/
lemma core_of {q k u : ℕ} {s : Fin (u + 1) → ℕ} {M : Fin (u + 1) → Matrix (Fin (8 * 16 ^ q * k)) (Fin (8 * 16 ^ q * k)) ℤ}
    (h : IsOD (8 * 16 ^ q * k) (u + 1) s M) (hu : 8 * q + 5 ≤ u) (s' : ℕ → ℕ)
    (hs' : ∀ i : Fin (u + 1), s' i = s i) (hone : ∀ i ≤ 8 * q + 5, s' i = 1) :
    ∃ (e J : Matrix (Fin (8 * 16 ^ q * k)) (Fin (8 * 16 ^ q * k)) ℚ)
      (X : ℕ → Matrix (Fin (8 * 16 ^ q * k)) (Fin (8 * 16 ^ q * k)) ℚ), Core k e J ∧
      (∀ i, 8 * q + 5 < i → i ≤ u → Ext e J (X i) (s' i)) ∧
      ∀ i j, 8 * q + 5 < i → i ≤ u → 8 * q + 5 < j → j ≤ u → i ≠ j → X i * X j = -(X j * X i) := by
  obtain ⟨N, hN⟩ := normal h (by rw [← hs']; exact hone _ (Nat.zero_le _)) s' hs'
  have hQ : CliffordFamily N (8 * q + 5) := by
    refine ⟨fun i h1 h2 => ⟨hN.skew i h1 (by omega), ?_⟩, fun i j h1 h2 h3 h4 h5 =>
      hN.anti i j h1 (by omega) h3 (by omega) h5⟩
    rw [hN.sq i h1 (by omega), hone i h2]
    simp
  obtain ⟨e, J, Y, h1, h2, h3⟩ := exists_core q k rfl N hQ
  have hA : ∀ i, 8 * q + 5 < i → i ≤ u → ∀ l, 1 ≤ l → l ≤ 8 * q + 5 → N i * N l = -(N l * N i) :=
    fun i hi1 hi2 l hl1 hl2 => hN.anti i l (by omega) hi2 hl1 (by omega) (by omega)
  refine ⟨e, J, fun i => Y * N i, h1, fun i hi1 hi2 => ?_, fun i j hi1 hi2 hj1 hj2 hij => ?_⟩
  · exact h2 (N i) (s' i) (hN.skew i (by omega) hi2) (hN.sq i (by omega) hi2) (hA i hi1 hi2)
  · show (Y * N i) * (Y * N j) = -((Y * N j) * (Y * N i))
    rw [h3 _ _ (hA i hi1 hi2), h3 _ _ (hA j hj1 hj2), hN.anti i j (by omega) hi2 (by omega) hj2 hij]

/-! ## The theorems -/

section

variable {q k : ℕ}

theorem six_only (hk : Odd k) (w : ℕ) {M : Fin (8 * q + 7) → Matrix (Fin (8 * 16 ^ q * k)) (Fin (8 * 16 ^ q * k)) ℤ}
    (h : IsOD (8 * 16 ^ q * k) (8 * q + 7) (fun i => if (i : ℕ) < 8 * q + 6 then 1 else w) M) :
    ∃ x y : ℤ, (w : ℤ) = x ^ 2 + y ^ 2 := by
  obtain ⟨e, J, X, h1, h2, -⟩ := core_of (u := 8 * q + 6) h (by omega)
    (fun i => if i < 8 * q + 6 then 1 else w) (fun _ => rfl) (fun i hi => if_pos (by omega))
  have h3 := h2 (8 * q + 6) (by omega) le_rfl
  rw [if_neg (lt_irrefl _)] at h3
  exact core_two_squares h1 hk h3

theorem two_only (hk : Odd k) (s t : ℕ)
    {M : Fin (8 * q + 6 + 2) → Matrix (Fin (8 * 16 ^ q * k)) (Fin (8 * 16 ^ q * k)) ℤ}
    (h : IsOD (8 * 16 ^ q * k) (8 * q + 6 + 2) (two (8 * q + 6) s t) M) :
    (∃ z : ℤ, ((s * t : ℕ) : ℤ) = z ^ 2) ∧ (∃ x y : ℤ, (s : ℤ) = x ^ 2 + y ^ 2) ∧
      ∃ x y : ℤ, (t : ℤ) = x ^ 2 + y ^ 2 := by
  obtain ⟨e, J, X, h1, h2, h3⟩ := core_of (u := 8 * q + 6 + 1) h (by omega)
    (fun i => if i < 8 * q + 6 then 1 else if i = 8 * q + 6 then s else t) (fun _ => rfl)
    (fun i hi => if_pos (by omega))
  have hs := h2 (8 * q + 6) (by omega) (by omega)
  have ht := h2 (8 * q + 6 + 1) (by omega) le_rfl
  rw [if_neg (lt_irrefl _), if_pos rfl] at hs
  rw [if_neg (by omega), if_neg (by omega)] at ht
  refine ⟨?_, core_two_squares h1 hk hs, core_two_squares h1 hk ht⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · exact ⟨0, by simp⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · exact ⟨0, by simp⟩
  obtain ⟨z, hz⟩ := core_square h1 hk hs0 ht0 hs ht
    (h3 _ _ (by omega) (by omega) (by omega) le_rfl (by omega))
  exact ⟨z, by rw [hz]; push_cast; ring⟩

theorem three_none (hk : Odd k) (r s t : ℕ) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    {M : Fin (8 * q + 6 + 3) → Matrix (Fin (8 * 16 ^ q * k)) (Fin (8 * 16 ^ q * k)) ℤ}
    (h : IsOD (8 * 16 ^ q * k) (8 * q + 6 + 3) (three (8 * q + 6) r s t) M) : False := by
  obtain ⟨e, J, X, h1, h2, h3⟩ := core_of (u := 8 * q + 6 + 2) h (by omega)
    (fun i => if i < 8 * q + 6 then 1 else if i = 8 * q + 6 then r else if i = 8 * q + 6 + 1 then s else t)
    (fun _ => rfl) (fun i hi => if_pos (by omega))
  have x1 := h2 (8 * q + 6) (by omega) (by omega)
  have x2 := h2 (8 * q + 6 + 1) (by omega) (by omega)
  have x3 := h2 (8 * q + 6 + 2) (by omega) le_rfl
  rw [if_neg (lt_irrefl _), if_pos rfl] at x1
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl] at x2
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at x3
  exact core_three h1 hk hr hs ht x1 x2 x3 (h3 _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
    (h3 _ _ (by omega) (by omega) (by omega) le_rfl (by omega))
    (h3 _ _ (by omega) (by omega) (by omega) le_rfl (by omega))

theorem seven_only (hk : Odd k) (w : ℕ)
    {M : Fin (8 * q + 8) → Matrix (Fin (8 * 16 ^ q * k)) (Fin (8 * 16 ^ q * k)) ℤ}
    (h : IsOD (8 * 16 ^ q * k) (8 * q + 8) (fun i => if (i : ℕ) < 8 * q + 7 then 1 else w) M) :
    ∃ x : ℤ, (w : ℤ) = x ^ 2 := by
  have h1 : IsOD (8 * 16 ^ q * k) (8 * q + 6 + 2) (two (8 * q + 6) 1 w) (fun i => M (id i)) :=
    h.restrict id Function.injective_id _ fun i => by
      have := i.isLt
      unfold two
      simp only [id]
      split_ifs <;> first | rfl | omega
  obtain ⟨⟨z, hz⟩, -⟩ := two_only hk 1 w h1
  exact ⟨z, by rw [← hz, one_mul]⟩

theorem seven_two_none (hk : Odd k) (s t : ℕ) (hs : 0 < s) (ht : 0 < t)
    {M : Fin (8 * q + 7 + 2) → Matrix (Fin (8 * 16 ^ q * k)) (Fin (8 * 16 ^ q * k)) ℤ}
    (h : IsOD (8 * 16 ^ q * k) (8 * q + 7 + 2) (two (8 * q + 7) s t) M) : False := by
  have h1 : IsOD (8 * 16 ^ q * k) (8 * q + 6 + 3) (three (8 * q + 6) 1 s t) (fun i => M (id i)) :=
    h.restrict id Function.injective_id _ fun i => by
      have := i.isLt
      unfold two three
      simp only [id]
      split_ifs <;> first | rfl | omega
  exact three_none hk 1 s t one_pos hs ht h1

theorem eight_none (hk : Odd k) (w : ℕ) (hw : 0 < w)
    {M : Fin (8 * q + 9) → Matrix (Fin (8 * 16 ^ q * k)) (Fin (8 * 16 ^ q * k)) ℤ}
    (h : IsOD (8 * 16 ^ q * k) (8 * q + 9) (fun i => if (i : ℕ) < 8 * q + 8 then 1 else w) M) : False := by
  have h1 : IsOD (8 * 16 ^ q * k) (8 * q + 6 + 3) (three (8 * q + 6) 1 1 w) (fun i => M (id i)) :=
    h.restrict id Function.injective_id _ fun i => by
      have := i.isLt
      unfold three
      simp only [id]
      split_ifs <;> first | rfl | omega
  exact three_none hk 1 1 w one_pos one_pos hw h1

end

end OD4.SixOnes
