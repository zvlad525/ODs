import OD3.StatementRat
import OD4.FiveQ.TypesTwo
import OD4.SixOnes.Nonexist

/-!
# Existence

The product step for the designs `OD(8;1_8)`, `OD(24;1_6,2,8)`, and the shift by eight ones.
-/

open Matrix OD3.Statement

namespace OD4.SixOnes

open OD4.FiveQ (exists_prod exists_shifted shift_exists tabM isOD_of_tab)

/-- the weights of the design of order 24 -/
def w28 : Fin 8 → ℕ := ![1, 1, 1, 1, 1, 1, 2, 8]

theorem base28 : ∃ M, IsOD 24 8 w28 M :=
  ⟨_, OD4.FiveQ.base24.restrict ![0, 1, 2, 3, 4, 6, 5, 7] (by decide) _ (by decide)⟩

theorem six_exists (q x y : ℕ) : ∃ k, Odd k ∧ ∃ M, IsOD (8 * 16 ^ q * k) (8 * q + 7)
    (fun i => if (i : ℕ) < 8 * q + 6 then 1 else x ^ 2 + y ^ 2) M :=
  exists_shifted 5 8 _ q _ (by ring)
    (exists_prod OD3.StatementRat.classical_od8 ![1, 1, 1, 1, 1, 1, x, y]
      (![0, 1, 2, 3, 4, 5, 6, 6] : Fin 8 → Fin 7) _ (fun a => by
        rw [Finset.sum_filter]
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
        fin_cases a <;> simp [Fin.ext_iff]))

theorem seven_exists (q x : ℕ) : ∃ k, Odd k ∧ ∃ M, IsOD (8 * 16 ^ q * k) (8 * q + 8)
    (fun i => if (i : ℕ) < 8 * q + 7 then 1 else x ^ 2) M :=
  exists_shifted 6 8 _ q _ (by ring)
    (exists_prod OD3.StatementRat.classical_od8 ![1, 1, 1, 1, 1, 1, 1, x]
      (![0, 1, 2, 3, 4, 5, 6, 7] : Fin 8 → Fin 8) _ (fun a => by
        rw [Finset.sum_filter]
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
        fin_cases a <;> simp [Fin.ext_iff]))

/-- The shift for two more weights. -/
theorem two_shift (n s t : ℕ) (h : ∃ M, IsOD n (6 + 2) (two 6 s t) M) (q : ℕ) :
    ∃ M, IsOD (16 ^ q * n) (8 * q + 6 + 2) (two (8 * q + 6) s t) M := by
  induction q with
  | zero =>
    have e : 8 * 0 + 6 = 6 := rfl
    rw [pow_zero, one_mul, e]
    exact h
  | succ q ih =>
    refine shift_exists (u := 8 * q + 7) _ ih (by rw [pow_succ]; ring) (by omega) _ (fun i => ?_)
    have := i.isLt
    unfold two
    simp only [Fin.val_zero]
    split_ifs <;> first | rfl | omega

/-- From a design of type `(1_6, s, t)` and order `8b`, `b` odd, to the types `(1_{8q+6}, s x², t y²)`. -/
theorem two_exists {b s t : ℕ} (hb : Odd b) (h : ∃ M, IsOD (8 * b) 8 ![1, 1, 1, 1, 1, 1, s, t] M) (q x y : ℕ) :
    ∃ k, Odd k ∧ ∃ M, IsOD (8 * 16 ^ q * k) (8 * q + 6 + 2) (two (8 * q + 6) (s * x ^ 2) (t * y ^ 2)) M := by
  obtain ⟨v, hv, h1⟩ := exists_prod h ![1, 1, 1, 1, 1, 1, x, y]
      (![0, 1, 2, 3, 4, 5, 6, 7] : Fin 8 → Fin (6 + 2)) (two 6 (s * x ^ 2) (t * y ^ 2)) (fun a => by
        rw [Finset.sum_filter]
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
        fin_cases a <;> simp [two, Fin.ext_iff])
  refine ⟨b * v, hb.mul hv, ?_⟩
  have h2 := two_shift _ _ _ h1 q
  rwa [show 16 ^ q * (8 * b * v) = 8 * 16 ^ q * (b * v) by ring] at h2

end OD4.SixOnes
