import OD3.StatementRat
import OD3.Rational.Normal
import OD3.Rational.Alg5

/-!
# Proofs of the statements of `OD3/StatementRat2.lean`
-/

open Matrix
open OD3.StatementRat (IsRatFamily)

set_option linter.unusedSectionVars false

namespace OD3

lemma StatementRat.IsRatFamily.toEqs {n u : ℕ} {s : Fin u → ℕ}
    {M : Fin u → Matrix (Fin n) (Fin n) ℚ} (h : IsRatFamily n u s M) : RatEqs n u s M := ⟨h.orth, h.anti⟩

/-- leaving out or renumbering the matrices of a rational family through an injective map -/
lemma StatementRat.IsRatFamily.restrict {n u u' : ℕ} {s : Fin u → ℕ}
    {M : Fin u → Matrix (Fin n) (Fin n) ℚ} (h : IsRatFamily n u s M) (f : Fin u' → Fin u) (hf : Function.Injective f)
    (s' : Fin u' → ℕ) (hs' : ∀ i, s' i = s (f i)) : IsRatFamily n u' s' (fun i => M (f i)) :=
  ⟨fun i => by rw [hs' i]; exact h.orth (f i), fun i i' hii => h.anti _ _ (hf.ne hii)⟩

theorem rat_normal_fin (n u : ℕ) (s : Fin (u + 1) → ℕ)
    (M : Fin (u + 1) → Matrix (Fin n) (Fin n) ℚ) (h : IsRatFamily n (u + 1) s M) (hs0 : s 0 = 1) :
    (∀ i : Fin u, ((M 0)ᵀ * M i.succ)ᵀ = -((M 0)ᵀ * M i.succ)) ∧
    (∀ i : Fin u, ((M 0)ᵀ * M i.succ) * ((M 0)ᵀ * M i.succ) =
      -((s i.succ : ℕ) : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)) ∧
    (∀ i j : Fin u, i ≠ j → ((M 0)ᵀ * M i.succ) * ((M 0)ᵀ * M j.succ) =
      -(((M 0)ᵀ * M j.succ) * ((M 0)ᵀ * M i.succ))) := by
  obtain ⟨h1, h2, h3⟩ := rat_normal_core h.toEqs hs0
  exact ⟨fun i => h1 _ (Fin.succ_ne_zero i), fun i => h2 _ (Fin.succ_ne_zero i),
    fun i j hij => h3 _ _ (Fin.succ_ne_zero i) (Fin.succ_ne_zero j)
      (fun e => hij (Fin.succ_injective _ e))⟩

theorem ladder_rat_fin (m n : ℕ) (hm : 2 ≤ m) (hm8 : m % 8 = 2 ∨ m % 8 = 7)
    (M : Fin (m + 2) → Matrix (Fin n) (Fin n) ℚ)
    (h : IsRatFamily n (m + 2)
      (fun i => if (i : ℕ) < m then 1 else if (i : ℕ) = m then 2 else 3) M) :
    2 ^ (m / 2 + 2) ∣ n :=
  ladder_rat_core m hm hm8 M h.toEqs

theorem no_rat_ladder_fin (a n : ℕ) (ha : a % 4 = 2) (ha6 : 6 ≤ a) (hn : 2 ^ a ∣ n)
    (hodd : Odd (n / 2 ^ a)) :
    ¬ ∃ M : Fin (2 * a) → Matrix (Fin n) (Fin n) ℚ,
      IsRatFamily n (2 * a)
        (fun i => if (i : ℕ) < 2 * a - 2 then 1 else if (i : ℕ) = 2 * a - 2 then 2 else 3) M := by
  rintro ⟨M, h⟩
  have hu : 2 * a - 2 + 2 = 2 * a := by omega
  have h' := h.restrict (Fin.cast hu) (Fin.cast_injective hu)
    (fun i => if (i : ℕ) < 2 * a - 2 then 1 else if (i : ℕ) = 2 * a - 2 then 2 else 3)
    (fun i => by simp)
  have hdvd := ladder_rat_core (2 * a - 2) (by omega) (Or.inl (by omega)) _ h'.toEqs
  obtain ⟨k, rfl⟩ := hn
  rw [Nat.mul_div_cancel_left _ (by positivity)] at hodd
  rw [show (2 * a - 2) / 2 + 2 = a + 1 by omega, pow_succ] at hdvd
  have h2 : 2 ∣ k := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ a)).1 hdvd
  obtain ⟨r, hr⟩ := hodd
  omega

theorem no_int_oct7_fin (q n : ℕ) (hn : 16 ^ (q + 1) ∣ n) (hodd : Odd (n / 16 ^ (q + 1))) :
    ¬ ∃ M : Fin (8 * q + 8) → Matrix (Fin n) (Fin n) ℚ,
      IsRatFamily n (8 * q + 8) (fun i => if (i : ℕ) < 8 * q + 7 then 1 else 7) M ∧
        ∀ i a b, ∃ z : ℤ, M i a b = z := by
  rintro ⟨M, h, hint⟩
  exact int_oct7_core q M h.toEqs hint hn hodd

theorem no_int_1111111_7_fin (n : ℕ) (hn : 16 ∣ n) (hodd : Odd (n / 16)) :
    ¬ ∃ M : Fin 8 → Matrix (Fin n) (Fin n) ℚ,
      IsRatFamily n 8 ![1, 1, 1, 1, 1, 1, 1, 7] M ∧ ∀ i a b, ∃ z : ℤ, M i a b = z := by
  rintro ⟨M, h, hint⟩
  have h' := h.restrict id Function.injective_id
    (fun i => if (i : ℕ) < 8 * 0 + 7 then 1 else 7) (fun i => by fin_cases i <;> rfl)
  exact no_int_oct7_fin 0 n (by simpa using hn) (by simpa using hodd) ⟨_, h', fun i a b => hint i a b⟩

end OD3
