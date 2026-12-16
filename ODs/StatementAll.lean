import ODs.Statement
import ODs.StatementSix
import OD3.Statement

/-!
# The nonexistence theorems with one definition of an orthogonal design

`OD3.Statement.IsOD n u s M` (from the library `OD3` of this package) says that
`M 0, ..., M (u-1)` are the coefficient matrices of an `OD(n; s 0, ..., s (u-1))`.  With this one
definition:

(1) `od111123_sixteen_dvd_isOD`: `16 ∣ n` for an `OD(n;1,1,1,1,2,3)`
    (from `od111123_sixteen_dvd`, Statement.lean);
(2) `od11111123_thirtytwo_dvd_isOD`: `32 ∣ n` for an `OD(n;1,1,1,1,1,1,2,3)`
    (from `od11111123_thirtytwo_dvd`, StatementSix.lean);
(3) `thm7b_full`: the order of an `OD(n;1_m,2,3)` is divisible by
    `ℓ(m) = 2^(⌊m/2⌋ + 2)` when `m ≤ 11` or `m % 8 ∈ {0, 1, 2, 3, 7}`.  The cases
    `m % 8 ∈ {0, 1, 2, 3, 7}` are `OD3.Statement.thm7b`; the other cases with `m ≤ 11` are
    `m = 4` (by (1)), `m = 5` (leave out one coefficient matrix of weight 1, then (1)) and
    `m = 6` (by (2)).
-/

open Matrix OD3.Statement

namespace ODs

/-- `IsOD` for the type `(1,1,1,1,2,3)` gives `IsCoeffOD111123` -/
theorem isCoeffOD111123_of_isOD {n : ℕ} {M : Fin 6 → Matrix (Fin n) (Fin n) ℤ}
    (h : IsOD n 6 ![1, 1, 1, 1, 2, 3] M) : IsCoeffOD111123 M := by
  dsimp only [IsCoeffOD111123]
  refine ⟨fun p => h.entries p, fun p q hpq => h.disjoint p q hpq, fun p => ?_,
    fun p q hpq => h.anti p q hpq⟩
  rw [h.orth p]
  fin_cases p <;> simp

/-- `IsOD` for the type `(1,1,1,1,1,1,2,3)` gives `IsCoeffOD11111123` -/
theorem isCoeffOD11111123_of_isOD {n : ℕ} {M : Fin 8 → Matrix (Fin n) (Fin n) ℤ}
    (h : IsOD n 8 ![1, 1, 1, 1, 1, 1, 2, 3] M) : IsCoeffOD11111123 M := by
  dsimp only [IsCoeffOD11111123]
  refine ⟨fun p => h.entries p, fun p q hpq => h.disjoint p q hpq, fun p => ?_,
    fun p q hpq => h.anti p q hpq⟩
  rw [h.orth p]
  fin_cases p <;> simp

/-- If an `OD(n;1,1,1,1,2,3)` exists, then `16` divides `n`. -/
theorem od111123_sixteen_dvd_isOD (n : ℕ) (M : Fin 6 → Matrix (Fin n) (Fin n) ℤ)
    (h : IsOD n 6 ![1, 1, 1, 1, 2, 3] M) : 16 ∣ n :=
  od111123_sixteen_dvd M (isCoeffOD111123_of_isOD h)

/-- If an `OD(n;1,1,1,1,1,1,2,3)` exists, then `32` divides `n`. -/
theorem od11111123_thirtytwo_dvd_isOD (n : ℕ) (M : Fin 8 → Matrix (Fin n) (Fin n) ℤ)
    (h : IsOD n 8 ![1, 1, 1, 1, 1, 1, 2, 3] M) : 32 ∣ n :=
  od11111123_thirtytwo_dvd M (isCoeffOD11111123_of_isOD h)

/-- If `m ≥ 2`, and `m ≤ 11` or `m % 8 ∈ {0, 1, 2, 3, 7}`, then the order of every `OD(n;1_m,2,3)`
is divisible by `ℓ(m) = 2^(⌊m/2⌋ + 2)`. -/
theorem thm7b_full (m n : ℕ) (hm : 2 ≤ m)
    (h11 : m ≤ 11 ∨ m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 7)
    (M : Fin (m + 2) → Matrix (Fin n) (Fin n) ℤ)
    (h : IsOD n (m + 2) (fun i => if (i : ℕ) < m then 1 else if (i : ℕ) = m then 2 else 3) M) :
    2 ^ (m / 2 + 2) ∣ n := by
  by_cases hm8 : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 7
  · exact thm7b m n hm hm8 M h
  have hm456 : m = 4 ∨ m = 5 ∨ m = 6 := by omega
  rcases hm456 with rfl | rfl | rfl
  · -- `m = 4`: the type is `(1,1,1,1,2,3)`
    have h' := h.restrict (u' := 6) (fun i => ⟨i, by omega⟩) (fun i j hij => by
      simpa [Fin.ext_iff] using hij) ![1, 1, 1, 1, 2, 3] (by decide)
    exact od111123_sixteen_dvd_isOD n _ h'
  · -- `m = 5`: leave out the first coefficient matrix of weight `1`
    have h' := h.restrict (u' := 6) (fun i => ⟨i + 1, by omega⟩) (fun i j hij => by
      simpa [Fin.ext_iff] using hij) ![1, 1, 1, 1, 2, 3] (by decide)
    exact od111123_sixteen_dvd_isOD n _ h'
  · -- `m = 6`: the type is `(1,1,1,1,1,1,2,3)`
    have h' := h.restrict (u' := 8) (fun i => ⟨i, by omega⟩) (fun i j hij => by
      simpa [Fin.ext_iff] using hij) ![1, 1, 1, 1, 1, 1, 2, 3] (by decide)
    exact od11111123_thirtytwo_dvd_isOD n _ h'

end ODs
