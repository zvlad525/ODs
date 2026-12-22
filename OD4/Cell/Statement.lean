import ODs.StatementAll
import OD4.Cell.Main

/-!
# The orders of the orthogonal designs `OD(n; 1_m, 2, 3)`

`OD3.Statement.IsOD n u s M` says that the integer matrices `M 0, ..., M (u-1)` of order `n` are the
coefficient matrices of an `OD(n; s 0, ..., s (u-1))`: entries in `{0, 1, -1}`, pairwise disjoint
supports, `M i (M i)ᵀ = s i I` and `M i (M l)ᵀ + M l (M i)ᵀ = 0` for `i ≠ l`.

The type `(1_m, 2, 3)` has `m` weights `1`, then the weights `2` and `3`. For every `m ≥ 2`:

* `ladder_nonexist`: the order of an `OD(n; 1_m, 2, 3)` is divisible by `2 ^ (m / 2 + 2)`
  (`m / 2` is rounded down);
* `ladder_exist`: an `OD(n; 1_m, 2, 3)` exists for every `n` divisible by `2 ^ (m / 2 + 2)`;
* `ladder_iff`: both together.
-/

open Matrix OD3.Statement

namespace OD4.Cell

/-- If `m ≥ 2` and an `OD(n; 1_m, 2, 3)` exists, then `2 ^ (m / 2 + 2)` divides `n`. -/
theorem ladder_nonexist (m n : ℕ) (hm : 2 ≤ m) (M : Fin (m + 2) → Matrix (Fin n) (Fin n) ℤ)
    (h : IsOD n (m + 2) (fun i => if (i : ℕ) < m then 1 else if (i : ℕ) = m then 2 else 3) M) :
    2 ^ (m / 2 + 2) ∣ n := by
  by_cases h8 : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 7
  · exact ODs.thm7b_full m n hm (Or.inr h8) M h
  · obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    obtain ⟨F⟩ := nonempty_mlist_of_isOD M h
    have h1 := F.ladder_dvd (by omega)
    rwa [Fintype.card_fin] at h1

/-- If `m ≥ 2` and `2 ^ (m / 2 + 2)` divides `n`, then an `OD(n; 1_m, 2, 3)` exists. -/
theorem ladder_exist (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ^ (m / 2 + 2) ∣ n) :
    ∃ M : Fin (m + 2) → Matrix (Fin n) (Fin n) ℤ,
      IsOD n (m + 2) (fun i => if (i : ℕ) < m then 1 else if (i : ℕ) = m then 2 else 3) M := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  obtain ⟨F⟩ := exists_mlist (r := r) (by omega) hn
  exact ⟨F.coef, F.isOD⟩

/-- For `m ≥ 2`, an `OD(n; 1_m, 2, 3)` exists if and only if `2 ^ (m / 2 + 2)` divides `n`. -/
theorem ladder_iff (m n : ℕ) (hm : 2 ≤ m) :
    (∃ M : Fin (m + 2) → Matrix (Fin n) (Fin n) ℤ,
      IsOD n (m + 2) (fun i => if (i : ℕ) < m then 1 else if (i : ℕ) = m then 2 else 3) M) ↔
    2 ^ (m / 2 + 2) ∣ n :=
  ⟨fun ⟨M, h⟩ => ladder_nonexist m n hm M h, ladder_exist m n hm⟩

end OD4.Cell
