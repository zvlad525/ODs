import OD4.Weak.Circulant

/-!
# Weak solutions from a table of codes

`code j h` describes the block `j` at the position `h`: `0` is empty, and `± v` says that the entry
`± 1` belongs to the variable `v = 1, …, 4`. The supports are then disjoint.
-/

namespace OD4.Weak

variable {n : ℕ} [NeZero n]

/-- the entries of the variable `i` -/
def yc (code : Fin 4 → ZMod n → ℤ) (i j : Fin 4) (h : ZMod n) : ℤ :=
  if code j h = ((i : ℕ) : ℤ) + 1 then 1 else if code j h = -(((i : ℕ) : ℤ) + 1) then -1 else 0

/-- The constructor: only the two sums are left to check. -/
def ofCode (code : Fin 4 → ZMod n → ℤ) (s : Fin 4 → ℕ)
    (sq : ∀ i g, ∑ j, ∑ h, yc code i j h * yc code i j (h - g) = if g = 0 then (s i : ℤ) else 0)
    (anti : ∀ i l, i ≠ l → ∀ g, ∑ j, ∑ h, yc code i j h * yc code l j (h - g)
      + ∑ j, ∑ h, yc code l j h * yc code i j (h - g) = 0) : WeakSol (ZMod n) s :=
  ofCirculant (yc code)
    (fun i j g => by
      unfold yc
      split_ifs <;> simp)
    (fun i l j hil g => by
      have hne : (i : ℕ) ≠ (l : ℕ) := fun e => hil (Fin.ext e)
      by_cases h1 : yc code i j g = 0
      · exact Or.inl h1
      refine Or.inr ?_
      unfold yc at h1 ⊢
      split_ifs at h1 ⊢ <;> omega)
    sq anti

end OD4.Weak
