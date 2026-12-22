import OD4.Weak.Circulant

/-!
# The weak solution of type `(1, 2, 11, 22)` over `Z_21`

`code j h` describes the block `j` at the position `h`: `0` is empty, and `± v` says that the entry
`± 1` belongs to the variable `v` (the variables `1, 2, 3, 4` have the weights `1, 2, 11, 22`).
-/

namespace OD4.Weak

def code : Fin 4 → ZMod 21 → ℤ :=
  ![![0, 0, 4, -3, 0, 0, -3, 0, 4, 0, 0, 4, -3, 0, -4, 0, 0, 0, 0, 0, 0],
    ![3, 4, -4, 0, 4, 4, 0, 0, -4, 0, 0, -4, 0, 0, 2, 0, 4, 4, 0, 0, 4],
    ![0, -3, 0, 0, -3, 0, 0, -1, 0, 0, 3, 0, 0, 3, 0, 0, -3, 0, 0, 3, 0],
    ![2, 0, 0, -4, 0, 0, -4, 0, 0, 4, -4, 0, -4, -4, -3, 4, 0, 0, 4, -4, 0]]

def y12 (i j : Fin 4) (h : ZMod 21) : ℤ :=
  if code j h = ((i : ℕ) : ℤ) + 1 then 1 else if code j h = -(((i : ℕ) : ℤ) + 1) then -1 else 0

lemma y12_ent (i j : Fin 4) (h : ZMod 21) : y12 i j h = 0 ∨ y12 i j h = 1 ∨ y12 i j h = -1 := by
  unfold y12
  split_ifs <;> simp

lemma y12_disj (i l j : Fin 4) (hil : i ≠ l) (h : ZMod 21) : y12 i j h = 0 ∨ y12 l j h = 0 := by
  have hne : (i : ℕ) ≠ (l : ℕ) := fun e => hil (Fin.ext e)
  by_cases h1 : y12 i j h = 0
  · exact Or.inl h1
  refine Or.inr ?_
  unfold y12 at h1 ⊢
  split_ifs at h1 ⊢ <;> omega

theorem weak_sol12 : HasWeak ![1, 2, 11, 22] := by
  refine ⟨ZMod 21, inferInstance, inferInstance, by decide,
    ⟨ofCirculant y12 y12_ent y12_disj ?_ ?_⟩⟩
  · decide +kernel
  · decide +kernel

end OD4.Weak
