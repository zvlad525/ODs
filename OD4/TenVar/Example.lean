import OD4.Merge

/-!
# The hypotheses can be met: an `OD(32;1,1,1,1,1,1,1,1,1,1)`

Ten signed permutation matrices: the matrix number `i` has in the row `x` one entry, in the column
`x xor a i`, with the sign given by the parity of the binary word `b i and (x xor a i)`.
-/

open Matrix Finset OD3.Statement

namespace OD4.TenVar.Example

def a : Fin 10 → ℕ := ![0, 16, 24, 12, 8, 4, 28, 22, 20, 23]
def b : Fin 10 → ℕ := ![0, 16, 8, 24, 28, 20, 4, 12, 14, 15]

def move (i : Fin 10) (x : Fin 32) : Fin 32 := Fin.ofNat 32 (x.val ^^^ a i)

def sgn (i : Fin 10) (y : Fin 32) : ℤ :=
  (-1) ^ (∑ t ∈ range 5, ((b i &&& y.val).testBit t).toNat)

def M (i : Fin 10) : Matrix (Fin 32) (Fin 32) ℤ :=
  Matrix.of fun x y => if y = move i x then sgn i y else 0

lemma move_move : ∀ i x, move i (move i x) = x := by decide

lemma move_inj : ∀ i j x, move i x = move j x → i = j := by decide

lemma sgn_sq (i : Fin 10) (y : Fin 32) : sgn i y * sgn i y = 1 := by
  rw [sgn, ← mul_pow]; simp

lemma sgn_anti : ∀ i j x, i ≠ j →
    sgn i (move i x) * sgn j (move i x) + sgn j (move j x) * sgn i (move j x) = 0 := by decide

lemma move_comm : ∀ i j x, move j (move i x) = move i (move j x) := by decide

lemma mul_apply' (i j : Fin 10) (x z : Fin 32) :
    (M i * (M j)ᵀ) x z
      = if z = move j (move i x) then sgn i (move i x) * sgn j (move i x) else 0 := by
  have h : (M i * (M j)ᵀ) x z = sgn i (move i x) * M j z (move i x) := by
    rw [Matrix.mul_apply, sum_eq_single (move i x)]
    · simp [M]
    · intro y _ hy; simp [M, hy]
    · simp
  rw [h]
  have e : move i x = move j z ↔ z = move j (move i x) :=
    ⟨fun h => by rw [h, move_move], fun h => by rw [h, move_move]⟩
  simp only [M, Matrix.of_apply, e, mul_ite, mul_zero]

theorem isOD_example : IsOD 32 10 (fun _ => 1) M where
  entries i x y := by
    simp only [M, Matrix.of_apply, sgn]
    split_ifs
    · rcases neg_one_pow_eq_or ℤ (∑ t ∈ range 5, ((b i &&& y.val).testBit t).toNat) with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · exact Or.inl rfl
  disjoint i j hij x y := by
    by_cases h : y = move i x
    · refine Or.inr ?_
      have : y ≠ move j x := fun h' => hij (move_inj i j x (h.symm.trans h'))
      simp [M, this]
    · exact Or.inl (by simp [M, h])
  orth i := by
    ext x z
    rw [mul_apply', move_move]
    simp [Matrix.one_apply, sgn_sq, eq_comm]
  anti i j hij := by
    ext x z
    rw [Matrix.add_apply, mul_apply', mul_apply', move_comm j i, Matrix.zero_apply]
    split_ifs
    · exact sgn_anti i j x hij
    · simp

end OD4.TenVar.Example
