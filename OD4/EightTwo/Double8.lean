import OD4.FiveQ.Double

/-!
# Seven matrices and two matrices that commute with them give a design with eight ones

Let `G 0, G 1` be the coefficient matrices of an `OD(n; w 0, w 1)` and let `E 0, ..., E 6` be skew, pairwise
anticommuting signed matrices with disjoint supports and zero diagonal which commute with `G k` and `(G k)ᵀ`. Then
`I`, `diag(E i, -E i)` and `[0, G k; -(G k)ᵀ, 0]` are the coefficient matrices of an `OD(2n; 1_8, w 0, w 1)`.
-/

open Matrix OD3.Statement

namespace OD4.EightTwo

open OD4.FiveQ

section

variable {n : ℕ} (E : Fin 7 → Matrix (Fin n) (Fin n) ℤ) (G : Fin 2 → Matrix (Fin n) (Fin n) ℤ)

def big : Fin 1 ⊕ Fin 7 ⊕ Fin 2 → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ
  | .inl _ => fromBlocks 1 0 0 1
  | .inr (.inl i) => fromBlocks (E i) 0 0 (-E i)
  | .inr (.inr k) => fromBlocks 0 (G k) (-(G k)ᵀ) 0

def bigW (w : Fin 2 → ℕ) : Fin 1 ⊕ Fin 7 ⊕ Fin 2 → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr k) => w k

theorem double8 (w : Fin 2 → ℕ) (hG : IsOD n 2 w G)
    (hent : ∀ i a b, E i a b = 0 ∨ E i a b = 1 ∨ E i a b = -1) (hsk : ∀ i, (E i)ᵀ = -E i)
    (horth : ∀ i, E i * (E i)ᵀ = 1) (hanti : ∀ i j, i ≠ j → E i * (E j)ᵀ + E j * (E i)ᵀ = 0)
    (hdis : ∀ i j, i ≠ j → ∀ a b, E i a b = 0 ∨ E j a b = 0) (hdiag : ∀ i a, E i a a = 0)
    (hc : ∀ i k, E i * G k = G k * E i) (hct : ∀ i k, E i * (G k)ᵀ = (G k)ᵀ * E i)
    (g : Fin 10 ≃ Fin 1 ⊕ Fin 7 ⊕ Fin 2) (s : Fin 10 → ℕ) (hs : ∀ i, s i = bigW w (g i)) :
    ∃ M : Fin 10 → Matrix (Fin (n + n)) (Fin (n + n)) ℤ, IsOD (n + n) 10 s M := by
  have m01 : ∀ x : ℤ, x = 0 ∨ x = 1 ∨ x = -1 → -x = 0 ∨ -x = 1 ∨ -x = -1 := by
    rintro x (h | h | h) <;> simp [h]
  have one01 : ∀ a b : Fin n, (1 : Matrix (Fin n) (Fin n) ℤ) a b = 0 ∨
      (1 : Matrix (Fin n) (Fin n) ℤ) a b = 1 ∨ (1 : Matrix (Fin n) (Fin n) ℤ) a b = -1 := by
    intro a b; rw [one_apply]; split_ifs <;> simp
  have z01 : (0 : ℤ) = 0 ∨ (0 : ℤ) = 1 ∨ (0 : ℤ) = -1 := Or.inl rfl
  have h1 : ∀ k x y, big E G k x y = 0 ∨ big E G k x y = 1 ∨ big E G k x y = -1 := by
    rintro (_ | i | k) (a | a) (b | b) <;>
      simp only [big, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.neg_apply, transpose_apply] <;>
      first
        | exact Or.inl trivial
        | exact z01
        | exact one01 _ _
        | exact hent _ _ _
        | exact m01 _ (hent _ _ _)
        | exact hG.entries _ _ _
        | exact m01 _ (hG.entries _ _ _)
  have d1 : ∀ i (a b : Fin n), (1 : Matrix (Fin n) (Fin n) ℤ) a b = 0 ∨ E i a b = 0 := by
    intro i a b
    by_cases h : a = b
    · subst h; exact Or.inr (hdiag i a)
    · exact Or.inl (one_apply_ne h)
  have h2 : ∀ k l, k ≠ l → ∀ x y, big E G k x y = 0 ∨ big E G l x y = 0 := by
    rintro (i0 | i | k) (j0 | j | l) hkl (a | a) (b | b) <;>
      simp only [big, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.neg_apply, transpose_apply, neg_eq_zero, true_or, or_true]
    all_goals first
      | exact (hkl (congrArg Sum.inl (Subsingleton.elim _ _))).elim
      | exact d1 _ _ _
      | exact (d1 _ _ _).symm
      | exact hdis _ _ (fun h => hkl (by rw [h])) _ _
      | exact hG.disjoint _ _ (fun h => hkl (by rw [h])) _ _
  have h3 : ∀ k, big E G k * (big E G k)ᵀ = ((bigW w k : ℕ) : ℤ) • 1 := by
    have one2 : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ) = fromBlocks 1 0 0 1 :=
      fromBlocks_one.symm
    rintro (_ | i | k) <;> rw [one2, fromBlocks_smul] <;>
      simp only [big, bigW, fromBlocks_transpose, fromBlocks_multiply, smul_zero]
    · simp
    · simp [transpose_neg, horth]
    · simp only [transpose_zero, transpose_neg, transpose_transpose, Matrix.zero_mul, Matrix.mul_zero,
        add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero]
      rw [hG.orth k, IsOD.transpose_orth hG k]
  have c1 : ∀ i, fromBlocks (1 : Matrix (Fin n) (Fin n) ℤ) 0 0 1 * (fromBlocks (E i) 0 0 (-E i))ᵀ +
      fromBlocks (E i) 0 0 (-E i) * (fromBlocks (1 : Matrix (Fin n) (Fin n) ℤ) 0 0 1)ᵀ = 0 := by
    intro i
    rw [fromBlocks_one, transpose_one, Matrix.one_mul, Matrix.mul_one, fromBlocks_transpose, fromBlocks_add,
      transpose_neg, hsk]
    simp
  have c2 : ∀ k, fromBlocks (1 : Matrix (Fin n) (Fin n) ℤ) 0 0 1 * (fromBlocks 0 (G k) (-(G k)ᵀ) 0)ᵀ +
      fromBlocks 0 (G k) (-(G k)ᵀ) 0 * (fromBlocks (1 : Matrix (Fin n) (Fin n) ℤ) 0 0 1)ᵀ = 0 := by
    intro k
    rw [fromBlocks_one, transpose_one, Matrix.one_mul, Matrix.mul_one, fromBlocks_transpose, fromBlocks_add]
    simp
  have c3 : ∀ i k, fromBlocks (E i) 0 0 (-E i) * (fromBlocks 0 (G k) (-(G k)ᵀ) 0)ᵀ +
      fromBlocks 0 (G k) (-(G k)ᵀ) 0 * (fromBlocks (E i) 0 0 (-E i))ᵀ = 0 := by
    intro i k
    simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, transpose_zero, transpose_neg,
      transpose_transpose, hsk, neg_neg, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.neg_mul, Matrix.mul_neg, neg_zero]
    rw [hc, hct]
    simp
  have h4 : ∀ k l, k ≠ l → big E G k * (big E G l)ᵀ + big E G l * (big E G k)ᵀ = 0 := by
    rintro (i0 | i | k) (j0 | j | l) hkl <;> simp only [big]
    · exact (hkl (congrArg Sum.inl (Subsingleton.elim _ _))).elim
    · exact c1 j
    · exact c2 l
    · rw [add_comm]; exact c1 i
    · have hij : i ≠ j := fun h => hkl (by rw [h])
      simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, transpose_zero, transpose_neg,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        neg_zero]
      rw [hanti i j hij]
      exact fromBlocks_zero
    · exact c3 i l
    · rw [add_comm]; exact c2 k
    · rw [add_comm]; exact c3 j k
    · have hkl' : k ≠ l := fun h => hkl (by rw [h])
      simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, transpose_zero, transpose_neg,
        transpose_transpose, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul,
        Matrix.mul_neg, neg_neg, neg_zero]
      rw [hG.anti k l hkl', IsOD.transpose_anti hG k l hkl']
      simp
  exact ⟨_, isOD_of_index finSumFinEquiv (fun i => big E G (g i)) (fun i => h1 _)
    (fun i j h => h2 _ _ (g.injective.ne h)) (fun i => by rw [hs]; exact h3 _)
    (fun i j h => h4 _ _ (g.injective.ne h))⟩

end

end OD4.EightTwo
