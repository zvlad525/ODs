import OD3.Rational.Cor

/-!
# The rational construction lemma, part (b), with `Fin` indices

The matrices are numbered by `Fin v`, and the order `2n` is written as `Fin (2 * n)`.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace OD3

theorem b_rat_b_fin (n v t : ℕ) (hv : 3 ≤ v) (ht : 0 < t) (N : Fin v → Matrix (Fin n) (Fin n) ℚ)
    (s : Fin v → ℕ) (hskew : ∀ i, (N i)ᵀ = -N i)
    (hsq : ∀ i, N i * N i = -((s i : ℕ) : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ))
    (hanti : ∀ i j, i ≠ j → N i * N j = -(N j * N i))
    (hs : ∀ i : Fin v, (i : ℕ) < 3 → s i = 1) :
    ∃ N' : Fin (v + 1) → Matrix (Fin (2 * n)) (Fin (2 * n)) ℚ,
      (∀ i, (N' i)ᵀ = -N' i) ∧
      (∀ i : Fin v, N' i.castSucc * N' i.castSucc =
        -((s i : ℕ) : ℚ) • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℚ)) ∧
      N' (Fin.last v) * N' (Fin.last v) = -((t : ℕ) : ℚ) • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℚ) ∧
      (∀ i j, i ≠ j → N' i * N' j = -(N' j * N' i)) := by
  let Nn : ℕ → Matrix (Fin n) (Fin n) ℚ :=
    fun i => if h : 1 ≤ i ∧ i ≤ v then N ⟨i - 1, by omega⟩ else 0
  let sn : ℕ → ℕ := fun i => if h : 1 ≤ i ∧ i ≤ v then s ⟨i - 1, by omega⟩ else 0
  have hNn : ∀ i (h : 1 ≤ i ∧ i ≤ v), Nn i = N ⟨i - 1, by omega⟩ := fun i h => dif_pos h
  have hsn : ∀ i (h : 1 ≤ i ∧ i ≤ v), sn i = s ⟨i - 1, by omega⟩ := fun i h => dif_pos h
  have hfam : RatFam Nn sn v := by
    refine ⟨fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i j h1 h2 h3 h4 hij => ?_⟩
    · rw [hNn i ⟨h1, h2⟩]; exact hskew _
    · rw [hNn i ⟨h1, h2⟩, hsn i ⟨h1, h2⟩]; exact hsq _
    · rw [hNn i ⟨h1, h2⟩, hNn j ⟨h3, h4⟩]
      exact hanti _ _ fun h => hij (by have := congrArg Fin.val h; simp at this; omega)
  have h1 : sn 1 = 1 := by rw [hsn 1 ⟨le_rfl, by omega⟩]; exact hs _ (by simp)
  have h2 : sn 2 = 1 := by rw [hsn 2 ⟨by norm_num, by omega⟩]; exact hs _ (by simp)
  have h3 : sn 3 = 1 := by rw [hsn 3 ⟨by norm_num, by omega⟩]; exact hs _ (by simp)
  obtain ⟨N'', hN''⟩ := stepB Nn sn v hfam hv h1 h2 h3 t ht
  have hR := hN''.reindex (finSumFinEquiv.trans (finCongr (two_mul n).symm))
  refine ⟨fun i => Matrix.reindex (finSumFinEquiv.trans (finCongr (two_mul n).symm))
    (finSumFinEquiv.trans (finCongr (two_mul n).symm)) (N'' ((i : ℕ) + 1)),
    fun i => ?_, fun i => ?_, ?_, fun i j hij => ?_⟩
  · have e := hR.skew ((i : ℕ) + 1) (by omega) (by omega)
    beta_reduce at e
    exact e
  · have e := hR.sq ((i.castSucc : ℕ) + 1) (by omega) (by simp)
    beta_reduce at e
    have hw : (if (i.castSucc : ℕ) + 1 ≤ v then sn ((i.castSucc : ℕ) + 1) else t) = s i := by
      rw [if_pos (by simp), hsn _ ⟨by omega, by simp⟩]
      congr 1
    rw [hw] at e
    exact e
  · have e := hR.sq (((Fin.last v : Fin (v + 1)) : ℕ) + 1) (by omega) (by simp)
    beta_reduce at e
    have hw : (if ((Fin.last v : Fin (v + 1)) : ℕ) + 1 ≤ v then
        sn (((Fin.last v : Fin (v + 1)) : ℕ) + 1) else t) = t := by
      rw [if_neg (by simp)]
    rw [hw] at e
    exact e
  · have e := hR.anti ((i : ℕ) + 1) ((j : ℕ) + 1) (by omega) (by omega) (by omega) (by omega)
      (fun h => hij (Fin.ext (by omega)))
    beta_reduce at e
    exact e

end OD3
