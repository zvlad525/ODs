import OD4.Weak.Statement

/-!
# The form of the conjecture for any squarefree type with a weak solution

`eades_two_coset`: `c` squarefree weights with a weak solution, `g₁` prime to all of them, and `e`
a number whose product with `c` is a permutation of `c` up to squares. Then for `a = 2` the
conjecture holds for every `s` whose squarefree parts are, in some order, those of `e g₁ c`.
-/

open Matrix OD3.Statement OD4.Pairs

namespace OD4.Weak

/-- **General theorem.** -/
theorem eades_two_coset (c : Fin 4 → ℕ) (hc : ∀ i, Squarefree (c i)) (hW : HasWeak c)
    (e : ℕ) (τ : Equiv.Perm (Fin 4)) (he : ∀ i, ∃ k, 0 < k ∧ e * c i = c (τ i) * k ^ 2)
    (g1 : ℕ) (hg1 : 0 < g1) (hcop : ∀ i, Nat.Coprime g1 (c i))
    (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) (σ : Equiv.Perm (Fin 4))
    (h : ∀ i, IsSquare (s (σ i) * (e * g1 * c i))) :
    ∃ K, ∀ k, K ≤ k → ∃ M : Fin 4 → Matrix (Fin (2 ^ 2 * k)) (Fin (2 ^ 2 * k)) ℤ,
      IsOD (2 ^ 2 * k) 4 s M := by
  obtain ⟨g0, k0, hg0, hk0, hgk, hsf⟩ := Nat.sq_mul_squarefree_of_pos hg1
  have cpos : ∀ i, 0 < c i := fun i => Nat.pos_of_ne_zero (hc i).ne_zero
  have sfc : ∀ i, Squarefree (c i * g0) := by
    intro i
    have h0 : Nat.Coprime g0 (c i) :=
      Nat.Coprime.coprime_dvd_left ⟨k0 ^ 2, by rw [← hgk, mul_comm]⟩ (hcop i)
    rw [Nat.squarefree_mul h0.symm]
    exact ⟨hc i, hsf⟩
  have part : ∀ i, ∃ y, s (σ i) = c (τ i) * g0 * y ^ 2 := by
    intro i
    obtain ⟨k, hk, hek⟩ := he i
    have hc0 : 0 < c (τ i) * g0 := Nat.mul_pos (cpos _) hg0
    have sq : IsSquare (s (σ i) * (c (τ i) * g0)) := by
      refine isSquare_of_sq_mul (m := k0 * k) (Nat.mul_ne_zero hk0.ne' hk.ne') ?_
      have e3 : e * g1 * c i = c (τ i) * g0 * (k0 * k) ^ 2 := by
        calc e * g1 * c i = k0 ^ 2 * g0 * (e * c i) := by rw [← hgk]; ring
          _ = c (τ i) * g0 * (k0 * k) ^ 2 := by rw [hek]; ring
      have e2 : k0 * k * (k0 * k) * (s (σ i) * (c (τ i) * g0)) = s (σ i) * (e * g1 * c i) := by
        rw [e3]; ring
      rw [e2]
      exact h i
    obtain ⟨t, x, y, -, ht, -, hy, ha, hb⟩ := same_part (hs (σ i)) hc0 sq
    have hy1 : y = 1 := by
      have : y * y ∣ c (τ i) * g0 := ⟨t, by rw [hb]; ring⟩
      exact Nat.isUnit_iff.1 (sfc (τ i) y this)
    refine ⟨x, ?_⟩
    rw [ha, hb, hy1, one_pow, mul_one]
  choose y hy using part
  set π : Equiv.Perm (Fin 4) := τ.symm.trans σ with hπ
  obtain ⟨N, hN⟩ := weak_large (times_squares (closure hW g0) (fun i => y (τ.symm i)))
  refine ⟨N, fun k hk => ?_⟩
  have h' := (hN k hk).comp π.symm π.symm.injective
  have ee : (fun i => g0 * c i * y (τ.symm i) ^ 2) ∘ π.symm = s := by
    funext i
    have := hy (τ.symm (π.symm i))
    have e1 : σ (τ.symm (π.symm i)) = i := by
      show π (π.symm i) = i
      exact π.apply_symm_apply i
    rw [e1, Equiv.apply_symm_apply] at this
    rw [Function.comp_apply, this, mul_comm g0]
  rw [ee] at h'
  exact h'

end OD4.Weak
