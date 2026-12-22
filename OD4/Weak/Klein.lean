import OD4.Pairs.Arith

/-!
# The types whose squarefree parts are those of `(g, p g, q g, p q g)`

For different primes `p`, `q`. `klein_form`: if `s (σ i)` times the `i`-th of `g, p g, q g, p q g`
is a square for every `i`, then `s (π i) = c i · g₁ · m i²` for a permutation `π`, where
`c = (1, p, q, p q)`.
-/

namespace OD4.Weak

open OD4.Pairs

def c4 (p q : ℕ) : Fin 4 → ℕ := ![1, p, q, p * q]

/-- Multiplication by `e ∣ p q` permutes `1, p, q, p q` up to squares. -/
lemma klein (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (e : ℕ) (he : e ∣ p * q) :
    ∃ τ : Equiv.Perm (Fin 4), ∀ i, ∃ k, 0 < k ∧ e * c4 p q i = c4 p q (τ i) * k ^ 2 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.1 he
  have hp0 := hp.pos
  have hq0 := hq.pos
  rcases (Nat.dvd_prime hp).1 ha with h1 | h1 <;> rcases (Nat.dvd_prime hq).1 hb with h2 | h2 <;>
    subst a b
  · exact ⟨Equiv.refl _, fun i => ⟨1, one_pos, by simp⟩⟩
  · refine ⟨(Equiv.swap 0 2).trans (Equiv.swap 1 3), fun i => ?_⟩
    fin_cases i
    · exact ⟨1, one_pos, by show 1 * q * 1 = q * 1 ^ 2; ring⟩
    · exact ⟨1, one_pos, by show 1 * q * p = p * q * 1 ^ 2; ring⟩
    · exact ⟨q, hq0, by show 1 * q * q = 1 * q ^ 2; ring⟩
    · exact ⟨q, hq0, by show 1 * q * (p * q) = p * q ^ 2; ring⟩
  · refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 2 3), fun i => ?_⟩
    fin_cases i
    · exact ⟨1, one_pos, by show p * 1 * 1 = p * 1 ^ 2; ring⟩
    · exact ⟨p, hp0, by show p * 1 * p = 1 * p ^ 2; ring⟩
    · exact ⟨1, one_pos, by show p * 1 * q = p * q * 1 ^ 2; ring⟩
    · exact ⟨p, hp0, by show p * 1 * (p * q) = q * p ^ 2; ring⟩
  · refine ⟨(Equiv.swap 0 3).trans (Equiv.swap 1 2), fun i => ?_⟩
    fin_cases i
    · exact ⟨1, one_pos, by show p * q * 1 = p * q * 1 ^ 2; ring⟩
    · exact ⟨p, hp0, by show p * q * p = q * p ^ 2; ring⟩
    · exact ⟨q, hq0, by show p * q * q = p * q ^ 2; ring⟩
    · exact ⟨p * q, Nat.mul_pos hp0 hq0, by show p * q * (p * q) = 1 * (p * q) ^ 2; ring⟩

lemma klein_form (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (s : Fin 4 → ℕ)
    (hs : ∀ i, 0 < s i) (g : ℕ) (hg : 0 < g) (σ : Equiv.Perm (Fin 4))
    (h : ∀ i, IsSquare (s (σ i) * (![g, p * g, q * g, p * q * g] i))) :
    ∃ (g1 : ℕ) (π : Equiv.Perm (Fin 4)) (m : Fin 4 → ℕ), ∀ i, s (π i) = c4 p q i * g1 * m i ^ 2 := by
  obtain ⟨g0, k0, hg0, hk0, hgk, hsf⟩ := Nat.sq_mul_squarefree_of_pos hg
  set e := Nat.gcd g0 (p * q) with he
  obtain ⟨g1, hg1⟩ : e ∣ g0 := Nat.gcd_dvd_left _ _
  have hepq : e ∣ p * q := Nat.gcd_dvd_right _ _
  have hsf1 : Squarefree g1 := hsf.squarefree_of_dvd ⟨e, by rw [hg1, mul_comm]⟩
  have hg1pos : 0 < g1 := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hg1; omega
  -- `g1` is prime to `p q`
  have coppq : Nat.Coprime g1 (p * q) := by
    refine Nat.coprime_of_dvd fun r hr h1 h6 => ?_
    have hr0 : r ∣ g0 := by rw [hg1]; exact h1.mul_left _
    have hre : r ∣ e := Nat.dvd_gcd hr0 h6
    have : r * r ∣ g0 := by
      have h := Nat.mul_dvd_mul hre h1
      rwa [← hg1] at h
    exact hr.not_isUnit (hsf r this)
  have sfc : ∀ i, Squarefree (c4 p q i * g1) := by
    intro i
    have hc : c4 p q i ∣ p * q := by
      fin_cases i
      · exact one_dvd _
      · exact dvd_mul_right _ _
      · exact dvd_mul_left _ _
      · exact dvd_refl _
    have hsc : Squarefree (c4 p q i) := by
      have h2 : Squarefree (p * q) := by
        rw [Nat.squarefree_mul ((Nat.coprime_primes hp hq).2 hpq)]
        exact ⟨hp.squarefree, hq.squarefree⟩
      exact h2.squarefree_of_dvd hc
    rw [Nat.squarefree_mul (Nat.Coprime.coprime_dvd_left hc coppq.symm)]
    exact ⟨hsc, hsf1⟩
  obtain ⟨τ, hτ⟩ := klein p q hp hq e hepq
  have cpos : ∀ t, 0 < c4 p q t := by
    intro t
    fin_cases t
    · exact one_pos
    · exact hp.pos
    · exact hq.pos
    · exact Nat.mul_pos hp.pos hq.pos
  -- the variable `σ i` has the squarefree part `c (τ i) · g1`
  have part : ∀ i, ∃ y, s (σ i) = c4 p q (τ i) * g1 * y ^ 2 := by
    intro i
    obtain ⟨k, hk, hek⟩ := hτ i
    have e1 : (![g, p * g, q * g, p * q * g] : Fin 4 → ℕ) i = c4 p q i * g := by
      fin_cases i <;> simp [c4]
    have hc0 : 0 < c4 p q (τ i) * g1 := Nat.mul_pos (cpos _) hg1pos
    have sq : IsSquare (s (σ i) * (c4 p q (τ i) * g1)) := by
      refine isSquare_of_sq_mul (m := k0 * k) (Nat.mul_ne_zero hk0.ne' hk.ne') ?_
      have e2 : k0 * k * (k0 * k) * (s (σ i) * (c4 p q (τ i) * g1))
          = s (σ i) * (c4 p q i * g) := by
        have e3 : c4 p q i * g = c4 p q (τ i) * g1 * (k0 * k) ^ 2 := by
          calc c4 p q i * g = k0 ^ 2 * g1 * (e * c4 p q i) := by rw [← hgk, hg1]; ring
            _ = c4 p q (τ i) * g1 * (k0 * k) ^ 2 := by rw [hek]; ring
        rw [e3]; ring
      rw [e2, ← e1]
      exact h i
    obtain ⟨t, x, y, -, ht, -, hy, ha, hb⟩ := same_part (hs (σ i)) hc0 sq
    have hy1 : y = 1 := by
      have : y * y ∣ c4 p q (τ i) * g1 := ⟨t, by rw [hb]; ring⟩
      exact Nat.isUnit_iff.1 (sfc (τ i) y this)
    refine ⟨x, ?_⟩
    rw [ha, hb, hy1, one_pow, mul_one]
  choose y hy using part
  refine ⟨g1, τ.symm.trans σ, fun i => y (τ.symm i), fun i => ?_⟩
  rw [Equiv.trans_apply, hy, Equiv.apply_symm_apply]

end OD4.Weak
