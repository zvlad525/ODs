import OD4.Weak.Design
import OD4.Weak.Closure
import OD4.Weak.Sol1236
import OD4.Weak.Sol12
import OD4.Weak.Klein
import OD4.Eades.Defs

/-!
# The weak block lemma, the closure under `g`, and the class `(1, 2, 3, 6)`

`closure`, `times_squares` and `weak_1236` are in `Closure.lean` and `Sol1236.lean`.
-/

open Matrix OD3.Statement OD4.FiveQ

namespace OD4.Weak

/-- **Weak block lemma.** A weak solution on `κ` gives an `OD(4 |κ|; s)`. -/
theorem weak_design {κ : Type} [Fintype κ] [DecidableEq κ] {u : ℕ} {s : Fin u → ℕ}
    (S : WeakSol κ s) : HasOD (4 * Fintype.card κ) s :=
  design S

/-- With `|κ|` odd: all large orders `4 n`. -/
theorem weak_large {u : ℕ} {s : Fin u → ℕ} (h : HasWeak s) :
    ∃ N, ∀ n, N ≤ n → HasOD (4 * n) s := by
  obtain ⟨κ, _, _, hodd, ⟨S⟩⟩ := h
  have h := weak_design S
  have e : 4 * Fintype.card κ = 2 ^ 2 * Fintype.card κ := by norm_num
  rw [e] at h
  obtain ⟨N, hN⟩ := exists_large hodd h
  exact ⟨N, fun n hn => hN n hn⟩

/-- **Theorem B.** An `OD(4n; g m₁², 2g m₂², 3g m₃², 6g m₄²)` exists for all large `n`. (No
positivity is needed.) -/
theorem theorem_B (g m1 m2 m3 m4 : ℕ) : ∃ N, ∀ n, N ≤ n →
    HasOD (4 * n) ![g * m1 ^ 2, 2 * g * m2 ^ 2, 3 * g * m3 ^ 2, 6 * g * m4 ^ 2] := by
  have h := weak_large (times_squares (closure weak_1236 g) ![m1, m2, m3, m4])
  have e : (fun i => g * (![1, 2, 3, 6] : Fin 4 → ℕ) i * (![m1, m2, m3, m4] : Fin 4 → ℕ) i ^ 2)
      = ![g * m1 ^ 2, 2 * g * m2 ^ 2, 3 * g * m3 ^ 2, 6 * g * m4 ^ 2] := by
    funext i
    fin_cases i <;> simp [mul_comm]
  rwa [e] at h

/-- **The form of the conjecture, for two different primes.** If there is a weak solution of type
`(1, p, q, p q)`, then for `a = 2` it holds for every `s` whose squarefree parts are, in some order,
those of `(g, p g, q g, p q g)`.

For a type `(1, a, b, a b)` with `a` or `b` not prime the same `closure` and `times_squares` give all
large orders for every `(g m₁², a g m₂², b g m₃², a b g m₄²)`. For `g` prime to `a b` (and `a b`
squarefree) these are all the types with the squarefree parts `(g, a g, b g, a b g)`; for other `g`
the squarefree parts can be others and are not covered by this statement. -/
theorem eades_two_klein (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hW : HasWeak ![1, p, q, p * q]) (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) (g : ℕ) (hg : 0 < g)
    (σ : Equiv.Perm (Fin 4)) (h : ∀ i, IsSquare (s (σ i) * (![g, p * g, q * g, p * q * g] i))) :
    ∃ K, ∀ k, K ≤ k → ∃ M : Fin 4 → Matrix (Fin (2 ^ 2 * k)) (Fin (2 ^ 2 * k)) ℤ,
      IsOD (2 ^ 2 * k) 4 s M := by
  obtain ⟨g1, π, m, hm⟩ := klein_form p q hp hq hpq s hs g hg σ h
  obtain ⟨N, hN⟩ := weak_large (times_squares (closure hW g1) m)
  refine ⟨N, fun k hk => ?_⟩
  have h' := (hN k hk).comp π.symm π.symm.injective
  have e : (fun i => g1 * (![1, p, q, p * q] : Fin 4 → ℕ) i * m i ^ 2) ∘ π.symm = s := by
    funext i
    have := hm (π.symm i)
    rw [Equiv.apply_symm_apply] at this
    rw [Function.comp_apply, this]
    show g1 * c4 p q _ * _ = c4 p q _ * g1 * _
    rw [mul_comm g1]
  rw [e] at h'
  exact h'

/-- The instance `(1, 2, 3, 6)`. -/
theorem eades_two_1236 (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) (g : ℕ) (hg : 0 < g)
    (σ : Equiv.Perm (Fin 4)) (h : ∀ i, IsSquare (s (σ i) * (![g, 2 * g, 3 * g, 6 * g] i))) :
    ∃ K, ∀ k, K ≤ k → ∃ M : Fin 4 → Matrix (Fin (2 ^ 2 * k)) (Fin (2 ^ 2 * k)) ℤ,
      IsOD (2 ^ 2 * k) 4 s M :=
  eades_two_klein 2 3 Nat.prime_two Nat.prime_three (by decide) weak_1236 s hs g hg σ
    (by simpa using h)

/-- **The weak solution of type `(1, 2, 11, 22)`** over `Z_21`. -/
theorem weak_1_2_11_22 : HasWeak ![1, 2, 11, 22] := weak_sol12

/-- An `OD(84; 1, 2, 11, 22)`. -/
theorem od_84 : HasOD 84 ![1, 2, 11, 22] := by
  obtain ⟨S⟩ : Nonempty (WeakSol (ZMod 21) ![1, 2, 11, 22]) :=
    ⟨ofCirculant y12 y12_ent y12_disj (by decide +kernel) (by decide +kernel)⟩
  have h := weak_design S
  rwa [ZMod.card] at h

/-- The conjecture for `a = 2` for the class of `(1, 2, 11, 22)`. -/
theorem eades_two_1_2_11_22 (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) (g : ℕ) (hg : 0 < g)
    (σ : Equiv.Perm (Fin 4)) (h : ∀ i, IsSquare (s (σ i) * (![g, 2 * g, 11 * g, 22 * g] i))) :
    ∃ K, ∀ k, K ≤ k → ∃ M : Fin 4 → Matrix (Fin (2 ^ 2 * k)) (Fin (2 ^ 2 * k)) ℤ,
      IsOD (2 ^ 2 * k) 4 s M :=
  eades_two_klein 2 11 Nat.prime_two Nat.prime_eleven (by decide) weak_1_2_11_22 s hs g hg σ
    (by simpa using h)

end OD4.Weak
