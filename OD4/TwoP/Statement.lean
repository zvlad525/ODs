import OD4.Merge
import OD4.TwoP.Excl
import OD4.TwoP.Main

/-!
# Exactly two weights divisible by an odd prime, orders `32 k`, `k` odd: statements

`HasOD n s` says that an orthogonal design of order `n` and type `s` exists (`OD4/Merge.lean`). The criterion `Excl` is in
`Excl.lean`.

* `two_weights`: `k` odd, ten integer matrices `X l` of order `32 k` with `X l (X l)ᵀ = c l I` and
  `X l (X m)ᵀ + X m (X l)ᵀ = 0` for `l ≠ m`, `p` an odd prime. If `c i = p r` and `c j = p s` (`i ≠ j`) with `r`, `s` not
  divisible by `p`, and the other eight numbers `c l` are not divisible by `p`, then `-r s` is a square modulo `p`.
* `two_weights_od`: the same for an orthogonal design of order `32 k`.
* `no_od_of_excl`: a type that satisfies the criterion `Excl p` for an odd prime `p` is not the type of an orthogonal design of
  order `32 k`, `k` odd.
-/

open Matrix

namespace OD4.TwoP

/-- Ten integer matrices of order `32 k`, `k` odd, with `X l (X l)ᵀ = c l I` and `X l (X m)ᵀ + X m (X l)ᵀ = 0`: if exactly two of
the numbers `c l` are divisible by the odd prime `p`, both exactly once, `c i = p r` and `c j = p s`, then `- r s` is a square
modulo `p`. -/
theorem two_weights {k : ℕ} (hk : Odd k) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (c : Fin 10 → ℤ)
    (X : Fin 10 → Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ)
    (horth : ∀ l, X l * (X l)ᵀ = c l • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ))
    (hanti : ∀ l m, l ≠ m → X l * (X m)ᵀ + X m * (X l)ᵀ = 0)
    (i j : Fin 10) (hij : i ≠ j) (r s : ℤ) (hi : c i = p * r) (hj : c j = p * s)
    (hr : ¬ (p : ℤ) ∣ r) (hs : ¬ (p : ℤ) ∣ s) (hl : ∀ l, l ≠ i → l ≠ j → ¬ (p : ℤ) ∣ c l) :
    IsSquare ((-(r * s) : ℤ) : ZMod p) :=
  two_weights_int hk p hp2 c X horth hanti i j hij r s hi hj hr hs hl

/-- The same for an orthogonal design of order `32 k`, `k` odd, with ten variables. -/
theorem two_weights_od {k : ℕ} (hk : Odd k) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (t : Fin 10 → ℕ)
    (h : HasOD (32 * k) t) (i j : Fin 10) (hij : i ≠ j) (r s : ℕ) (hi : t i = p * r) (hj : t j = p * s)
    (hr : ¬ p ∣ r) (hs : ¬ p ∣ s) (hl : ∀ l, l ≠ i → l ≠ j → ¬ p ∣ t l) :
    IsSquare ((-((r : ℤ) * (s : ℤ)) : ℤ) : ZMod p) := by
  obtain ⟨M, hM⟩ := h
  refine two_weights hk p hp2 (fun l => ((t l : ℕ) : ℤ)) M hM.orth hM.anti i j hij r s ?_ ?_ ?_ ?_ ?_
  · show ((t i : ℕ) : ℤ) = _
    rw [hi, Nat.cast_mul]
  · show ((t j : ℕ) : ℤ) = _
    rw [hj, Nat.cast_mul]
  · exact fun h => hr (Int.natCast_dvd_natCast.1 h)
  · exact fun h => hs (Int.natCast_dvd_natCast.1 h)
  · exact fun l h h' h'' => hl l h h' (Int.natCast_dvd_natCast.1 h'')

/-- A type that satisfies the criterion `Excl p` for an odd prime `p` is not the type of an orthogonal design of order `32 k`,
`k` odd. -/
theorem no_od_of_excl {k : ℕ} (hk : Odd k) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (t : Fin 10 → ℕ)
    (h : Excl p t) : ¬ HasOD (32 * k) t := by
  haveI := Fact.mk hp
  obtain ⟨i, j, hij, hd, hi2, hj2, hx⟩ := h
  intro hD
  have hi := (Nat.mul_div_cancel' ((hd i).2 (Or.inl rfl))).symm
  have hj := (Nat.mul_div_cancel' ((hd j).2 (Or.inr rfl))).symm
  generalize t i / p = r at hi hx
  generalize t j / p = s at hj hx
  have hr : ¬ p ∣ r := fun h => hi2 (by rw [hi, pow_two]; exact Nat.mul_dvd_mul_left p h)
  have hs : ¬ p ∣ s := fun h => hj2 (by rw [hj, pow_two]; exact Nat.mul_dvd_mul_left p h)
  obtain ⟨y, hy⟩ := two_weights_od hk p hp2 t hD i j hij r s hi hj hr hs
    (fun l h h' h'' => ((hd l).1 h'').elim h h')
  refine hx y.val (ZMod.val_lt y) ?_
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast at hy ⊢
  rw [ZMod.natCast_zmod_val]
  linear_combination (-1 : ZMod p) * hy

end OD4.TwoP
