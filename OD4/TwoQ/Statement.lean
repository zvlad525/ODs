import OD4.TwoP.Statement
import OD4.TwoQ.Excl
import OD4.TwoQ.MainQ

/-!
# Three weights divisible by an odd prime, orders `32 k`, `k` odd: statements

`HasOD n s` says that an orthogonal design of order `n` and type `s` exists (`OD4/Merge.lean`). The criteria `ExclA` and
`ExclB` are in `Excl.lean`.

* `three_weights_a`: `k` odd, ten integer matrices `X l` of order `32 k` with `X l (X l)ᵀ = c l I` and
  `X l (X m)ᵀ + X m (X l)ᵀ = 0` for `l ≠ m`, `p` an odd prime. If `c i = p r`, `c j = p s`, `c m = p ^ 2 t` (`i`, `j`, `m`
  different) with `r`, `s`, `t` not divisible by `p`, and the other seven numbers `c l` are not divisible by `p`, then `- r s`
  is a square modulo `p`.
* `three_weights_b`: the same with `c i = p r`, `c j = p ^ 2 s`, `c m = p ^ 2 t`: then `- s t` is a square modulo `p`.
* `three_weights_a_od`, `three_weights_b_od`: the same for an orthogonal design of order `32 k`.
* `no_od_of_exclA`, `no_od_of_exclB`: a type that satisfies the criterion `ExclA p` or `ExclB p` for an odd prime `p` is not
  the type of an orthogonal design of order `32 k`, `k` odd.
* `no_od_seven_types`: seven types with ten variables are not types of orthogonal designs of order `32 k`, `k` odd.
-/

open Matrix

namespace OD4.TwoQ

/-- Ten integer matrices of order `32 k`, `k` odd, with `X l (X l)ᵀ = c l I` and `X l (X m)ᵀ + X m (X l)ᵀ = 0`: if exactly three
of the numbers `c l` are divisible by the odd prime `p`, namely `c i = p r`, `c j = p s`, `c m = p ^ 2 t` with `r`, `s`, `t` not
divisible by `p`, then `- r s` is a square modulo `p`. -/
theorem three_weights_a {k : ℕ} (hk : Odd k) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (c : Fin 10 → ℤ)
    (X : Fin 10 → Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ)
    (horth : ∀ l, X l * (X l)ᵀ = c l • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ))
    (hanti : ∀ l m, l ≠ m → X l * (X m)ᵀ + X m * (X l)ᵀ = 0)
    (i j m : Fin 10) (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) (r s t : ℤ)
    (hi : c i = p * r) (hj : c j = p * s) (hm : c m = p ^ 2 * t)
    (hr : ¬ (p : ℤ) ∣ r) (hs : ¬ (p : ℤ) ∣ s) (ht : ¬ (p : ℤ) ∣ t)
    (hl : ∀ l, l ≠ i → l ≠ j → l ≠ m → ¬ (p : ℤ) ∣ c l) :
    IsSquare ((-(r * s) : ℤ) : ZMod p) :=
  three_int_a hk p hp2 c X horth hanti i j m hij him hjm r s t hi hj hm hr ht hl

/-- The same with one weight `p r` and two weights `p ^ 2 s`, `p ^ 2 t`: then `- s t` is a square modulo `p`. -/
theorem three_weights_b {k : ℕ} (hk : Odd k) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (c : Fin 10 → ℤ)
    (X : Fin 10 → Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ)
    (horth : ∀ l, X l * (X l)ᵀ = c l • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ))
    (hanti : ∀ l m, l ≠ m → X l * (X m)ᵀ + X m * (X l)ᵀ = 0)
    (i j m : Fin 10) (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) (r s t : ℤ)
    (hi : c i = p * r) (hj : c j = p ^ 2 * s) (hm : c m = p ^ 2 * t)
    (hr : ¬ (p : ℤ) ∣ r) (hs : ¬ (p : ℤ) ∣ s) (ht : ¬ (p : ℤ) ∣ t)
    (hl : ∀ l, l ≠ i → l ≠ j → l ≠ m → ¬ (p : ℤ) ∣ c l) :
    IsSquare ((-(s * t) : ℤ) : ZMod p) :=
  three_int_b hk p hp2 c X horth hanti i j m hij him hjm r s t hi hj hm hr hs hl

/-- `three_weights_a` for an orthogonal design of order `32 k`, `k` odd, with ten variables. -/
theorem three_weights_a_od {k : ℕ} (hk : Odd k) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (w : Fin 10 → ℕ)
    (h : HasOD (32 * k) w) (i j m : Fin 10) (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) (r s t : ℕ)
    (hi : w i = p * r) (hj : w j = p * s) (hm : w m = p ^ 2 * t)
    (hr : ¬ p ∣ r) (hs : ¬ p ∣ s) (ht : ¬ p ∣ t) (hl : ∀ l, l ≠ i → l ≠ j → l ≠ m → ¬ p ∣ w l) :
    IsSquare ((-((r : ℤ) * (s : ℤ)) : ℤ) : ZMod p) := by
  obtain ⟨M, hM⟩ := h
  refine three_weights_a hk p hp2 (fun l => ((w l : ℕ) : ℤ)) M hM.orth hM.anti i j m hij him hjm r s t ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show ((w i : ℕ) : ℤ) = _
    rw [hi, Nat.cast_mul]
  · show ((w j : ℕ) : ℤ) = _
    rw [hj, Nat.cast_mul]
  · show ((w m : ℕ) : ℤ) = _
    rw [hm, Nat.cast_mul, Nat.cast_pow]
  · exact fun h => hr (Int.natCast_dvd_natCast.1 h)
  · exact fun h => hs (Int.natCast_dvd_natCast.1 h)
  · exact fun h => ht (Int.natCast_dvd_natCast.1 h)
  · exact fun l h h' h'' h''' => hl l h h' h'' (Int.natCast_dvd_natCast.1 h''')

/-- `three_weights_b` for an orthogonal design of order `32 k`, `k` odd, with ten variables. -/
theorem three_weights_b_od {k : ℕ} (hk : Odd k) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (w : Fin 10 → ℕ)
    (h : HasOD (32 * k) w) (i j m : Fin 10) (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) (r s t : ℕ)
    (hi : w i = p * r) (hj : w j = p ^ 2 * s) (hm : w m = p ^ 2 * t)
    (hr : ¬ p ∣ r) (hs : ¬ p ∣ s) (ht : ¬ p ∣ t) (hl : ∀ l, l ≠ i → l ≠ j → l ≠ m → ¬ p ∣ w l) :
    IsSquare ((-((s : ℤ) * (t : ℤ)) : ℤ) : ZMod p) := by
  obtain ⟨M, hM⟩ := h
  refine three_weights_b hk p hp2 (fun l => ((w l : ℕ) : ℤ)) M hM.orth hM.anti i j m hij him hjm r s t ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show ((w i : ℕ) : ℤ) = _
    rw [hi, Nat.cast_mul]
  · show ((w j : ℕ) : ℤ) = _
    rw [hj, Nat.cast_mul, Nat.cast_pow]
  · show ((w m : ℕ) : ℤ) = _
    rw [hm, Nat.cast_mul, Nat.cast_pow]
  · exact fun h => hr (Int.natCast_dvd_natCast.1 h)
  · exact fun h => hs (Int.natCast_dvd_natCast.1 h)
  · exact fun h => ht (Int.natCast_dvd_natCast.1 h)
  · exact fun l h h' h'' h''' => hl l h h' h'' (Int.natCast_dvd_natCast.1 h''')

/-- if `p ^ 2` divides `a` and `p ^ 3` does not, then `p` does not divide `a / p ^ 2` -/
lemma not_dvd_quot {p a : ℕ} (h2 : p ^ 2 ∣ a) (h3 : ¬ p ^ 3 ∣ a) : ¬ p ∣ a / p ^ 2 := by
  intro h
  apply h3
  obtain ⟨b, hb⟩ := h
  have e : a = p ^ 2 * (a / p ^ 2) := (Nat.mul_div_cancel' h2).symm
  rw [e, hb]
  exact ⟨b, by ring⟩

/-- A type that satisfies the criterion `ExclA p` for an odd prime `p` is not the type of an orthogonal design of order `32 k`,
`k` odd. -/
theorem no_od_of_exclA {k : ℕ} (hk : Odd k) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (w : Fin 10 → ℕ)
    (h : ExclA p w) : ¬ HasOD (32 * k) w := by
  haveI := Fact.mk hp
  obtain ⟨i, j, m, hij, him, hjm, hd, hi2, hj2, hm2, hm3, hx⟩ := h
  intro hD
  have hi := (Nat.mul_div_cancel' ((hd i).2 (Or.inl rfl))).symm
  have hj := (Nat.mul_div_cancel' ((hd j).2 (Or.inr (Or.inl rfl)))).symm
  have hm := (Nat.mul_div_cancel' hm2).symm
  have ht : ¬ p ∣ w m / p ^ 2 := not_dvd_quot hm2 hm3
  generalize w i / p = r at hi hx
  generalize w j / p = s at hj hx
  generalize w m / p ^ 2 = t at hm ht
  have hr : ¬ p ∣ r := fun h => hi2 (by rw [hi, pow_two]; exact Nat.mul_dvd_mul_left p h)
  have hs : ¬ p ∣ s := fun h => hj2 (by rw [hj, pow_two]; exact Nat.mul_dvd_mul_left p h)
  obtain ⟨y, hy⟩ := three_weights_a_od hk p hp2 w hD i j m hij him hjm r s t hi hj hm hr hs ht
    (fun l h h' h'' h''' => by
      rcases (hd l).1 h''' with e | e | e
      · exact h e
      · exact h' e
      · exact h'' e)
  refine hx y.val (ZMod.val_lt y) ?_
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast at hy ⊢
  rw [ZMod.natCast_zmod_val]
  linear_combination (-1 : ZMod p) * hy

/-- A type that satisfies the criterion `ExclB p` for an odd prime `p` is not the type of an orthogonal design of order `32 k`,
`k` odd. -/
theorem no_od_of_exclB {k : ℕ} (hk : Odd k) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (w : Fin 10 → ℕ)
    (h : ExclB p w) : ¬ HasOD (32 * k) w := by
  haveI := Fact.mk hp
  obtain ⟨i, j, m, hij, him, hjm, hd, hi2, hj2, hj3, hm2, hm3, hx⟩ := h
  intro hD
  have hi := (Nat.mul_div_cancel' ((hd i).2 (Or.inl rfl))).symm
  have hj := (Nat.mul_div_cancel' hj2).symm
  have hm := (Nat.mul_div_cancel' hm2).symm
  have hs : ¬ p ∣ w j / p ^ 2 := not_dvd_quot hj2 hj3
  have ht : ¬ p ∣ w m / p ^ 2 := not_dvd_quot hm2 hm3
  generalize w i / p = r at hi
  generalize w j / p ^ 2 = s at hj hs hx
  generalize w m / p ^ 2 = t at hm ht hx
  have hr : ¬ p ∣ r := fun h => hi2 (by rw [hi, pow_two]; exact Nat.mul_dvd_mul_left p h)
  obtain ⟨y, hy⟩ := three_weights_b_od hk p hp2 w hD i j m hij him hjm r s t hi hj hm hr hs ht
    (fun l h h' h'' h''' => by
      rcases (hd l).1 h''' with e | e | e
      · exact h e
      · exact h' e
      · exact h'' e)
  refine hx y.val (ZMod.val_lt y) ?_
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast at hy ⊢
  rw [ZMod.natCast_zmod_val]
  linear_combination (-1 : ZMod p) * hy

/-- None of the types `(1,2,2,2,2,2,2,3,3,9)`, `(1,2,2,2,2,3,3,4,4,9)`, `(1,2,2,2,2,3,3,4,5,5)`, `(1,2,2,2,3,3,4,5,5,5)`,
`(2,2,2,2,2,2,3,3,5,5)`, `(2,2,2,2,2,2,3,3,7,7)`, `(2,2,2,2,3,3,4,4,5,5)` is the type of an orthogonal design of order `32 k`,
`k` odd. -/
theorem no_od_seven_types {k : ℕ} (hk : Odd k) :
    ¬ HasOD (32 * k) ![1, 2, 2, 2, 2, 2, 2, 3, 3, 9] ∧
    ¬ HasOD (32 * k) ![1, 2, 2, 2, 2, 3, 3, 4, 4, 9] ∧
    ¬ HasOD (32 * k) ![1, 2, 2, 2, 2, 3, 3, 4, 5, 5] ∧
    ¬ HasOD (32 * k) ![1, 2, 2, 2, 3, 3, 4, 5, 5, 5] ∧
    ¬ HasOD (32 * k) ![2, 2, 2, 2, 2, 2, 3, 3, 5, 5] ∧
    ¬ HasOD (32 * k) ![2, 2, 2, 2, 2, 2, 3, 3, 7, 7] ∧
    ¬ HasOD (32 * k) ![2, 2, 2, 2, 3, 3, 4, 4, 5, 5] := by
  have h3 : Nat.Prime 3 := by norm_num
  have h32 : (3 : ℕ) ≠ 2 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine no_od_of_exclA hk 3 h3 h32 _ ⟨7, 8, 9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine no_od_of_exclA hk 3 h3 h32 _ ⟨5, 6, 9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine OD4.TwoP.no_od_of_excl hk 3 h3 h32 _ ⟨5, 6, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine OD4.TwoP.no_od_of_excl hk 3 h3 h32 _ ⟨4, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine OD4.TwoP.no_od_of_excl hk 3 h3 h32 _ ⟨6, 7, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine OD4.TwoP.no_od_of_excl hk 3 h3 h32 _ ⟨6, 7, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine OD4.TwoP.no_od_of_excl hk 3 h3 h32 _ ⟨4, 5, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end OD4.TwoQ
