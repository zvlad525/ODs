import OD4.FiveQ.Form
import OD4.FiveQ.Statement

/-!
# The type `(1_{8q+5}, 2, t)` in the orders `8 * 16^q * k`, `k` odd: `t = x² + 8y²`

* `od_five_two_t_form`: if an orthogonal design of this type and order exists, then `t = x² + 8y²` for some
  integers `x, y`.
* `od_1111112t_form`: the case `q = 0`, that is, the type `(1,1,1,1,1,2,t)` in the orders `n ≡ 8 (mod 16)`.
  This is `OD2.Statement.od_1111112t_x2_8y2` without its hypothesis `t = x² + 2y²`.
-/

open Matrix

namespace OD4.FiveQ

/-- If `t = x² + 2y²` and `t ≡ 0` or `1 (mod 4)`, then `t = x² + 8y²`. -/
lemma form_of_mod4 (t : ℕ) (h4 : t % 4 = 0 ∨ t % 4 = 1)
    (h : ∃ x y : ℤ, (t : ℤ) = x ^ 2 + 2 * y ^ 2) : ∃ x y : ℤ, (t : ℤ) = x ^ 2 + 8 * y ^ 2 := by
  obtain ⟨x, y, hxy⟩ := h
  rcases Int.even_or_odd y with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact ⟨x, r, by rw [hxy, hr]; ring⟩
  · exfalso
    subst hr
    rcases Int.even_or_odd x with ⟨j, hj⟩ | ⟨j, hj⟩
    · subst hj
      obtain ⟨m, hm⟩ : ∃ m : ℤ, (t : ℤ) = 4 * m + 2 :=
        ⟨j ^ 2 + 2 * r ^ 2 + 2 * r, by rw [hxy]; ring⟩
      omega
    · subst hj
      obtain ⟨m, hm⟩ : ∃ m : ℤ, (t : ℤ) = 4 * m + 3 :=
        ⟨j ^ 2 + j + 2 * r ^ 2 + 2 * r, by rw [hxy]; ring⟩
      omega

/-- If an `OD(n;1_{8q+5},2,t)` exists, where `n = 8 * 16^q * k` with `k` odd, then `t = x² + 8y²` for some
integers `x, y`. -/
theorem od_five_two_t_form (q k n t : ℕ) (hn : n = 8 * 16 ^ q * k) (hk : Odd k)
    (M : Fin (8 * q + 7) → Matrix (Fin n) (Fin n) ℤ)
    (h : OD3.Statement.IsOD n (8 * q + 7)
      (fun i => if (i : ℕ) < 8 * q + 5 then 1 else if (i : ℕ) = 8 * q + 5 then 2 else t) M) :
    ∃ x y : ℤ, (t : ℤ) = x ^ 2 + 8 * y ^ 2 :=
  form_of_mod4 t (od_five_two_t_mod4 q k n t hn hk M h) (od_five_two_t_x2_2y2 q k n t hn hk M h)

/-- If an `OD(n;1,1,1,1,1,2,t)` exists with `n ≡ 8 (mod 16)`, then `t = x² + 8y²` for some integers
`x, y`. -/
theorem od_1111112t_form (n t : ℕ) (M : Fin 7 → Matrix (Fin n) (Fin n) ℤ)
    (h : OD3.Statement.IsOD n 7 ![1, 1, 1, 1, 1, 2, t] M) (hn : n % 16 = 8) :
    ∃ x y : ℤ, (t : ℤ) = x ^ 2 + 8 * y ^ 2 := by
  have e : (![1, 1, 1, 1, 1, 2, t] : Fin 7 → ℕ) =
      fun i : Fin 7 => if (i : ℕ) < 8 * 0 + 5 then 1 else if (i : ℕ) = 8 * 0 + 5 then 2 else t := by
    funext i
    fin_cases i <;> rfl
  rw [e] at h
  exact od_five_two_t_form 0 (n / 8) n t (by omega) (by rw [Nat.odd_iff]; omega) M h

end OD4.FiveQ
