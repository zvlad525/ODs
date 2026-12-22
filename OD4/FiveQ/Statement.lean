import OD3.Statement
import OD4.FiveQ.Normal
import OD4.FiveQ.Pairs

/-!
# The type `(1_{8q+5}, 2, t)` in the orders `8 * 16^q * k`, `k` odd: statement

`IsOD n u s M` (from `OD3/Statement.lean`) says that `M 0, ..., M (u-1)` are the coefficient
matrices of an orthogonal design `OD(n; s 0, ..., s (u-1))`. Below there are `u = 8q+7` weights:
the weight number `i` is `1` for `i < 8q+5`, it is `2` for `i = 8q+5` and `t` for `i = 8q+6`.
For `q = 0` this is `OD2.Statement.od_1111112t_mod4`.
-/

open Matrix

namespace OD4.FiveQ

/-- If an `OD(n;1_{8q+5},2,t)` exists, where `n = 8 * 16^q * k` with `k` odd, then
`t ≡ 0` or `1 (mod 4)`. -/
theorem od_five_two_t_mod4 (q k n t : ℕ) (hn : n = 8 * 16 ^ q * k) (hk : Odd k)
    (M : Fin (8 * q + 7) → Matrix (Fin n) (Fin n) ℤ)
    (h : OD3.Statement.IsOD n (8 * q + 7)
      (fun i => if (i : ℕ) < 8 * q + 5 then 1 else if (i : ℕ) = 8 * q + 5 then 2 else t) M) :
    t % 4 = 0 ∨ t % 4 = 1 := by
  obtain ⟨F⟩ := normal_form5 (q := q) (t := t) M h.entries h.disjoint (fun i => h.orth i) h.anti
  exact F.main (by rw [Fintype.card_fin]; exact hn) hk

/-- For every `q` there is no `OD(n;1_{8q+5},2,3)` in an order `n = 8 * 16^q * k` with `k` odd. -/
theorem no_od_five_two_three (q k n : ℕ) (hn : n = 8 * 16 ^ q * k) (hk : Odd k) :
    ¬ ∃ M : Fin (8 * q + 7) → Matrix (Fin n) (Fin n) ℤ,
      OD3.Statement.IsOD n (8 * q + 7)
        (fun i => if (i : ℕ) < 8 * q + 5 then 1 else if (i : ℕ) = 8 * q + 5 then 2 else 3) M := by
  rintro ⟨M, h⟩
  have := od_five_two_t_mod4 q k n 3 hn hk M h
  omega

end OD4.FiveQ
