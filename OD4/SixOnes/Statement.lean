import OD4.SixOnes.Exist

/-!
# Six, seven and eight ones in the orders `8 * 16^q * k`, `k` odd

`IsOD n u s M` (from `OD3/Statement.lean`) says that `M 0, ..., M (u-1)` are the coefficient matrices of an orthogonal
design `OD(n; s 0, ..., s (u-1))`. Here `q` is any natural number and `1_m` stands for `m` weights equal to 1. For `q = 0` the
types are `(1_6, ...)`, `(1_7, ...)`, `(1_8, ...)` and the orders are `8k`; this case is written out at the end.

For `q = 0` the statement on `(1_6, w)` and the necessary form of the weights in `(1_6, s, t)` are known, classical results.

* `six_iff`: `(1_{8q+6}, w)` exists for some odd `k` if and only if `w = x² + y²`.
* `seven_iff`: `(1_{8q+7}, w)` exists for some odd `k` if and only if `w = x²`.
* `six_two`: if `(1_{8q+6}, s, t)` exists for some odd `k`, then `s t` is a square, and `s` and `t` are sums of two squares.
* `six_two_a`, `six_two_b`: the pairs `(a², b²)`, `(2a², 8b²)` exist for some odd `k`.
* `no_six_three`, `no_seven_two`, `no_eight_one`: there is no design of the types `(1_{8q+6}, r, s, t)`, `(1_{8q+7}, s, t)`,
  `(1_{8q+8}, w)` with positive weights.
The lists of weights `two m s t = (1_m, s, t)` and `three m r s t = (1_m, r, s, t)` are defined in `OD4/SixOnes/Defs.lean`.
-/

open Matrix OD3.Statement

namespace OD4.SixOnes

/-! ## One more weight -/

/-- For every `q`: an `OD(8 * 16^q * k; 1_{8q+6}, w)` exists for some odd `k` if and only if `w = x² + y²`. -/
theorem six_iff (q w : ℕ) :
    (∃ k, Odd k ∧ ∃ M : Fin (8 * q + 7) → Matrix (Fin (8 * 16 ^ q * k)) (Fin (8 * 16 ^ q * k)) ℤ,
      IsOD (8 * 16 ^ q * k) (8 * q + 7) (fun i => if (i : ℕ) < 8 * q + 6 then 1 else w) M) ↔
    ∃ x y : ℤ, (w : ℤ) = x ^ 2 + y ^ 2 := by
  constructor
  · rintro ⟨k, hk, M, h⟩
    exact six_only hk w h
  · rintro ⟨x, y, h⟩
    have hw : w = x.natAbs ^ 2 + y.natAbs ^ 2 := by zify; rw [sq_abs, sq_abs]; exact h
    rw [hw]
    exact six_exists q _ _

/-- For every `q`: an `OD(8 * 16^q * k; 1_{8q+7}, w)` exists for some odd `k` if and only if `w = x²`. -/
theorem seven_iff (q w : ℕ) :
    (∃ k, Odd k ∧ ∃ M : Fin (8 * q + 8) → Matrix (Fin (8 * 16 ^ q * k)) (Fin (8 * 16 ^ q * k)) ℤ,
      IsOD (8 * 16 ^ q * k) (8 * q + 8) (fun i => if (i : ℕ) < 8 * q + 7 then 1 else w) M) ↔
    ∃ x : ℤ, (w : ℤ) = x ^ 2 := by
  constructor
  · rintro ⟨k, hk, M, h⟩
    exact seven_only hk w h
  · rintro ⟨x, h⟩
    have hw : w = x.natAbs ^ 2 := by zify; rw [sq_abs]; exact h
    rw [hw]
    exact seven_exists q _

/-! ## Two more weights -/

/-- If an `OD(8 * 16^q * k; 1_{8q+6}, s, t)` with `k` odd exists, then `s t` is a square, and `s` and `t` are sums of two
squares. -/
theorem six_two (q k s t : ℕ) (hk : Odd k)
    (M : Fin (8 * q + 6 + 2) → Matrix (Fin (8 * 16 ^ q * k)) (Fin (8 * 16 ^ q * k)) ℤ)
    (h : IsOD (8 * 16 ^ q * k) (8 * q + 6 + 2) (two (8 * q + 6) s t) M) :
    (∃ z : ℤ, ((s * t : ℕ) : ℤ) = z ^ 2) ∧ (∃ x y : ℤ, (s : ℤ) = x ^ 2 + y ^ 2) ∧
      ∃ x y : ℤ, (t : ℤ) = x ^ 2 + y ^ 2 :=
  two_only hk s t h

/-- The type `(1_{8q+6}, a², b²)` exists for some odd `k`. -/
theorem six_two_a (q a b : ℕ) :
    ∃ k, Odd k ∧ ∃ M : Fin (8 * q + 6 + 2) → Matrix (Fin (8 * 16 ^ q * k)) (Fin (8 * 16 ^ q * k)) ℤ,
      IsOD (8 * 16 ^ q * k) (8 * q + 6 + 2) (two (8 * q + 6) (a ^ 2) (b ^ 2)) M := by
  have h := two_exists (b := 1) (s := 1) (t := 1) odd_one
    (by obtain ⟨M, h⟩ := OD3.StatementRat.classical_od8
        exact ⟨_, h.restrict id Function.injective_id _ (by decide)⟩) q a b
  simpa only [one_mul] using h

/-- The type `(1_{8q+6}, 2a², 8b²)` exists for some odd `k`. -/
theorem six_two_b (q a b : ℕ) :
    ∃ k, Odd k ∧ ∃ M : Fin (8 * q + 6 + 2) → Matrix (Fin (8 * 16 ^ q * k)) (Fin (8 * 16 ^ q * k)) ℤ,
      IsOD (8 * 16 ^ q * k) (8 * q + 6 + 2) (two (8 * q + 6) (2 * a ^ 2) (8 * b ^ 2)) M :=
  two_exists (b := 3) (by decide) base28 q a b

/-! ## Too many variables -/

/-- There is no `OD(8 * 16^q * k; 1_{8q+6}, r, s, t)` with `k` odd and positive weights. -/
theorem no_six_three (q k r s t : ℕ) (hk : Odd k) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    ¬ ∃ M : Fin (8 * q + 6 + 3) → Matrix (Fin (8 * 16 ^ q * k)) (Fin (8 * 16 ^ q * k)) ℤ,
      IsOD (8 * 16 ^ q * k) (8 * q + 6 + 3) (three (8 * q + 6) r s t) M :=
  fun ⟨_, h⟩ => three_none hk r s t hr hs ht h

/-- There is no `OD(8 * 16^q * k; 1_{8q+7}, s, t)` with `k` odd and positive weights. -/
theorem no_seven_two (q k s t : ℕ) (hk : Odd k) (hs : 0 < s) (ht : 0 < t) :
    ¬ ∃ M : Fin (8 * q + 7 + 2) → Matrix (Fin (8 * 16 ^ q * k)) (Fin (8 * 16 ^ q * k)) ℤ,
      IsOD (8 * 16 ^ q * k) (8 * q + 7 + 2) (two (8 * q + 7) s t) M :=
  fun ⟨_, h⟩ => seven_two_none hk s t hs ht h

/-- There is no `OD(8 * 16^q * k; 1_{8q+8}, w)` with `k` odd and `w > 0`. -/
theorem no_eight_one (q k w : ℕ) (hk : Odd k) (hw : 0 < w) :
    ¬ ∃ M : Fin (8 * q + 9) → Matrix (Fin (8 * 16 ^ q * k)) (Fin (8 * 16 ^ q * k)) ℤ,
      IsOD (8 * 16 ^ q * k) (8 * q + 9) (fun i => if (i : ℕ) < 8 * q + 8 then 1 else w) M :=
  fun ⟨_, h⟩ => eight_none hk w hw h

/-! ## The case `q = 0`: the orders `8k` -/

/-- Known: an `OD(8k; 1_6, w)` exists for some odd `k` if and only if `w = x² + y²`. -/
theorem six_iff_8 (w : ℕ) :
    (∃ k, Odd k ∧ ∃ M : Fin 7 → Matrix (Fin (8 * k)) (Fin (8 * k)) ℤ, IsOD (8 * k) 7 ![1, 1, 1, 1, 1, 1, w] M) ↔
    ∃ x y : ℤ, (w : ℤ) = x ^ 2 + y ^ 2 := by
  rw [← six_iff 0 w]
  constructor <;> rintro ⟨k, hk, M, h⟩ <;> refine ⟨k, hk, ?_⟩ <;>
    have e : 8 * 16 ^ 0 * k = 8 * k := by rw [pow_zero, mul_one]
  · rw [e]
    exact ⟨_, h.restrict id Function.injective_id _ fun i => by fin_cases i <;> rfl⟩
  · rw [← e]
    exact ⟨_, h.restrict id Function.injective_id _ fun i => by fin_cases i <;> rfl⟩

/-- An `OD(8k; 1_7, w)` exists for some odd `k` if and only if `w = x²`. -/
theorem seven_iff_8 (w : ℕ) :
    (∃ k, Odd k ∧ ∃ M : Fin 8 → Matrix (Fin (8 * k)) (Fin (8 * k)) ℤ,
      IsOD (8 * k) 8 ![1, 1, 1, 1, 1, 1, 1, w] M) ↔
    ∃ x : ℤ, (w : ℤ) = x ^ 2 := by
  rw [← seven_iff 0 w]
  constructor <;> rintro ⟨k, hk, M, h⟩ <;> refine ⟨k, hk, ?_⟩ <;>
    have e : 8 * 16 ^ 0 * k = 8 * k := by rw [pow_zero, mul_one]
  · rw [e]
    exact ⟨_, h.restrict id Function.injective_id _ fun i => by fin_cases i <;> rfl⟩
  · rw [← e]
    exact ⟨_, h.restrict id Function.injective_id _ fun i => by fin_cases i <;> rfl⟩

/-- Known: if an `OD(8k; 1_6, s, t)` with `k` odd exists, then `s t` is a square, and `s` and `t` are sums of two squares. -/
theorem six_two_8 (k s t : ℕ) (hk : Odd k) (M : Fin 8 → Matrix (Fin (8 * k)) (Fin (8 * k)) ℤ)
    (h : IsOD (8 * k) 8 ![1, 1, 1, 1, 1, 1, s, t] M) :
    (∃ z : ℤ, ((s * t : ℕ) : ℤ) = z ^ 2) ∧ (∃ x y : ℤ, (s : ℤ) = x ^ 2 + y ^ 2) ∧
      ∃ x y : ℤ, (t : ℤ) = x ^ 2 + y ^ 2 := by
  have e : 8 * 16 ^ 0 * k = 8 * k := by rw [pow_zero, mul_one]
  have h1 : ∃ M : Fin (8 * 0 + 6 + 2) → Matrix (Fin (8 * 16 ^ 0 * k)) (Fin (8 * 16 ^ 0 * k)) ℤ,
      IsOD (8 * 16 ^ 0 * k) (8 * 0 + 6 + 2) (two (8 * 0 + 6) s t) M := by
    rw [e]
    exact ⟨_, h.restrict id Function.injective_id _ fun i => by fin_cases i <;> rfl⟩
  obtain ⟨M', h'⟩ := h1
  exact six_two 0 k s t hk M' h'

end OD4.SixOnes
