import OD4.Ratio.Names

/-!
# The two tables: `(q, 2q, p, 2p)` over `Z_5` and `(N, 3N, 2, 6)` over `Z_9`
-/

open Finset

namespace OD4.Ratio

open OD4.Weak

/-! ## `(q, 2q, p, 2p)`, `q = x'² + 2y'²`, `p = x² + 2y²`

Names `0, 1, 2, 3` are `x', y', x, y`. -/

def code2 : Fin 4 → ZMod 5 → ℤ :=
  ![![1, -2, 4, -4, -2],
    ![2, 1, 4, 0, 3],
    ![2, 1, -4, 0, -3],
    ![3, 2, -4, -4, -2]]

def name2 : Fin 4 → ZMod 5 → Fin 4 :=
  ![![0, 1, 3, 3, 1],
    ![0, 1, 2, 0, 3],
    ![0, 1, 2, 0, 3],
    ![2, 1, 3, 3, 1]]

def e2 : Fin 4 → Fin 4 → ℤ :=
  ![![1, 2, 0, 0],
    ![2, 4, 0, 0],
    ![0, 0, 1, 2],
    ![0, 0, 2, 4]]

lemma sq2 : ∀ i g a b, coef code2 name2 i i g a b + coef code2 name2 i i g b a
    = if a = b ∧ g = 0 then 2 * e2 i a else 0 := by
  decide +kernel

lemma anti2 : ∀ i l, i ≠ l → ∀ g a b, coef code2 name2 i l g a b + coef code2 name2 i l g b a
    + (coef code2 name2 l i g a b + coef code2 name2 l i g b a) = 0 := by
  decide +kernel

theorem weak_q_2q_p_2p (x' y' x y : ℕ) :
    HasWeak ![x' ^ 2 + 2 * y' ^ 2, 2 * (x' ^ 2 + 2 * y' ^ 2),
      x ^ 2 + 2 * y ^ 2, 2 * (x ^ 2 + 2 * y ^ 2)] := by
  refine hasWeak_names (by decide) code2 name2 ![x', y', x, y] e2 _ (fun i => ?_) sq2 anti2
  fin_cases i <;> simp [e2, Fin.sum_univ_four] <;> ring

/-! ## `(N, 3N, 2, 6)`, `N = x² + 3y²`

Names `0, 1, 2` are `1, x, y`. -/

def code3 : Fin 4 → ZMod 9 → ℤ :=
  ![![1, 0, 0, 4, 0, -2, -4, -2, -2],
    ![2, 2, 3, -2, 0, 4, 0, 0, 1],
    ![2, 4, -2, 2, 1, 0, 0, -3, 0],
    ![2, -4, 2, 0, -4, 0, 0, 1, -2]]

def name3 : Fin 4 → ZMod 9 → Fin 3 :=
  ![![1, 0, 0, 0, 0, 2, 0, 2, 2],
    ![1, 2, 0, 2, 0, 0, 0, 0, 2],
    ![1, 0, 2, 2, 2, 0, 0, 0, 0],
    ![1, 0, 2, 0, 0, 0, 0, 2, 2]]

def e3 : Fin 4 → Fin 3 → ℤ :=
  ![![0, 1, 3],
    ![0, 3, 9],
    ![2, 0, 0],
    ![6, 0, 0]]

lemma sq3 : ∀ i g a b, coef code3 name3 i i g a b + coef code3 name3 i i g b a
    = if a = b ∧ g = 0 then 2 * e3 i a else 0 := by
  decide +kernel

lemma anti3 : ∀ i l, i ≠ l → ∀ g a b, coef code3 name3 i l g a b + coef code3 name3 i l g b a
    + (coef code3 name3 l i g a b + coef code3 name3 l i g b a) = 0 := by
  decide +kernel

theorem weak_N_3N_2_6 (x y : ℕ) :
    HasWeak ![x ^ 2 + 3 * y ^ 2, 3 * (x ^ 2 + 3 * y ^ 2), 2, 6] := by
  refine hasWeak_names (by decide) code3 name3 ![1, x, y] e3 _ (fun i => ?_) sq3 anti3
  fin_cases i <;> simp [e3, Fin.sum_univ_three] <;> ring

end OD4.Ratio
