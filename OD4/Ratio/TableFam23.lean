import OD4.Ratio.Names

open Finset

namespace OD4.Ratio

open OD4.Weak

/-! Names `0, 1, 2` are `1, x, y`. -/

def codeFam23 : Fin 4 → ZMod 9 → ℤ :=
  ![![2, 2, 0, 3, 0, -2, -4, 0, -1],
    ![2, 0, 3, 0, -2, 4, 0, 1, -2],
    ![-1, -4, 1, 1, -2, -2, 2, -2, 1],
    ![1, -1, -2, -1, -1, -2, -2, -2, 2]]

def nameFam23 : Fin 4 → ZMod 9 → Fin 3 :=
  ![![1, 2, 0, 0, 0, 2, 0, 0, 2],
    ![2, 0, 0, 0, 2, 0, 0, 2, 1],
    ![1, 0, 1, 2, 1, 2, 2, 1, 2],
    ![2, 1, 2, 1, 2, 1, 2, 2, 1]]

def eFam23 : Fin 4 → Fin 3 → ℤ :=
  ![![0, 4, 6],
    ![0, 6, 9],
    ![2, 0, 0],
    ![3, 0, 0]]

lemma sqFam23 : ∀ i g a b, coef codeFam23 nameFam23 i i g a b + coef codeFam23 nameFam23 i i g b a
    = if a = b ∧ g = 0 then 2 * eFam23 i a else 0 := by
  decide +kernel

lemma antiFam23 : ∀ i l, i ≠ l → ∀ g a b, coef codeFam23 nameFam23 i l g a b + coef codeFam23 nameFam23 i l g b a
    + (coef codeFam23 nameFam23 l i g a b + coef codeFam23 nameFam23 l i g b a) = 0 := by
  decide +kernel

theorem weakFam23 (z : Fin 3 → ℕ) (s : Fin 4 → ℕ)
    (hs : ∀ i, (s i : ℤ) = ∑ a, eFam23 i a * ((z a ^ 2 : ℕ) : ℤ)) : HasWeak s :=
  hasWeak_names (by decide) codeFam23 nameFam23 z eFam23 s hs sqFam23 antiFam23

end OD4.Ratio
