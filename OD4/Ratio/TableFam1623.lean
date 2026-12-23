import OD4.Ratio.Names

open Finset

namespace OD4.Ratio

open OD4.Weak

/-! Names `0, 1, 2` are `1, x, y`. -/

def codeFam1623 : Fin 4 → ZMod 15 → ℤ :=
  ![![3, -4, 0, 0, 0, 2, 1, 0, 0, -1, -2, 0, 0, 0, 4],
    ![-1, -2, 2, 1, 0, -4, -2, 2, -1, -2, -1, 2, 2, -1, 2],
    ![2, 1, 0, 4, 2, 2, -1, -2, 1, -2, 2, -1, 2, 1, 2],
    ![-2, -1, 0, 0, -1, 2, 0, 0, 0, 4, -2, 4, 0, 0, 0]]

def nameFam1623 : Fin 4 → ZMod 15 → Fin 3 :=
  ![![0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 0, 0],
    ![2, 2, 2, 2, 0, 0, 1, 2, 1, 2, 2, 2, 2, 2, 2],
    ![2, 2, 0, 0, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2],
    ![2, 2, 0, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0]]

def eFam1623 : Fin 4 → Fin 3 → ℤ :=
  ![![0, 2, 12],
    ![0, 3, 18],
    ![1, 0, 0],
    ![6, 0, 0]]

lemma sqFam1623 : ∀ i g a b, coef codeFam1623 nameFam1623 i i g a b + coef codeFam1623 nameFam1623 i i g b a
    = if a = b ∧ g = 0 then 2 * eFam1623 i a else 0 := by
  decide +kernel

lemma antiFam1623 : ∀ i l, i ≠ l → ∀ g a b, coef codeFam1623 nameFam1623 i l g a b + coef codeFam1623 nameFam1623 i l g b a
    + (coef codeFam1623 nameFam1623 l i g a b + coef codeFam1623 nameFam1623 l i g b a) = 0 := by
  decide +kernel

theorem weakFam1623 (z : Fin 3 → ℕ) (s : Fin 4 → ℕ)
    (hs : ∀ i, (s i : ℤ) = ∑ a, eFam1623 i a * ((z a ^ 2 : ℕ) : ℤ)) : HasWeak s :=
  hasWeak_names (by decide) codeFam1623 nameFam1623 z eFam1623 s hs sqFam1623 antiFam1623

end OD4.Ratio
