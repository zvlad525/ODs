import OD4.Ratio.Names

open Finset

namespace OD4.Ratio

open OD4.Weak

/-! Names `0, 1, 2` are `1, x, y`. -/

def codeFam16 : Fin 4 → ZMod 15 → ℤ :=
  ![![3, 2, 0, 0, 0, 2, -4, 0, 0, 4, -2, 0, 0, 0, -2],
    ![2, -1, -2, -1, -2, 2, -2, 0, -2, -2, 4, 2, 2, 2, -2],
    ![-2, 1, -2, -2, 2, 2, -2, -4, -2, -2, 0, 2, -2, -2, -1],
    ![0, -4, -2, 0, 0, 0, 2, -1, 2, 0, 0, 0, 2, -4, 0]]

def nameFam16 : Fin 4 → ZMod 15 → Fin 3 :=
  ![![0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 1],
    ![1, 2, 2, 1, 2, 1, 2, 0, 1, 2, 0, 2, 2, 1, 2],
    ![2, 2, 1, 2, 1, 2, 2, 0, 2, 1, 0, 2, 1, 2, 1],
    ![0, 0, 2, 0, 0, 0, 1, 2, 1, 0, 0, 0, 2, 0, 0]]

def eFam16 : Fin 4 → Fin 3 → ℤ :=
  ![![0, 2, 3],
    ![0, 12, 18],
    ![1, 0, 0],
    ![6, 0, 0]]

lemma sqFam16 : ∀ i g a b, coef codeFam16 nameFam16 i i g a b + coef codeFam16 nameFam16 i i g b a
    = if a = b ∧ g = 0 then 2 * eFam16 i a else 0 := by
  decide +kernel

lemma antiFam16 : ∀ i l, i ≠ l → ∀ g a b, coef codeFam16 nameFam16 i l g a b + coef codeFam16 nameFam16 i l g b a
    + (coef codeFam16 nameFam16 l i g a b + coef codeFam16 nameFam16 l i g b a) = 0 := by
  decide +kernel

theorem weakFam16 (z : Fin 3 → ℕ) (s : Fin 4 → ℕ)
    (hs : ∀ i, (s i : ℤ) = ∑ a, eFam16 i a * ((z a ^ 2 : ℕ) : ℤ)) : HasWeak s :=
  hasWeak_names (by decide) codeFam16 nameFam16 z eFam16 s hs sqFam16 antiFam16

end OD4.Ratio
