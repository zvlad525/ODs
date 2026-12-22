import OD4.Ratio.NamesG

open Finset

namespace OD4.Ratio

open OD4.Weak

/-! Names `0, 1, 2` are `1, x, y`. The element `(a, b)` of `Z_5 × Z_5` is at row `b`, column `a`. -/

def codeTabFam15 : Fin 4 → Fin 5 → Fin 5 → ℤ :=
  ![![![3, 0, 0, 0, 0],
      ![2, 0, 0, -2, -2],
      ![-2, 0, 0, -2, 0],
      ![2, 0, 2, 0, 0],
      ![-2, 2, 2, 0, 0]],
    ![![-1, 0, 0, 0, 2],
      ![2, 2, 2, -2, 2],
      ![2, 0, 0, -2, 0],
      ![-2, 2, 0, 2, 2],
      ![-2, 2, 0, 0, -2]],
    ![![4, -2, 0, 0, 0],
      ![0, 0, -4, 0, 0],
      ![0, 0, 0, -1, 0],
      ![-1, 4, 0, 0, 0],
      ![0, 0, -2, 0, 0]],
    ![![0, 0, 0, 0, -1],
      ![0, 0, 0, 0, -2],
      ![0, 0, 0, -1, -4],
      ![0, -4, -2, 0, 0],
      ![0, 2, 1, 0, 0]]]

def codeFam15 (j : Fin 4) (h : ZMod 5 × ZMod 5) : ℤ := codeTabFam15 j h.2 h.1

def nameTabFam15 : Fin 4 → Fin 5 → Fin 5 → Fin 3 :=
  ![![![0, 0, 0, 0, 0],
      ![2, 0, 0, 2, 2],
      ![2, 0, 0, 2, 0],
      ![2, 0, 2, 0, 0],
      ![2, 2, 2, 0, 0]],
    ![![1, 0, 0, 0, 2],
      ![2, 2, 2, 2, 2],
      ![2, 0, 0, 2, 0],
      ![2, 2, 0, 2, 2],
      ![2, 2, 0, 0, 2]],
    ![![0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0],
      ![0, 0, 0, 2, 0],
      ![2, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0]],
    ![![0, 0, 0, 0, 2],
      ![0, 0, 0, 0, 1],
      ![0, 0, 0, 2, 0],
      ![0, 0, 1, 0, 0],
      ![0, 1, 2, 0, 0]]]

def nameFam15 (j : Fin 4) (h : ZMod 5 × ZMod 5) : Fin 3 := nameTabFam15 j h.2 h.1

def eFam15 : Fin 4 → Fin 3 → ℤ :=
  ![![0, 1, 5],
    ![0, 5, 25],
    ![1, 0, 0],
    ![5, 0, 0]]

lemma sqFam15_0 : ∀ g a b, coefG codeFam15 nameFam15 0 0 g a b
    + coefG codeFam15 nameFam15 0 0 g b a
    = if a = b ∧ g = 0 then 2 * eFam15 0 a else 0 := by
  decide +kernel

lemma sqFam15_1 : ∀ g a b, coefG codeFam15 nameFam15 1 1 g a b
    + coefG codeFam15 nameFam15 1 1 g b a
    = if a = b ∧ g = 0 then 2 * eFam15 1 a else 0 := by
  decide +kernel

lemma sqFam15_2 : ∀ g a b, coefG codeFam15 nameFam15 2 2 g a b
    + coefG codeFam15 nameFam15 2 2 g b a
    = if a = b ∧ g = 0 then 2 * eFam15 2 a else 0 := by
  decide +kernel

lemma sqFam15_3 : ∀ g a b, coefG codeFam15 nameFam15 3 3 g a b
    + coefG codeFam15 nameFam15 3 3 g b a
    = if a = b ∧ g = 0 then 2 * eFam15 3 a else 0 := by
  decide +kernel

lemma antiFam15_01 : ∀ g a b, coefG codeFam15 nameFam15 0 1 g a b
    + coefG codeFam15 nameFam15 0 1 g b a
    + (coefG codeFam15 nameFam15 1 0 g a b
    + coefG codeFam15 nameFam15 1 0 g b a) = 0 := by
  decide +kernel

lemma antiFam15_02 : ∀ g a b, coefG codeFam15 nameFam15 0 2 g a b
    + coefG codeFam15 nameFam15 0 2 g b a
    + (coefG codeFam15 nameFam15 2 0 g a b
    + coefG codeFam15 nameFam15 2 0 g b a) = 0 := by
  decide +kernel

lemma antiFam15_03 : ∀ g a b, coefG codeFam15 nameFam15 0 3 g a b
    + coefG codeFam15 nameFam15 0 3 g b a
    + (coefG codeFam15 nameFam15 3 0 g a b
    + coefG codeFam15 nameFam15 3 0 g b a) = 0 := by
  decide +kernel

lemma antiFam15_12 : ∀ g a b, coefG codeFam15 nameFam15 1 2 g a b
    + coefG codeFam15 nameFam15 1 2 g b a
    + (coefG codeFam15 nameFam15 2 1 g a b
    + coefG codeFam15 nameFam15 2 1 g b a) = 0 := by
  decide +kernel

lemma antiFam15_13 : ∀ g a b, coefG codeFam15 nameFam15 1 3 g a b
    + coefG codeFam15 nameFam15 1 3 g b a
    + (coefG codeFam15 nameFam15 3 1 g a b
    + coefG codeFam15 nameFam15 3 1 g b a) = 0 := by
  decide +kernel

lemma antiFam15_23 : ∀ g a b, coefG codeFam15 nameFam15 2 3 g a b
    + coefG codeFam15 nameFam15 2 3 g b a
    + (coefG codeFam15 nameFam15 3 2 g a b
    + coefG codeFam15 nameFam15 3 2 g b a) = 0 := by
  decide +kernel

theorem weakFam15 (z : Fin 3 → ℕ) (s : Fin 4 → ℕ)
    (hs : ∀ i, (s i : ℤ) = ∑ a, eFam15 i a * ((z a ^ 2 : ℕ) : ℤ)) : HasWeak s := by
  refine hasWeak_namesG (H := ZMod 5 × ZMod 5) (by decide) codeFam15 nameFam15 z eFam15 s hs ?_ ?_
  · intro i
    fin_cases i
    · exact sqFam15_0
    · exact sqFam15_1
    · exact sqFam15_2
    · exact sqFam15_3
  · intro i l h
    fin_cases i <;> fin_cases l
    · exact absurd h (by decide)
    · exact antiFam15_01
    · exact antiFam15_02
    · exact antiFam15_03
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact antiFam15_12
    · exact antiFam15_13
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact antiFam15_23
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)

end OD4.Ratio
