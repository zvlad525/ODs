import OD4.Weak.Code

namespace OD4.Ratio

open OD4.Weak

def code15630 : Fin 4 → ZMod 13 → ℤ :=
  ![![1, -4, 4, 4, 0, 4, -4, 4, -4, 0, -4, -4, 4],
    ![-2, -4, 0, 4, 4, 0, -3, -2, -4, 4, -4, -4, 0],
    ![0, 4, -2, 3, 4, -4, -4, 3, 4, 4, 4, -4, 0],
    ![-3, 2, 3, 4, 0, 4, 4, 4, -2, 0, 0, -3, 4]]

def sol15630 : WeakSol (ZMod 13) ![1, 5, 6, 30] :=
  ofCode code15630 _ (by decide +kernel) (by decide +kernel)

end OD4.Ratio
