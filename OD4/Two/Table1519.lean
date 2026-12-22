import OD4.Weak.Code

namespace OD4.Two

open OD4.Weak

def code1519 : Fin 4 → ZMod 9 → ℤ :=
  ![![-2, 2, 2, 1, 1, -2, -2, 1, 0],
    ![-2, 2, -2, 1, 2, -1, 1, -2, 1],
    ![1, 2, 1, 1, -2, -1, 2, 0, -1],
    ![2, 2, -1, -2, 2, 1, 2, 2, 1]]

def sol1519 : WeakSol (ZMod 9) ![15, 19, 0, 0] :=
  ofCode code1519 _ (by decide +kernel) (by decide +kernel)

end OD4.Two
