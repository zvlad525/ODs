import OD4.Ratio.Quat

/-! The vector `r` over `Z_39` with `s = 38`. -/

namespace OD4.Ratio

open OD4.Weak

def r38 : Fin 4 → ZMod 39 → ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1, 0, 0, 0, -1, 0, 0, -1, 0, 1, 1, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 1],
    ![0, -1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, -1, 1, -1, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 1, -1, -1, -1, -1, 1, 0, 0, -1, -1, 0, 0]]

/-- the weak solution of type `(1, 3, 38, 114)` -/
def sol_1_3_38_114 : WeakSol (ZMod 39) ![1, 3, 38, 3 * 38] :=
  ofQuat r38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 38 (by decide +kernel)

end OD4.Ratio
