import OD4.Ratio.Quat

/-! The vector `r` over `Z_15` with `s = 14`. -/

namespace OD4.Ratio

open OD4.Weak

def r14 : Fin 4 → ZMod 15 → ℤ :=
  ![![0, 0, -1, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 1, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, -1, 0, -1, 0, 1, 0, 0],
    ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1]]

/-- the weak solution of type `(1, 3, 14, 42)` -/
def sol_1_3_14_42 : WeakSol (ZMod 15) ![1, 3, 14, 3 * 14] :=
  ofQuat r14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 14 (by decide +kernel)

end OD4.Ratio
