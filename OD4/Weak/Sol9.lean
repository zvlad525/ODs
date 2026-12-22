import OD4.Weak.Code

/-!
# The weak solutions of the types `(2, 3, 10, 15)` and `(1, 2, 11, 22)` over `Z_9`
-/

namespace OD4.Weak

def code23 : Fin 4 → ZMod 9 → ℤ :=
  ![![2, 0, 0, 4, 0, -1, 3, -4, -4],
    ![-3, -3, 4, -4, -4, -3, 3, -4, -4],
    ![-3, -4, 4, -2, 0, 0, 4, 0, -1],
    ![-4, 3, -3, -4, -2, -4, 3, 3, 4]]

/-- the weak solution of type `(2, 3, 10, 15)` -/
def sol23 : WeakSol (ZMod 9) ![2, 3, 10, 15] :=
  ofCode code23 _ (by decide +kernel) (by decide +kernel)

def code12b : Fin 4 → ZMod 9 → ℤ :=
  ![![4, -4, 3, 4, 4, 1, -4, -4, -3],
    ![4, 4, -3, -4, 4, 3, 2, 4, -3],
    ![-4, 3, -4, 4, 3, -3, 2, -4, -4],
    ![4, 4, -4, 4, 3, 3, -4, 4, 3]]

/-- the weak solution of type `(1, 2, 11, 22)` -/
def sol12b : WeakSol (ZMod 9) ![1, 2, 11, 22] :=
  ofCode code12b _ (by decide +kernel) (by decide +kernel)

end OD4.Weak
