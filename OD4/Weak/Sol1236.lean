import OD4.Weak.Circulant

/-!
# The weak solution of type `(1, 2, 3, 6)` over `Z_3`

Each element is the list of the coefficients of `1, w, w²`; the rows are the variables, the columns
the blocks.
-/

namespace OD4.Weak

def y1236 : Fin 4 → Fin 4 → ZMod 3 → ℤ :=
  ![![![-1, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![-1, 0, 0], ![0, 0, 0], ![0, 0, -1]],
    ![![0, 0, 0], ![0, 0, -1], ![-1, 0, 0], ![1, 0, 0]],
    ![![0, -1, 1], ![0, -1, 0], ![0, 1, 1], ![0, 1, 0]]]

theorem weak_1236 : HasWeak ![1, 2, 3, 6] := by
  refine ⟨ZMod 3, inferInstance, inferInstance, by decide, ⟨ofCirculant y1236 ?_ ?_ ?_ ?_⟩⟩
  · decide
  · decide
  · decide
  · decide

end OD4.Weak
