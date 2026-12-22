import OD3.Statement

/-! # Two lists of weights -/

namespace OD4.SixOnes

/-- the weights `1_m, s, t` -/
def two (m s t : ℕ) (i : Fin (m + 2)) : ℕ := if (i : ℕ) < m then 1 else if (i : ℕ) = m then s else t

/-- the weights `1_m, r, s, t` -/
def three (m r s t : ℕ) (i : Fin (m + 3)) : ℕ :=
  if (i : ℕ) < m then 1 else if (i : ℕ) = m then r else if (i : ℕ) = m + 1 then s else t

end OD4.SixOnes
