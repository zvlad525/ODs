import OD2.Normal
import OD2.Count
import OD2.Pairs

/-!
# The main theorem for the internal form of a (4,t)-family

The abstract count `count_main` (the end of the proof of the theorem on
`OD(n;1,1,1,1,1,2,t)` with `n ≡ 8 (mod 16)`) applied to the orbits: `Q` the set of the orbits,
`sz O = |O|`, `c O O' = c(O,O')`.
-/

open Matrix Finset

namespace OD2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The theorem on `OD(n;1,1,1,1,1,2,t)` with `n ≡ 8 (mod 16)`, for a (4,t)-family on a finite
type of size `8 (mod 16)`. -/
theorem Fam.main {t : ℕ} (F : Fam ι t) (hn : Fintype.card ι % 16 = 8) :
    t % 4 = 0 ∨ t % 4 = 1 :=
  count_main F.Orbs Finset.card F.cO t
    (fun _ hO => F.card_Orbs_mem hO)
    (fun _ hO _ hO' => F.H1 hO hO')
    (fun _ hO => F.H2 hO)
    (fun _ hO _ hO'' => F.H3 hO hO'')
    (fun _ hO h8 => F.H4 hO h8)
    F.pairs_even
    (F.H6 hn)

end OD2
