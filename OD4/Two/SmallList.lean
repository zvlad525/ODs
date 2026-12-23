import OD4.Ratio.QuatList
import OD4.Weak.Circulant

/-!
# Weak solutions from the lists of the supports

`rows i j` lists the pairs (group element, value) of the entry of variable `i` in the block `j`.
`corr rows i l g` is the coefficient of `g` in `∑ j, Y i j (Y l j)*`, written as a sum over the list.
-/

open Finset OD4.Weak OD4.Ratio

namespace OD4.Two

variable {n : ℕ} [NeZero n]

def corr (rows : Fin 4 → Fin 4 → List (ZMod n × ℤ)) (i l : Fin 4) (g : ZMod n) : ℤ :=
  ∑ j, ((rows i j).map fun p => p.2 * ofList (rows l j) (p.1 - g)).sum

lemma corr_eq (rows : Fin 4 → Fin 4 → List (ZMod n × ℤ)) (i l : Fin 4) (g : ZMod n) :
    ∑ j, ∑ h, ofList (rows i j) h * ofList (rows l j) (h - g) = corr rows i l g :=
  sum_congr rfl fun j _ => sum_ofList (rows i j) fun h => ofList (rows l j) (h - g)

def weakOfRows (rows : Fin 4 → Fin 4 → List (ZMod n × ℤ)) (s : Fin 4 → ℕ)
    (ent : ∀ i j g, ofList (rows i j) g = 0 ∨ ofList (rows i j) g = 1 ∨ ofList (rows i j) g = -1)
    (disj : ∀ i l j, i ≠ l → ∀ g, ofList (rows i j) g = 0 ∨ ofList (rows l j) g = 0)
    (sq : ∀ i g, corr rows i i g = if g = 0 then (s i : ℤ) else 0)
    (anti : ∀ i l, i < l → ∀ g, corr rows i l g + corr rows l i g = 0) : WeakSol (ZMod n) s :=
  ofCirculant (fun i j => ofList (rows i j)) ent disj
    (fun i g => by rw [corr_eq]; exact sq i g)
    (fun i l hil g => by
      rw [corr_eq, corr_eq]
      rcases lt_or_gt_of_ne hil with h | h
      · exact anti i l h g
      · rw [add_comm]
        exact anti l i h g)

end OD4.Two
