import OD3.StatementRat
import OD4.Eades.Rows

/-!
# Rational families for `a = 4p + 2` and `a = 4p + 3`

`fam_two`: the type `(1_{8p+2}, t)`, order `2^(4p+2)`, for `p ≥ 1` and every `t > 0`.
`fam_three`: the types `(1_m, 2, 3)` with `m ≤ 8p + 5`, order `2^(4p+3)`, for every `p`.
-/

open Matrix
open OD3 OD3.StatementRat

namespace OD4.Eades

/-- the last two weights of the type `(1_m, 2, 3)` -/
lemma two_three_weights (m : ℕ) (i : Fin (m + 2)) (j : Fin 2) (hij : (i : ℕ) = m + j) :
    (((if (i : ℕ) < m then 1 else if (i : ℕ) = m then 2 else 3 : ℕ)) : ℚ) =
      (![2, 3] : Fin 2 → ℚ) j := by
  fin_cases j
  · simp at hij; simp [hij]
  · simp at hij; simp [hij]

/-- the `2 × 2` matrix `[[0, 1], [-1, 0]]`, a family with one matrix of weight 1 and order 2 -/
def oneF : ℕ → Matrix (Fin 2) (Fin 2) ℚ := fun _ => !![0, 1; -1, 0]

lemma oneF_fam : RatFam oneF (fun _ => 1) 1 := by
  refine ⟨fun i _ _ => ?_, fun i _ _ => ?_, fun i j h1 h2 h3 h4 h5 => by omega⟩
  · ext a b; fin_cases a <;> fin_cases b <;> simp [oneF]
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [oneF, Matrix.mul_apply, Fin.sum_univ_two]

/-- For `p ≥ 1` and `t > 0` there is a rational family of type `(1_{8p+2}, t)` and order
`2^(4p+2)`. -/
theorem fam_two (p t : ℕ) (hp : 1 ≤ p) (ht : 0 < t) :
    ∃ M : Fin (8 * p + 3) → Matrix (Fin (2 ^ (4 * p + 2))) (Fin (2 ^ (4 * p + 2))) ℚ,
      IsRatFamily (2 ^ (4 * p + 2)) (8 * p + 3) (fun i => if (i : ℕ) < 8 * p + 2 then 1 else t)
        M := by
  obtain ⟨N, hN⟩ := iterC OmegaF OmegaF_fam 2 1 oneF oneF_fam p
  obtain ⟨N', hN'⟩ := stepB N (fun _ => 1) (8 * p + 1) hN (by omega) rfl rfl rfl t ht
  exact ofEqs (finishB hN' (2 ^ (4 * p + 2)) (by rw [pow_add, pow_mul]; ring) _
    (fun i => by have := i.isLt; split_ifs <;> omega))

/-- For every `p` and every `m ≤ 8p + 5` there is a rational family of type `(1_m, 2, 3)` and order
`2^(4p+3)`. -/
theorem fam_three (p m : ℕ) (hm : m ≤ 8 * p + 5) :
    ∃ M : Fin (m + 2) → Matrix (Fin (2 ^ (4 * p + 3))) (Fin (2 ^ (4 * p + 3))) ℚ,
      IsRatFamily (2 ^ (4 * p + 3)) (m + 2)
        (fun i => if (i : ℕ) < m then 1 else if (i : ℕ) = m then 2 else 3) M := by
  obtain ⟨N, hN⟩ := iterC OmegaF OmegaF_fam 8 7 omegaF omegaF_fam p
  have horder : 16 ^ p * 8 = 2 ^ (4 * p + 3) := by rw [pow_add, pow_mul]; norm_num
  rw [← horder]
  obtain ⟨P, hP⟩ := rows_exist m 2 (8 * p + 7 + 1) (m + 2) rfl (by omega) _ _ row_two_three
    (fun i => if (i : ℕ) < m then 1 else if (i : ℕ) = m then 2 else 3)
    (fun i hi => if_pos hi) (two_three_weights m)
  exact ⟨_, b_rat_a _ _ _ (fun j : Fin (8 * p + 7) => N ((j : ℕ) + 1))
    (fun j => hN.skew _ (by omega) (by omega))
    (fun j => by rw [hN.sq _ (by omega) (by omega)]; simp)
    (fun j l hjl => hN.anti _ _ (by omega) (by omega) (by omega) (by omega)
      (fun h => hjl (Fin.ext (by omega)))) P _ hP⟩

end OD4.Eades
