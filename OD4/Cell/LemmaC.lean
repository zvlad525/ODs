import OD4.Cell.Twist

/-!
# Counting modulo `2 d`

`nb S R` is the number of the nonzero entries of `B` with the row in `S` and the column in `R`. If `S`
is a cell without twisted coordinates and `R` is closed, then `(1/2) fr S R` is a symmetric idempotent
matrix with the trace `nb S R / 2` that commutes with the `A i` and with `C`; so `2 d` divides
`nb S R`. If moreover `4 d` divides `nb S S` for every cell `S` without twisted coordinates, then `2 d`
divides the order of the list (`two_dd_dvd_of_cells`).
-/

open Matrix Finset ODs

set_option linter.unusedSectionVars false

namespace OD4.Cell
namespace MList

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (F : MList ι r)

/-- the number of the nonzero entries of `B` with the row in `S` and the column in `R` -/
def nb (S R : Finset ι) : ℕ := ∑ j ∈ S, F.cnt j R

lemma nb_comm (S R : Finset ι) : F.nb S R = F.nb R S := by
  unfold nb cnt
  have h : ∀ (j : ι) (R : Finset ι), (F.N j ∩ R).card = ∑ k ∈ R, if k ∈ F.N j then 1 else 0 := by
    intro j R
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [F.mem_N_comm (j := j) (k := k)]

variable {F} in
lemma Closed.mem_iff_of_cell {R : Finset ι} (hR : F.Closed R) {a b : ι} (h : b ∈ F.cell a) :
    a ∈ R ↔ b ∈ R :=
  ⟨fun ha => F.cell_subset hR ha h, fun hb => F.cell_subset hR hb (F.cell_symm h)⟩

lemma not_tw_cell {j i : ι} (h : ¬F.Tw j) (hi : i ∈ F.cell j) : ¬F.Tw i :=
  fun h' => h (F.tw_cell h' (F.cell_symm hi))

/-- if `j` is not twisted and has exactly one neighbour in a closed set, then `star j` is in the cell
of `j` -/
lemma star_mem_of_not_tw {j : ι} (h : ¬F.Tw j) {R : Finset ι} (hR : F.Closed R)
    (hc : F.cnt j R = 1) : F.star j ∈ F.cell j := by
  by_contra hs
  obtain ⟨k, hk⟩ := F.N_nonempty j
  have hk' : F.star k ∈ F.cell k := by
    by_contra hk'
    exact h ((F.tw_iff hk).mpr ⟨hs, hk'⟩)
  have h1 := hR.mem_iff_of_cell hk'
  rw [F.cnt_eq hk] at hc
  by_cases h2 : k ∈ R
  · rw [if_pos h2, if_pos (h1.mp h2)] at hc; omega
  · rw [if_neg h2, if_neg fun h3 => h2 (h1.mpr h3)] at hc; omega

lemma star_mem_cell_of_not_tw {j i : ι} (h : ¬F.Tw j) {R : Finset ι} (hR : F.Closed R)
    (hi : i ∈ F.cell j) (hc : F.cnt i R = 1) : F.star i ∈ F.cell j := by
  have := F.star_mem_of_not_tw (F.not_tw_cell h hi) hR hc
  rwa [F.cell_eq_of_mem hi] at this

/-- the entry `(j, star j)` of `fr S R` is `0` if `j` has not exactly one neighbour in `R` -/
lemma fr_star_zero {S : Finset ι} (R : Finset ι) {j : ι} (hj : j ∈ S) (hc : F.cnt j R ≠ 1) :
    F.fr S R j (F.star j) = 0 := by
  by_cases hs : F.star j ∈ S
  · have := F.fr_star_sq R hj hs
    rw [if_neg hc] at this
    exact mul_self_eq_zero.mp this
  · exact F.fr_right R j hs

lemma fr_sq {j : ι} (h : ¬F.Tw j) {R : Finset ι} (hR : F.Closed R) :
    F.fr (F.cell j) R * F.fr (F.cell j) R = (2 : ℤ) • F.fr (F.cell j) R := by
  ext a b
  rw [F.fr_mul_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases ha : a ∈ F.cell j
  swap
  · rw [F.fr_left R ha, F.fr_left R ha, F.fr_left R ha]; ring
  have hle := F.cnt_le a R
  have hc3 : F.cnt a R = 0 ∨ F.cnt a R = 1 ∨ F.cnt a R = 2 := by omega
  rcases hc3 with c | c | c
  · have h1 := F.fr_star_zero R ha (by omega)
    have h2 := F.fr_self R ha
    rw [c, Nat.cast_zero] at h2
    have h3 : F.fr (F.cell j) R a b = 0 := by
      by_cases hb : b = a
      · rw [hb, h2]
      · by_cases hb' : b = F.star a
        · rw [hb', h1]
        · exact F.fr_zero _ R hb hb'
    rw [h1, h2, h3]; ring
  · have hs := F.star_mem_cell_of_not_tw h hR ha c
    have h1 := F.fr_star_sq R ha hs
    rw [if_pos c] at h1
    have h2 := F.fr_self R ha
    have h4 := F.fr_self R hs
    rw [F.cnt_star, c, Nat.cast_one] at h4
    rw [c, Nat.cast_one] at h2
    have h3 : F.fr (F.cell j) R a (F.star a) * F.fr (F.cell j) R (F.star a) b =
        F.fr (F.cell j) R a b := by
      by_cases hb : b = a
      · rw [hb, F.fr_symm _ R (F.star a) a, h1, h2]
      · by_cases hb' : b = F.star a
        · rw [hb', h4, mul_one]
        · rw [F.fr_zero _ R hb hb', F.fr_zero _ R hb' (by rwa [F.star_star]), mul_zero]
    rw [h3, h2]; ring
  · have h1 := F.fr_star_zero R ha (by omega)
    have h2 := F.fr_self R ha
    rw [c] at h2
    rw [h1, h2]; push_cast; ring

lemma trace_fr (S R : Finset ι) : (F.fr S R).trace = (F.nb S R : ℤ) := by
  unfold nb
  rw [Matrix.trace]
  simp only [diag_apply]
  push_cast
  rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => F.fr_left R hj j]
  exact Finset.sum_congr rfl fun j hj => F.fr_self R hj

/-- `2 d` divides `nb S R` for a cell `S` without twisted coordinates and a closed set `R` -/
theorem two_dd_dvd_nb (hr : r % 8 = 3 ∨ r % 8 = 5) {j : ι} (h : ¬F.Tw j) {R : Finset ι}
    (hR : F.Closed R) : 2 * dd r ∣ F.nb (F.cell j) R := by
  have hS := F.cell_closed j
  obtain ⟨k, hk⟩ := F.dd_dvd_trace hr ((1 / 2 : ℚ) • toQ (F.fr (F.cell j) R))
    (by
      rw [Matrix.smul_mul, Matrix.mul_smul, ← toQ_mul, F.fr_sq h hR, toQ_smul, smul_smul, smul_smul]
      norm_num)
    (fun i => by
      rw [Matrix.smul_mul, Matrix.mul_smul, ← toQ_mul, ← toQ_mul, F.fr_comm_A hS hR i])
    (by rw [Matrix.smul_mul, Matrix.mul_smul, ← toQ_mul, ← toQ_mul, F.fr_comm_C hS hR])
  rw [trace_smul, trace_toQ, trace_fr, smul_eq_mul] at hk
  refine ⟨k, ?_⟩
  have : (F.nb (F.cell j) R : ℚ) = ((2 * dd r * k : ℕ) : ℚ) := by
    push_cast at hk ⊢
    linarith
  exact_mod_cast this

/-- the theorem on the numbers `nb S S` -/
theorem two_dd_dvd_of_cells (hr : r % 8 = 3 ∨ r % 8 = 5)
    (h : ∀ j, ¬F.Tw j → 4 * dd r ∣ F.nb (F.cell j) (F.cell j)) : 2 * dd r ∣ Fintype.card ι := by
  classical
  have h1 := F.two_dd_dvd_card_tw hr
  have h2 : (univ.filter fun j => F.Tw j).card + (univ.filter fun j => ¬F.Tw j).card =
      Fintype.card ι := Finset.card_filter_add_card_filter_not _
  rw [← h2]
  refine Nat.dvd_add (by convert h1) ?_
  set T := univ.filter fun j => ¬F.Tw j with hT
  have hmem : ∀ j, j ∈ T ↔ ¬F.Tw j := fun j => by simp [hT]
  set D := T.image F.cell with hD
  -- the fibres of `cell`
  have hfib : ∀ S ∈ D, (T.filter fun j => F.cell j = S) = S := by
    intro S hS
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hS
    ext i
    rw [Finset.mem_filter, hmem, F.mem_cell_iff]
    exact ⟨fun h => h.2,
      fun h => ⟨F.not_tw_cell ((hmem j).mp hj) (F.mem_cell_iff.mpr h), h⟩⟩
  -- every coordinate of `T` has two neighbours in the sets of `D`
  have hrow : ∀ j ∈ T, ∑ R ∈ D, F.cnt j R = 2 := by
    intro j hj
    have h3 : ∀ R, F.cnt j R = ∑ k ∈ F.N j, if k ∈ R then 1 else 0 := by
      intro R
      unfold cnt
      rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
    simp only [h3]
    rw [Finset.sum_comm]
    have h4 : ∀ k ∈ F.N j, ∑ R ∈ D, (if k ∈ R then 1 else 0) = 1 := by
      intro k hk
      have hkT : k ∈ T := (hmem k).mpr fun h' => (hmem j).mp hj (h'.nbr F (F.mem_N_comm.mp hk))
      have hkD : F.cell k ∈ D := Finset.mem_image_of_mem _ hkT
      rw [Finset.sum_eq_single (F.cell k)]
      · rw [if_pos (F.self_mem_cell k)]
      · intro R hR hne
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hR
        rw [if_neg]
        exact fun h' => hne (F.cell_eq_of_mem h').symm
      · intro h'; exact absurd hkD h'
    rw [Finset.sum_congr rfl h4, Finset.sum_const, F.card_N, smul_eq_mul]
  have hsum : 2 * T.card = ∑ p ∈ D ×ˢ D, F.nb p.1 p.2 := by
    rw [Finset.sum_product]
    have h5 : ∑ j ∈ T, ∑ R ∈ D, F.cnt j R = 2 * T.card := by
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← h5, ← Finset.sum_fiberwise_of_maps_to (t := D) (g := F.cell)
      (fun j hj => Finset.mem_image_of_mem _ hj)]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [hfib S hS, Finset.sum_comm]
    rfl
  have h4 : 4 * dd r ∣ 2 * T.card := by
    rw [hsum, ← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
    refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨S, R⟩ hp
      obtain ⟨hS, hR⟩ := Finset.mem_product.mp hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hR
      show ((F.nb (F.cell j) (F.cell k) : ℕ) : ZMod (4 * dd r)) +
        ((F.nb (F.cell k) (F.cell j) : ℕ) : ZMod (4 * dd r)) = 0
      rw [F.nb_comm (F.cell k), ← Nat.cast_add, ZMod.natCast_eq_zero_iff, ← two_mul,
        show 4 * dd r = 2 * (2 * dd r) by ring]
      exact Nat.mul_dvd_mul_left 2 (F.two_dd_dvd_nb hr ((hmem j).mp hj) (F.cell_closed k))
    · rintro ⟨S, R⟩ hp hne he
      obtain ⟨hS, -⟩ := Finset.mem_product.mp hp
      have hRS : R = S := congrArg Prod.fst he
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hS
      subst hRS
      exact hne ((ZMod.natCast_eq_zero_iff _ _).mpr (h j ((hmem j).mp hj)))
    · rintro ⟨S, R⟩ hp
      obtain ⟨hS, hR⟩ := Finset.mem_product.mp hp
      exact Finset.mem_product.mpr ⟨hR, hS⟩
    · rintro ⟨S, R⟩ _
      rfl
  rw [show 4 * dd r = 2 * (2 * dd r) by ring] at h4
  exact (Nat.mul_dvd_mul_iff_left (by norm_num)).mp h4

end

end MList
end OD4.Cell
