import OD4.Cell.Frame
import OD4.Cell.FromA

/-!
# Twisted coordinates

A coordinate `j` is twisted if `j` and `star j` are in different cells and the two neighbours of `j`
are in different cells. In a cell all coordinates are twisted or none is (`tw_cell`), and the number
of the twisted coordinates is divisible by `2 d` (`two_dd_dvd_card_tw`).
-/

open Matrix Finset ODs

set_option linter.unusedSectionVars false

namespace OD4.Cell
namespace MList

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (F : MList ι r)

/-! ### The set of the coordinates of `S` with one neighbour in `R` and `star j` outside `S` -/

lemma one_step_aux {S R : Finset ι} {X : Matrix ι ι ℤ}
    (h : X * F.fr S R = F.fr S R * X) {j k : ι} (hj : j ∈ S) (hc : F.cnt j R = 1)
    (hs : F.star j ∉ S) (hX : X j k ≠ 0) (hk : k ∈ S) : F.cnt k R = 1 ∧ F.star k ∉ S := by
  have e1 := F.fr_key h j k
  have e2 := F.fr_key h j (F.star k)
  rw [F.star_star] at e2
  rw [F.fr_self R hj, hc, F.fr_right R j hs, F.fr_self R hk] at e1
  rw [F.fr_self R hj, hc, F.fr_right R j hs, F.fr_symm S R (F.star k) k] at e2
  by_cases hks : F.star k ∈ S
  · exfalso
    have hsq := F.fr_star_sq R hk hks
    rw [F.fr_self R hks, F.cnt_star] at e2
    have hle := F.cnt_le k R
    generalize F.fr S R k (F.star k) = s at e1 e2 hsq
    apply hX
    have hc3 : F.cnt k R = 0 ∨ F.cnt k R = 1 ∨ F.cnt k R = 2 := by omega
    rcases hc3 with c | c | c <;> rw [c] at e1 e2 hsq
    · have hs0 : s = 0 := by simpa using hsq
      rw [hs0] at e1
      push_cast at e1
      linarith
    · have hs1 : s * s = 1 := by simpa using hsq
      push_cast at e1 e2
      have h3 : X j k * s = 0 := by linarith
      have h4 : X j k * (s * s) = 0 := by rw [← mul_assoc, h3, zero_mul]
      rwa [hs1, mul_one] at h4
    · have hs0 : s = 0 := by simpa using hsq
      rw [hs0] at e1
      push_cast at e1
      linarith
  · refine ⟨?_, hks⟩
    rw [F.fr_right R k hks] at e1
    push_cast at e1
    have h3 : X j k * ((F.cnt k R : ℤ) - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 hX
    · have : (F.cnt k R : ℤ) = 1 := by linarith
      exact_mod_cast this

lemma one_step {S R : Finset ι} (hS : F.Closed S) (hR : F.Closed R) {j k : ι} (hj : j ∈ S)
    (hc : F.cnt j R = 1) (hs : F.star j ∉ S) (h : F.Adj j k) : F.cnt k R = 1 ∧ F.star k ∉ S := by
  have hk := hS j hj k h
  rcases h with ⟨i, h⟩ | h
  · exact F.one_step_aux (F.fr_comm_A hS hR i) hj hc hs h hk
  · exact F.one_step_aux (F.fr_comm_C hS hR) hj hc hs h hk

lemma one_cell {S R : Finset ι} (hS : F.Closed S) (hR : F.Closed R) {j : ι} (hj : j ∈ S)
    (hc : F.cnt j R = 1) (hs : F.star j ∉ S) {i : ι} (hi : i ∈ F.cell j) :
    F.cnt i R = 1 ∧ F.star i ∉ S := by
  have hcl : F.Closed (S.filter fun i => F.cnt i R = 1 ∧ F.star i ∉ S) := by
    intro a ha b hab
    obtain ⟨ha1, ha2, ha3⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hS a ha1 b hab, F.one_step hS hR ha1 ha2 ha3 hab⟩
  exact (Finset.mem_filter.mp (F.cell_subset hcl (Finset.mem_filter.mpr ⟨hj, hc, hs⟩) hi)).2

/-! ### Twisted coordinates -/

/-- `j` and `star j` are in different cells, and the neighbours `k`, `star k` of `j` are in different
cells -/
def Tw (j : ι) : Prop := F.star j ∉ F.cell j ∧ ∀ k ∈ F.N j, F.star k ∉ F.cell k

lemma star_cell_symm {j : ι} (h : F.star j ∉ F.cell j) : F.star (F.star j) ∉ F.cell (F.star j) := by
  rw [F.star_star]
  exact fun h' => h (F.cell_symm h')

lemma tw_iff {j k : ι} (hk : k ∈ F.N j) :
    F.Tw j ↔ F.star j ∉ F.cell j ∧ F.star k ∉ F.cell k := by
  constructor
  · intro h; exact ⟨h.1, h.2 k hk⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun l hl => ?_⟩
    rw [F.N_eq_pair hk, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact h2
    · exact F.star_cell_symm h2

lemma Tw.nbr {j k : ι} (h : F.Tw j) (hk : k ∈ F.N j) : F.Tw k :=
  (F.tw_iff (F.mem_N_comm.mp hk)).mpr ((F.tw_iff hk).mp h).symm

lemma Tw.star {j : ι} (h : F.Tw j) : F.Tw (F.star j) :=
  ⟨F.star_cell_symm h.1, fun k hk => h.2 k (by rwa [F.N_star] at hk)⟩

lemma Tw.cnt_eq_one {j k : ι} (h : F.Tw j) (hk : k ∈ F.N j) : F.cnt j (F.cell k) = 1 := by
  rw [F.cnt_eq hk, if_pos (F.self_mem_cell k), if_neg (h.2 k hk)]

/-- in a cell all coordinates are twisted or none is -/
lemma tw_cell {j i : ι} (h : F.Tw j) (hi : i ∈ F.cell j) : F.Tw i := by
  obtain ⟨k, hk⟩ := F.N_nonempty j
  obtain ⟨h1, h2⟩ := F.one_cell (F.cell_closed j) (F.cell_closed k) (F.self_mem_cell j)
    (h.cnt_eq_one F hk) h.1 hi
  have hpos : 0 < (F.N i ∩ F.cell k).card := by
    have : (F.N i ∩ F.cell k).card = 1 := h1
    omega
  obtain ⟨l, hl⟩ := Finset.card_pos.mp hpos
  obtain ⟨hl1, hl2⟩ := Finset.mem_inter.mp hl
  refine (F.tw_iff hl1).mpr ⟨?_, ?_⟩
  · rw [F.cell_eq_of_mem hi]; exact h2
  · rw [F.cell_eq_of_mem hl2]
    intro h3
    rw [F.cnt_eq hl1, if_pos hl2, if_pos h3] at h1
    omega

/-- for a twisted `j` the map `star` maps the cell of `j` into the cell of `star j` -/
lemma star_mem_cell {j i : ι} (h : F.Tw j) (hi : i ∈ F.cell j) : F.star i ∈ F.cell (F.star j) := by
  obtain ⟨k, hk⟩ := F.N_nonempty j
  have hk' : k ∈ F.N (F.star j) := by rw [F.N_star]; exact hk
  -- `i` has a neighbour `l` in the cell of `k`
  have h1 := (F.one_cell (F.cell_closed j) (F.cell_closed k) (F.self_mem_cell j)
    (h.cnt_eq_one F hk) h.1 hi).1
  have hpos : 0 < (F.N i ∩ F.cell k).card := by
    have : (F.N i ∩ F.cell k).card = 1 := h1
    omega
  obtain ⟨l, hl⟩ := Finset.card_pos.mp hpos
  obtain ⟨hl1, hl2⟩ := Finset.mem_inter.mp hl
  -- `l` has one neighbour in the cell of `star j`
  have hTk : F.Tw k := h.nbr F hk
  have h2 := (F.one_cell (F.cell_closed k) (F.cell_closed (F.star j)) (F.self_mem_cell k)
    (hTk.cnt_eq_one F (F.mem_N_comm.mp hk')) hTk.1 hl2).1
  rw [F.cnt_eq (F.mem_N_comm.mp hl1)] at h2
  by_contra h3
  rw [if_neg h3] at h2
  have h4 : i ∈ F.cell (F.star j) := by
    by_contra h4
    rw [if_neg h4] at h2
    omega
  have h5 : F.cell j = F.cell (F.star j) := by
    rw [← F.cell_eq_of_mem hi, ← F.cell_eq_of_mem h4]
  exact h.1 (by rw [h5]; exact F.self_mem_cell _)

lemma image_star_cell {j : ι} (h : F.Tw j) : (F.cell j).image F.star = F.cell (F.star j) := by
  apply Finset.Subset.antisymm
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact F.star_mem_cell h hi
  · intro a ha
    have := F.star_mem_cell (h.star F) ha
    rw [F.star_star] at this
    exact Finset.mem_image.mpr ⟨F.star a, this, F.star_star a⟩

lemma card_cell_star {j : ι} (h : F.Tw j) : (F.cell (F.star j)).card = (F.cell j).card := by
  rw [← F.image_star_cell h, Finset.card_image_of_injective _ F.star_injective]

/-! ### Numbers of coordinates -/

lemma prj_sq (S : Finset ι) : prj S * prj S = prj S := by
  unfold prj
  rw [diagonal_mul_diagonal]
  congr 1
  funext j
  split_ifs <;> simp

lemma trace_prj (S : Finset ι) : (prj S).trace = (S.card : ℤ) := by
  unfold prj
  rw [trace_diagonal, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    mul_one]

lemma trace_toQ (X : Matrix ι ι ℤ) : (toQ X).trace = ((X.trace : ℤ) : ℚ) := by
  simp [Matrix.trace]

/-- `d` divides the trace of `E` for an idempotent rational matrix `E` that commutes with
all `A i` and with `C` -/
lemma dd_dvd_trace (hr : r % 8 = 3 ∨ r % 8 = 5) (E : Matrix ι ι ℚ) (hE2 : E * E = E)
    (hEA : ∀ i, E * toQ (F.A i) = toQ (F.A i) * E)
    (hEC : E * toQ F.C = toQ F.C * E) : ∃ k : ℕ, E.trace = ((dd r * k : ℕ) : ℚ) := by
  have hstab : ∀ X : Matrix ι ι ℚ, E * X = X * E → ∀ v ∈ OD3.rng E, X *ᵥ v ∈ OD3.rng E := by
    intro X hX v hv
    obtain ⟨x, rfl⟩ := OD3.mem_rng.mp hv
    exact OD3.mem_rng.mpr ⟨X *ᵥ x, by rw [mulVec_mulVec, mulVec_mulVec, hX]⟩
  obtain ⟨k, hk⟩ := F.dd_dvd_finrank hr (OD3.rng E) (fun i => hstab _ (hEA i)) (hstab _ hEC)
  exact ⟨k, by rw [← OD3.finrank_rng hE2, hk]⟩

lemma dd_dvd_closed (hr : r % 8 = 3 ∨ r % 8 = 5) {S : Finset ι} (hS : F.Closed S) :
    dd r ∣ S.card := by
  obtain ⟨k, hk⟩ := F.dd_dvd_trace hr (toQ (prj S))
    (by rw [← toQ_mul, prj_sq])
    (fun i => by rw [← toQ_mul, ← toQ_mul, hS.prj_comm fun _ _ h => Or.inl ⟨i, h⟩])
    (by rw [← toQ_mul, ← toQ_mul, hS.prj_comm fun _ _ h => Or.inr h])
  rw [trace_toQ, trace_prj] at hk
  exact ⟨k, by exact_mod_cast hk⟩

open scoped Classical in
/-- the number of the twisted coordinates is divisible by `2 d` -/
theorem two_dd_dvd_card_tw (hr : r % 8 = 3 ∨ r % 8 = 5) :
    2 * dd r ∣ (univ.filter fun j => F.Tw j).card := by
  set T := univ.filter fun j => F.Tw j with hT
  have hmem : ∀ j, j ∈ T ↔ F.Tw j := fun j => by simp [hT]
  rw [Finset.card_eq_sum_card_image F.cell T]
  have hfib : ∀ S ∈ T.image F.cell, (T.filter fun j => F.cell j = S).card = S.card := by
    intro S hS
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hS
    congr 1
    ext i
    rw [Finset.mem_filter, hmem, F.mem_cell_iff]
    exact ⟨fun h => h.2, fun h => ⟨F.tw_cell ((hmem j).mp hj) (F.mem_cell_iff.mpr h), h⟩⟩
  rw [Finset.sum_congr rfl hfib, ← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  refine Finset.sum_involution (fun S _ => S.image F.star) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hS
    have hj' := (hmem j).mp hj
    rw [F.image_star_cell hj', F.card_cell_star hj', ← Nat.cast_add, ZMod.natCast_eq_zero_iff,
      ← two_mul]
    exact Nat.mul_dvd_mul_left 2 (F.dd_dvd_closed hr (F.cell_closed j))
  · intro S hS _
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hS
    have hj' := (hmem j).mp hj
    rw [F.image_star_cell hj']
    intro h
    exact hj'.1 (by rw [← h]; exact F.self_mem_cell _)
  · intro S hS
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hS
    have hj' := (hmem j).mp hj
    rw [F.image_star_cell hj']
    exact Finset.mem_image.mpr ⟨F.star j, (hmem _).mpr (hj'.star F), rfl⟩
  · intro S hS
    rw [Finset.image_image]
    have : F.star ∘ F.star = id := funext F.star_star
    rw [this, Finset.image_id]

end

end MList
end OD4.Cell
