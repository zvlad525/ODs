import OD3.Lattice.Basic
import OD3.Lattice.Eidem

/-!
# Frames: the space `e ℚ^ι` has an orthogonal basis of vectors whose norms are powers of 2

A frame is a set `S` of vectors with `-S = S`, such that any two of its vectors are equal, opposite or
orthogonal, and the norm of every vector is a power of 2. The vectors `±e_j` are a frame. If `P` is a
symmetric matrix with `P² = 1` that maps the frame `S` to itself, then the vectors `v + P v ≠ 0`, `v ∈ S`,
are a frame again (`IsFrame.step`). So for a product `hp Ps` of commuting factors `(1/2)(1 + P)`, where
every `P` maps `±e_j` to `±e_l`, the space `hp Ps ℚ^ι` is spanned by a frame (`frame_hp`).
-/

open Matrix

set_option linter.unusedSectionVars false

namespace OD4.FiveQ

open OD3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure IsFrame (S : Set (ι → ℚ)) : Prop where
  neg : ∀ v ∈ S, -v ∈ S
  orth : ∀ v ∈ S, ∀ w ∈ S, w = v ∨ w = -v ∨ v ⬝ᵥ w = 0
  norm : ∀ v ∈ S, ∃ a : ℕ, v ⬝ᵥ v = 2 ^ a

lemma IsFrame.ne_zero {S : Set (ι → ℚ)} (h : IsFrame S) {v : ι → ℚ} (hv : v ∈ S) : v ≠ 0 := by
  rintro rfl
  obtain ⟨a, ha⟩ := h.norm 0 hv
  rw [zero_dotProduct] at ha
  exact (pow_ne_zero a (two_ne_zero : (2 : ℚ) ≠ 0)) ha.symm

/-- the vectors `v + P v ≠ 0` -/
def stepS (P : Matrix ι ι ℚ) (S : Set (ι → ℚ)) : Set (ι → ℚ) :=
  {u | u ≠ 0 ∧ ∃ v ∈ S, u = v + P *ᵥ v}

lemma sym_dot {P : Matrix ι ι ℚ} (hP : Pᵀ = P) (u w : ι → ℚ) :
    (P *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (P *ᵥ w) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hP]

lemma IsFrame.step {S : Set (ι → ℚ)} (h : IsFrame S) {P : Matrix ι ι ℚ} (hP : Pᵀ = P)
    (hP2 : P * P = 1) (hPS : ∀ v ∈ S, P *ᵥ v ∈ S) : IsFrame (stepS P S) := by
  have hPP : ∀ v, P *ᵥ (P *ᵥ v) = v := fun v => by rw [mulVec_mulVec, hP2, one_mulVec]
  have hnn : ∀ v w, (P *ᵥ v) ⬝ᵥ (P *ᵥ w) = v ⬝ᵥ w := fun v w => by rw [sym_dot hP, hPP]
  constructor
  · rintro u ⟨hu, v, hv, rfl⟩
    exact ⟨neg_ne_zero.2 hu, -v, h.neg v hv, by rw [mulVec_neg, neg_add]⟩
  · rintro u ⟨hu, v, hv, rfl⟩ u' ⟨hu', w, hw, rfl⟩
    rcases h.orth v hv w hw with rfl | rfl | h1
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by rw [mulVec_neg, neg_add]))
    · rcases h.orth (P *ᵥ v) (hPS v hv) w hw with rfl | rfl | h2
      · left; rw [hPP, add_comm]
      · right; left; rw [mulVec_neg, hPP, neg_add, add_comm]
      · right; right
        rw [add_dotProduct, dotProduct_add, dotProduct_add, hnn, ← sym_dot hP, h1, h2]
        ring
  · rintro u ⟨hu, v, hv, rfl⟩
    obtain ⟨a, ha⟩ := h.norm v hv
    rcases h.orth v hv (P *ᵥ v) (hPS v hv) with h1 | h1 | h1
    · refine ⟨a + 2, ?_⟩
      rw [h1, add_dotProduct, dotProduct_add, ha, pow_add]; ring
    · exact absurd (by rw [h1, add_neg_cancel]) hu
    · refine ⟨a + 1, ?_⟩
      have h2 : (P *ᵥ v) ⬝ᵥ v = 0 := by rw [dotProduct_comm]; exact h1
      rw [add_dotProduct, dotProduct_add, dotProduct_add, hnn, h1, h2, ha, pow_succ]; ring

/-- the vectors `±e_j` -/
def unitS : Set (ι → ℚ) := {v | ∃ j, v = Pi.single j 1 ∨ v = -Pi.single j 1}

lemma unitS_frame : IsFrame (unitS (ι := ι)) := by
  have h1 : ∀ j l : ι, (Pi.single j 1 : ι → ℚ) = Pi.single l 1 ∨
      (Pi.single l 1 : ι → ℚ) ⬝ᵥ Pi.single j 1 = 0 := by
    intro j l
    by_cases h : j = l
    · left; rw [h]
    · right
      rw [dotProduct_single, Pi.single_eq_of_ne h, zero_mul]
  constructor
  · rintro v ⟨j, rfl | rfl⟩
    · exact ⟨j, Or.inr rfl⟩
    · exact ⟨j, Or.inl (neg_neg _)⟩
  · rintro v ⟨l, rfl | rfl⟩ w ⟨j, rfl | rfl⟩
    · rcases h1 j l with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rcases h1 j l with h | h
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr (by rw [dotProduct_neg, h, neg_zero]))
    · rcases h1 j l with h | h
      · exact Or.inr (Or.inl (by rw [h, neg_neg]))
      · exact Or.inr (Or.inr (by rw [neg_dotProduct, h, neg_zero]))
    · rcases h1 j l with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (Or.inr (by rw [neg_dotProduct, dotProduct_neg, h, neg_zero, neg_zero]))
  · rintro v ⟨j, rfl | rfl⟩
    · exact ⟨0, by rw [dotProduct_single, Pi.single_eq_same]; norm_num⟩
    · exact ⟨0, by
        rw [neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_single, Pi.single_eq_same]; norm_num⟩

/-- `X` maps the vectors `±e_j` to such vectors. -/
def Mono (X : Matrix ι ι ℚ) : Prop := ∀ v ∈ unitS (ι := ι), X *ᵥ v ∈ unitS (ι := ι)

lemma Mono.mul {X Y : Matrix ι ι ℚ} (hX : Mono X) (hY : Mono Y) : Mono (X * Y) := fun v hv => by
  rw [← mulVec_mulVec]; exact hX _ (hY v hv)

lemma Mono.one : Mono (1 : Matrix ι ι ℚ) := fun v hv => by rw [one_mulVec]; exact hv

lemma Mono.lprod {Q : ℕ → Matrix ι ι ℚ} (L : List ℕ) (h : ∀ i ∈ L, Mono (Q i)) :
    Mono (OD3.lprod Q L) := by
  induction L with
  | nil => exact Mono.one
  | cons a L ih =>
    rw [lprod_cons]
    exact (h a List.mem_cons_self).mul (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

/-- The space of a product of commuting factors `(1/2)(1 + P)` is spanned by a frame. -/
theorem frame_hp : ∀ Ps : List (Matrix ι ι ℚ), (∀ P ∈ Ps, Pᵀ = P) → (∀ P ∈ Ps, P * P = 1) →
    (∀ P ∈ Ps, ∀ P' ∈ Ps, P * P' = P' * P) → (∀ P ∈ Ps, Mono P) →
    ∃ S : Set (ι → ℚ), IsFrame S ∧
      (∀ X : Matrix ι ι ℚ, Mono X → X * X = 1 → (∀ P ∈ Ps, X * P = P * X) → ∀ v ∈ S, X *ᵥ v ∈ S) ∧
      (∀ v ∈ S, hp Ps *ᵥ v = v) ∧ ∀ x, hp Ps *ᵥ x ∈ Submodule.span ℚ S
  | [], _, _, _, _ => by
    refine ⟨unitS, unitS_frame, fun X hX _ _ => hX, fun v _ => by simp [hp], fun x => ?_⟩
    have h0 : hp ([] : List (Matrix ι ι ℚ)) = 1 := by simp [hp]
    rw [h0, one_mulVec, pi_eq_sum_univ' x]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Or.inl rfl⟩)
  | P :: Ps, hsym, hsq, hcomm, hmono => by
    obtain ⟨S, hS, hinv, hfix, hspan⟩ := frame_hp Ps
      (fun P' h => hsym P' (List.mem_cons_of_mem _ h))
      (fun P' h => hsq P' (List.mem_cons_of_mem _ h))
      (fun P' h P'' h' => hcomm P' (List.mem_cons_of_mem _ h) P'' (List.mem_cons_of_mem _ h'))
      (fun P' h => hmono P' (List.mem_cons_of_mem _ h))
    have hP := hsym P List.mem_cons_self
    have hP2 := hsq P List.mem_cons_self
    have hPc : ∀ P' ∈ Ps, P * P' = P' * P := fun P' h =>
      hcomm P List.mem_cons_self P' (List.mem_cons_of_mem _ h)
    have hPS := hinv P (hmono P List.mem_cons_self) hP2 hPc
    have hPhp : P * hp Ps = hp Ps * P := hp_commute Ps P hPc
    refine ⟨stepS P S, hS.step hP hP2 hPS, ?_, ?_, ?_⟩
    · rintro X hX hX2 hXc u ⟨hu, v, hv, rfl⟩
      have hXv := hinv X hX hX2 (fun P' h => hXc P' (List.mem_cons_of_mem _ h)) v hv
      refine ⟨?_, X *ᵥ v, hXv, ?_⟩
      · intro h0
        apply hu
        have := congrArg (fun y => X *ᵥ y) h0
        simp only [mulVec_mulVec, hX2, one_mulVec, mulVec_zero] at this
        exact this
      · rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, hXc P List.mem_cons_self]
    · rintro u ⟨_, v, hv, rfl⟩
      have h1 : hp Ps *ᵥ (v + P *ᵥ v) = v + P *ᵥ v := by
        rw [mulVec_add, mulVec_mulVec, ← hPhp, ← mulVec_mulVec, hfix v hv]
      rw [hp_cons, ← mulVec_mulVec, h1, smul_mulVec, add_mulVec, one_mulVec, mulVec_add,
        mulVec_mulVec, hP2, one_mulVec, add_comm (P *ᵥ v) v, ← two_smul ℚ (v + P *ᵥ v), smul_smul]
      norm_num
    · intro x
      have h1 : ∀ y ∈ Submodule.span ℚ S, y + P *ᵥ y ∈ Submodule.span ℚ (stepS P S) := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem v hv =>
          by_cases h0 : v + P *ᵥ v = 0
          · rw [h0]; exact Submodule.zero_mem _
          · exact Submodule.subset_span ⟨h0, v, hv, rfl⟩
        | zero => rw [mulVec_zero, add_zero]; exact Submodule.zero_mem _
        | add a b _ _ ha hb =>
          have : a + b + P *ᵥ (a + b) = (a + P *ᵥ a) + (b + P *ᵥ b) := by
            rw [mulVec_add]; abel
          rw [this]; exact Submodule.add_mem _ ha hb
        | smul c a _ ha =>
          rw [mulVec_smul, ← smul_add]; exact Submodule.smul_mem _ _ ha
      rw [hp_cons, ← mulVec_mulVec, smul_mulVec, add_mulVec, one_mulVec]
      exact Submodule.smul_mem _ _ (h1 _ (hspan x))

/-! ## The matrix `eQ Q q` as such a product -/

lemma hp_append (L M : List (Matrix ι ι ℚ)) : hp (L ++ M) = hp L * hp M := by
  simp [hp, List.map_append, List.prod_append]

lemma eQ_list (Q : ℕ → Matrix ι ι ℚ) (r : ℕ) (hQ : CliffordFamily Q r)
    (hM : ∀ i, 1 ≤ i → i ≤ r → Mono (Q i)) : ∀ q, 8 * q ≤ r →
    ∃ Ps : List (Matrix ι ι ℚ), eQ Q q = hp Ps ∧ (∀ P ∈ Ps, Pᵀ = P) ∧ (∀ P ∈ Ps, P * P = 1) ∧
      (∀ P ∈ Ps, ∀ P' ∈ Ps, P * P' = P' * P) ∧ (∀ P ∈ Ps, Mono P) ∧
      ∀ P ∈ Ps, ∀ X : Matrix ι ι ℚ, (∀ i, 1 ≤ i → i ≤ 8 * q → X * Q i = -(Q i * X)) →
        X * P = P * X := by
  intro q
  induction q with
  | zero => intro _; exact ⟨[], by simp [eQ, hp], by simp, by simp, by simp, by simp, by simp⟩
  | succ q ih =>
    intro hq
    obtain ⟨Ps, h1, h2, h3, h4, h5, h6⟩ := ih (by omega)
    let Q' : ℕ → Matrix ι ι ℚ := fun i => Q (8 * q + i)
    have hQ' : CliffordFamily Q' 8 := hQ.shift (8 * q) 8 (by omega)
    let Ls : List (List ℕ) := [[1, 2, 3, 8], [1, 4, 5, 8], [2, 4, 6, 8], [1, 2, 4, 7]]
    have hL1 : ∀ L ∈ Ls, L.Nodup ∧ (∀ i ∈ L, 1 ≤ i ∧ i ≤ 8) ∧ L.length = 4 := by
      show ∀ L ∈ [[1, 2, 3, 8], [1, 4, 5, 8], [2, 4, 6, 8], [1, 2, 4, 7]], _
      decide
    have hL2 : ∀ L ∈ Ls, ∀ M ∈ Ls, Even (L.length * M.length + (L.filter (· ∈ M)).length) := by
      show ∀ L ∈ [[1, 2, 3, 8], [1, 4, 5, 8], [2, 4, 6, 8], [1, 2, 4, 7]],
        ∀ M ∈ [[1, 2, 3, 8], [1, 4, 5, 8], [2, 4, 6, 8], [1, 2, 4, 7]], _
      decide
    have hnew : ∀ P ∈ Ls.map (lprod Q'), ∃ L ∈ Ls, P = lprod Q' L := by
      intro P hP
      obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hP
      exact ⟨L, hL, rfl⟩
    -- a new factor commutes with everything that anticommutes with all `Q i`, `i` in its block
    have hnewX : ∀ L ∈ Ls, ∀ X : Matrix ι ι ℚ, (∀ i, 1 ≤ i → i ≤ 8 → X * Q' i = -(Q' i * X)) →
        X * lprod Q' L = lprod Q' L * X := by
      intro L hL X hX
      rw [lprod_anti Q' L X (fun j hj => hX j ((hL1 L hL).2.1 j hj).1 ((hL1 L hL).2.1 j hj).2),
        (hL1 L hL).2.2]
      norm_num
    -- an old factor commutes with a new one
    have hold : ∀ P ∈ Ps, ∀ L ∈ Ls, P * lprod Q' L = lprod Q' L * P := by
      intro P hP L hL
      apply commute_lprod
      intro i hi
      have hi' := (hL1 L hL).2.1 i hi
      exact (h6 P hP (Q' i) (fun j hj1 hj2 =>
        hQ.2 _ _ (by omega) (by omega) hj1 (by omega) (by omega))).symm
    refine ⟨Ps ++ Ls.map (lprod Q'), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eQ_succ, hp_append, h1]
      congr 1
      exact b8_eq Q'
    · intro P hP
      rcases List.mem_append.1 hP with h | h
      · exact h2 P h
      · obtain ⟨L, hL, rfl⟩ := hnew P h
        exact (hQ'.prod_sym L (hL1 L hL).1 (hL1 L hL).2.1 (Or.inr (hL1 L hL).2.2)).1
    · intro P hP
      rcases List.mem_append.1 hP with h | h
      · exact h3 P h
      · obtain ⟨L, hL, rfl⟩ := hnew P h
        exact (hQ'.prod_sym L (hL1 L hL).1 (hL1 L hL).2.1 (Or.inr (hL1 L hL).2.2)).2
    · intro P hP P' hP'
      rcases List.mem_append.1 hP with h | h <;> rcases List.mem_append.1 hP' with h' | h'
      · exact h4 P h P' h'
      · obtain ⟨L, hL, rfl⟩ := hnew P' h'
        exact hold P h L hL
      · obtain ⟨L, hL, rfl⟩ := hnew P h
        exact (hold P' h' L hL).symm
      · obtain ⟨L, hL, rfl⟩ := hnew P h
        obtain ⟨M, hM', rfl⟩ := hnew P' h'
        refine hQ'.prod_comm L M (hL1 M hM').1 ?_ (hL2 L hL M hM')
        intro i hi
        rcases List.mem_append.1 hi with hi | hi
        · exact (hL1 L hL).2.1 i hi
        · exact (hL1 M hM').2.1 i hi
    · intro P hP
      rcases List.mem_append.1 hP with h | h
      · exact h5 P h
      · obtain ⟨L, hL, rfl⟩ := hnew P h
        refine Mono.lprod L fun i hi => ?_
        have hi' := (hL1 L hL).2.1 i hi
        exact hM _ (by omega) (by omega)
    · intro P hP X hX
      rcases List.mem_append.1 hP with h | h
      · exact h6 P h X (fun i hi1 hi2 => hX i hi1 (by omega))
      · obtain ⟨L, hL, rfl⟩ := hnew P h
        exact hnewX L hL X (fun i hi1 hi2 => hX _ (by omega) (by omega))

/-- The space `eQ Q q ℚ^ι` is spanned by a frame, if every `Q i` maps `±e_j` to such a vector. -/
theorem frame_eQ (Q : ℕ → Matrix ι ι ℚ) (r : ℕ) (hQ : CliffordFamily Q r)
    (hM : ∀ i, 1 ≤ i → i ≤ r → Mono (Q i)) (q : ℕ) (hq : 8 * q ≤ r) :
    ∃ S : Set (ι → ℚ), IsFrame S ∧ Submodule.span ℚ S = rng (eQ Q q) := by
  obtain ⟨Ps, h1, h2, h3, h4, h5, -⟩ := eQ_list Q r hQ hM q hq
  obtain ⟨S, hS, -, hfix, hspan⟩ := frame_hp Ps h2 h3 h4 h5
  refine ⟨S, hS, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro v hv
    exact mem_rng.2 ⟨v, by rw [h1]; exact hfix v hv⟩
  · intro v hv
    obtain ⟨x, rfl⟩ := mem_rng.1 hv
    rw [h1]
    exact hspan x

end OD4.FiveQ
