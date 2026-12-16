import ODs.Six.Blocks5
import ODs.Sub
import ODs.Scalar

/-!
# The row weight lemma and the row weights `x_TQ`

`wt j S` is the number of nonzero entries of row `j` of `C` in the columns of `S`.  For a union
`T` of blocks with `8` coordinates (that is, a block of dimension 8) and a union of blocks `Q`,
`C_TQ C_TQᵀ = x I` (part (b) of the row weight lemma); so `wt j Q` is the same for all `j ∈ T` (this
is the number `x_TQ`).
-/

open Matrix Finset

namespace ODs
namespace FamR

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Fam5 ι)

/-! ### Row weights of `C` -/

/-- the number of nonzero entries of row `j` of `C` in the columns of `S` -/
def wt (j : ι) (S : Finset ι) : ℕ := (S.filter (fun k => F.C j k ≠ 0)).card

lemma wt_eq_sum (j : ι) (S : Finset ι) : (F.wt j S : ℤ) = ∑ k ∈ S, F.C j k * F.C j k := by
  rw [wt, Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl (fun k _ => (sq_ent (F.entC j k)).symm)

lemma wt_univ (j : ι) : F.wt j univ = 3 := F.card_rowC j

lemma wt_union (j : ι) {S S' : Finset ι} (h : Disjoint S S') :
    F.wt j (S ∪ S') = F.wt j S + F.wt j S' := by
  unfold wt
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

lemma wt_mono (j : ι) {S S' : Finset ι} (h : S ⊆ S') : F.wt j S ≤ F.wt j S' :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma wt_le_three (j : ι) (S : Finset ι) : F.wt j S ≤ 3 := by
  rw [← F.wt_univ j]; exact F.wt_mono j (Finset.subset_univ S)

lemma wt_eq_zero_iff (j : ι) (S : Finset ι) : F.wt j S = 0 ↔ ∀ k ∈ S, F.C j k = 0 := by
  unfold wt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

lemma wt_pos_of (j : ι) {S : Finset ι} {k : ι} (hk : k ∈ S) (h : F.C j k ≠ 0) : 0 < F.wt j S := by
  unfold wt
  exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, h⟩⟩

lemma wt_compl (j : ι) (S : Finset ι) : F.wt j S + F.wt j Sᶜ = 3 := by
  rw [← F.wt_union j disjoint_compl_right, Finset.union_compl, F.wt_univ]

/-- double count of the nonzero entries of `C_PQ` and `C_QP` -/
lemma sum_wt_comm (P Q : Finset ι) : ∑ j ∈ P, F.wt j Q = ∑ k ∈ Q, F.wt k P := by
  simp only [wt, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
  exact if_congr (skew_ne_zero_iff F.skC _ _) rfl rfl

/-! ### The four matrices `A_1, A_2, A_3, B` as one family -/

/-- `G 0, G 1, G 2, G 3 = A_1, A_2, A_3, B` -/
def G : Fin 4 → Matrix ι ι ℤ := ![F.A 0, F.A 1, F.A 2, F.B]

/-- the squares `-c` of `G` -/
def cG : Fin 4 → ℤ := ![1, 1, 1, 2]

lemma G_skew (i : Fin 4) : (F.G i)ᵀ = -F.G i := by
  fin_cases i
  · exact F.skA 0
  · exact F.skA 1
  · exact F.skA 2
  · exact F.skB

lemma BA (i : Fin 5) : F.B * F.A i = -(F.A i * F.B) := by
  rw [F.acAB i, neg_neg]

lemma G_anti (i l : Fin 4) (h : i ≠ l) : F.G i * F.G l = -(F.G l * F.G i) := by
  fin_cases i <;> fin_cases l <;> simp only [G] at h ⊢ <;>
    first
    | exact absurd rfl h
    | exact F.acAA _ _ (by decide)
    | exact F.acAB _
    | exact F.BA _

lemma G_sq (i : Fin 4) : F.G i * F.G i = -((cG i) • (1 : Matrix ι ι ℤ)) := by
  fin_cases i <;> simp only [G, cG]
  · simp [F.sqA 0]
  · simp [F.sqA 1]
  · simp [F.sqA 2]
  · simp [F.sqB, neg_smul]

lemma G_C (i : Fin 4) : F.G i * F.C = -(F.C * F.G i) := by
  fin_cases i
  · exact F.acAC 0
  · exact F.acAC 1
  · exact F.acAC 2
  · exact F.acBC

lemma G_cross {S : Finset ι} (hS : F.IsUnion S) (i : Fin 4) {j k : ι} (hj : j ∈ S) (hk : k ∉ S) :
    F.G i j k = 0 := by
  fin_cases i
  · exact F.A_zero_cross hS 0 hj hk
  · exact F.A_zero_cross hS 1 hj hk
  · exact F.A_zero_cross hS 2 hj hk
  · exact F.B_zero_cross hS hj hk

lemma G_cross' {S : Finset ι} (hS : F.IsUnion S) (i : Fin 4) {j k : ι} (hj : j ∉ S) (hk : k ∈ S) :
    F.G i j k = 0 := by
  fin_cases i
  · exact F.A_zero_cross' hS 0 hj hk
  · exact F.A_zero_cross' hS 1 hj hk
  · exact F.A_zero_cross' hS 2 hj hk
  · exact F.B_zero_cross' hS hj hk

lemma sub_G_mul {S : Finset ι} (hS : F.IsUnion S) (i : Fin 4) (X : Matrix ι ι ℤ) (Q : Finset ι) :
    sub (F.G i * X) S Q = sub (F.G i) S S * sub X S Q :=
  sub_mul_eq _ _ _ _ _ (fun j hj k _ m hm => by rw [F.G_cross hS i hj hm, zero_mul])

lemma sub_mul_G {S : Finset ι} (hS : F.IsUnion S) (i : Fin 4) (X : Matrix ι ι ℤ) (P : Finset ι) :
    sub (X * F.G i) P S = sub X P S * sub (F.G i) S S :=
  sub_mul_eq _ _ _ _ _ (fun j _ k hk m hm => by rw [F.G_cross' hS i hm hk, mul_zero])

lemma subG_skew (S : Finset ι) (i : Fin 4) : (sub (F.G i) S S)ᵀ = -sub (F.G i) S S :=
  sub_transpose_of_skew (F.G_skew i) S S

lemma subG_anti {S : Finset ι} (hS : F.IsUnion S) (i l : Fin 4) (h : i ≠ l) :
    sub (F.G i) S S * sub (F.G l) S S = -(sub (F.G l) S S * sub (F.G i) S S) := by
  rw [← F.sub_G_mul hS, ← F.sub_G_mul hS, F.G_anti i l h, sub_neg]

lemma subG_sq {S : Finset ι} (hS : F.IsUnion S) (i : Fin 4) :
    sub (F.G i) S S * sub (F.G i) S S = -((cG i) • (1 : Matrix S S ℤ)) := by
  rw [← F.sub_G_mul hS, F.G_sq i, sub_neg, sub_smul_one]

lemma subG_C {T Q : Finset ι} (hT : F.IsUnion T) (hQ : F.IsUnion Q) (i : Fin 4) :
    sub (F.G i) T T * sub F.C T Q = -(sub F.C T Q * sub (F.G i) Q Q) := by
  rw [← F.sub_G_mul hT, ← F.sub_mul_G hQ, F.G_C i, sub_neg]

/-! ### Part (b) of the row weight lemma -/

lemma mul_transpose_sub_diag (T Q : Finset ι) (j : T) :
    (sub F.C T Q * (sub F.C T Q)ᵀ) j j = (F.wt j.1 Q : ℤ) := by
  rw [F.wt_eq_sum, mul_apply]
  simp only [sub_apply, transpose_apply]
  exact Finset.sum_coe_sort Q (fun k => F.C j.1 k * F.C j.1 k)

lemma castQ_inj {P Q : Type*} {X Y : Matrix P Q ℤ}
    (h : X.map (Int.castRingHom ℚ) = Y.map (Int.castRingHom ℚ)) : X = Y := by
  ext j k
  have := congrFun (congrFun h j) k
  simpa using this

lemma map_smul_one {S : Type*} [Fintype S] [DecidableEq S] (c : ℤ) :
    ((c • (1 : Matrix S S ℤ)).map (Int.castRingHom ℚ)) = (c : ℚ) • (1 : Matrix S S ℚ) := by
  ext j k
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply]
  by_cases h : j = k
  · subst h; rw [one_apply_eq, one_apply_eq]; simp
  · rw [one_apply_ne h, one_apply_ne h]; simp

lemma map_neg' {P Q : Type*} (X : Matrix P Q ℤ) :
    (-X).map (Int.castRingHom ℚ) = -(X.map (Int.castRingHom ℚ)) := by
  ext a b; simp

lemma map_neg_smul_one {S : Type*} [Fintype S] [DecidableEq S] (c : ℤ) :
    ((-(c • (1 : Matrix S S ℤ))).map (Int.castRingHom ℚ)) = -((c : ℚ) • (1 : Matrix S S ℚ)) := by
  rw [map_neg', map_smul_one]

/-- part (b) of the row weight lemma: for a union `T` of blocks with `8` coordinates and a union `Q`
of blocks, `C_TQ C_TQᵀ` is a scalar matrix -/
theorem norm_scalar {T Q : Finset ι} (hT : F.IsUnion T) (hT8 : T.card = 8) (hQ : F.IsUnion Q)
    (j0 : T) : sub F.C T Q * (sub F.C T Q)ᵀ = (F.wt j0.1 Q : ℤ) • (1 : Matrix T T ℤ) := by
  have hcomm : ∀ i, sub (F.G i) T T * (sub F.C T Q * (sub F.C T Q)ᵀ)
      = (sub F.C T Q * (sub F.C T Q)ᵀ) * sub (F.G i) T T := fun i =>
    comm_of_anti (F.subG_skew T i) (F.subG_skew Q i) (F.subG_C hT hQ i)
  have key := scalar_of_anticomm (T := T) (by simp [hT8])
    (fun i => (sub (F.G i) T T).map (Int.castRingHom ℚ)) (fun i => (cG i : ℚ))
    (by intro i; fin_cases i <;> simp [cG])
    (by intro i; rw [← transpose_map, F.subG_skew T i]; exact map_neg' _)
    (by intro i l h; rw [← Matrix.map_mul, ← Matrix.map_mul, F.subG_anti hT i l h]
        exact map_neg' _)
    (by intro i; rw [← Matrix.map_mul, F.subG_sq hT i]; exact map_neg_smul_one _)
    ((sub F.C T Q * (sub F.C T Q)ᵀ).map (Int.castRingHom ℚ))
    (by rw [← transpose_map, transpose_mul, transpose_transpose])
    (by intro i; rw [← Matrix.map_mul, ← Matrix.map_mul, hcomm i]) j0
  apply castQ_inj
  rw [key, map_smul_one]
  congr 1
  rw [Matrix.map_apply, F.mul_transpose_sub_diag T Q j0]
  simp

lemma wt_const {T Q : Finset ι} (hT : F.IsUnion T) (hT8 : T.card = 8) (hQ : F.IsUnion Q)
    {j j' : ι} (hj : j ∈ T) (hj' : j' ∈ T) : F.wt j Q = F.wt j' Q := by
  have h := F.norm_scalar hT hT8 hQ ⟨j, hj⟩
  have h' := congrFun (congrFun h ⟨j', hj'⟩) ⟨j', hj'⟩
  rw [F.mul_transpose_sub_diag T Q ⟨j', hj'⟩] at h'
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h'
  exact_mod_cast h'.symm

/-- the symmetry `x_TQ = x_QT` for two unions of blocks with `8` coordinates -/
lemma wt_symm {T Q : Finset ι} (hT : F.IsUnion T) (hT8 : T.card = 8) (hQ : F.IsUnion Q)
    (hQ8 : Q.card = 8) {j k : ι} (hj : j ∈ T) (hk : k ∈ Q) : F.wt j Q = F.wt k T := by
  have h := F.sum_wt_comm T Q
  rw [Finset.sum_congr rfl (fun j' hj' => F.wt_const hT hT8 hQ hj' hj),
    Finset.sum_congr rfl (fun k' hk' => F.wt_const hQ hQ8 hT hk' hk),
    Finset.sum_const, Finset.sum_const, hT8, hQ8] at h
  simp only [smul_eq_mul] at h
  omega

lemma transpose_mul_scalar {T Q : Finset ι} (hT : F.IsUnion T) (hT8 : T.card = 8)
    (hQ : F.IsUnion Q) (hQ8 : Q.card = 8) {j : ι} (hj : j ∈ T) :
    (sub F.C T Q)ᵀ * sub F.C T Q = (F.wt j Q : ℤ) • (1 : Matrix Q Q ℤ) := by
  obtain ⟨k, hk⟩ : Q.Nonempty := by rw [← Finset.card_pos, hQ8]; norm_num
  have hY : sub F.C Q T = -(sub F.C T Q)ᵀ := by rw [sub_transpose_of_skew F.skC, neg_neg]
  have h := F.norm_scalar hQ hQ8 hT ⟨k, hk⟩
  rw [hY, transpose_neg, transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg] at h
  rw [h, F.wt_symm hT hT8 hQ hQ8 hj hk]

end

end FamR
end ODs
