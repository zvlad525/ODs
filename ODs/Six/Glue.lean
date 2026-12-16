import ODs.Six.Pair

/-!
# Glue for the lemmas on blocks of dimension `16` and `32`

* blocks `R` with `κ_PR = 0` give `ξ_PR = 0` and `ζ_PR = 0`;
* if the numbers `κ_PR` of a set `F` of blocks add up to `3|P|`, all other `κ_PR` vanish;
* sums over all blocks reduce to sums over such a set `F`;
* `δ(Z²) = δ(Z)²` and `δ(cY) = c² δ(Y)` for maps of a plane.
-/

open Matrix Finset

namespace ODs
namespace Set53

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

lemma restr_zero_of_kap {P Q : Finset ι} (h : S.kap P Q = 0) : restr (qz S.C) P Q = 0 := by
  by_contra hne
  have := (S.kap_pos_iff P Q).mpr hne
  omega

lemma Xi_zero_of_kap {P Q : Finset ι} (h : S.kap P Q = 0) : S.Xi P Q = 0 := by
  unfold Xi
  rw [qz_mul, qz_transpose, qz_restr, S.restr_zero_of_kap h, Matrix.zero_mul]

lemma Zm_zero_of_kap {P Q : Finset ι} (hP : S.IsUnion P) (h : S.kap P Q = 0) :
    S.Zm P Q = 0 := by
  rw [S.Zm_eq_H_mul hP, S.restr_zero_of_kap h, Matrix.mul_zero]

lemma Zm_zero_of_kap' {P Q : Finset ι} (hQ : S.IsUnion Q) (h : S.kap P Q = 0) :
    S.Zm Q P = 0 :=
  S.Zm_zero_of_kap hQ (by rw [S.kap_symm]; exact h)

/-- if the numbers `κ_PR` of the blocks `R` of `F` add up to `3|P|`, then `κ_PR = 0` for every
other block `R` -/
lemma kap_rest_zero {P : Finset ι} (hP : S.IsUnion P) (F : Finset (Finset ι))
    (hF : F ⊆ S.blocks) (h : ∑ R ∈ F, S.kap P R = 3 * P.card) :
    ∀ R ∈ S.blocks, R ∉ F → S.kap P R = 0 := by
  intro R hR hRF
  have hs := S.kap_sum hP
  rw [← Finset.sum_sdiff hF, h] at hs
  have : ∑ x ∈ S.blocks \ F, S.kap P x = 0 := by omega
  exact (Finset.sum_eq_zero_iff.mp this) R (Finset.mem_sdiff.mpr ⟨hR, hRF⟩)

/-- a sum over all blocks that vanishes outside `F` is the sum over `F` -/
lemma sum_blocks_eq {M : Type*} [AddCommMonoid M] (F : Finset (Finset ι)) (hF : F ⊆ S.blocks)
    (f : Finset ι → M) (h : ∀ R ∈ S.blocks, R ∉ F → f R = 0) :
    ∑ R ∈ S.blocks, f R = ∑ R ∈ F, f R :=
  (Finset.sum_subset hF (fun R hR hRF => h R hR hRF)).symm

lemma blocks_pair {a b : ι} : ({S.blk a, S.blk b} : Finset (Finset ι)) ⊆ S.blocks := by
  intro R hR
  simp only [Finset.mem_insert, Finset.mem_singleton] at hR
  rcases hR with rfl | rfl <;> exact S.blk_mem_blocks _

lemma blocks_single {a : ι} : ({S.blk a} : Finset (Finset ι)) ⊆ S.blocks := by
  intro R hR
  rw [Finset.mem_singleton] at hR
  rw [hR]; exact S.blk_mem_blocks _

lemma blocks_triple {a b c : ι} :
    ({S.blk a, S.blk b, S.blk c} : Finset (Finset ι)) ⊆ S.blocks := by
  intro R hR
  simp only [Finset.mem_insert, Finset.mem_singleton] at hR
  rcases hR with rfl | rfl | rfl <;> exact S.blk_mem_blocks _

/-- `δ(c Y) = c² δ(Y)` -/
lemma dq_smul (c : ℚ) (Y : Matrix ι ι ℚ) : dq (c • Y) = c ^ 2 * dq Y := by
  unfold dq
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, trace_smul, smul_eq_mul,
    smul_eq_mul]
  ring

lemma tq_smul (c : ℚ) (Y : Matrix ι ι ℚ) : tq (c • Y) = c * tq Y := by
  unfold tq; rw [trace_smul, smul_eq_mul]; ring

/-- `δ(Z²) = δ(Z)²` for a map of a plane -/
theorem dq_sq {U : Finset ι} (hU : S.IsUnion U) (h16 : U.card = 16) {Z : Matrix ι ι ℚ}
    (hE : S.IsEquiv Z) (hL : LiesIn Z U U) : dq (Z * Z) = (dq Z) ^ 2 := by
  have hch := S.ch2 hU h16 hE hL
  have hZ2 : Z * Z = tq Z • Z - dq Z • ind U := by
    rw [← sub_eq_zero, ← hch]; abel
  have hZi : Z * ind U = Z := mul_ind_of_lies hL
  have hiZ : ind U * Z = Z := ind_mul_of_lies hL
  have tZ : Z.trace = 8 * tq Z := by unfold tq; ring
  have tZZ : (Z * Z).trace = 8 * (tq Z ^ 2 - 2 * dq Z) := by unfold dq tq; ring
  have tI : (ind U).trace = 16 := by rw [trace_ind, h16]; norm_num
  have h4 : (Z * Z) * (Z * Z) = (tq Z * tq Z) • (Z * Z) - (tq Z * dq Z) • Z -
      (dq Z * tq Z) • Z + (dq Z * dq Z) • ind U := by
    conv_lhs => rw [hZ2]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hZi,
      hiZ, ind_mul_ind]
    module
  have t4 : ((Z * Z) * (Z * Z)).trace =
      tq Z * tq Z * (8 * (tq Z ^ 2 - 2 * dq Z)) - tq Z * dq Z * (8 * tq Z) -
        dq Z * tq Z * (8 * tq Z) + dq Z * dq Z * 16 := by
    rw [h4, trace_add, trace_sub, trace_sub, trace_smul, trace_smul, trace_smul, trace_smul, tZZ,
      tZ, tI]
    simp only [smul_eq_mul]
  have e : dq (Z * Z) = (((Z * Z).trace / 8) ^ 2 - ((Z * Z) * (Z * Z)).trace / 8) / 2 := rfl
  rw [e, t4, tZZ]
  ring

end

end Set53
end ODs
