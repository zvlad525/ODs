import OD4.Full.Families

/-!
# The exchange of two rows

* `design_of_sum`: four elements with given different exponents and given coefficients in the array.
* `rows_exists`: from a quaternary Golay pair of length `g` the type `(2_4, (4g)_4)` in every order `8k`, `k ≥ 2g+1`. The four
  elements are `u_1 + u'_1, u_1 - u'_1, u_2 + u'_2, u_2 - u'_2`.
-/

open Finset AddMonoidAlgebra OD3.Statement

namespace OD4.Full

variable {k : ℕ}

/-- Four elements with the coefficients `F a i` at the exponents `e i`, which are different modulo `k`, give a design. -/
theorem design_of_sum [NeZero k] {u : ℕ} (s : Fin u → ℕ) {I : Type} [Fintype I] (e : I → ℤ)
    (he : Function.Injective fun i => (e i : ZMod k)) (F : Fin 4 → I → (Fin u → ℤ) → GaussianInt)
    (hF : ∀ a i, IsC (F a i)) (Z : Fin 4 → (Fin u → ℤ) → GR (ZMod k))
    (hZ : ∀ a x, Z a x = ∑ i, CC (F a i x) * X (e i))
    (hN : ∀ x, ∑ a, Z a x * sig (Z a x) = CC ((∑ j, (s j : ℤ) * x j ^ 2 : ℤ) : GaussianInt)) :
    HasOD (8 * k) s := by
  classical
  have hC : ∀ a g, IsC fun x => (Z a x).coeff g := by
    intro a g
    simp only [hZ, ← single_eq]
    exact isC_sum _ he _ (hF a) g
  have key := array_exists (G := ZMod k) s (fun a g x => (Z a x).coeff g)
    (fun a g => (hC a g).re) (fun a g => (hC a g).im) ?_
  · rw [ZMod.card] at key
    obtain ⟨M, hM, -⟩ := key
    exact ⟨M, hM⟩
  · intro x g
    have h3 := congrArg (fun y : GR (ZMod k) => y.coeff g) (hN x)
    simp only [CC_def, coeff_single, Finsupp.single_apply] at h3
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h3
    simp only [coeff_mul_sig] at h3
    rw [h3]
    simp only [eq_comm]

/-- Different integers with differences less than `k` are different modulo `k`. -/
lemma inj_mod {I : Type} (e : I → ℤ) (he : Function.Injective e) (hk : ∀ i j, |e j - e i| < k) :
    Function.Injective fun i => (e i : ZMod k) := by
  intro i j hij
  have h1 : (k : ℤ) ∣ e j - e i := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hij
  have h2 := Int.eq_zero_of_abs_lt_dvd h1 (hk i j)
  exact he (by omega)

/-! ## The exchange of two rows, with a Golay pair -/

/-- The two basic elements of a Golay pair have the norm `2g(|c|² + |d|²)`. -/
lemma golay_two_norm {g : ℕ} {A B : ℕ → GaussianInt} (h : IsGolay g A B) (c d : GaussianInt) :
    ((seqEl (g + g) fun j => u0 g A B j c d) * sig (seqEl (g + g) fun j => u0 g A B j c d) +
      (seqEl (g + g) fun j => u1 g A B j c d) * sig (seqEl (g + g) fun j => u1 g A B j c d) : GR (ZMod k)) =
      CC ((2 * g : ℕ) : GaussianInt) * (CC c * CC (star c) + CC d * CC (star d)) := by
  have hG := golay_ring (k := k) h
  have hx := X_mul_neg (k := k) (g : ℤ)
  have hz := X_mul_neg (k := k) ((g : ℤ) - 1)
  rw [seqEl_u0, seqEl_u1, ← hG]
  simp only [map_add, map_mul, map_neg, sig_X, sig_CC, sig_sig]
  generalize (X (g : ℤ) : GR (ZMod k)) = x at *
  generalize (X (-(g : ℤ)) : GR (ZMod k)) = x' at *
  generalize (X ((g : ℤ) - 1) : GR (ZMod k)) = z at *
  generalize (X (-((g : ℤ) - 1)) : GR (ZMod k)) = z' at *
  generalize (sig (seqEl g A) : GR (ZMod k)) = α' at *
  generalize (sig (seqEl g B) : GR (ZMod k)) = β' at *
  generalize (seqEl g A : GR (ZMod k)) = α at *
  generalize (seqEl g B : GR (ZMod k)) = β at *
  generalize (CC (star c) : GR (ZMod k)) = c' at *
  generalize (CC (star d) : GR (ZMod k)) = d' at *
  generalize (CC c : GR (ZMod k)) = c at *
  generalize (CC d : GR (ZMod k)) = d at *
  linear_combination (-(β' * c) + x * α' * d) * (-(β * c') + x' * α * d') * hz +
    (β * β' * d * d' + α * α' * d * d') * hx

/-- the coefficients of the four elements -/
def rowsF (g : ℕ) (A B : ℕ → GaussianInt) (a : Fin 4) :
    Unit ⊕ Fin (g + g) → (Fin 8 → ℤ) → GaussianInt := Sum.elim
  (fun _ x => ![⟨x 0, x 1⟩, ⟨x 0, x 1⟩, ⟨x 2, x 3⟩, ⟨x 2, x 3⟩] a)
  (fun j x => ![u0 g A B j ⟨x 4, x 5⟩ ⟨x 6, x 7⟩, -u0 g A B j ⟨x 4, x 5⟩ ⟨x 6, x 7⟩,
    u1 g A B j ⟨x 4, x 5⟩ ⟨x 6, x 7⟩, -u1 g A B j ⟨x 4, x 5⟩ ⟨x 6, x 7⟩] a)

lemma sum_rows (m : ℕ) (c : GaussianInt) (w : ℕ → GaussianInt) :
    (CC c * X 0 + ∑ j : Fin m, CC (w j) * X (((j : ℕ) : ℤ) + 1) : GR (ZMod k)) = CC c + X 1 * seqEl m w := by
  rw [X_zero, mul_one]
  congr 1
  unfold seqEl
  rw [mul_sum, ← Fin.sum_univ_eq_sum_range (fun j => (X 1 * (CC (w j) * X (j : ℤ)) : GR (ZMod k)))]
  refine sum_congr rfl fun j _ => ?_
  rw [X_add]
  ring

theorem rows_exists {g : ℕ} {A B : ℕ → GaussianInt} (h : IsGolay g A B) (hk : 2 * g + 1 ≤ k) :
    HasOD (8 * k) ![2, 2, 2, 2, 4 * g, 4 * g, 4 * g, 4 * g] := by
  haveI : NeZero k := ⟨by omega⟩
  let e : Unit ⊕ Fin (g + g) → ℤ := Sum.elim (fun _ => 0) (fun j => ((j : ℕ) : ℤ) + 1)
  have he : Function.Injective fun i => (e i : ZMod k) := by
    refine inj_mod e ?_ ?_
    · rintro (_ | i) (_ | j) hij <;> simp only [e, Sum.elim_inl, Sum.elim_inr] at hij
      · rfl
      · omega
      · omega
      · rw [Fin.ext (show (i : ℕ) = j by omega)]
    · rintro (_ | i) (_ | j) <;> simp only [e, Sum.elim_inl, Sum.elim_inr] <;> rw [abs_lt] <;>
        constructor <;> omega
  have hc : ∀ p q : Fin 8, IsC fun x : Fin 8 → ℤ => (⟨x p, x q⟩ : GaussianInt) := fun p q =>
    isC_mk (isCoord_var p) (isCoord_var q)
  have h0 : ∀ j < g + g, IsC fun x : Fin 8 → ℤ => u0 g A B j ⟨x 4, x 5⟩ ⟨x 6, x 7⟩ := by
    intro j hj
    unfold u0
    split_ifs with hjg
    · exact (hc 4 5).quarter (h.entryA j hjg)
    · exact (hc 6 7).quarter (h.entryB _ (by omega))
  have h1 : ∀ j < g + g, IsC fun x : Fin 8 → ℤ => u1 g A B j ⟨x 4, x 5⟩ ⟨x 6, x 7⟩ := by
    intro j hj
    unfold u1
    split_ifs with hjg
    · exact ((hc 4 5).quarter (h.entryB _ (by omega)).star).neg
    · exact (hc 6 7).quarter (h.entryA _ (by omega)).star
  refine design_of_sum _ e he (rowsF g A B) ?_ (fun a x => ∑ i, CC (rowsF g A B a i x) * X (e i))
    (fun _ _ => rfl) fun x => ?_
  · rintro a (_ | j)
    · fin_cases a
      exacts [hc 0 1, hc 0 1, hc 2 3, hc 2 3]
    · fin_cases a
      exacts [h0 j j.2, (h0 j j.2).neg, h1 j j.2, (h1 j j.2).neg]
  · have hn := golay_two_norm (k := k) h ⟨x 4, x 5⟩ ⟨x 6, x 7⟩
    have hx := X_mul_neg (k := k) 1
    have r0 := sum_rows (k := k) (g + g) ⟨x 0, x 1⟩ fun j => u0 g A B j ⟨x 4, x 5⟩ ⟨x 6, x 7⟩
    have r1 := sum_rows (k := k) (g + g) ⟨x 2, x 3⟩ fun j => u1 g A B j ⟨x 4, x 5⟩ ⟨x 6, x 7⟩
    have r0' := sum_rows (k := k) (g + g) ⟨x 0, x 1⟩ fun j => -u0 g A B j ⟨x 4, x 5⟩ ⟨x 6, x 7⟩
    have r1' := sum_rows (k := k) (g + g) ⟨x 2, x 3⟩ fun j => -u1 g A B j ⟨x 4, x 5⟩ ⟨x 6, x 7⟩
    have hneg : ∀ w : ℕ → GaussianInt, (seqEl (g + g) fun j => -w j : GR (ZMod k)) = -seqEl (g + g) w := by
      intro w
      unfold seqEl
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by rw [map_neg, neg_mul]
    rw [hneg] at r0' r1'
    have hS : (2 * ((⟨x 0, x 1⟩ : GaussianInt) * star (⟨x 0, x 1⟩ : GaussianInt) +
        (⟨x 2, x 3⟩ : GaussianInt) * star (⟨x 2, x 3⟩ : GaussianInt)) +
        2 * (((2 * g : ℕ) : GaussianInt) * ((⟨x 4, x 5⟩ : GaussianInt) * star (⟨x 4, x 5⟩ : GaussianInt) +
          (⟨x 6, x 7⟩ : GaussianInt) * star (⟨x 6, x 7⟩ : GaussianInt)))) =
        ((∑ j, ((![2, 2, 2, 2, 4 * g, 4 * g, 4 * g, 4 * g] j : ℕ) : ℤ) * x j ^ 2 : ℤ) : GaussianInt) := by
      simp only [Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ext <;> simp [pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
    have hS := congrArg (CC (k := k)) hS
    rw [← hS]
    clear hS hneg
    simp only [Fin.sum_univ_four, Fintype.sum_sum_type, univ_unique, sum_singleton, rowsF, e, Sum.elim_inl,
      Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, r0, r1, r0', r1']
    simp only [map_add, map_mul, map_neg, sig_X, sig_CC, map_ofNat]
    linear_combination 2 * hn +
      2 * ((seqEl (g + g) fun j => u0 g A B j ⟨x 4, x 5⟩ ⟨x 6, x 7⟩) *
          sig (seqEl (g + g) fun j => u0 g A B j ⟨x 4, x 5⟩ ⟨x 6, x 7⟩) +
        (seqEl (g + g) fun j => u1 g A B j ⟨x 4, x 5⟩ ⟨x 6, x 7⟩) *
          sig (seqEl (g + g) fun j => u1 g A B j ⟨x 4, x 5⟩ ⟨x 6, x 7⟩)) * hx

end OD4.Full
