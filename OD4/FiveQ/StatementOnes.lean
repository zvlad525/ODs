import OD3.Statement
import OD4.FiveQ.Orthon
import OD4.FiveQ.TwoAdic

/-!
# The type `(1_{8q+1}, t)` in the orders `4 * 16^q * k`, `k` odd

If an `OD(n;1_{8q+1},t)` exists, where `n = 4 * 16^q * k` with `k` odd, then `t` is not of the form
`4^e (8f + 7)`. (By the three squares theorem, which is not used here, this says that `t` is a sum of
three squares.)

Proof. Let `N 1, ..., N (8q+1)` be the normal form, `e = eQ N q` the matrix of the idempotent lemma for
`N 1, ..., N (8q)` and `W = e ℚ^n`, a space of dimension `4k`. The matrix `C = N (8q+1)` maps `W` to itself,
and `C² = -t`. The space `W` is spanned by a frame, and its Gram determinants are squares, because `C`
splits `W` into `2k` planes. So `W` has an orthonormal basis, and in this basis `C` is a skew rational matrix
of order `4k` with the square `-t`. For `t = 4^e (8f + 7)` this is impossible by `skew_order_even`.
-/

open Matrix

namespace OD4.FiveQ

open OD3

/-- A matrix `X` with integer entries and `Xᵀ X = 1` maps the vectors `±e_j` to such vectors. -/
lemma mono_of_int {n : ℕ} (X : Matrix (Fin n) (Fin n) ℚ) (hint : ∀ a b, ∃ z : ℤ, X a b = z)
    (hX : Xᵀ * X = 1) : Mono X := by
  choose z hz using hint
  have hcol : ∀ j, ∃ l, X *ᵥ Pi.single j 1 = Pi.single l 1 ∨ X *ᵥ Pi.single j 1 = -Pi.single l 1 := by
    intro j
    have h := congrFun (congrFun hX j) j
    rw [mul_apply, one_apply_eq] at h
    simp only [transpose_apply, hz] at h
    have h1 : ∑ a, z a j * z a j = 1 := by exact_mod_cast h
    -- one entry of the column is not zero
    obtain ⟨l, hl⟩ : ∃ l, z l j ≠ 0 := by
      by_contra hno
      push Not at hno
      simp [hno] at h1
    have hsplit := Finset.add_sum_erase Finset.univ (fun a => z a j * z a j) (Finset.mem_univ l)
    have hrest : 0 ≤ ∑ a ∈ Finset.univ.erase l, z a j * z a j :=
      Finset.sum_nonneg fun a _ => mul_self_nonneg _
    have hl1 : 1 ≤ z l j * z l j := by
      have := mul_self_pos.2 hl
      omega
    have hl2 : z l j * z l j = 1 := by
      omega
    have hrest0 : ∑ a ∈ Finset.univ.erase l, z a j * z a j = 0 := by
      omega
    have h0 : ∀ a, a ≠ l → z a j = 0 := by
      intro a ha
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mul_self_nonneg (z a j))).1 hrest0 a
        (Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩)
      exact mul_self_eq_zero.1 this
    refine ⟨l, ?_⟩
    have hent : ∀ a, (X *ᵥ Pi.single j 1) a = (z a j : ℚ) := by
      intro a
      rw [mulVec_single_one]
      exact hz a j
    rcases mul_self_eq_one_iff.1 hl2 with h3 | h3
    · left
      funext a
      rw [hent]
      by_cases ha : a = l
      · subst ha; rw [h3, Pi.single_eq_same]; norm_num
      · rw [h0 a ha, Pi.single_eq_of_ne ha]; norm_num
    · right
      funext a
      rw [hent, Pi.neg_apply]
      by_cases ha : a = l
      · subst ha; rw [h3, Pi.single_eq_same]; norm_num
      · rw [h0 a ha, Pi.single_eq_of_ne ha]; norm_num
  rintro v ⟨j, rfl | rfl⟩
  · obtain ⟨l, hl⟩ := hcol j
    exact ⟨l, hl⟩
  · obtain ⟨l, hl | hl⟩ := hcol j
    · exact ⟨l, Or.inr (by rw [mulVec_neg, hl])⟩
    · exact ⟨l, Or.inl (by rw [mulVec_neg, hl, neg_neg])⟩

/-- If an `OD(n;1_{8q+1},t)` exists, where `n = 4 * 16^q * k` with `k` odd, then `t` is not of the form
`4^e (8f + 7)`. -/
theorem od_ones_t_not_4e8f7 (q k n t : ℕ) (hn : n = 4 * 16 ^ q * k) (hk : Odd k)
    (M : Fin (8 * q + 2) → Matrix (Fin n) (Fin n) ℤ)
    (h : OD3.Statement.IsOD n (8 * q + 2) (fun i => if (i : ℕ) < 8 * q + 1 then 1 else t) M) :
    ¬ ∃ e f : ℕ, t = 4 ^ e * (8 * f + 7) := by
  rintro ⟨e, f, rfl⟩
  set t := 4 ^ e * (8 * f + 7) with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨N, hN0, hint⟩ := normal_form_gen (u := 8 * q + 1) _ M h.entries h.disjoint h.orth h.anti
    (by simp)
  have hN := hN0.congr_weights (s' := fun i => if i < 8 * q + 1 then 1 else t)
    (fun i h1 h2 => by dsimp only; rw [dif_pos (by omega)])
  have hQ : CliffordFamily N (8 * q) := by
    refine ⟨fun i h1 h2 => ⟨hN.skew i h1 (by omega), ?_⟩,
      fun i j h1 h2 h3 h4 h5 => hN.anti i j h1 (by omega) h3 (by omega) h5⟩
    rw [hN.sq i h1 (by omega), if_pos (by omega)]; simp
  have hmono : ∀ i, 1 ≤ i → i ≤ 8 * q → Mono (N i) := by
    intro i h1 h2
    refine mono_of_int (N i) (hint i) ?_
    rw [(hQ.1 i h1 h2).1, Matrix.neg_mul, (hQ.1 i h1 h2).2, neg_neg]
  let C := N (8 * q + 1)
  have hCs : Cᵀ = -C := hN.skew (8 * q + 1) (by omega) le_rfl
  have hC2 : C * C = (-(t : ℚ)) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    have h1 := hN.sq (8 * q + 1) (by omega) le_rfl
    rw [if_neg (by omega)] at h1
    exact h1
  have hCe : C * eQ N q = eQ N q * C := eQ_commute_anti N q C fun i h1 h2 =>
    hN.anti (8 * q + 1) i (by omega) le_rfl h1 (by omega) (by omega)
  obtain ⟨-, he2, hetr, -⟩ := eidem_c N (8 * q) q hQ le_rfl
  -- the dimension of W
  have hdim : Module.finrank ℚ (rng (eQ N q)) = 4 * k := by
    have h1 := finrank_rng he2
    have h16 : (16 : ℚ) ^ q ≠ 0 := by positivity
    have hnQ : (n : ℚ) = (4 * k) * 16 ^ q := by rw [hn]; push_cast; ring
    rw [hetr, Fintype.card_fin, hnQ, mul_div_cancel_right₀ _ h16] at h1
    exact_mod_cast h1
  have hCW : ∀ u ∈ rng (eQ N q), C *ᵥ u ∈ rng (eQ N q) := by
    intro u hu
    obtain ⟨x, rfl⟩ := mem_rng.1 hu
    exact mem_rng.2 ⟨C *ᵥ x, by rw [mulVec_mulVec, mulVec_mulVec, hCe]⟩
  -- the Gram determinants of W are squares
  obtain ⟨k', hk', hall⟩ := planes2_b (rng (eQ N q)) C (t : ℚ) (by exact_mod_cast ht0) hCW
    (fun u _ v _ => by
      rw [dotProduct_mulVec, ← mulVec_transpose, hCs, neg_mulVec, neg_dotProduct, neg_neg])
    (fun u _ => by rw [mulVec_mulVec, hC2, smul_mulVec, one_mulVec])
  have hk'2 : k' = 2 * k := by omega
  obtain ⟨S, hS, hSW⟩ := frame_eQ N (8 * q) hQ hmono q le_rfl
  obtain ⟨κ, _, _, U, hcard, hUU, hUW, hWU⟩ := exists_orthonormal (rng (eQ N q)) S hS hSW
    (fun w hw => by
      obtain ⟨c, -, hc⟩ := hall w hw
      exact ⟨(t : ℚ) ^ k * c, by rw [hc, hk'2]; ring⟩)
  -- the matrix of C in the orthonormal basis, divided by 2^e
  have hUCU : U * (Uᵀ * (C * U)) = C * U := by
    ext i j
    obtain ⟨z, hz⟩ := hWU (C *ᵥ (U *ᵥ Pi.single j 1)) (hCW _ (hUW _))
    have h1 : U *ᵥ (Uᵀ *ᵥ (C *ᵥ (U *ᵥ Pi.single j 1))) = C *ᵥ (U *ᵥ Pi.single j 1) := by
      rw [← hz, mulVec_mulVec z Uᵀ U, hUU, one_mulVec]
    rw [mulVec_mulVec _ C U, mulVec_mulVec _ Uᵀ (C * U), mulVec_mulVec _ U _] at h1
    simp only [mulVec_single_one] at h1
    exact congrFun h1 i
  let R : Matrix κ κ ℚ := (1 / 2 ^ e : ℚ) • (Uᵀ * (C * U))
  have hRs : Rᵀ = -R := by
    show ((1 / 2 ^ e : ℚ) • (Uᵀ * (C * U)))ᵀ = -((1 / 2 ^ e : ℚ) • (Uᵀ * (C * U)))
    rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, hCs, Matrix.mul_neg,
      Matrix.neg_mul, smul_neg, Matrix.mul_assoc]
  have hR2 : R * R = (-((8 * f + 7 : ℕ) : ℚ)) • (1 : Matrix κ κ ℚ) := by
    show ((1 / 2 ^ e : ℚ) • (Uᵀ * (C * U))) * ((1 / 2 ^ e : ℚ) • (Uᵀ * (C * U))) = _
    have h1 : (Uᵀ * (C * U)) * (Uᵀ * (C * U)) = (-(t : ℚ)) • (1 : Matrix κ κ ℚ) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc C, hUCU, ← Matrix.mul_assoc C, hC2, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_smul, hUU]
    rw [Matrix.smul_mul, Matrix.mul_smul, h1, smul_smul, smul_smul]
    congr 1
    have h4 : (t : ℚ) = 2 ^ e * 2 ^ e * ((8 * f + 7 : ℕ) : ℚ) := by
      rw [ht]
      push_cast
      rw [show (4 : ℚ) = 2 * 2 by norm_num, mul_pow]
    have h0 : (2 : ℚ) ^ e ≠ 0 := by positivity
    rw [h4]
    field_simp
  have heven := skew_order_even R hRs (8 * f + 7) (by omega) hR2 (hcard.trans hdim)
  exact (Nat.not_even_iff_odd.2 hk) heven

/-- For every `q` there is no `OD(n;1_{8q+1},7)` in an order `n = 4 * 16^q * k` with `k` odd. -/
theorem no_od_ones_seven (q k n : ℕ) (hn : n = 4 * 16 ^ q * k) (hk : Odd k) :
    ¬ ∃ M : Fin (8 * q + 2) → Matrix (Fin n) (Fin n) ℤ,
      OD3.Statement.IsOD n (8 * q + 2) (fun i => if (i : ℕ) < 8 * q + 1 then 1 else 7) M := by
  rintro ⟨M, h⟩
  exact od_ones_t_not_4e8f7 q k n 7 hn hk M h ⟨0, 0, by norm_num⟩

end OD4.FiveQ
