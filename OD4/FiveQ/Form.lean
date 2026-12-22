import OD3.Statement
import OD3.Family
import OD3.Lattice.Planes
import OD3.Lattice.TwoForms
import OD3.StatementRat2
import OD4.FiveQ.FormRel
import OD4.FiveQ.Orthon

/-!
# The type `(1_{8q+5}, 2, t)` in the orders `8 * 16^q * k`, `k` odd: `t = x² + 2y²`

This holds for every rational family of this type and order (`rat_five_two_t_x2_2y2`), so also for every
orthogonal design (`od_five_two_t_x2_2y2`).

Let `N 1, ..., N (8q+6)` be the normal form, `e₀ = eQ N q` the matrix of the idempotent lemma for the first
`8q` matrices, `a, b, c, d` the next four, `B = N (8q+5)` (`B² = -2`) and `C = N (8q+6)` (`C² = -t`). Put
`w = a b c d`, `u = a (b + c)`, `P = u B / 2`, `X = b c C`. Then `e = e₀ (1+P)/2 (1+w)/2` is a symmetric
idempotent matrix with the trace `2k`, and it commutes with `u` and `X`. Let `F = e ℚ^n`, `dim F = 2k`.
* `u` is skew and `u² = -2`. So the Gram determinant of a basis of `F` is `2^k` times a square.
* `X` is symmetric and `X² = t`. If `t` is not a square, `F` is the sum of `k` planes `⟨v, X v⟩`, and the
  determinant is a product of `k` factors `t x² - y²`.
Since `k` is odd, the lemma `twoforms` gives `t = x² + 2y²`.
-/

open Matrix

namespace OD4.FiveQ

open OD3

section

variable {n : ℕ}

/-- `t = x² + 2y²` from the matrices of the normal form. -/
theorem form_mat (q k t : ℕ) (hn : n = 8 * 16 ^ q * k) (hk : Odd k)
    (N : ℕ → Matrix (Fin n) (Fin n) ℚ)
    (hN : RatFam N (fun i => if i < 8 * q + 5 then 1 else if i = 8 * q + 5 then 2 else t) (8 * q + 6)) :
    ∃ x y : ℤ, (t : ℤ) = x ^ 2 + 2 * y ^ 2 := by
  -- a square t is of this form
  by_cases hsq : IsSquare t
  · obtain ⟨r, hr⟩ := hsq
    exact ⟨r, 0, by rw [hr]; push_cast; ring⟩
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · exact absurd (h ▸ ⟨0, rfl⟩ : IsSquare t) hsq
    · exact h
  have hone : ∀ i, 1 ≤ i → i ≤ 8 * q + 4 → N i * N i = -1 := by
    intro i h1 h2
    rw [hN.sq i h1 (by omega), if_pos (by omega)]; simp
  have hQ : CliffordFamily N (8 * q + 4) :=
    ⟨fun i h1 h2 => ⟨hN.skew i h1 (by omega), hone i h1 h2⟩,
      fun i j h1 h2 h3 h4 h5 => hN.anti i j h1 (by omega) h3 (by omega) h5⟩
  have hB2 : N (8 * q + 5) * N (8 * q + 5) = -(1 + 1) := by
    rw [hN.sq (8 * q + 5) (by omega) (by omega), if_neg (by omega), if_pos rfl]
    ext i j
    simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.add_apply, smul_eq_mul]
    push_cast
    ring
  have hC2 : N (8 * q + 6) * N (8 * q + 6) = (-(t : ℚ)) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    rw [hN.sq (8 * q + 6) (by omega) le_rfl, if_neg (by omega), if_neg (by omega)]
  have hanti : ∀ i j, 1 ≤ i → i ≤ 8 * q + 6 → 1 ≤ j → j ≤ 8 * q + 6 → i ≠ j →
      N i * N j = -(N j * N i) := hN.anti
  have h6 : Anti6 (N (8 * q + 1)) (N (8 * q + 2)) (N (8 * q + 3)) (N (8 * q + 4)) (N (8 * q + 5))
      (N (8 * q + 6)) := by
    constructor
    any_goals first
      | exact hone _ (by omega) (by omega)
      | exact hB2
      | exact hanti _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have hsk : ∀ i, 1 ≤ i → i ≤ 8 * q + 6 → (N i)ᵀ = -N i := hN.skew
  obtain ⟨he1, he2, he3, he4⟩ := eidem_c N (8 * q + 4) q hQ (by omega)
  have hNe : ∀ i, 8 * q < i → i ≤ 8 * q + 6 → N i * eQ N q = eQ N q * N i := fun i h1 h2 =>
    he4 (N i) fun l h3 h4 => hN.anti i l (by omega) h2 h3 (by omega) (by omega)
  have hN1 := hNe (8 * q + 1) (by omega) (by omega)
  have hN2 := hNe (8 * q + 2) (by omega) (by omega)
  have hN3 := hNe (8 * q + 3) (by omega) (by omega)
  have hN4 := hNe (8 * q + 4) (by omega) (by omega)
  have hN5 := hNe (8 * q + 5) (by omega) (by omega)
  have hN6 := hNe (8 * q + 6) (by omega) (by omega)
  have hs1 := hsk (8 * q + 1) (by omega) (by omega)
  have hs2 := hsk (8 * q + 2) (by omega) (by omega)
  have hs3 := hsk (8 * q + 3) (by omega) (by omega)
  have hs4 := hsk (8 * q + 4) (by omega) (by omega)
  have hs5 := hsk (8 * q + 5) (by omega) (by omega)
  have hs6 := hsk (8 * q + 6) (by omega) (by omega)
  generalize N (8 * q + 1) = a at *
  generalize N (8 * q + 2) = b at *
  generalize N (8 * q + 3) = c at *
  generalize N (8 * q + 4) = d at *
  generalize N (8 * q + 5) = B at *
  generalize N (8 * q + 6) = C at *
  generalize eQ N q = e0 at *
  have cm : ∀ {X Y : Matrix (Fin n) (Fin n) ℚ}, X * e0 = e0 * X → Y * e0 = e0 * Y →
      (X * Y) * e0 = e0 * (X * Y) := fun hX hY => mul_comm_comm hX hY
  have hbc : (b + c) * e0 = e0 * (b + c) := by rw [Matrix.add_mul, Matrix.mul_add, hN2, hN3]
  -- the matrices w, u, P, X
  let w := a * b * c * d
  let u := a * (b + c)
  let P : Matrix (Fin n) (Fin n) ℚ := (1 / 2 : ℚ) • (a * (b + c) * B)
  let X := b * c * C
  have hwt : wᵀ = w := by
    show (a * b * c * d)ᵀ = a * b * c * d
    rw [transpose_mul, transpose_mul, transpose_mul, hs1, hs2, hs3, hs4]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact h6.w_rev
  have hut : uᵀ = -u := by
    show (a * (b + c))ᵀ = -(a * (b + c))
    rw [transpose_mul, transpose_add, hs1, hs2, hs3, ← neg_add, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg]
    exact h6.u_rev
  have hPt : Pᵀ = P := by
    show ((1 / 2 : ℚ) • (a * (b + c) * B))ᵀ = (1 / 2 : ℚ) • (a * (b + c) * B)
    rw [transpose_smul, transpose_mul, transpose_mul, transpose_add, hs1, hs2, hs3, hs5, ← neg_add]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [h6.Y_rev, neg_neg]
  have hXt : Xᵀ = X := by
    show (b * c * C)ᵀ = b * c * C
    rw [transpose_mul, transpose_mul, hs2, hs3, hs6]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [h6.X_rev, neg_neg]
  have hw2 : w * w = 1 := h6.w_sq
  have hP2 : P * P = 1 := by
    show ((1 / 2 : ℚ) • (a * (b + c) * B)) * ((1 / 2 : ℚ) • (a * (b + c) * B)) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h6.Y_sq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hu2 : u * u = (-(2 : ℚ)) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    show (a * (b + c)) * (a * (b + c)) = _
    rw [h6.u_sq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hX2 : X * X = (t : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    show (b * c * C) * (b * c * C) = _
    rw [h6.X_sq, hC2, neg_smul, neg_neg]
  -- how the factors P and w commute with the other matrices
  have half : ∀ {Z : Matrix (Fin n) (Fin n) ℚ}, Z * (a * (b + c) * B) = (a * (b + c) * B) * Z →
      Z * P = P * Z := by
    intro Z h
    show Z * ((1 / 2 : ℚ) • (a * (b + c) * B)) = ((1 / 2 : ℚ) • (a * (b + c) * B)) * Z
    rw [Matrix.mul_smul, Matrix.smul_mul, h]
  have hwP : w * P = P * w := half h6.w_Y.symm
  have hwe : w * e0 = e0 * w := cm (cm (cm hN1 hN2) hN3) hN4
  have hue : u * e0 = e0 * u := cm hN1 hbc
  have hXe : X * e0 = e0 * X := cm (cm hN2 hN3) hN6
  have hPe : e0 * P = P * e0 := half (cm (cm hN1 hbc) hN5).symm
  -- the idempotent e
  let Ps : List (Matrix (Fin n) (Fin n) ℚ) := [P, w]
  have mPs : ∀ {Z}, Z ∈ Ps → Z = P ∨ Z = w := fun h => by
    simpa only [Ps, List.mem_cons, List.not_mem_nil, or_false] using h
  have hhp := hp_props Ps
    (fun Z h => by rcases mPs h with rfl | rfl; exacts [hPt, hwt])
    (fun Z h => by rcases mPs h with rfl | rfl; exacts [hP2, hw2])
    (fun Z h Z' h' => by
      rcases mPs h with rfl | rfl <;> rcases mPs h' with rfl | rfl
      exacts [rfl, hwP.symm, hwP, rfl])
  have hc0 : e0 * hp Ps = hp Ps * e0 := hp_commute Ps e0 fun Z h => by
    rcases mPs h with rfl | rfl; exacts [hPe, hwe.symm]
  obtain ⟨hesym, heidem⟩ := sym_idem_mul ⟨he1, he2⟩ hhp hc0
  have hcom : ∀ Z : Matrix (Fin n) (Fin n) ℚ, Z * e0 = e0 * Z → Z * P = P * Z → Z * w = w * Z →
      Z * (e0 * hp Ps) = (e0 * hp Ps) * Z := by
    intro Z h1 h2 h3
    have h4 : Z * hp Ps = hp Ps * Z := hp_commute Ps Z fun Z' h => by
      rcases mPs h with rfl | rfl; exacts [h2, h3]
    rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h4, Matrix.mul_assoc]
  have hue' := hcom u hue (half h6.u_Y) h6.u_w
  have hXe' := hcom X hXe (half h6.X_Y) h6.X_w
  -- the trace
  have hbcU : IsUnit (b * c) := ⟨⟨b * c, -(b * c), by rw [Matrix.mul_neg, h6.bc_sq, neg_neg],
    by rw [Matrix.neg_mul, h6.bc_sq, neg_neg]⟩, rfl⟩
  have haU : IsUnit a := ⟨⟨a, -a, by rw [Matrix.mul_neg, h6.aa, neg_neg],
    by rw [Matrix.neg_mul, h6.aa, neg_neg]⟩, rfl⟩
  have htr : (e0 * hp Ps).trace = 2 * k := by
    have h := hp_trace e0 [(P, b * c), (w, a)]
      ⟨hbcU, by
        show (b * c) * ((1 / 2 : ℚ) • (a * (b + c) * B)) = -(((1 / 2 : ℚ) • (a * (b + c) * B)) * (b * c))
        rw [Matrix.mul_smul, Matrix.smul_mul, h6.bc_Y, smul_neg], cm hN2 hN3, by
        intro x hx
        rw [List.mem_singleton] at hx
        rw [hx]
        exact h6.bc_w, haU, h6.a_w, hN1, by simp, trivial⟩
    simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil] at h
    show (e0 * hp [P, w]).trace = _
    rw [h, he3, Fintype.card_fin]
    have hnQ : (n : ℚ) = 8 * 16 ^ q * k := by rw [hn]; push_cast; ring
    have h16 : (16 : ℚ) ^ q ≠ 0 := by positivity
    rw [hnQ]
    field_simp
    ring
  have hdim : Module.finrank ℚ (rng (e0 * hp Ps)) = 2 * k := by
    have h := finrank_rng heidem
    rw [htr] at h
    exact_mod_cast h
  -- the determinant of F, computed with u and with X
  have hstab : ∀ Z : Matrix (Fin n) (Fin n) ℚ, Z * (e0 * hp Ps) = (e0 * hp Ps) * Z →
      ∀ v ∈ rng (e0 * hp Ps), Z *ᵥ v ∈ rng (e0 * hp Ps) := by
    intro Z hZ v hv
    obtain ⟨x, rfl⟩ := mem_rng.1 hv
    exact mem_rng.2 ⟨Z *ᵥ x, by rw [mulVec_mulVec, mulVec_mulVec, hZ]⟩
  obtain ⟨k1, hk1, hall⟩ := planes2_b (rng (e0 * hp Ps)) u 2 (by norm_num) (hstab u hue')
    (fun v _ v' _ => by
      rw [dotProduct_mulVec, ← mulVec_transpose, hut, neg_mulVec, neg_dotProduct, neg_neg])
    (fun v _ => by rw [mulVec_mulVec, hu2, smul_mulVec, one_mulVec])
  have hns : ¬ ∃ r : ℚ, r ^ 2 = (t : ℚ) := by
    rintro ⟨r, hr⟩
    apply hsq
    rw [← Rat.isSquare_natCast_iff]
    exact ⟨r, by rw [← hr, sq]⟩
  obtain ⟨k2, v, x, y, hk2, hv, -, hdet⟩ := planes2_a (rng (e0 * hp Ps)) X (t : ℚ)
    (by exact_mod_cast ht0) hns (hstab X hXe')
    (fun v _ v' _ => by rw [dotProduct_mulVec, ← mulVec_transpose, hXt])
    (fun v _ => by rw [mulVec_mulVec, hX2, smul_mulVec, one_mulVec])
  have hkk1 : k1 = k := by omega
  have hkk2 : k2 = k := by omega
  subst hkk2
  obtain ⟨g, hg0, hg⟩ := hall v hv
  rw [hkk1] at hg
  refine (twoforms t ht0 hsq k2 hk (k2 : ℤ) g hg0 x y ?_).2 (by exact_mod_cast hk)
  rw [zpow_natCast, ← hg, hdet]

end

/-- If a rational family of type `(1_{8q+5}, 2, t)` and order `n = 8 * 16^q * k` with `k` odd exists, then
`t = x² + 2y²` for some integers `x, y`. -/
theorem rat_five_two_t_x2_2y2 (q k n t : ℕ) (hn : n = 8 * 16 ^ q * k) (hk : Odd k)
    (M : Fin (8 * q + 7) → Matrix (Fin n) (Fin n) ℚ)
    (h : OD3.StatementRat.IsRatFamily n (8 * q + 7)
      (fun i => if (i : ℕ) < 8 * q + 5 then 1 else if (i : ℕ) = 8 * q + 5 then 2 else t) M) :
    ∃ x y : ℤ, (t : ℤ) = x ^ 2 + 2 * y ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := OD3.StatementRat2.rat_normal_form n (8 * q + 6) _ M h (by simp)
  let N : ℕ → Matrix (Fin n) (Fin n) ℚ := fun i =>
    if hi : i - 1 < 8 * q + 6 then (M 0)ᵀ * M (Fin.succ ⟨i - 1, hi⟩) else 0
  have hN : ∀ i (hi : i - 1 < 8 * q + 6), N i = (M 0)ᵀ * M (Fin.succ ⟨i - 1, hi⟩) :=
    fun i hi => dif_pos hi
  refine form_mat q k t hn hk N ⟨?_, ?_, ?_⟩
  · intro i hi1 hi2
    rw [hN i (by omega)]
    exact h1 _
  · intro i hi1 hi2
    rw [hN i (by omega), h2]
    congr 3
    simp only [Fin.val_succ]
    split_ifs <;> first | rfl | omega
  · intro i j hi1 hi2 hj1 hj2 hij
    rw [hN i (by omega), hN j (by omega)]
    exact h3 _ _ (fun e => hij (by have := congrArg Fin.val e; simp only at this; omega))

/-- If an `OD(n;1_{8q+5},2,t)` exists, where `n = 8 * 16^q * k` with `k` odd, then `t = x² + 2y²` for some
integers `x, y`. -/
theorem od_five_two_t_x2_2y2 (q k n t : ℕ) (hn : n = 8 * 16 ^ q * k) (hk : Odd k)
    (M : Fin (8 * q + 7) → Matrix (Fin n) (Fin n) ℤ)
    (h : OD3.Statement.IsOD n (8 * q + 7)
      (fun i => if (i : ℕ) < 8 * q + 5 then 1 else if (i : ℕ) = 8 * q + 5 then 2 else t) M) :
    ∃ x y : ℤ, (t : ℤ) = x ^ 2 + 2 * y ^ 2 := by
  exact rat_five_two_t_x2_2y2 q k n t hn hk _ (OD3.StatementRat.isRatFamily_of_isOD h)

end OD4.FiveQ
