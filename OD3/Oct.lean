import OD3.Seven

/-!
# The proposition on the types `(1_{8q+7}, t)` to `(1_{8q+9}, t)` (matrix form)

The matrices `N 1, …, N v` have weight 1 and `N (v + 1)` has weight `t`; all have entries in
`Zh`. Part (a): `v = 8q+6`, parts (b) and (c): `v = 8q+7`, part (d): `v = 8q+8`.
-/

open Matrix

namespace OD3

variable {n : ℕ}

/-- The weights of the proposition on the types `(1_{8q+7}, t)` to `(1_{8q+9}, t)`. -/
def octW (v t : ℕ) : ℕ → ℕ := fun i => if i ≤ v then 1 else t

/-- Replace `N` by `0` outside `1, …, u` (so that the entries lie in `Zh` for every index). -/
lemma truncate {N : ℕ → Matrix (Fin n) (Fin n) ℚ} {s : ℕ → ℕ} {u : ℕ} (hN : RatFam N s u)
    (hZ : ∀ i, 1 ≤ i → i ≤ u → ∀ a b, N i a b ∈ Zh) :
    ∃ N' : ℕ → Matrix (Fin n) (Fin n) ℚ, RatFam N' s u ∧ (∀ i a b, N' i a b ∈ Zh) ∧
      ∀ i, 1 ≤ i → i ≤ u → N' i = N i := by
  refine ⟨fun i => if 1 ≤ i ∧ i ≤ u then N i else 0, ⟨fun i h1 h2 => ?_, fun i h1 h2 => ?_,
    fun i j h1 h2 h3 h4 h5 => ?_⟩, fun i a b => ?_, fun i h1 h2 => ?_⟩
  · simp only [h1, h2, and_self, if_true]; exact hN.skew i h1 h2
  · simp only [h1, h2, and_self, if_true]; exact hN.sq i h1 h2
  · simp only [h1, h2, h3, h4, and_self, if_true]; exact hN.anti i j h1 h2 h3 h4 h5
  · dsimp only
    split_ifs with h
    · exact hZ i h.1 h.2 a b
    · exact Zh.zero_mem
  · simp only [h1, h2, and_self, if_true]

lemma octW_clifford {N : ℕ → Matrix (Fin n) (Fin n) ℚ} {v t : ℕ} (hN : RatFam N (octW v t) (v + 1)) :
    CliffordFamily N v :=
  ⟨fun i h1 h2 => ⟨hN.skew i h1 (by omega), by rw [hN.sq i h1 (by omega)]; simp [octW, h2]⟩,
    fun i j h1 h2 h3 h4 h5 => hN.anti i j h1 (by omega) h3 (by omega) h5⟩

/-- signs for the product over an interval of indices -/
lemma lprod_range_signs {N : ℕ → Matrix (Fin n) (Fin n) ℚ} {v t : ℕ}
    (hN : RatFam N (octW v t) (v + 1)) (a m : ℕ) (ha : 1 ≤ a) (hm : a + m ≤ v + 2) :
    (lprod N (List.range' a m))ᵀ = (-1 : ℚ) ^ (m * (m + 1) / 2) • lprod N (List.range' a m) ∧
    lprod N (List.range' a m) * lprod N (List.range' a m) =
      ((-1 : ℚ) ^ (m * (m + 1) / 2) * ((List.range' a m).map fun k => (octW v t k : ℚ)).prod) •
        (1 : Matrix (Fin n) (Fin n) ℚ) := by
  have hmem : ∀ k ∈ List.range' a m, 1 ≤ k ∧ k ≤ v + 1 := by
    intro k hk; rw [List.mem_range'_1] at hk; omega
  have h := signs_a_list N (fun k => (octW v t k : ℚ)) (List.range' a m) List.nodup_range'
    (fun k hk => hN.skew k (hmem k hk).1 (hmem k hk).2)
    (fun k hk => hN.sq k (hmem k hk).1 (hmem k hk).2)
    (fun i hi j hj hij => hN.anti i j (hmem i hi).1 (hmem i hi).2 (hmem j hj).1 (hmem j hj).2 hij)
  rw [List.length_range'] at h
  exact h

lemma prod_octW_le (v t a m : ℕ) (hm : a + m ≤ v + 1) :
    ((List.range' a m).map fun k => (octW v t k : ℚ)).prod = 1 := by
  apply List.prod_eq_one
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
  rw [List.mem_range'_1] at hk
  simp [octW, show k ≤ v by omega]

lemma prod_octW_last (v t a m : ℕ) (hm : a + m = v + 1) :
    ((List.range' a (m + 1)).map fun k => (octW v t k : ℚ)).prod = t := by
  rw [List.range'_concat, List.map_append, List.prod_append, prod_octW_le v t a m (by omega)]
  simp [octW, show ¬ a + m ≤ v by omega]

lemma neg_one_pow_tri_odd (q : ℕ) : (-1 : ℚ) ^ ((8 * q + 9) * (8 * q + 9 + 1) / 2) = -1 := by
  have h : (8 * q + 9) * (8 * q + 9 + 1) / 2 = (8 * q + 9) * (4 * q + 5) := by
    rw [show 8 * q + 9 + 1 = 2 * (4 * q + 5) by ring, mul_left_comm, Nat.mul_div_cancel_left _
      (by norm_num)]
  rw [h]
  exact Odd.neg_one_pow (Nat.odd_mul.2 ⟨⟨4 * q + 4, by ring⟩, ⟨2 * q + 2, by ring⟩⟩)

lemma neg_one_pow_seven : (-1 : ℚ) ^ (7 * (7 + 1) / 2) = 1 := by norm_num

/-- From `(dim : ℚ) = n / D` and `dim = 2k`, with `n / D` twice an odd number, `k` is odd. -/
lemma odd_of_dim {n D k : ℕ} (hD : 0 < D) (hdiv : 2 * D ∣ n) (hodd : Odd (n / (2 * D)))
    (hdim : ((2 * k : ℕ) : ℚ) = n / D) : Odd k := by
  obtain ⟨w, rfl⟩ := hdiv
  have hD' : (D : ℚ) ≠ 0 := by positivity
  have : (k : ℚ) = w := by
    push_cast at hdim
    field_simp at hdim
    linarith
  have hkw : k = w := by exact_mod_cast this
  rw [Nat.mul_div_cancel_left _ (by positivity)] at hodd
  rw [hkw]; exact hodd

/-- The proposition on the types `(1_{8q+7}, t)` to `(1_{8q+9}, t)`, part (d), matrix form. -/
theorem b_oct_d_mat (q t : ℕ) (ht : 0 < t) (N : ℕ → Matrix (Fin n) (Fin n) ℚ)
    (hN : RatFam N (octW (8 * q + 8) t) (8 * q + 9))
    (hZ : ∀ i, 1 ≤ i → i ≤ 8 * q + 9 → ∀ a b, N i a b ∈ Zh)
    (hn : 2 * 16 ^ (q + 1) ∣ n) (hodd : Odd (n / (2 * 16 ^ (q + 1)))) :
    ∃ x : ℤ, (t : ℤ) = x ^ 2 ∨ (t : ℤ) = 2 * x ^ 2 := by
  obtain ⟨N', hN', hZ', hNN⟩ := truncate hN hZ
  have hQ := octW_clifford hN'
  obtain ⟨he1, he2, he3, -⟩ := eidem_c N' (8 * q + 8) (q + 1) hQ (by ring_nf; rfl)
  have heZ := (eidem_Zh N' hZ').2.2.1 (q + 1)
  obtain ⟨sb, b, j, hj⟩ := latgen_exists_basis _ he1 he2 heZ
  -- Y = N 1 ⋯ N (8q+9)
  obtain ⟨hY1, hY2⟩ := lprod_range_signs hN' 1 (8 * q + 9) le_rfl (by omega)
  rw [neg_one_pow_tri_odd, prod_octW_last _ _ 1 (8 * q + 8) (by ring), neg_one_smul,
    neg_one_mul] at *
  have hYc : lprod N' (List.range' 1 (8 * q + 9)) * eQ N' (q + 1) =
      eQ N' (q + 1) * lprod N' (List.range' 1 (8 * q + 9)) := by
    apply (eidem_commute N' (8 * q + 8) _ ?_).2.2.1 (q + 1) (by ring_nf; rfl)
    intro i h1 h2
    have hmem : i ∈ List.range' 1 (8 * q + 9) := by rw [List.mem_range'_1]; omega
    have := lprod_self N' (List.range' 1 (8 * q + 9)) List.nodup_range'
      (fun a ha b hb hab => by
        rw [List.mem_range'_1] at ha hb
        exact hN'.anti a b ha.1 (by omega) hb.1 (by omega) hab) i hmem
    rw [List.length_range'] at this
    rw [this, show 8 * q + 9 + 1 = 2 * (4 * q + 5) by ring, pow_mul]; norm_num
  obtain ⟨k, hk, hodd'⟩ := key_b _ he1 he2 heZ b j hj t ht _ hY1 hYc (by exact_mod_cast hY2)
  have hk' : Odd k := by
    apply odd_of_dim (by positivity) hn hodd
    rw [← hk, finrank_rng he2, he3, Fintype.card_fin]
    push_cast; rfl
  have h := hodd' hk'
  by_cases hje : Even j
  · obtain ⟨x, hx⟩ := h.1 hje; exact ⟨x, Or.inl hx⟩
  · obtain ⟨x, hx⟩ := h.2 (Int.not_even_iff_odd.1 hje); exact ⟨x, Or.inr hx⟩

/-- The matrix `E = e e₆` of parts (a) and (b). -/
lemma oct_E (q v t : ℕ) (N : ℕ → Matrix (Fin n) (Fin n) ℚ) (hN : RatFam N (octW v t) (v + 1))
    (hv : 8 * q + 6 ≤ v) (hZ : ∀ i a b, N i a b ∈ Zh) :
    (eQ N q * e6 (fun i => N (8 * q + i)))ᵀ = eQ N q * e6 (fun i => N (8 * q + i)) ∧
    (eQ N q * e6 (fun i => N (8 * q + i))) * (eQ N q * e6 (fun i => N (8 * q + i))) =
      eQ N q * e6 (fun i => N (8 * q + i)) ∧
    (∀ a b, (eQ N q * e6 (fun i => N (8 * q + i))) a b ∈ Zh) ∧
    (eQ N q * e6 (fun i => N (8 * q + i))).trace = (n : ℚ) / (8 * 16 ^ q) ∧
    ∀ X : Matrix (Fin n) (Fin n) ℚ, (∀ i, 1 ≤ i → i ≤ 6 → X * N (8 * q + i) = N (8 * q + i) * X) →
      ((∀ i, 1 ≤ i → i ≤ 8 * q → X * N i = -(N i * X)) ∨
        (∀ i, 1 ≤ i → i ≤ 8 * q → X * N i = N i * X)) →
      X * (eQ N q * e6 (fun i => N (8 * q + i))) = (eQ N q * e6 (fun i => N (8 * q + i))) * X := by
  have hQ := octW_clifford hN
  obtain ⟨he1, he2, he3, hanti⟩ := eidem_c N v q hQ (by omega)
  have hQ' : CliffordFamily (fun i => N (8 * q + i)) 6 := hQ.shift (8 * q) 6 hv
  obtain ⟨f1, f2, -⟩ := eidem_a _ hQ'
  have heN : ∀ i, 1 ≤ i → i ≤ 6 → eQ N q * N (8 * q + i) = N (8 * q + i) * eQ N q :=
    fun i h1 h2 => eQ_commute_Q N v q hQ (8 * q + i) (by omega) (by omega)
  have hc : eQ N q * e6 (fun i => N (8 * q + i)) = e6 (fun i => N (8 * q + i)) * eQ N q :=
    (eidem_commute _ 6 _ heN).1 le_rfl
  have hsi := sym_idem_mul ⟨he1, he2⟩ ⟨f1, f2⟩ hc
  refine ⟨hsi.1, hsi.2, ZhMat.mul ((eidem_Zh N hZ).2.2.1 q) (eidem_Zh _ (fun i => hZ _)).1,
    ?_, fun X hX hX' => ?_⟩
  · rw [eidem_a_trace _ hQ' _ heN, he3, Fintype.card_fin]
    field_simp
  · have hXe : X * eQ N q = eQ N q * X := by
      rcases hX' with h | h
      · exact hanti X h
      · exact (eidem_commute N (8 * q) X h).2.2.1 q le_rfl
    have hXf : X * e6 (fun i => N (8 * q + i)) = e6 (fun i => N (8 * q + i)) * X :=
      (eidem_commute _ 6 X hX).1 le_rfl
    rw [← Matrix.mul_assoc, hXe, Matrix.mul_assoc, hXf, Matrix.mul_assoc]

/-- The proposition on the types `(1_{8q+7}, t)` to `(1_{8q+9}, t)`, part (a), matrix form. -/
theorem b_oct_a_mat (q t : ℕ) (ht : 0 < t) (N : ℕ → Matrix (Fin n) (Fin n) ℚ)
    (hN : RatFam N (octW (8 * q + 6) t) (8 * q + 7))
    (hZ : ∀ i, 1 ≤ i → i ≤ 8 * q + 7 → ∀ a b, N i a b ∈ Zh)
    (hn : 16 ^ (q + 1) ∣ n) (hodd : Odd (n / 16 ^ (q + 1))) :
    ∃ x y : ℤ, (t : ℤ) = x ^ 2 + y ^ 2 ∨ (t : ℤ) = x ^ 2 + 2 * y ^ 2 := by
  by_cases hsq : IsSquare t
  · obtain ⟨r, hr⟩ := hsq
    exact ⟨r, 0, Or.inl (by rw [hr]; push_cast; ring)⟩
  obtain ⟨N', hN', hZ', hNN⟩ := truncate hN hZ
  obtain ⟨E1, E2, EZ, Etr, Ec⟩ := oct_E q (8 * q + 6) t N' hN' le_rfl hZ'
  obtain ⟨sb, b, j, hj⟩ := latgen_exists_basis _ E1 E2 EZ
  -- X = N (8q+1) ⋯ N (8q+7)
  obtain ⟨hX1, hX2⟩ := lprod_range_signs hN' (8 * q + 1) 7 (by omega) (by omega)
  rw [neg_one_pow_seven, one_smul] at hX1
  rw [neg_one_pow_seven, prod_octW_last _ _ (8 * q + 1) 6 (by ring), one_mul] at hX2
  have hA : AntiOn N' (List.range' (8 * q + 1) 7) := fun a ha b hb hab => by
    rw [List.mem_range'_1] at ha hb
    exact hN'.anti a b (by omega) (by omega) (by omega) (by omega) hab
  have hXc := Ec (lprod N' (List.range' (8 * q + 1) 7))
    (fun i h1 h2 => by
      have hm : 8 * q + i ∈ List.range' (8 * q + 1) 7 := by rw [List.mem_range'_1]; omega
      have := lprod_self N' _ List.nodup_range' hA (8 * q + i) hm
      rw [List.length_range'] at this
      rw [this]; norm_num)
    (Or.inl fun i h1 h2 => by
      have := lprod_anti N' (List.range' (8 * q + 1) 7) (N' i) (fun j hj => by
        rw [List.mem_range'_1] at hj
        exact hN'.anti i j h1 (by omega) (by omega) (by omega) (by omega))
      rw [List.length_range'] at this
      rw [eq_neg_iff_add_eq_zero, this]; norm_num)
  obtain ⟨k, hk, hodd'⟩ := key_a _ E1 E2 EZ b j hj t ht hsq _ hX1 hXc (by exact_mod_cast hX2)
  have h216 : 2 * (8 * 16 ^ q) = 16 ^ (q + 1) := by rw [pow_succ]; ring
  have hdim : ((2 * k : ℕ) : ℚ) = n / ((8 * 16 ^ q : ℕ) : ℚ) := by
    rw [← hk, finrank_rng E2, Etr]; push_cast; ring
  have hk' : Odd k := odd_of_dim (n := n) (D := 8 * 16 ^ q) (k := k) (by positivity)
    (by rw [h216]; exact hn) (by rw [h216]; exact hodd) hdim
  have h := hodd' hk'
  by_cases hje : Even j
  · obtain ⟨x, y, hxy⟩ := h.1 hje; exact ⟨x, y, Or.inl hxy⟩
  · obtain ⟨x, y, hxy⟩ := h.2 (Int.not_even_iff_odd.1 hje); exact ⟨x, y, Or.inr hxy⟩

/-- The proposition on the types `(1_{8q+7}, t)` to `(1_{8q+9}, t)`, part (b), matrix form. -/
theorem b_oct_b_mat (q t : ℕ) (ht : 0 < t) (N : ℕ → Matrix (Fin n) (Fin n) ℚ)
    (hN : RatFam N (octW (8 * q + 7) t) (8 * q + 8))
    (hZ : ∀ i, 1 ≤ i → i ≤ 8 * q + 8 → ∀ a b, N i a b ∈ Zh)
    (hn : 16 ^ (q + 1) ∣ n) (hodd : Odd (n / 16 ^ (q + 1))) :
    ∃ x : ℤ, (t : ℤ) = x ^ 2 ∨ (t : ℤ) = 2 * x ^ 2 := by
  obtain ⟨N', hN', hZ', hNN⟩ := truncate hN hZ
  obtain ⟨E1, E2, EZ, Etr, Ec⟩ := oct_E q (8 * q + 7) t N' hN' (by omega) hZ'
  obtain ⟨sb, b, j, hj⟩ := latgen_exists_basis _ E1 E2 EZ
  -- Y = N (8q+7) N (8q+8)
  obtain ⟨hY1, hY2⟩ := lprod_range_signs hN' (8 * q + 7) 2 (by omega) (by omega)
  have s3 : (-1 : ℚ) ^ (2 * (2 + 1) / 2) = -1 := by norm_num
  rw [s3, neg_one_smul] at hY1
  rw [s3, prod_octW_last _ _ (8 * q + 7) 1 (by ring), neg_one_mul] at hY2
  have hYcomm : ∀ i, 1 ≤ i → i ≤ 8 * q + 6 →
      lprod N' (List.range' (8 * q + 7) 2) * N' i = N' i * lprod N' (List.range' (8 * q + 7) 2) := by
    intro i h1 h2
    have := lprod_anti N' (List.range' (8 * q + 7) 2) (N' i) (fun j hj => by
      rw [List.mem_range'_1] at hj
      exact hN'.anti i j h1 (by omega) (by omega) (by omega) (by omega))
    rw [List.length_range'] at this
    rw [this]; norm_num
  have hYc := Ec (lprod N' (List.range' (8 * q + 7) 2))
    (fun i h1 h2 => (hYcomm (8 * q + i) (by omega) (by omega)))
    (Or.inr fun i h1 h2 => hYcomm i h1 (by omega))
  obtain ⟨k, hk, hodd'⟩ := key_b _ E1 E2 EZ b j hj t ht _ hY1 hYc (by exact_mod_cast hY2)
  have h216 : 2 * (8 * 16 ^ q) = 16 ^ (q + 1) := by rw [pow_succ]; ring
  have hdim : ((2 * k : ℕ) : ℚ) = n / ((8 * 16 ^ q : ℕ) : ℚ) := by
    rw [← hk, finrank_rng E2, Etr]; push_cast; ring
  have hk' : Odd k := odd_of_dim (n := n) (D := 8 * 16 ^ q) (k := k) (by positivity)
    (by rw [h216]; exact hn) (by rw [h216]; exact hodd) hdim
  have h := hodd' hk'
  by_cases hje : Even j
  · obtain ⟨x, hx⟩ := h.1 hje; exact ⟨x, Or.inl hx⟩
  · obtain ⟨x, hx⟩ := h.2 (Int.not_even_iff_odd.1 hje); exact ⟨x, Or.inr hx⟩

end OD3
