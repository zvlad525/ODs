import Mathlib

/-!
# Squarefree parts of sums `x² + y²` and `x² + 2y²`
-/

namespace OD4.EightTwo

/-- the exponent of `p` in `d² N` -/
lemma fac_sq_mul {s d N : ℕ} (hs : 0 < s) (h : d ^ 2 * N = s) (p : ℕ) :
    s.factorization p = 2 * d.factorization p + N.factorization p := by
  have hd : d ^ 2 ≠ 0 := by rintro h0; rw [h0, zero_mul] at h; omega
  have hN : N ≠ 0 := by rintro rfl; rw [mul_zero] at h; omega
  rw [← h, Nat.factorization_mul hd hN, Nat.factorization_pow]
  simp

/-- If `s t` is a square, then `s` and `t` have the same squarefree part. -/
lemma same_part {s t d e N M z : ℕ} (hs : 0 < s) (ht : 0 < t) (hd : d ^ 2 * N = s) (he : e ^ 2 * M = t)
    (hN : Squarefree N) (hM : Squarefree M) (h : s * t = z ^ 2) : N = M := by
  refine Nat.eq_of_factorization_eq hN.ne_zero hM.ne_zero fun p => ?_
  have h1 := congrArg (fun m => m.factorization p) h
  simp only [Nat.factorization_mul hs.ne' ht.ne', Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul] at h1
  rw [fac_sq_mul hs hd, fac_sq_mul ht he] at h1
  have := hN.natFactorization_le_one p
  have := hM.natFactorization_le_one p
  omega

/-- If `s t` is twice a square, then one of the squarefree parts is twice the other one. -/
lemma twice_part {s t d e N M z : ℕ} (hs : 0 < s) (ht : 0 < t) (hd : d ^ 2 * N = s) (he : e ^ 2 * M = t)
    (hN : Squarefree N) (hM : Squarefree M) (h : s * t = 2 * z ^ 2) : M = 2 * N ∨ N = 2 * M := by
  have hz : z ≠ 0 := by
    rintro rfl
    have : 0 < s * t := Nat.mul_pos hs ht
    omega
  have key : ∀ p, (N.factorization p + M.factorization p) % 2 = (Nat.factorization 2 p) % 2 := by
    intro p
    have h1 := congrArg (fun m => m.factorization p) h
    simp only [Nat.factorization_mul hs.ne' ht.ne', Nat.factorization_mul two_ne_zero (pow_ne_zero 2 hz),
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h1
    rw [fac_sq_mul hs hd, fac_sq_mul ht he] at h1
    omega
  have two : ∀ p, Nat.factorization 2 p = if p = 2 then 1 else 0 := by
    intro p
    rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply]
    simp only [eq_comm]
  have double : ∀ A B : ℕ, Squarefree A → Squarefree B →
      (∀ p, (A.factorization p + B.factorization p) % 2 = (Nat.factorization 2 p) % 2) →
      A.factorization 2 = 0 → B = 2 * A := by
    intro A B hA hB hk h0
    refine Nat.eq_of_factorization_eq hB.ne_zero (mul_ne_zero two_ne_zero hA.ne_zero) fun p => ?_
    rw [Nat.factorization_mul two_ne_zero hA.ne_zero, Finsupp.add_apply]
    have h1 := hk p
    have h2 := hA.natFactorization_le_one p
    have h3 := hB.natFactorization_le_one p
    rw [two] at h1 ⊢
    split_ifs at h1 ⊢ with hp
    · subst hp; omega
    · omega
  have h2 := key 2
  rw [two, if_pos rfl] at h2
  have := hN.natFactorization_le_one 2
  have := hM.natFactorization_le_one 2
  by_cases h0 : N.factorization 2 = 0
  · exact Or.inl (double N M hN hM key h0)
  · refine Or.inr (double M N hM hN (fun p => ?_) (by omega))
    rw [add_comm]; exact key p

/-- **Thue's lemma**, by the pigeonhole principle. -/
lemma thue (N : ℕ) (hN : 0 < N) (r : ZMod N) : ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a ^ 2 ≤ N ∧ b ^ 2 ≤ N ∧
    (a : ZMod N) = r * b := by
  haveI : NeZero N := ⟨hN.ne'⟩
  let m := Nat.sqrt N + 1
  have hcard : Fintype.card (ZMod N) < Fintype.card (Fin m × Fin m) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt N
  obtain ⟨u, v, huv, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun u : Fin m × Fin m => ((u.1 : ℕ) : ZMod N) - r * ((u.2 : ℕ) : ZMod N)) hcard
  have bound : ∀ i j : Fin m, (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) ^ 2 ≤ N := by
    intro i j
    have hi : (i : ℕ) ≤ Nat.sqrt N := Nat.lt_succ_iff.1 i.isLt
    have hj : (j : ℕ) ≤ Nat.sqrt N := Nat.lt_succ_iff.1 j.isLt
    have hs : ((Nat.sqrt N : ℕ) : ℤ) ^ 2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
    refine le_trans (sq_le_sq' ?_ ?_) hs <;> omega
  refine ⟨((u.1 : ℕ) : ℤ) - ((v.1 : ℕ) : ℤ), ((u.2 : ℕ) : ℤ) - ((v.2 : ℕ) : ℤ), ?_, bound _ _, bound _ _, ?_⟩
  · by_contra hc
    push Not at hc
    apply huv
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · push_cast
    linear_combination h

/-- From `x² + c y²` to a solution of `a² + c b² = m N` with small `a`, `b`, where `N` is the squarefree part. -/
lemma small_rep {s d N x y c : ℕ} (hs : 0 < s) (hd : d ^ 2 * N = s) (hN : Squarefree N) (hc : 0 < c)
    (h : s = x ^ 2 + c * y ^ 2) : ∃ a b m : ℤ, a ^ 2 ≤ N ∧ b ^ 2 ≤ N ∧ a ^ 2 + c * b ^ 2 = m * N ∧
      0 < m ∧ m ≤ 1 + c := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN.ne_zero
  -- take out the common divisor of x and y
  have hg : 0 < Nat.gcd x y := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    obtain ⟨hx, hy⟩ := Nat.gcd_eq_zero_iff.1 h0
    rw [hx, hy] at h
    simp at h
    omega
  obtain ⟨g, x', y', -, hco, hx, hy⟩ : ∃ g x' y' : ℕ, 0 < g ∧ Nat.Coprime x' y' ∧ x = x' * g ∧ y = y' * g :=
    Nat.exists_coprime' hg
  have hn : g ^ 2 * (x' ^ 2 + c * y' ^ 2) = s := by rw [h, hx, hy]; ring
  have hn0 : x' ^ 2 + c * y' ^ 2 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hn; omega
  have hdvd : N ∣ x' ^ 2 + c * y' ^ 2 := by
    refine (Nat.factorization_le_iff_dvd hN.ne_zero hn0).1 fun p => ?_
    have h1 := fac_sq_mul hs hd p
    have h2 := fac_sq_mul hs hn p
    have := hN.natFactorization_le_one p
    omega
  have hy' : Nat.Coprime y' N := by
    refine Nat.coprime_of_dvd fun p hp hpy hpN => ?_
    have h1 : p ∣ x' ^ 2 + c * y' ^ 2 := hpN.trans hdvd
    have h2 : p ∣ c * y' ^ 2 := Dvd.dvd.mul_left (dvd_pow hpy two_ne_zero) _
    have h3 : p ∣ x' := hp.dvd_of_dvd_pow ((Nat.dvd_add_left h2).1 h1)
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt h3 hpy hco
  have h0 : ((x' : ZMod N)) ^ 2 + (c : ZMod N) * (y' : ZMod N) ^ 2 = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    push_cast at this
    exact this
  have hinv : (y' : ZMod N) * (y' : ZMod N)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one y' hy'
  have hr : ((x' : ZMod N) * (y' : ZMod N)⁻¹) ^ 2 = -(c : ZMod N) := by
    linear_combination ((y' : ZMod N)⁻¹) ^ 2 * h0 -
      (c : ZMod N) * ((y' : ZMod N) * (y' : ZMod N)⁻¹ + 1) * hinv
  obtain ⟨a, b, hab, ha, hb, hr2⟩ := thue N hNpos ((x' : ZMod N) * (y' : ZMod N)⁻¹)
  have hdiv : (N : ℤ) ∣ a ^ 2 + c * b ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hr2, mul_pow, hr]
    ring
  obtain ⟨m, hm⟩ := hdiv
  have hN' : (0 : ℤ) < N := by exact_mod_cast hNpos
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  have pos : 0 < a ^ 2 + c * b ^ 2 := by
    rcases hab with h | h
    · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  refine ⟨a, b, m, ha, hb, by rw [hm, mul_comm], ?_, ?_⟩
  · rw [hm] at pos
    exact pos_of_mul_pos_right pos hN'.le
  · have h1 : a ^ 2 + c * b ^ 2 ≤ (N : ℤ) * (1 + c) := by
      have := mul_le_mul_of_nonneg_left hb hc'.le
      linarith
    rw [hm] at h1
    exact le_of_mul_le_mul_left h1 hN'

/-- `a² + 2b² = 2M` gives `M = b² + 2c²`. -/
lemma halve (a b : ℤ) (M : ℕ) (h : a ^ 2 + 2 * b ^ 2 = 2 * (M : ℤ)) : ∃ c : ℤ, (M : ℤ) = b ^ 2 + 2 * c ^ 2 := by
  have h1 : (2 : ℤ) ∣ a ^ 2 := ⟨M - b ^ 2, by linear_combination h⟩
  obtain ⟨c, hc⟩ := Int.prime_two.dvd_of_dvd_pow h1
  refine ⟨c, ?_⟩
  rw [hc] at h
  have h2 : 2 * (M : ℤ) = 2 * (b ^ 2 + 2 * c ^ 2) := by linear_combination -h
  omega

lemma rep_one {s d N x y : ℕ} (hs : 0 < s) (hd : d ^ 2 * N = s) (hN : Squarefree N)
    (h : s = x ^ 2 + y ^ 2) : ∃ a b : ℤ, (N : ℤ) = a ^ 2 + b ^ 2 := by
  obtain ⟨a, b, m, -, -, he, hm0, hm⟩ := small_rep (c := 1) (x := x) (y := y) hs hd hN one_pos (by rw [h]; ring)
  push_cast at he hm
  rw [one_mul] at he
  have : m = 1 ∨ m = 2 := by omega
  rcases this with rfl | rfl
  · exact ⟨a, b, by rw [he, one_mul]⟩
  · have hpar : Even (a + b) := by
      have h2 : Even (a ^ 2 + b ^ 2) := ⟨N, by rw [he]; ring⟩
      simpa [Int.even_add, Int.even_pow] using h2
    obtain ⟨u, hu⟩ := hpar
    refine ⟨u, u - b, ?_⟩
    have ha : a = 2 * u - b := by omega
    rw [ha] at he
    have h2 : 2 * (N : ℤ) = 2 * (u ^ 2 + (u - b) ^ 2) := by linear_combination -he
    omega

lemma rep_two {s d N x y : ℕ} (hs : 0 < s) (hd : d ^ 2 * N = s) (hN : Squarefree N)
    (h : s = x ^ 2 + 2 * y ^ 2) : ∃ a b : ℤ, (N : ℤ) = a ^ 2 + 2 * b ^ 2 := by
  obtain ⟨a, b, m, ha, hb, he, hm0, hm⟩ := small_rep (c := 2) hs hd hN two_pos h
  push_cast at he hm
  have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases this with rfl | rfl | rfl
  · exact ⟨a, b, by rw [he, one_mul]⟩
  · obtain ⟨c, hc⟩ := halve a b N he
    exact ⟨b, c, hc⟩
  · refine ⟨a, 0, ?_⟩
    have : a ^ 2 = (N : ℤ) := by omega
    rw [this]; ring

end OD4.EightTwo
