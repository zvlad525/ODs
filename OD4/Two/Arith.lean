import OD4.Ratio.Arith

/-!
# The arithmetic of the two-weight theorems

From `a b` a sum of three squares with `a ∈ {2, 3, 5, 6}`: `b` is a value of the ternary form that
belongs to `a`. All steps are congruences and signs. Then a descent for the two-square forms.
-/

namespace OD4.Two

/-! ## From three squares to the ternary forms -/

lemma sq_emod_two (t : ℤ) : t ^ 2 % 2 = t % 2 := by
  rcases Int.even_or_odd' t with ⟨k, rfl | rfl⟩
  · have e : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring
    omega
  · have e : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
    omega

lemma nat_form (b c1 c2 c3 : ℕ) (p q r : ℤ)
    (h : (b : ℤ) = c1 * p ^ 2 + c2 * q ^ 2 + c3 * r ^ 2) :
    ∃ x y z : ℕ, b = c1 * x ^ 2 + c2 * y ^ 2 + c3 * z ^ 2 := by
  refine ⟨p.natAbs, q.natAbs, r.natAbs, ?_⟩
  have : (b : ℤ) = c1 * (p.natAbs : ℤ) ^ 2 + c2 * (q.natAbs : ℤ) ^ 2
      + c3 * (r.natAbs : ℤ) ^ 2 := by
    rw [Int.natAbs_sq, Int.natAbs_sq, Int.natAbs_sq]; exact h
  exact_mod_cast this

/-- If three squares have an even sum, one of the numbers is even and the other two have the same
parity; it can be put at the third place. -/
lemma even_third (x y z S : ℤ) (hS : x ^ 2 + y ^ 2 + z ^ 2 = 2 * S) :
    ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 ∧ w % 2 = 0 ∧ (u + v) % 2 = 0 := by
  have hx := sq_emod_two x
  have hy := sq_emod_two y
  have hz := sq_emod_two z
  by_cases h3 : z % 2 = 0
  · exact ⟨x, y, z, rfl, h3, by omega⟩
  by_cases h2 : y % 2 = 0
  · exact ⟨x, z, y, by ring, h2, by omega⟩
  · exact ⟨y, z, x, by ring, by omega, by omega⟩

lemma form2 (b : ℕ) (x y z : ℤ) (h : 2 * (b : ℤ) = x ^ 2 + y ^ 2 + z ^ 2) :
    ∃ p q r : ℕ, b = 2 * p ^ 2 + 1 * q ^ 2 + 1 * r ^ 2 := by
  obtain ⟨u, v, w, e, hw, huv⟩ := even_third x y z b h.symm
  obtain ⟨c, hc⟩ : (2 : ℤ) ∣ w := by omega
  obtain ⟨s, hs⟩ : (2 : ℤ) ∣ u + v := by omega
  have hu : u = 2 * s - v := by omega
  refine nat_form b 2 1 1 c s (s - v) ?_
  rw [← e, hu, hc] at h
  have : 2 * (b : ℤ) = 2 * (2 * c ^ 2 + s ^ 2 + (s - v) ^ 2) := by rw [h]; ring
  push_cast
  omega

lemma signs3 : ∀ x y z : ZMod 3, x ^ 2 + y ^ 2 + z ^ 2 = 0 →
    (x + y = 0 ∨ x - y = 0) ∧ (x + z = 0 ∨ x - z = 0) := by decide

/-- signs for the residues modulo 3 -/
lemma choose3 (x y z S : ℤ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 3 * S) :
    ∃ y' z' : ℤ, y' ^ 2 = y ^ 2 ∧ z' ^ 2 = z ^ 2 ∧ y' % 2 = y % 2 ∧ z' % 2 = z % 2 ∧
      (3 : ℤ) ∣ x + y' ∧ (3 : ℤ) ∣ x - z' := by
  have h0 : (x : ZMod 3) ^ 2 + (y : ZMod 3) ^ 2 + (z : ZMod 3) ^ 2 = 0 := by
    have : ((x ^ 2 + y ^ 2 + z ^ 2 : ℤ) : ZMod 3) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 ⟨S, by rw [h]; norm_num⟩
    push_cast at this
    exact this
  obtain ⟨hy, hz⟩ := signs3 _ _ _ h0
  have d : ∀ t : ℤ, (t : ZMod 3) = 0 → (3 : ℤ) ∣ t := fun t ht => by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd t 3).1 ht
  obtain ⟨y', hy1, hy2, hy3⟩ : ∃ y' : ℤ, y' ^ 2 = y ^ 2 ∧ y' % 2 = y % 2 ∧ (3 : ℤ) ∣ x + y' := by
    rcases hy with hy | hy
    · exact ⟨y, rfl, rfl, d _ (by push_cast; exact hy)⟩
    · exact ⟨-y, by ring, by omega, d _ (by push_cast; rw [← sub_eq_add_neg]; exact hy)⟩
  obtain ⟨z', hz1, hz2, hz3⟩ : ∃ z' : ℤ, z' ^ 2 = z ^ 2 ∧ z' % 2 = z % 2 ∧ (3 : ℤ) ∣ x - z' := by
    rcases hz with hz | hz
    · exact ⟨-z, by ring, by omega, d _ (by push_cast; rw [sub_neg_eq_add]; exact hz)⟩
    · exact ⟨z, rfl, rfl, d _ (by push_cast; exact hz)⟩
  exact ⟨y', z', hy1, hz1, hy2, hz2, hy3, hz3⟩

/-- three numbers with sum `0`: two of them have the same parity -/
lemma two_six (p q r : ℤ) (h : p + q + r = 0) :
    ∃ m n : ℤ, p ^ 2 + q ^ 2 + r ^ 2 = 2 * m ^ 2 + 6 * n ^ 2 := by
  have pick : ∀ p q r : ℤ, p + q + r = 0 → (p + q) % 2 = 0 →
      ∃ m n : ℤ, p ^ 2 + q ^ 2 + r ^ 2 = 2 * m ^ 2 + 6 * n ^ 2 := by
    intro p q r h hpq
    obtain ⟨n, hn⟩ : (2 : ℤ) ∣ p + q := by omega
    have hp : p = 2 * n - q := by omega
    have hr : r = -(2 * n) := by omega
    exact ⟨n - q, n, by rw [hp, hr]; ring⟩
  by_cases h1 : (p + q) % 2 = 0
  · exact pick p q r h h1
  by_cases h2 : (p + r) % 2 = 0
  · obtain ⟨m, n, e⟩ := pick p r q (by omega) h2
    exact ⟨m, n, by rw [← e]; ring⟩
  · obtain ⟨m, n, e⟩ := pick q r p (by omega) (by omega)
    exact ⟨m, n, by rw [← e]; ring⟩

lemma form3 (b : ℕ) (x y z : ℤ) (h : 3 * (b : ℤ) = x ^ 2 + y ^ 2 + z ^ 2) :
    ∃ m n s : ℕ, b = 2 * m ^ 2 + 6 * n ^ 2 + 1 * s ^ 2 := by
  obtain ⟨y', z', hy, hz, -, -, h3y, h3z⟩ := choose3 x y z b h.symm
  obtain ⟨p, hp⟩ : (3 : ℤ) ∣ -(x + y') := (dvd_neg).2 h3y
  obtain ⟨q, hq⟩ : (3 : ℤ) ∣ x - z' := h3z
  have ey : y' = -(3 * p) - x := by omega
  have ez : z' = x - 3 * q := by omega
  -- `v = (p, q', r, s)` with `p + q' + r = 0`
  have hb : (b : ℤ) = p ^ 2 + q ^ 2 + (-p - q) ^ 2 + (q - p - x) ^ 2 := by
    rw [← hy, ← hz, ey, ez] at h
    have : 3 * (b : ℤ) = 3 * (p ^ 2 + q ^ 2 + (-p - q) ^ 2 + (q - p - x) ^ 2) := by
      rw [h]; ring
    omega
  obtain ⟨m, n, e⟩ := two_six p q (-p - q) (by ring)
  refine nat_form b 2 6 1 m n (q - p - x) ?_
  rw [hb, e]
  push_cast
  ring

lemma form6 (b : ℕ) (x y z : ℤ) (h : 6 * (b : ℤ) = x ^ 2 + y ^ 2 + z ^ 2) :
    ∃ p m s : ℕ, b = 3 * p ^ 2 + 2 * m ^ 2 + 1 * s ^ 2 := by
  obtain ⟨u, v, w, e, hw, huv⟩ := even_third x y z (3 * b) (by rw [← h]; ring)
  have h' : u ^ 2 + v ^ 2 + w ^ 2 = 3 * (2 * (b : ℤ)) := by rw [e, ← h]; ring
  obtain ⟨v', w', hv, hw', hv2, hw2, h3v, h3w⟩ := choose3 u v w _ h'
  obtain ⟨p, hp⟩ : (6 : ℤ) ∣ -(u + v') := by
    have : (3 : ℤ) ∣ -(u + v') := (dvd_neg).2 h3v
    omega
  obtain ⟨q, hq⟩ : (6 : ℤ) ∣ 2 * u + w' := by omega
  have ev : v' = -(6 * p) - u := by omega
  have ew : w' = 6 * q - 2 * u := by omega
  have hb : (b : ℤ) = 3 * p ^ 2 + 2 * (q + p) ^ 2 + (2 * q - p - u) ^ 2 := by
    rw [← hv, ← hw', ev, ew] at h'
    have : 6 * (b : ℤ) = 6 * (3 * p ^ 2 + 2 * (q + p) ^ 2 + (2 * q - p - u) ^ 2) := by
      have e6 : 6 * (b : ℤ) = 3 * (2 * (b : ℤ)) := by ring
      rw [e6, ← h']; ring
    omega
  refine nat_form b 3 2 1 p (q + p) (2 * q - p - u) ?_
  rw [hb]
  push_cast
  ring

lemma residues5 : ∀ x y z : ZMod 5, x ^ 2 + y ^ 2 + z ^ 2 = 0 →
    (x = 0 ∧ (2 * y - z = 0 ∨ 2 * y + z = 0)) ∨ (y = 0 ∧ (2 * x - z = 0 ∨ 2 * x + z = 0))
      ∨ (z = 0 ∧ (2 * x - y = 0 ∨ 2 * x + y = 0)) := by decide

lemma form5 (b : ℕ) (x y z : ℤ) (h : 5 * (b : ℤ) = x ^ 2 + y ^ 2 + z ^ 2) :
    ∃ p q r : ℕ, b = 5 * p ^ 2 + 1 * q ^ 2 + 1 * r ^ 2 := by
  have d : ∀ t : ℤ, (t : ZMod 5) = 0 → (5 : ℤ) ∣ t := fun t ht => by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd t 5).1 ht
  have step : ∀ u v w : ℤ, 5 * (b : ℤ) = u ^ 2 + v ^ 2 + w ^ 2 → (u : ZMod 5) = 0 →
      (2 * (v : ZMod 5) - w = 0 ∨ 2 * (v : ZMod 5) + w = 0) →
      ∃ p q r : ℕ, b = 5 * p ^ 2 + 1 * q ^ 2 + 1 * r ^ 2 := by
    intro u v w h hu hvw
    obtain ⟨w', hw2, hd⟩ : ∃ w' : ℤ, w' ^ 2 = w ^ 2 ∧ (5 : ℤ) ∣ 2 * v - w' := by
      rcases hvw with hvw | hvw
      · exact ⟨w, rfl, d _ (by push_cast; exact hvw)⟩
      · exact ⟨-w, by ring, d _ (by push_cast; rw [sub_neg_eq_add]; exact hvw)⟩
    obtain ⟨p, hp⟩ := d u hu
    obtain ⟨q, hq⟩ := hd
    have ew : w' = 2 * v - 5 * q := by omega
    have hb : (b : ℤ) = 5 * p ^ 2 + (v - 2 * q) ^ 2 + q ^ 2 := by
      rw [← hw2, ew, hp] at h
      have : 5 * (b : ℤ) = 5 * (5 * p ^ 2 + (v - 2 * q) ^ 2 + q ^ 2) := by rw [h]; ring
      omega
    refine nat_form b 5 1 1 p (v - 2 * q) q ?_
    rw [hb]
    push_cast
    ring
  have h0 : (x : ZMod 5) ^ 2 + (y : ZMod 5) ^ 2 + (z : ZMod 5) ^ 2 = 0 := by
    have : ((x ^ 2 + y ^ 2 + z ^ 2 : ℤ) : ZMod 5) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).2 ⟨b, by rw [← h]; norm_num⟩
    push_cast at this
    exact this
  rcases residues5 _ _ _ h0 with ⟨hx, hyz⟩ | ⟨hy, hxz⟩ | ⟨hz, hxy⟩
  · exact step x y z h hx hyz
  · exact step y x z (by rw [h]; ring) hy hxz
  · exact step z x y (by rw [h]; ring) hz hxy

/-! ## The descent for the forms `x² + e y²` -/

/-- A prime `q` for which `q ∣ x² + e y²` forces `q ∣ x, y` does not divide the squarefree part of
a number of the form `x² + e y²`. -/
lemma no_form (q c e : ℕ) (hq : q.Prime) (hsf : Squarefree c) (hqc : q ∣ c)
    (H : ∀ x y : ℤ, (q : ℤ) ∣ x ^ 2 + e * y ^ 2 → (q : ℤ) ∣ x ∧ (q : ℤ) ∣ y) :
    ∀ d : ℕ, 0 < d → ∀ x y : ℤ, (c : ℤ) * (d : ℤ) ^ 2 = x ^ 2 + e * y ^ 2 → False := by
  obtain ⟨c', rfl⟩ := hqc
  have hc' : ¬ q ∣ c' := by
    intro h
    exact hq.not_isUnit (hsf q (Nat.mul_dvd_mul_left q h))
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
  have hq0 : (q : ℤ) ≠ 0 := hqp.ne_zero
  have hc'' : ¬ (q : ℤ) ∣ c' := fun h => hc' (Int.natCast_dvd_natCast.1 h)
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro hd x y h
  push_cast at h
  obtain ⟨⟨x', hx⟩, ⟨y', hy⟩⟩ := H x y ⟨(c' : ℤ) * (d : ℤ) ^ 2, by rw [← h]; ring⟩
  have h1 : (c' : ℤ) * (d : ℤ) ^ 2 = q * (x' ^ 2 + e * y' ^ 2) := by
    apply mul_left_cancel₀ hq0
    rw [hx, hy] at h
    linear_combination h
  have hqd : q ∣ d := by
    have : (q : ℤ) ∣ (c' : ℤ) * (d : ℤ) ^ 2 := ⟨_, h1⟩
    have := (hqp.dvd_or_dvd this).resolve_left hc''
    exact Int.natCast_dvd_natCast.1 (hqp.dvd_of_dvd_pow this)
  obtain ⟨d', rfl⟩ := hqd
  have hd' : 0 < d' := Nat.pos_of_mul_pos_left hd
  refine ih d' (lt_mul_of_one_lt_left hd' hq.one_lt) hd' x' y' ?_
  apply mul_left_cancel₀ hq0
  push_cast at h1 ⊢
  linear_combination h1

/-- A squarefree number whose odd prime divisors are `≡ 1, 3 (mod 8)` is `q` or `2 q` with `q` of
the form `x² + 2y²`. -/
lemma one_or_two (a : ℕ) (hsf : Squarefree a)
    (h : ∀ q, q.Prime → q ∣ a → q ≠ 2 → q % 8 = 1 ∨ q % 8 = 3) :
    ∃ (i : Fin 2) (u v : ℕ), a = (![1, 2] : Fin 2 → ℕ) i * (u ^ 2 + 2 * v ^ 2) := by
  by_cases h2 : 2 ∣ a
  · obtain ⟨a', rfl⟩ := h2
    obtain ⟨u, v, huv⟩ := OD4.Ratio.rep_of_primes a' fun q hq hqa => by
      refine h q hq (hqa.mul_left _) fun e => ?_
      subst e
      exact Nat.prime_two.not_isUnit (hsf 2 (Nat.mul_dvd_mul_left 2 hqa))
    exact ⟨1, u, v, by rw [huv]; rfl⟩
  · obtain ⟨u, v, huv⟩ := OD4.Ratio.rep_of_primes a fun q hq hqa =>
      h q hq hqa fun e => h2 (e ▸ hqa)
    exact ⟨0, u, v, by rw [huv]; exact (one_mul _).symm⟩

/-- the common form of two positive numbers: `s₁ = g a m₁²`, `s₂ = g b m₂²` with `a b` squarefree -/
lemma two_parts (s1 s2 : ℕ) (h1 : 0 < s1) (h2 : 0 < s2) :
    ∃ g a b m1 m2 : ℕ, 0 < g * m1 * m2 ∧ Squarefree a ∧ Squarefree b ∧ Squarefree (a * b) ∧
      s1 = g * a * m1 ^ 2 ∧ s2 = g * b * m2 ^ 2 := by
  obtain ⟨t1, m1, ht1, hm1, e1, sf1⟩ := Nat.sq_mul_squarefree_of_pos h1
  obtain ⟨t2, m2, ht2, hm2, e2, sf2⟩ := Nat.sq_mul_squarefree_of_pos h2
  set g := Nat.gcd t1 t2 with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ ht1
  obtain ⟨a, ha⟩ : g ∣ t1 := Nat.gcd_dvd_left _ _
  obtain ⟨b, hb⟩ : g ∣ t2 := Nat.gcd_dvd_right _ _
  have sfa : Squarefree a := sf1.squarefree_of_dvd ⟨g, by rw [ha, mul_comm]⟩
  have sfb : Squarefree b := sf2.squarefree_of_dvd ⟨g, by rw [hb, mul_comm]⟩
  have cop : Nat.Coprime a b := by
    refine Nat.coprime_of_dvd fun p hp hpa hpb => ?_
    have h : g * p ∣ g := by
      have h3 : g * p ∣ t1 := by
        have := Nat.mul_dvd_mul_left g hpa
        rwa [← ha] at this
      have h4 : g * p ∣ t2 := by
        have := Nat.mul_dvd_mul_left g hpb
        rwa [← hb] at this
      exact Nat.dvd_gcd h3 h4
    have : p ∣ 1 := by
      have h' : g * p ∣ g * 1 := by rwa [mul_one]
      exact Nat.dvd_of_mul_dvd_mul_left hg0 h'
    exact hp.not_dvd_one this
  refine ⟨g, a, b, m1, m2, Nat.mul_pos (Nat.mul_pos hg0 hm1) hm2, sfa, sfb,
    (Nat.squarefree_mul cop).2 ⟨sfa, sfb⟩, ?_, ?_⟩
  · rw [← e1, ha]; ring
  · rw [← e2, hb]; ring

end OD4.Two
