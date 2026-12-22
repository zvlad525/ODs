import OD2.Count

/-!
# The orbit count modulo 4, in general form

`Q` is a finite set (the orbits), `sz O` the size of `O` and `c O O'` the number of the nonzero entries
of a matrix `C` in a row of `O` and the columns of `O'`. The hypotheses are:
* `H0`: every size is `D * 2^i` for some `i`;
* `H1`: `|O| c(O,O') = |O'| c(O',O)`;
* `H2`: the numbers `c(O,O')` of a row add up to `t`;
* `H3`: `Σ_{O'} c(O,O') c(O',O'') ≡ t [O = O''] (mod 2)`;
* `H6`: the number of the `O` of the smallest size `D` is odd.
The conclusion (`orbit_count`): the sum of the numbers `⌊c(O,O)/2⌋` over the `O` of size `D` has the
parity of `⌊t/2⌋`. `count_general` is the form that the main proof uses. The case with the sizes 8 and 16
only is `OD2.count_main`.
-/

open Finset

namespace OD4.FiveQ

open OD2

theorem orbit_count {β : Type*} [DecidableEq β] (Q : Finset β) (sz : β → ℕ) (c : β → β → ℕ)
    (D t : ℕ) (hD : 0 < D)
    (H0 : ∀ O ∈ Q, ∃ i, sz O = D * 2 ^ i)
    (H1 : ∀ O ∈ Q, ∀ O' ∈ Q, sz O * c O O' = sz O' * c O' O)
    (H2 : ∀ O ∈ Q, ∑ O' ∈ Q, c O O' = t)
    (H3 : ∀ O ∈ Q, ∀ O'' ∈ Q,
      (2 : ℤ) ∣ (∑ O' ∈ Q, (c O O' : ℤ) * c O' O'') - (if O = O'' then (t : ℤ) else 0))
    (H6 : Odd (Q.filter fun O => sz O = D).card) :
    (2 : ℤ) ∣ ∑ O ∈ Q.filter (fun O => sz O = D), ((c O O / 2 : ℕ) : ℤ) - ((t / 2 : ℕ) : ℤ) := by
  classical
  -- the sizes D, 2D and at least 4D
  set Q0 := Q.filter fun O => sz O = D with hQ0def
  set R := Q.filter fun O => ¬ sz O = D with hRdef
  set Q1 := R.filter fun O => sz O = 2 * D with hQ1def
  set Q2 := R.filter fun O => ¬ sz O = 2 * D with hQ2def
  have m0 : ∀ {O}, O ∈ Q0 → O ∈ Q ∧ sz O = D := fun h => mem_filter.mp h
  have m1 : ∀ {O}, O ∈ Q1 → O ∈ Q ∧ sz O = 2 * D := by
    intro O h
    obtain ⟨hR, h2⟩ := mem_filter.mp h
    exact ⟨(mem_filter.mp hR).1, h2⟩
  have m2 : ∀ {O}, O ∈ Q2 → O ∈ Q ∧ ∃ e, sz O = 4 * D * e := by
    intro O h
    obtain ⟨hR, h2⟩ := mem_filter.mp h
    obtain ⟨hQ, h1⟩ := mem_filter.mp hR
    refine ⟨hQ, ?_⟩
    obtain ⟨i, hi⟩ := H0 O hQ
    match i, hi with
    | 0, hi => exact absurd (by rw [hi]; ring) h1
    | 1, hi => exact absurd (by rw [hi]; ring) h2
    | i + 2, hi => exact ⟨2 ^ i, by rw [hi]; ring⟩
  have hsplit : ∀ f : β → ℤ,
      ∑ O ∈ Q, f O = ∑ O ∈ Q0, f O + (∑ O ∈ Q1, f O + ∑ O ∈ Q2, f O) := by
    intro f
    rw [← sum_filter_add_sum_filter_not Q (fun O => sz O = D) f,
      ← sum_filter_add_sum_filter_not R (fun O => sz O = 2 * D) f]
  -- how c(O,O') and c(O',O) are related
  have sym0 : ∀ {O O'}, O ∈ Q0 → O' ∈ Q0 → c O O' = c O' O := by
    intro O O' h h'
    have := H1 O (m0 h).1 O' (m0 h').1
    rw [(m0 h).2, (m0 h').2] at this
    exact Nat.eq_of_mul_eq_mul_left hD this
  have two01 : ∀ {O O'}, O ∈ Q0 → O' ∈ Q1 → c O O' = 2 * c O' O := by
    intro O O' h h'
    have := H1 O (m0 h).1 O' (m1 h').1
    rw [(m0 h).2, (m1 h').2] at this
    exact Nat.eq_of_mul_eq_mul_left hD (by rw [this]; ring)
  have four02 : ∀ {O O'}, O ∈ Q0 → O' ∈ Q2 → ∃ m, c O O' = 4 * m := by
    intro O O' h h'
    obtain ⟨hQ', e, he⟩ := m2 h'
    have := H1 O (m0 h).1 O' hQ'
    rw [(m0 h).2, he] at this
    exact ⟨e * c O' O, Nat.eq_of_mul_eq_mul_left hD (by rw [this]; ring)⟩
  have sym1 : ∀ {O O'}, O ∈ Q1 → O' ∈ Q1 → c O O' = c O' O := by
    intro O O' h h'
    have := H1 O (m1 h).1 O' (m1 h').1
    rw [(m1 h).2, (m1 h').2] at this
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * D) this
  have two12 : ∀ {O O'}, O ∈ Q1 → O' ∈ Q2 → ∃ m, c O O' = 2 * m := by
    intro O O' h h'
    obtain ⟨hQ', e, he⟩ := m2 h'
    have := H1 O (m1 h).1 O' hQ'
    rw [(m1 h).2, he] at this
    exact ⟨e * c O' O, Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * D) (by rw [this]; ring)⟩
  -- Φ^2 = t I modulo 2, where Φ is c modulo 2 on the orbits of size D
  have hPhi : ∀ O ∈ Q0, ∀ O'' ∈ Q0,
      (2 : ℤ) ∣ (∑ O' ∈ Q0, (c O O' : ℤ) * c O' O'') - (if O = O'' then (t : ℤ) else 0) := by
    intro O hO O'' hO''
    have h := H3 O (m0 hO).1 O'' (m0 hO'').1
    rw [hsplit] at h
    have h1 : (2 : ℤ) ∣ ∑ O' ∈ Q1, (c O O' : ℤ) * c O' O'' := by
      refine dvd_sum fun O' hO' => ?_
      rw [two01 hO hO']
      exact ⟨(c O' O : ℤ) * c O' O'', by push_cast; ring⟩
    have h2 : (2 : ℤ) ∣ ∑ O' ∈ Q2, (c O O' : ℤ) * c O' O'' := by
      refine dvd_sum fun O' hO' => ?_
      obtain ⟨m, hm⟩ := four02 hO hO'
      rw [hm]
      exact ⟨2 * (m : ℤ) * c O' O'', by push_cast; ring⟩
    have := dvd_sub h (dvd_add h1 h2)
    convert this using 1
    all_goals first | rfl | ring
  -- a row of an orbit of size 2D has an even number of nonzero entries in the columns of the
  -- orbits of size D
  have hrow1 : ∀ O ∈ Q1, (2 : ℤ) ∣ ∑ O' ∈ Q0, (c O O' : ℤ) := by
    intro O hO
    have h := H3 O (m1 hO).1 O (m1 hO).1
    rw [if_pos rfl, hsplit] at h
    have h0 : (2 : ℤ) ∣ ∑ O' ∈ Q0, (c O O' : ℤ) * c O' O := by
      refine dvd_sum fun O' hO' => ?_
      rw [two01 hO' hO]
      exact ⟨(c O O' : ℤ) * c O O', by push_cast; ring⟩
    have h1 : (2 : ℤ) ∣ ∑ O' ∈ Q1, (c O O' : ℤ) * c O' O - ∑ O' ∈ Q1, (c O O' : ℤ) := by
      rw [← sum_sub_distrib]
      refine dvd_sum fun O' hO' => ?_
      rw [sym1 hO' hO]
      exact two_dvd_sq_sub_self _
    have h2 : (2 : ℤ) ∣ ∑ O' ∈ Q2, (c O O' : ℤ) * c O' O := by
      refine dvd_sum fun O' hO' => ?_
      obtain ⟨m, hm⟩ := two12 hO hO'
      rw [hm]
      exact ⟨(m : ℤ) * c O' O, by push_cast; ring⟩
    have h3 : (2 : ℤ) ∣ ∑ O' ∈ Q2, (c O O' : ℤ) := by
      refine dvd_sum fun O' hO' => ?_
      obtain ⟨m, hm⟩ := two12 hO hO'
      rw [hm]
      exact ⟨(m : ℤ), by push_cast; ring⟩
    have hrow : ∑ O' ∈ Q, (c O O' : ℤ) = t := by exact_mod_cast H2 O (m1 hO).1
    rw [hsplit] at hrow
    omega
  -- t |Q0| is the sum of the three sums over the rows in Q0
  have hT : (t : ℤ) * Q0.card = ∑ O ∈ Q0, ∑ O' ∈ Q0, (c O O' : ℤ) +
      (∑ O ∈ Q0, ∑ O' ∈ Q1, (c O O' : ℤ) + ∑ O ∈ Q0, ∑ O' ∈ Q2, (c O O' : ℤ)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    have : ∀ O ∈ Q0, ∑ O' ∈ Q0, (c O O' : ℤ) +
        (∑ O' ∈ Q1, (c O O' : ℤ) + ∑ O' ∈ Q2, (c O O' : ℤ)) = t := by
      intro O hO; rw [← hsplit]; exact_mod_cast H2 O (m0 hO).1
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]; ring
  have hS01 : (4 : ℤ) ∣ ∑ O ∈ Q0, ∑ O' ∈ Q1, (c O O' : ℤ) := by
    have : ∑ O ∈ Q0, ∑ O' ∈ Q1, (c O O' : ℤ) = 2 * ∑ O' ∈ Q1, ∑ O ∈ Q0, (c O' O : ℤ) := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun O' hO' => ?_
      rw [mul_sum]
      refine sum_congr rfl fun O hO => ?_
      rw [two01 hO hO']; push_cast; ring
    rw [this]
    obtain ⟨q, hq⟩ : (2 : ℤ) ∣ ∑ O' ∈ Q1, ∑ O ∈ Q0, (c O' O : ℤ) :=
      dvd_sum fun O' hO' => hrow1 O' hO'
    exact ⟨q, by rw [hq]; ring⟩
  have hS02 : (4 : ℤ) ∣ ∑ O ∈ Q0, ∑ O' ∈ Q2, (c O O' : ℤ) := by
    refine dvd_sum fun O hO => dvd_sum fun O' hO' => ?_
    obtain ⟨m, hm⟩ := four02 hO hO'
    rw [hm]
    exact ⟨(m : ℤ), by push_cast; ring⟩
  -- the sum over Q0 x Q0 is the number of ones of Φ plus twice the sum of the numbers ⌊c/2⌋
  have hS00 : ∑ O ∈ Q0, ∑ O' ∈ Q0, (c O O' : ℤ) =
      ∑ O ∈ Q0, ∑ O' ∈ Q0, ((c O O' % 2 : ℕ) : ℤ) +
        2 * ∑ O ∈ Q0, ∑ O' ∈ Q0, ((c O O' / 2 : ℕ) : ℤ) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun O _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun O' _ => ?_
    have := Nat.div_add_mod (c O O') 2
    push_cast
    omega
  have hhalf : (2 : ℤ) ∣ ∑ O ∈ Q0, ∑ O' ∈ Q0, ((c O O' / 2 : ℕ) : ℤ) -
      ∑ O ∈ Q0, ((c O O / 2 : ℕ) : ℤ) :=
    two_dvd_sum_sub_diag Q0 (fun O O' => ((c O O' / 2 : ℕ) : ℤ))
      (fun O hO O' hO' => by rw [sym0 hO hO'])
  -- the number of ones of Φ
  have hW : (4 : ℤ) ∣ ∑ O ∈ Q0, ∑ O' ∈ Q0, ((c O O' % 2 : ℕ) : ℤ) -
      ((t % 2 : ℕ) : ℤ) * Q0.card := by
    apply lemmaW Q0 (fun O O' => ((c O O' % 2 : ℕ) : ℤ)) ((t % 2 : ℕ) : ℤ)
    · intro i _ j _; push_cast; omega
    · intro i hi j hj; rw [sym0 hi hj]
    · intro i hi j hj hij
      have h := hPhi i hi j hj
      rw [if_neg hij, sub_zero] at h
      have h' : (2 : ℤ) ∣ ∑ k ∈ Q0, ((c i k % 2 : ℕ) : ℤ) * ((c k j % 2 : ℕ) : ℤ) -
          ∑ k ∈ Q0, (c i k : ℤ) * c k j := by
        rw [← sum_sub_distrib]; exact dvd_sum fun k _ => two_dvd_mod_mul _ _
      have := dvd_add h' h
      simpa using this
    · intro i hi
      have h := hPhi i hi i hi
      rw [if_pos rfl] at h
      have h' : (2 : ℤ) ∣ ∑ k ∈ Q0, ((c i k % 2 : ℕ) : ℤ) * ((c k i % 2 : ℕ) : ℤ) -
          ∑ k ∈ Q0, (c i k : ℤ) * c k i := by
        rw [← sum_sub_distrib]; exact dvd_sum fun k _ => two_dvd_mod_mul _ _
      have ht : (2 : ℤ) ∣ (t : ℤ) - ((t % 2 : ℕ) : ℤ) :=
        ⟨((t / 2 : ℕ) : ℤ), by push_cast; omega⟩
      have := dvd_add (dvd_add h' h) ht
      convert this using 1
      all_goals first | rfl | ring
    · push_cast; omega
  -- combine: (t - t % 2) |Q0| = 2 ⌊t/2⌋ |Q0| with |Q0| odd
  obtain ⟨m, hm⟩ := H6
  have hα : ((Q0.card : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
  have hu : (t : ℤ) = 2 * ((t / 2 : ℕ) : ℤ) + ((t % 2 : ℕ) : ℤ) := by push_cast; omega
  have e1 : (t : ℤ) * Q0.card = 4 * (((t / 2 : ℕ) : ℤ) * m) + 2 * ((t / 2 : ℕ) : ℤ) +
      ((t % 2 : ℕ) : ℤ) * Q0.card := by
    conv_lhs => rw [hu]
    rw [hα]; ring
  rw [hT, hS00] at e1
  generalize ((t % 2 : ℕ) : ℤ) * (Q0.card : ℤ) = x1 at e1 hW
  generalize ((t / 2 : ℕ) : ℤ) * (m : ℤ) = x2 at e1
  generalize ((t / 2 : ℕ) : ℤ) = x3 at e1 ⊢
  omega

/-- The count in the form that the main proof uses: with `c(O,O) ≤ 3` for the orbits of the smallest
size, and an even number of these orbits with `c(O,O) ≥ 2`, the weight `t` is `0` or `1` modulo 4. -/
theorem count_general {β : Type*} [DecidableEq β] (Q : Finset β) (sz : β → ℕ) (c : β → β → ℕ)
    (D t : ℕ) (hD : 0 < D)
    (H0 : ∀ O ∈ Q, ∃ i, sz O = D * 2 ^ i)
    (H1 : ∀ O ∈ Q, ∀ O' ∈ Q, sz O * c O O' = sz O' * c O' O)
    (H2 : ∀ O ∈ Q, ∑ O' ∈ Q, c O O' = t)
    (H3 : ∀ O ∈ Q, ∀ O'' ∈ Q,
      (2 : ℤ) ∣ (∑ O' ∈ Q, (c O O' : ℤ) * c O' O'') - (if O = O'' then (t : ℤ) else 0))
    (H4 : ∀ O ∈ Q, sz O = D → c O O ≤ 3)
    (H5 : Even (Q.filter fun O => sz O = D ∧ 2 ≤ c O O).card)
    (H6 : Odd (Q.filter fun O => sz O = D).card) :
    t % 4 = 0 ∨ t % 4 = 1 := by
  classical
  have h := orbit_count Q sz c D t hD H0 H1 H2 H3 H6
  have h2 : ∑ O ∈ Q.filter (fun O => sz O = D), ((c O O / 2 : ℕ) : ℤ) =
      ((Q.filter fun O => sz O = D ∧ 2 ≤ c O O).card : ℤ) := by
    rw [← filter_filter, natCast_card_filter]
    refine sum_congr rfl fun O hO => ?_
    obtain ⟨hO1, hO2⟩ := mem_filter.1 hO
    have := H4 O hO1 hO2
    split_ifs with h <;> push_cast <;> omega
  rw [h2] at h
  obtain ⟨k, hk⟩ := H5
  rw [hk] at h
  push_cast at h
  omega

end OD4.FiveQ
