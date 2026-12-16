import OD2.LemmaW

/-!
# The count modulo 4, in abstract form

This is the end of the proof of the theorem on `OD(n;1,1,1,1,1,2,t)` with `n ≡ 8 (mod 16)`.
`Q` is the set of the orbits, `sz O` the size of the orbit `O`, `c O O'` the number of nonzero
entries of `C` in a row of `O` and the columns of `O'`. The hypotheses are the facts that the
geometric part provides:
* `H0`: every orbit has 8 or 16 elements (the orbit lemma, part (a));
* `H1`: `c(O,O') |O| = c(O',O) |O'|` (the orbit lemma, part (b));
* `H2`: the numbers `c(O,O')` of a row add up to `t` (the orbit lemma, part (b));
* `H3`: `C̄^2 = t I` read on the orbits: `Σ_{O'} c(O,O') c(O',O'') ≡ t [O = O''] (mod 2)`;
* `H4`: `c(O,O) ≤ 3` if `|O| = 8` (the orbit lemma, part (c));
* `H5`: the number of orbits `O` with 8 elements and `c(O,O) ≥ 2` is even (the pairing lemma);
* `H6`: the number of orbits with 8 elements is odd (the orbit lemma, part (a)).
-/

open Finset

namespace OD2

lemma two_dvd_sq_sub_self (x : ℤ) : (2 : ℤ) ∣ x * x - x := by
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨2 * k * k - k, by ring⟩
  · exact ⟨2 * k * k + k, by ring⟩

lemma two_dvd_mod_mul (a b : ℕ) :
    (2 : ℤ) ∣ ((a % 2 : ℕ) : ℤ) * ((b % 2 : ℕ) : ℤ) - (a : ℤ) * b := by
  have ha : (a : ℤ) = 2 * ((a / 2 : ℕ) : ℤ) + ((a % 2 : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod a 2).symm
  have hb : (b : ℤ) = 2 * ((b / 2 : ℕ) : ℤ) + ((b % 2 : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod b 2).symm
  rw [ha, hb]
  exact ⟨-(2 * ((a / 2 : ℕ) : ℤ) * ((b / 2 : ℕ) : ℤ) + ((a / 2 : ℕ) : ℤ) * ((b % 2 : ℕ) : ℤ) +
    ((a % 2 : ℕ) : ℤ) * ((b / 2 : ℕ) : ℤ)), by ring⟩

theorem count_main {β : Type*} [DecidableEq β] (Q : Finset β) (sz : β → ℕ) (c : β → β → ℕ)
    (t : ℕ)
    (H0 : ∀ O ∈ Q, sz O = 8 ∨ sz O = 16)
    (H1 : ∀ O ∈ Q, ∀ O' ∈ Q, sz O * c O O' = sz O' * c O' O)
    (H2 : ∀ O ∈ Q, ∑ O' ∈ Q, c O O' = t)
    (H3 : ∀ O ∈ Q, ∀ O'' ∈ Q,
      (2 : ℤ) ∣ (∑ O' ∈ Q, (c O O' : ℤ) * c O' O'') - (if O = O'' then (t : ℤ) else 0))
    (H4 : ∀ O ∈ Q, sz O = 8 → c O O ≤ 3)
    (H5 : Even (Q.filter fun O => sz O = 8 ∧ 2 ≤ c O O).card)
    (H6 : Odd (Q.filter fun O => sz O = 8).card) :
    t % 4 = 0 ∨ t % 4 = 1 := by
  classical
  -- the orbits with 8 and with 16 elements
  have h58 : Q.filter (fun O => sz O = 8 ∧ 2 ≤ c O O) =
      (Q.filter fun O => sz O = 8).filter (fun O => 2 ≤ c O O) := by
    rw [filter_filter]
  rw [h58] at H5
  set Q8 := Q.filter fun O => sz O = 8 with hQ8def
  set Q16 := Q.filter fun O => ¬ sz O = 8 with hQ16def
  have m8 : ∀ {O}, O ∈ Q8 → O ∈ Q ∧ sz O = 8 := fun h => mem_filter.mp h
  have m16 : ∀ {O}, O ∈ Q16 → O ∈ Q ∧ sz O = 16 := by
    intro O h
    obtain ⟨hQ, hne⟩ := mem_filter.mp h
    exact ⟨hQ, (H0 O hQ).resolve_left hne⟩
  have hsplit : ∀ f : β → ℤ, ∑ O ∈ Q, f O = ∑ O ∈ Q8, f O + ∑ O ∈ Q16, f O :=
    fun f => (sum_filter_add_sum_filter_not Q _ f).symm
  have sym8 : ∀ {O O'}, O ∈ Q8 → O' ∈ Q8 → c O O' = c O' O := by
    intro O O' h h'
    have := H1 O (m8 h).1 O' (m8 h').1
    rw [(m8 h).2, (m8 h').2] at this
    omega
  have two816 : ∀ {O O'}, O ∈ Q8 → O' ∈ Q16 → c O O' = 2 * c O' O := by
    intro O O' h h'
    have := H1 O (m8 h).1 O' (m16 h').1
    rw [(m8 h).2, (m16 h').2] at this
    omega
  have sym16 : ∀ {O O'}, O ∈ Q16 → O' ∈ Q16 → c O O' = c O' O := by
    intro O O' h h'
    have := H1 O (m16 h).1 O' (m16 h').1
    rw [(m16 h).2, (m16 h').2] at this
    omega
  -- Φ^2 = t I modulo 2 (Φ is c modulo 2 on the orbits with 8 elements)
  have hPhi : ∀ O ∈ Q8, ∀ O'' ∈ Q8,
      (2 : ℤ) ∣ (∑ O' ∈ Q8, (c O O' : ℤ) * c O' O'') - (if O = O'' then (t : ℤ) else 0) := by
    intro O hO O'' hO''
    have h := H3 O (m8 hO).1 O'' (m8 hO'').1
    rw [hsplit] at h
    have h16 : (2 : ℤ) ∣ ∑ O' ∈ Q16, (c O O' : ℤ) * c O' O'' := by
      refine dvd_sum fun O' hO' => ?_
      rw [two816 hO hO']
      exact ⟨(c O' O : ℤ) * c O' O'', by push_cast; ring⟩
    have := dvd_sub h h16
    convert this using 1 <;> first | rfl | ring
  -- a row of an orbit with 16 elements has an even number of nonzero entries in the columns
  -- of the orbits with 8 elements (the matrix Ψ over `F_2` with the entries `c(O,O') mod 2`,
  -- `|O| = 16`, `|O'| = 8`, has an even number of ones)
  have hrow16 : ∀ O ∈ Q16, (2 : ℤ) ∣ ∑ O' ∈ Q8, (c O O' : ℤ) := by
    intro O hO
    have h := H3 O (m16 hO).1 O (m16 hO).1
    rw [if_pos rfl, hsplit] at h
    have h8 : (2 : ℤ) ∣ ∑ O' ∈ Q8, (c O O' : ℤ) * c O' O := by
      refine dvd_sum fun O' hO' => ?_
      rw [two816 hO' hO]
      exact ⟨(c O O' : ℤ) * c O O', by push_cast; ring⟩
    have h16 : (2 : ℤ) ∣ ∑ O' ∈ Q16, (c O O' : ℤ) * c O' O - ∑ O' ∈ Q16, (c O O' : ℤ) := by
      rw [← sum_sub_distrib]
      refine dvd_sum fun O' hO' => ?_
      rw [sym16 hO' hO]
      exact two_dvd_sq_sub_self _
    have hrow : ∑ O' ∈ Q, (c O O' : ℤ) = t := by exact_mod_cast H2 O (m16 hO).1
    rw [hsplit] at hrow
    have := dvd_sub (dvd_sub h h8) h16
    have e : ∑ O' ∈ Q8, (c O O' : ℤ) * c O' O + ∑ O' ∈ Q16, (c O O' : ℤ) * c O' O - t -
        ∑ O' ∈ Q8, (c O O' : ℤ) * c O' O -
        (∑ O' ∈ Q16, (c O O' : ℤ) * c O' O - ∑ O' ∈ Q16, (c O O' : ℤ)) =
        -∑ O' ∈ Q8, (c O O' : ℤ) := by linarith
    rw [e] at this
    exact (dvd_neg).mp this
  -- t α = S88 + S816
  have hT : (t : ℤ) * Q8.card = ∑ O ∈ Q8, ∑ O' ∈ Q8, (c O O' : ℤ) +
      ∑ O ∈ Q8, ∑ O' ∈ Q16, (c O O' : ℤ) := by
    rw [← sum_add_distrib]
    have : ∀ O ∈ Q8, ∑ O' ∈ Q8, (c O O' : ℤ) + ∑ O' ∈ Q16, (c O O' : ℤ) = t := by
      intro O hO; rw [← hsplit]; exact_mod_cast H2 O (m8 hO).1
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]; ring
  -- S816 ≡ 0 (mod 4)
  have hS816 : (4 : ℤ) ∣ ∑ O ∈ Q8, ∑ O' ∈ Q16, (c O O' : ℤ) := by
    have : ∑ O ∈ Q8, ∑ O' ∈ Q16, (c O O' : ℤ) = 2 * ∑ O' ∈ Q16, ∑ O ∈ Q8, (c O' O : ℤ) := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun O' hO' => ?_
      rw [mul_sum]
      refine sum_congr rfl fun O hO => ?_
      rw [two816 hO hO']; push_cast; ring
    rw [this]
    obtain ⟨q, hq⟩ : (2 : ℤ) ∣ ∑ O' ∈ Q16, ∑ O ∈ Q8, (c O' O : ℤ) :=
      dvd_sum fun O' hO' => hrow16 O' hO'
    exact ⟨q, by rw [hq]; ring⟩
  -- S88 ≡ (number of ones of Φ) (mod 4)
  have hS88 : (4 : ℤ) ∣ ∑ O ∈ Q8, ∑ O' ∈ Q8, (c O O' : ℤ) -
      ∑ O ∈ Q8, ∑ O' ∈ Q8, ((c O O' % 2 : ℕ) : ℤ) := by
    have hdec : ∑ O ∈ Q8, ∑ O' ∈ Q8, (c O O' : ℤ) -
        ∑ O ∈ Q8, ∑ O' ∈ Q8, ((c O O' % 2 : ℕ) : ℤ) =
        2 * ∑ O ∈ Q8, ∑ O' ∈ Q8, ((c O O' / 2 : ℕ) : ℤ) := by
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun O _ => ?_
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun O' _ => ?_
      have := Nat.div_add_mod (c O O') 2
      push_cast
      omega
    rw [hdec]
    have hsymh : ∀ O ∈ Q8, ∀ O' ∈ Q8, ((c O O' / 2 : ℕ) : ℤ) = ((c O' O / 2 : ℕ) : ℤ) := by
      intro O hO O' hO'; rw [sym8 hO hO']
    have h1 := two_dvd_sum_sub_diag Q8 (fun O O' => ((c O O' / 2 : ℕ) : ℤ)) hsymh
    have h2 : ∑ O ∈ Q8, ((c O O / 2 : ℕ) : ℤ) =
        ((Q8.filter fun O => 2 ≤ c O O).card : ℤ) := by
      rw [natCast_card_filter]
      refine sum_congr rfl fun O hO => ?_
      have := H4 O (m8 hO).1 (m8 hO).2
      split_ifs with h <;> push_cast <;> omega
    rw [h2] at h1
    obtain ⟨k, hk⟩ := H5
    have h3 : (2 : ℤ) ∣ ∑ O ∈ Q8, ∑ O' ∈ Q8, ((c O O' / 2 : ℕ) : ℤ) := by
      obtain ⟨q, hq⟩ := h1
      refine ⟨q + k, ?_⟩
      have : (((Q8.filter fun O => 2 ≤ c O O).card : ℕ) : ℤ) = k + k := by exact_mod_cast hk
      rw [this] at hq
      linarith
    obtain ⟨q, hq⟩ := h3
    exact ⟨q, by rw [hq]; ring⟩
  -- Lemma W: the number of ones of Φ is t α (mod 4) when t is even or odd
  have hW : (4 : ℤ) ∣ ∑ O ∈ Q8, ∑ O' ∈ Q8, ((c O O' % 2 : ℕ) : ℤ) -
      ((t % 2 : ℕ) : ℤ) * Q8.card := by
    apply lemmaW Q8 (fun O O' => ((c O O' % 2 : ℕ) : ℤ)) ((t % 2 : ℕ) : ℤ)
    · intro i _ j _; push_cast; omega
    · intro i hi j hj; rw [sym8 hi hj]
    · intro i hi j hj hij
      have h := hPhi i hi j hj
      rw [if_neg hij, sub_zero] at h
      have h' : (2 : ℤ) ∣ ∑ k ∈ Q8, ((c i k % 2 : ℕ) : ℤ) * ((c k j % 2 : ℕ) : ℤ) -
          ∑ k ∈ Q8, (c i k : ℤ) * c k j := by
        rw [← sum_sub_distrib]; exact dvd_sum fun k _ => two_dvd_mod_mul _ _
      have := dvd_add h' h
      simpa using this
    · intro i hi
      have h := hPhi i hi i hi
      rw [if_pos rfl] at h
      have h' : (2 : ℤ) ∣ ∑ k ∈ Q8, ((c i k % 2 : ℕ) : ℤ) * ((c k i % 2 : ℕ) : ℤ) -
          ∑ k ∈ Q8, (c i k : ℤ) * c k i := by
        rw [← sum_sub_distrib]; exact dvd_sum fun k _ => two_dvd_mod_mul _ _
      have ht : (2 : ℤ) ∣ (t : ℤ) - ((t % 2 : ℕ) : ℤ) :=
        ⟨((t / 2 : ℕ) : ℤ), by push_cast; omega⟩
      have := dvd_add (dvd_add h' h) ht
      convert this using 1 <;> first | rfl | ring
    · push_cast; omega
  -- combine
  have hfin : (4 : ℤ) ∣ ((t : ℤ) - ((t % 2 : ℕ) : ℤ)) * Q8.card := by
    have e1 : ((t : ℤ) - ((t % 2 : ℕ) : ℤ)) * Q8.card =
        (∑ O ∈ Q8, ∑ O' ∈ Q8, (c O O' : ℤ) - ∑ O ∈ Q8, ∑ O' ∈ Q8, ((c O O' % 2 : ℕ) : ℤ)) +
        ∑ O ∈ Q8, ∑ O' ∈ Q16, (c O O' : ℤ) +
        (∑ O ∈ Q8, ∑ O' ∈ Q8, ((c O O' % 2 : ℕ) : ℤ) - ((t % 2 : ℕ) : ℤ) * Q8.card) := by
      rw [sub_mul, hT]; ring
    rw [e1]
    exact dvd_add (dvd_add hS88 hS816) hW
  obtain ⟨m, hm⟩ := H6
  have hα : ((Q8.card : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
  have hu : (t : ℤ) - ((t % 2 : ℕ) : ℤ) = 2 * ((t / 2 : ℕ) : ℤ) := by push_cast; omega
  rw [hα, hu] at hfin
  have e2 : 2 * ((t / 2 : ℕ) : ℤ) * (2 * (m : ℤ) + 1) =
      4 * (((t / 2 : ℕ) : ℤ) * m) + 2 * ((t / 2 : ℕ) : ℤ) := by ring
  rw [e2] at hfin
  have h4 : (4 : ℤ) ∣ 2 * ((t / 2 : ℕ) : ℤ) := by
    have := dvd_sub hfin (dvd_mul_right 4 (((t / 2 : ℕ) : ℤ) * m))
    simpa using this
  have : (4 : ℤ) ∣ 2 * ((t : ℤ) / 2) := by exact_mod_cast h4
  omega

end OD2
