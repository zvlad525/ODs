import OD3.Lattice.Basic

/-!
# The comparison of the powers of `p`

A step of the proof of the proposition on the types `(1_{8q+7}, t)` to `(1_{8q+9}, t)`, part (c).
`A i` are the numerators of the elementary divisors `γ_i`, and `T`, `T'` are (integer multiples
of) the Gram matrices of the two bases. From `A i * A l * T i l = t * 2^(e i + e l) * T' i l`
and `A i ∣ t * 2^m` we get, with `C` the set of the `i` with `2 v_p(A i) < v_p(t)` and
`v_p(t)` odd: `p ∣ T i l` for `i, l ∈ C`, and `p ∣ T' i l` for `i, l ∉ C`.
-/

namespace OD3

/-- `a = p^v a'` with `p ∤ a'`, where `v = v_p(a)`. -/
lemma int_split (p : ℕ) [hp : Fact p.Prime] (a : ℤ) (ha : a ≠ 0) :
    ∃ a' : ℤ, a = (p : ℤ) ^ padicValInt p a * a' ∧ ¬ (p : ℤ) ∣ a' := by
  set v := padicValInt p a with hv
  obtain ⟨a', ha'⟩ := padicValInt_dvd (p := p) a
  refine ⟨a', ha', fun h => ?_⟩
  have h1 : (p : ℤ) ^ (v + 1) ∣ a := by
    rw [pow_succ]
    conv_rhs => rw [ha']
    exact mul_dvd_mul_left _ h
  rw [padicValInt_dvd_iff] at h1
  rcases h1 with h0 | h1
  · exact ha h0
  · omega

lemma not_dvd_two_pow (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (m : ℕ) : ¬ (p : ℤ) ∣ 2 ^ m := by
  intro h
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
  have h2 : (p : ℤ) ∣ 2 := hpZ.dvd_of_dvd_pow h
  have : p ∣ 2 := by exact_mod_cast h2
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)

lemma zero_blocks {κ : Type*} [Fintype κ] (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (t : ℕ)
    (ht : 0 < t) (hβ : Odd (padicValNat p t)) (A : κ → ℤ) (hA : ∀ i, A i ≠ 0)
    (hAt : ∀ i, ∃ m : ℕ, A i ∣ (t : ℤ) * 2 ^ m) (T T' : κ → κ → ℤ) (e : κ → ℕ)
    (hrel : ∀ i l, A i * A l * T i l = t * 2 ^ (e i + e l) * T' i l) :
    (∀ i l, 2 * padicValInt p (A i) < padicValNat p t → 2 * padicValInt p (A l) < padicValNat p t →
      (p : ℤ) ∣ T i l) ∧
    (∀ i l, ¬ 2 * padicValInt p (A i) < padicValNat p t →
      ¬ 2 * padicValInt p (A l) < padicValNat p t → (p : ℤ) ∣ T' i l) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  set β := padicValNat p t with hβdef
  -- t = p^β t'
  have ht0 : (t : ℤ) ≠ 0 := by exact_mod_cast ht.ne'
  obtain ⟨t', htt', ht'p⟩ := int_split p (t : ℤ) ht0
  have hvt : padicValInt p (t : ℤ) = β := by simp [hβdef, padicValInt]
  rw [hvt] at htt'
  -- v_p(A i) ≤ β
  have hle : ∀ i, padicValInt p (A i) ≤ β := by
    intro i
    obtain ⟨m, hm⟩ := hAt i
    obtain ⟨a', ha', _⟩ := int_split p (A i) (hA i)
    have h1 : (p : ℤ) ^ padicValInt p (A i) ∣ (t : ℤ) * 2 ^ m :=
      dvd_trans ⟨a', ha'⟩ hm
    have h2 : (p : ℤ) ^ padicValInt p (A i) ∣ (t : ℤ) := by
      have hcop : IsCoprime ((p : ℤ) ^ padicValInt p (A i)) (2 ^ m) := by
        apply IsCoprime.pow
        rw [Prime.coprime_iff_not_dvd hpZ]
        exact fun h => not_dvd_two_pow p hp2 1 (by simpa using h)
      exact hcop.dvd_of_dvd_mul_right h1
    have := (padicValInt_dvd_iff (p := p) (padicValInt p (A i)) (t : ℤ)).1 h2
    rcases this with h0 | h3
    · exact absurd h0 ht0
    · rw [hvt] at h3; exact h3
  refine ⟨fun i l hi hl => ?_, fun i l hi hl => ?_⟩
  · obtain ⟨ai, hai, hai'⟩ := int_split p (A i) (hA i)
    obtain ⟨al, hal, hal'⟩ := int_split p (A l) (hA l)
    have h := hrel i l
    rw [hai, hal, htt'] at h
    set vi := padicValInt p (A i)
    set vl := padicValInt p (A l)
    have hsum : vi + vl < β := by omega
    -- cancel p^(vi+vl)
    have hsplit : (p : ℤ) ^ β = (p : ℤ) ^ (vi + vl) * (p : ℤ) ^ (β - (vi + vl)) := by
      rw [← pow_add, Nat.add_sub_cancel' hsum.le]
    have h' : (p : ℤ) ^ (vi + vl) * (ai * al * T i l) =
        (p : ℤ) ^ (vi + vl) * ((p : ℤ) ^ (β - (vi + vl)) * (t' * 2 ^ (e i + e l) * T' i l)) := by
      linear_combination h + (t' * 2 ^ (e i + e l) * T' i l) * hsplit
    have h'' := mul_left_cancel₀ (pow_ne_zero _ hp0) h'
    have hdvd : (p : ℤ) ∣ ai * al * T i l := by
      rw [h'']
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    rcases hpZ.dvd_or_dvd hdvd with h1 | h1
    · rcases hpZ.dvd_or_dvd h1 with h2 | h2
      · exact absurd h2 hai'
      · exact absurd h2 hal'
    · exact h1
  · obtain ⟨ai, hai, hai'⟩ := int_split p (A i) (hA i)
    obtain ⟨al, hal, hal'⟩ := int_split p (A l) (hA l)
    have h := hrel i l
    rw [hai, hal, htt'] at h
    set vi := padicValInt p (A i)
    set vl := padicValInt p (A l)
    obtain ⟨b, hb⟩ := hβ
    have hsum : β + 1 ≤ vi + vl := by omega
    have hsplit2 : (p : ℤ) ^ (vi + vl) = (p : ℤ) ^ β * (p : ℤ) ^ (vi + vl - β) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have h' : (p : ℤ) ^ β * ((p : ℤ) ^ (vi + vl - β) * (ai * al * T i l)) =
        (p : ℤ) ^ β * (t' * 2 ^ (e i + e l) * T' i l) := by
      linear_combination h - (ai * al * T i l) * hsplit2
    have h'' := mul_left_cancel₀ (pow_ne_zero _ hp0) h'
    have hdvd : (p : ℤ) ∣ t' * 2 ^ (e i + e l) * T' i l := by
      rw [← h'']
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    rcases hpZ.dvd_or_dvd hdvd with h1 | h1
    · rcases hpZ.dvd_or_dvd h1 with h2 | h2
      · exact absurd h2 ht'p
      · exact absurd h2 (not_dvd_two_pow p hp2 _)
    · exact h1

end OD3
