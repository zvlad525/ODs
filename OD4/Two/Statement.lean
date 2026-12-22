import OD4.Pairs.Statement
import OD4.Ratio.Statement
import OD4.Weak.Statement2
import OD4.Two.Arith
import OD4.Two.Table1519

/-!
# Orthogonal designs `OD(4n; s₁, s₂)` in all large orders

`theorem_A`: `s₁ = g a m²`, `s₂ = g b k²` where one of `a`, `b` is `1, 2, 3, 5` or `6` and `a b` is
a sum of three squares.
`theorem_B`: `s₁ s₂` is of the form `x² + y²` or `x² + 2y²`.
`od_11_23`, `od_15_19`: two examples.
-/

open Matrix OD3.Statement OD4.Weak OD4.Pairs

namespace OD4.Two

/-- One variable of a design of four variables is kept, the other three are made equal. -/
lemma merge_three {n : ℕ} (t : Fin 4 → ℕ) (i0 : Fin 4) (h : OD4.HasOD n t) (A B : ℕ)
    (hA : t i0 = A) (hB : ∑ j, (if j = i0 then 0 else t j) = B) : OD4.HasOD n ![A, B] := by
  refine h.of_contains ⟨fun j => if j = i0 then some 0 else some 1, fun i => ?_⟩
  have e0 : ∀ j, (if (if j = i0 then some (0 : Fin 2) else some 1) = some 0 then t j else 0)
      = if j = i0 then t j else 0 := by
    intro j
    by_cases h : j = i0 <;> simp [h]
  have e1 : ∀ j, (if (if j = i0 then some (0 : Fin 2) else some 1) = some 1 then t j else 0)
      = if j = i0 then 0 else t j := by
    intro j
    by_cases h : j = i0 <;> simp [h]
  fin_cases i
  · show A = ∑ j, if (if j = i0 then some (0 : Fin 2) else some 1) = some 0 then t j else 0
    simp only [e0, Finset.sum_ite_eq', Finset.mem_univ, if_true, hA]
  · show B = ∑ j, if (if j = i0 then some (0 : Fin 2) else some 1) = some 1 then t j else 0
    simp only [e1, hB]

/-- The special weight first. -/
lemma theorem_A_first (g a b m k : ℕ) (ha : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 6)
    (h : ∃ x y z : ℕ, a * b = x ^ 2 + y ^ 2 + z ^ 2) :
    ∃ N, ∀ n, N ≤ n → OD4.HasOD (4 * n) ![g * a * m ^ 2, g * b * k ^ 2] := by
  obtain ⟨x, y, z, h⟩ := h
  have hz : (a : ℤ) * (b : ℤ) = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 := by exact_mod_cast h
  -- the two cases with a weak solution of type `(3, 6, 1, 2)`
  have h36 : ∀ w x' y' z' : ℕ, ∃ N, ∀ n, N ≤ n →
      OD4.HasOD (4 * n) ![3 * g * w ^ 2, 6 * g * x' ^ 2, g * y' ^ 2, 2 * g * z' ^ 2] := by
    intro w x' y' z'
    have hW := times_squares (OD4.Weak.closure (OD4.Ratio.weak_ratio2 1 1 1 0) g) ![w, x', y', z']
    have key : (fun i => g * (![1 ^ 2 + 2 * 1 ^ 2, 2 * (1 ^ 2 + 2 * 1 ^ 2), 1 ^ 2 + 2 * 0 ^ 2,
          2 * (1 ^ 2 + 2 * 0 ^ 2)] : Fin 4 → ℕ) i * (![w, x', y', z'] : Fin 4 → ℕ) i ^ 2)
        = ![3 * g * w ^ 2, 6 * g * x' ^ 2, g * y' ^ 2, 2 * g * z' ^ 2] := by
      funext i
      fin_cases i
      · exact show g * (1 ^ 2 + 2 * 1 ^ 2) * w ^ 2 = 3 * g * w ^ 2 by ring
      · exact show g * (2 * (1 ^ 2 + 2 * 1 ^ 2)) * x' ^ 2 = 6 * g * x' ^ 2 by ring
      · exact show g * (1 ^ 2 + 2 * 0 ^ 2) * y' ^ 2 = g * y' ^ 2 by ring
      · exact show g * (2 * (1 ^ 2 + 2 * 0 ^ 2)) * z' ^ 2 = 2 * g * z' ^ 2 by ring
    rw [key] at hW
    exact weak_large hW
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · -- `b = p² + q² + r²`
    have hb : b = x ^ 2 + y ^ 2 + z ^ 2 := by rw [← h, one_mul]
    obtain ⟨N, hN⟩ := pair_explicit g 1 1 m (k * x) (k * y) (k * z) ⟨1, 0, rfl⟩ ⟨1, 0, rfl⟩
    refine ⟨N, fun n hn => merge_three _ 0 (hN n hn) _ _ ?_ ?_⟩
    · rfl
    · rw [Fin.sum_univ_four, hb]
      show 0 + g * 1 * (k * x) ^ 2 + g * 1 * (k * y) ^ 2 + g * 1 * (k * z) ^ 2 = _
      ring
  · -- `b = 2p² + q² + r²`
    obtain ⟨p, q, r, hb⟩ := form2 b x y z (by exact_mod_cast hz)
    obtain ⟨N, hN⟩ := pair_explicit g 2 1 m (k * p) (k * q) (k * r) ⟨1, 1, rfl⟩ ⟨1, 0, rfl⟩
    refine ⟨N, fun n hn => merge_three _ 0 (hN n hn) _ _ ?_ ?_⟩
    · rfl
    · rw [Fin.sum_univ_four, hb]
      show 0 + g * 2 * (k * p) ^ 2 + g * 1 * (k * q) ^ 2 + g * 1 * (k * r) ^ 2 = _
      ring
  · -- `b = 2m'² + 6n'² + s²`
    obtain ⟨p, q, r, hb⟩ := form3 b x y z (by exact_mod_cast hz)
    obtain ⟨N, hN⟩ := h36 m (k * q) (k * r) (k * p)
    refine ⟨N, fun n hn => merge_three _ 0 (hN n hn) _ _ ?_ ?_⟩
    · exact show 3 * g * m ^ 2 = g * 3 * m ^ 2 by ring
    · rw [Fin.sum_univ_four, hb]
      show 0 + 6 * g * (k * q) ^ 2 + g * (k * r) ^ 2 + 2 * g * (k * p) ^ 2 = _
      ring
  · -- `b = 5p² + q² + r²`
    obtain ⟨p, q, r, hb⟩ := form5 b x y z (by exact_mod_cast hz)
    obtain ⟨N, hN⟩ := pair_explicit g 5 1 m (k * p) (k * q) (k * r) ⟨2, 1, rfl⟩ ⟨1, 0, rfl⟩
    refine ⟨N, fun n hn => merge_three _ 0 (hN n hn) _ _ ?_ ?_⟩
    · rfl
    · rw [Fin.sum_univ_four, hb]
      show 0 + g * 5 * (k * p) ^ 2 + g * 1 * (k * q) ^ 2 + g * 1 * (k * r) ^ 2 = _
      ring
  · -- `b = 3p² + 2m'² + s²`
    obtain ⟨p, q, r, hb⟩ := form6 b x y z (by exact_mod_cast hz)
    obtain ⟨N, hN⟩ := h36 (k * p) m (k * r) (k * q)
    refine ⟨N, fun n hn => merge_three _ 1 (hN n hn) _ _ ?_ ?_⟩
    · exact show 6 * g * m ^ 2 = g * 6 * m ^ 2 by ring
    · rw [Fin.sum_univ_four, hb]
      show 3 * g * (k * p) ^ 2 + 0 + g * (k * r) ^ 2 + 2 * g * (k * q) ^ 2 = _
      ring

/-- **Theorem A.** If one of `a`, `b` is `1, 2, 3, 5` or `6` and `a b` is a sum of three squares,
then an `OD(4n; g a m², g b k²)` exists for all large `n`. (No coprimality, squarefreeness or
positivity is needed.) -/
theorem theorem_A (g a b m k : ℕ)
    (hab : (a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 6) ∨ (b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 5 ∨ b = 6))
    (h : ∃ x y z : ℕ, a * b = x ^ 2 + y ^ 2 + z ^ 2) :
    ∃ N, ∀ n, N ≤ n → OD4.HasOD (4 * n) ![g * a * m ^ 2, g * b * k ^ 2] := by
  rcases hab with ha | hb
  · exact theorem_A_first g a b m k ha h
  · obtain ⟨N, hN⟩ := theorem_A_first g b a k m hb (by rw [mul_comm]; exact h)
    refine ⟨N, fun n hn => ?_⟩
    have h' := (hN n hn).comp (Equiv.swap (0 : Fin 2) 1) (Equiv.injective _)
    have e : (![g * b * k ^ 2, g * a * m ^ 2] : Fin 2 → ℕ) ∘ (Equiv.swap (0 : Fin 2) 1)
        = ![g * a * m ^ 2, g * b * k ^ 2] := by
      funext i
      fin_cases i <;> rfl
    rwa [e] at h'

/-- **Theorem B.** If `s₁ s₂` is of the form `x² + y²` or `x² + 2y²`, then an `OD(4n; s₁, s₂)`
exists for all large `n`. -/
theorem theorem_B (s1 s2 : ℕ) (h1 : 0 < s1) (h2 : 0 < s2)
    (h : (∃ x y : ℕ, s1 * s2 = x ^ 2 + y ^ 2) ∨ (∃ x y : ℕ, s1 * s2 = x ^ 2 + 2 * y ^ 2)) :
    ∃ N, ∀ n, N ≤ n → OD4.HasOD (4 * n) ![s1, s2] := by
  obtain ⟨g, a, b, m1, m2, hd, sfa, sfb, sfab, e1, e2⟩ := two_parts s1 s2 h1 h2
  have prod : s1 * s2 = a * b * (g * m1 * m2) ^ 2 := by rw [e1, e2]; ring
  rcases h with ⟨x, y, h⟩ | ⟨x, y, h⟩
  · have eq : ((a * b : ℕ) : ℤ) * ((g * m1 * m2 : ℕ) : ℤ) ^ 2
        = (x : ℤ) ^ 2 + ((1 : ℕ) : ℤ) * (y : ℤ) ^ 2 := by
      rw [prod] at h
      rw [Nat.cast_one, one_mul]
      exact_mod_cast h
    have no : ∀ q, q.Prime → q % 4 = 3 → ¬ q ∣ a * b := by
      intro q hq h3 hqab
      haveI := Fact.mk hq
      refine no_form q (a * b) 1 hq sfab hqab (fun u v huv => ?_) _ hd _ _ eq
      rw [Nat.cast_one, one_mul] at huv
      exact two_sq_dvd h3 u v huv
    have ra := two_sq_of_primes a fun q hq h3 hqa => no q hq h3 (hqa.mul_right _)
    have rb := two_sq_of_primes b fun q hq h3 hqb => no q hq h3 (hqb.mul_left _)
    obtain ⟨N, hN⟩ := pair_explicit g a b m1 0 m2 0 ra rb
    refine ⟨N, fun n hn => ?_⟩
    have h' := (hN n hn).comp (![0, 2] : Fin 2 → Fin 4) (by decide)
    have e : (![g * a * m1 ^ 2, g * a * 0 ^ 2, g * b * m2 ^ 2, g * b * 0 ^ 2] : Fin 4 → ℕ)
        ∘ (![0, 2] : Fin 2 → Fin 4) = ![s1, s2] := by
      funext i
      fin_cases i
      · exact e1.symm
      · exact e2.symm
    rwa [e] at h'
  · have eq : ((a * b : ℕ) : ℤ) * ((g * m1 * m2 : ℕ) : ℤ) ^ 2
        = (x : ℤ) ^ 2 + ((2 : ℕ) : ℤ) * (y : ℤ) ^ 2 := by
      rw [prod] at h
      exact_mod_cast h
    have no : ∀ q, q.Prime → q ∣ a * b → q ≠ 2 → q % 8 = 1 ∨ q % 8 = 3 := by
      intro q hq hqab hq2
      haveI := Fact.mk hq
      have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
      by_contra hc
      have h8 : q % 8 = 5 ∨ q % 8 = 7 := by omega
      refine no_form q (a * b) 2 hq sfab hqab (fun u v huv => ?_) _ hd _ _ eq
      have := OD4.Ratio.two_dvd_of h8 v u (by rw [add_comm]; exact_mod_cast huv)
      exact ⟨this.2, this.1⟩
    obtain ⟨i, u, v, ha⟩ := one_or_two a sfa fun q hq hqa => no q hq (hqa.mul_right _)
    obtain ⟨j, u', v', hb⟩ := one_or_two b sfb fun q hq hqb => no q hq (hqb.mul_left _)
    have hW := times_squares (OD4.Weak.closure (OD4.Ratio.weak_ratio2 u v u' v') g)
      ![m1, m1, m2, m2]
    obtain ⟨N, hN⟩ := weak_large hW
    refine ⟨N, fun n hn => ?_⟩
    have inj : ∀ i j : Fin 2,
        Function.Injective (![Fin.castAdd 2 i, Fin.natAdd 2 j] : Fin 2 → Fin 4) := by decide
    have h' := (hN n hn).comp _ (inj i j)
    have e : (fun t => g * (![u ^ 2 + 2 * v ^ 2, 2 * (u ^ 2 + 2 * v ^ 2), u' ^ 2 + 2 * v' ^ 2,
          2 * (u' ^ 2 + 2 * v' ^ 2)] : Fin 4 → ℕ) t * (![m1, m1, m2, m2] : Fin 4 → ℕ) t ^ 2)
        ∘ (![Fin.castAdd 2 i, Fin.natAdd 2 j] : Fin 2 → Fin 4) = ![s1, s2] := by
      funext t
      fin_cases t
      · show _ = s1
        rw [e1, ha]
        fin_cases i
        · exact show g * (u ^ 2 + 2 * v ^ 2) * m1 ^ 2 = g * (1 * (u ^ 2 + 2 * v ^ 2)) * m1 ^ 2 by
            ring
        · rfl
      · show _ = s2
        rw [e2, hb]
        fin_cases j
        · exact show g * (u' ^ 2 + 2 * v' ^ 2) * m2 ^ 2
              = g * (1 * (u' ^ 2 + 2 * v' ^ 2)) * m2 ^ 2 by ring
        · rfl
    rwa [e] at h'

/-! ## Two examples -/

/-- `(11, 23)` from a design of type `(1, 2, 11, 22)`: `23 = 1 + 22`. -/
theorem od_11_23 : ∃ N, ∀ n, N ≤ n → OD4.HasOD (4 * n) ![11, 23] := by
  obtain ⟨N, hN⟩ := weak_large weak_1_2_11_22
  exact ⟨N, fun n hn => (hN n hn).of_contains ⟨![some 1, none, some 0, some 1], by decide⟩⟩

theorem od36_11_23 : OD4.HasOD 36 ![11, 23] :=
  od36_1_2_11_22.of_contains ⟨![some 1, none, some 0, some 1], by decide⟩

/-- An `OD(36; 15, 19)`. -/
theorem od36_15_19 : OD4.HasOD 36 ![15, 19] := by
  have h := weak_design sol1519
  rw [ZMod.card] at h
  have h' := h.comp (![0, 1] : Fin 2 → Fin 4) (by decide)
  have e : (![15, 19, 0, 0] : Fin 4 → ℕ) ∘ (![0, 1] : Fin 2 → Fin 4) = ![15, 19] := by
    funext i
    fin_cases i <;> rfl
  rwa [e] at h'

/-- `(15, 19)` in all large orders. -/
theorem od_15_19 : ∃ N, ∀ n, N ≤ n → OD4.HasOD (4 * n) ![15, 19] := by
  obtain ⟨N, hN⟩ := weak_large (s := ![15, 19, 0, 0])
    ⟨ZMod 9, inferInstance, inferInstance, by decide, ⟨sol1519⟩⟩
  refine ⟨N, fun n hn => ?_⟩
  have h' := (hN n hn).comp (![0, 1] : Fin 2 → Fin 4) (by decide)
  have e : (![15, 19, 0, 0] : Fin 4 → ℕ) ∘ (![0, 1] : Fin 2 → Fin 4) = ![15, 19] := by
    funext i
    fin_cases i <;> rfl
  rwa [e] at h'

/-- The hypotheses of Theorem A can be met: the type `(3, 7)`, `3 · 7 = 4² + 2² + 1²`. -/
example : ∃ N, ∀ n, N ≤ n → OD4.HasOD (4 * n) ![3, 7] := by
  simpa using theorem_A 1 3 7 1 1 (Or.inl (by omega)) ⟨4, 2, 1, by norm_num⟩

end OD4.Two
