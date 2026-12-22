import OD4.Weak.Statement2
import OD4.Ratio.Table15630
import OD4.Ratio.TableFam23

/-!
# The types with the squarefree parts of `(1, 5, 6, 30)` and `(2, 3, 10, 15)`, and the family `(2N, 3N, 2, 3)`

`weak_1_5_6_30`: a weak solution of type `(1, 5, 6, 30)` over `Z_13`.
`eades_two_families`: the conjecture for `a = 2` for every type whose squarefree parts are, in some
order, those of `g (1, 5, 6, 30)` or of `g (2, 3, 10, 15)`, for every `g > 0`.
`weak_family_2_3`, `theorem_family_2_3`: the family `(2N, 3N, 2, 3)` with `N = 2x² + 3y²`.
-/

open Matrix OD3.Statement OD4.Weak OD4.Pairs

namespace OD4.Ratio

/-! ## The type `(1, 5, 6, 30)` -/

theorem weak_1_5_6_30 : HasWeak ![1, 5, 6, 30] :=
  ⟨ZMod 13, inferInstance, inferInstance, by decide, ⟨sol15630⟩⟩

/-- An `OD(52; 1, 5, 6, 30)`. -/
theorem od52_1_5_6_30 : HasOD 52 ![1, 5, 6, 30] := by
  have h := weak_design sol15630
  rwa [ZMod.card] at h

/-- All types `(g m₁², 5g m₂², 6g m₃², 30g m₄²)`. -/
theorem theorem_1_5_6_30 (g m1 m2 m3 m4 : ℕ) : ∃ N, ∀ n, N ≤ n →
    HasOD (4 * n) ![g * m1 ^ 2, 5 * g * m2 ^ 2, 6 * g * m3 ^ 2, 30 * g * m4 ^ 2] := by
  have hW := times_squares (OD4.Weak.closure weak_1_5_6_30 g) ![m1, m2, m3, m4]
  have key : (fun i => g * (![1, 5, 6, 30] : Fin 4 → ℕ) i * (![m1, m2, m3, m4] : Fin 4 → ℕ) i ^ 2)
      = ![g * m1 ^ 2, 5 * g * m2 ^ 2, 6 * g * m3 ^ 2, 30 * g * m4 ^ 2] := by
    funext i
    fin_cases i
    · exact show g * 1 * m1 ^ 2 = g * m1 ^ 2 by ring
    · exact show g * 5 * m2 ^ 2 = 5 * g * m2 ^ 2 by ring
    · exact show g * 6 * m3 ^ 2 = 6 * g * m3 ^ 2 by ring
    · exact show g * 30 * m4 ^ 2 = 30 * g * m4 ^ 2 by ring
  rw [key] at hW
  exact weak_large hW

/-! ## The two families of squarefree parts -/

/-- Multiplication by a divisor of `30` permutes, up to squares, within the two quadruples. -/
lemma multiply30 (c : Fin 4 → ℕ) (hc : c = ![1, 5, 6, 30] ∨ c = ![2, 3, 10, 15])
    (e : ℕ) (he : e ∣ 30) :
    ∃ (b : Fin 4 → ℕ) (π : Fin 4 → Fin 4) (k : Fin 4 → ℕ),
      (b = ![1, 5, 6, 30] ∨ b = ![2, 3, 10, 15]) ∧ Function.Bijective π ∧
      ∀ i, 0 < k i ∧ e * c i = b (π i) * k i ^ 2 := by
  have h30 : e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 5 ∨ e = 6 ∨ e = 10 ∨ e = 15 ∨ e = 30 := by
    have := Nat.le_of_dvd (by norm_num) he
    interval_cases e <;> revert he <;> decide
  rcases hc with rfl | rfl
  · rcases h30 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨![1, 5, 6, 30], ![0, 1, 2, 3], ![1, 1, 1, 1], Or.inl rfl, by decide, by decide⟩
    · exact ⟨![2, 3, 10, 15], ![0, 2, 1, 3], ![1, 1, 2, 2], Or.inr rfl, by decide, by decide⟩
    · exact ⟨![2, 3, 10, 15], ![1, 3, 0, 2], ![1, 1, 3, 3], Or.inr rfl, by decide, by decide⟩
    · exact ⟨![1, 5, 6, 30], ![1, 0, 3, 2], ![1, 5, 1, 5], Or.inl rfl, by decide, by decide⟩
    · exact ⟨![1, 5, 6, 30], ![2, 3, 0, 1], ![1, 1, 6, 6], Or.inl rfl, by decide, by decide⟩
    · exact ⟨![2, 3, 10, 15], ![2, 0, 3, 1], ![1, 5, 2, 10], Or.inr rfl, by decide, by decide⟩
    · exact ⟨![2, 3, 10, 15], ![3, 1, 2, 0], ![1, 5, 3, 15], Or.inr rfl, by decide, by decide⟩
    · exact ⟨![1, 5, 6, 30], ![3, 2, 1, 0], ![1, 5, 6, 30], Or.inl rfl, by decide, by decide⟩
  · rcases h30 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨![2, 3, 10, 15], ![0, 1, 2, 3], ![1, 1, 1, 1], Or.inr rfl, by decide, by decide⟩
    · exact ⟨![1, 5, 6, 30], ![0, 2, 1, 3], ![2, 1, 2, 1], Or.inl rfl, by decide, by decide⟩
    · exact ⟨![1, 5, 6, 30], ![2, 0, 3, 1], ![1, 3, 1, 3], Or.inl rfl, by decide, by decide⟩
    · exact ⟨![2, 3, 10, 15], ![2, 3, 0, 1], ![1, 1, 5, 5], Or.inr rfl, by decide, by decide⟩
    · exact ⟨![2, 3, 10, 15], ![1, 0, 3, 2], ![2, 3, 2, 3], Or.inr rfl, by decide, by decide⟩
    · exact ⟨![1, 5, 6, 30], ![1, 3, 0, 2], ![2, 1, 10, 5], Or.inl rfl, by decide, by decide⟩
    · exact ⟨![1, 5, 6, 30], ![3, 1, 2, 0], ![1, 3, 5, 15], Or.inl rfl, by decide, by decide⟩
    · exact ⟨![2, 3, 10, 15], ![3, 2, 1, 0], ![2, 3, 10, 15], Or.inr rfl, by decide, by decide⟩

lemma squarefree_30 : Squarefree 30 := by
  rw [show (30 : ℕ) = 2 * 3 * 5 from rfl, Nat.squarefree_mul (by decide),
    Nat.squarefree_mul (by decide)]
  exact ⟨⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩, Nat.prime_five.squarefree⟩

/-- **The conjecture for `a = 2` for both families.** Every type whose squarefree parts are, in some
order, those of `g (1, 5, 6, 30)` or of `g (2, 3, 10, 15)`, for any `g > 0`. -/
theorem eades_two_families (c : Fin 4 → ℕ) (hc : c = ![1, 5, 6, 30] ∨ c = ![2, 3, 10, 15])
    (g : ℕ) (hg : 0 < g) (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) (σ : Equiv.Perm (Fin 4))
    (h : ∀ i, IsSquare (s (σ i) * (g * c i))) :
    ∃ K, ∀ k, K ≤ k → ∃ M : Fin 4 → Matrix (Fin (2 ^ 2 * k)) (Fin (2 ^ 2 * k)) ℤ,
      IsOD (2 ^ 2 * k) 4 s M := by
  -- `g = m² e g1` with `e ∣ 30` and `g1` prime to `30`
  obtain ⟨g0, m, hg0, hm, hgm, hsf⟩ := Nat.sq_mul_squarefree_of_pos hg
  set e := Nat.gcd g0 30 with he
  obtain ⟨g1, hg1⟩ : e ∣ g0 := Nat.gcd_dvd_left _ _
  have he30 : e ∣ 30 := Nat.gcd_dvd_right _ _
  have hg1pos : 0 < g1 := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hg1; omega
  have cop30 : Nat.Coprime g1 30 := by
    refine Nat.coprime_of_dvd fun r hr h1 h6 => ?_
    have hr0 : r ∣ g0 := by rw [hg1]; exact h1.mul_left _
    have hre : r ∣ e := Nat.dvd_gcd hr0 h6
    have : r * r ∣ g0 := by
      have h := Nat.mul_dvd_mul hre h1
      rwa [← hg1] at h
    exact hr.not_isUnit (hsf r this)
  obtain ⟨b, π, k, hb, hπ, hk⟩ := multiply30 c hc e he30
  have bdvd : ∀ i, b i ∣ 30 := by
    intro i
    rcases hb with rfl | rfl <;> fin_cases i <;> decide
  have bW : HasWeak b := by
    rcases hb with rfl | rfl
    · exact weak_1_5_6_30
    · exact weak_2_3_10_15
  set P : Equiv.Perm (Fin 4) := Equiv.ofBijective π hπ with hP
  refine eades_two_coset b (fun i => squarefree_30.squarefree_of_dvd (bdvd i)) bW 1 (Equiv.refl _)
    (fun i => ⟨1, one_pos, by simp⟩) g1 hg1pos (fun i => ?_) s hs (P.symm.trans σ) (fun j => ?_)
  · exact Nat.Coprime.coprime_dvd_right (bdvd i) cop30
  · obtain ⟨i, rfl⟩ := P.surjective j
    have e1 : (P.symm.trans σ) (P i) = σ i := by
      rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    have e2 : P i = π i := rfl
    rw [e1, e2, one_mul]
    refine isSquare_of_sq_mul (m := m * k i) (Nat.mul_ne_zero hm.ne' (hk i).1.ne') ?_
    have e3 : g * c i = m * k i * (m * k i) * (g1 * b (π i)) := by
      calc g * c i = m ^ 2 * g1 * (e * c i) := by rw [← hgm, hg1]; ring
        _ = _ := by rw [(hk i).2]; ring
    have e4 : m * k i * (m * k i) * (s (σ i) * (g1 * b (π i))) = s (σ i) * (g * c i) := by
      rw [e3]; ring
    rw [e4]
    exact h i

/-! ## The family `(2N, 3N, 2, 3)`, `N = 2x² + 3y²` -/

theorem weak_family_2_3 (x y : ℕ) :
    HasWeak ![2 * (2 * x ^ 2 + 3 * y ^ 2), 3 * (2 * x ^ 2 + 3 * y ^ 2), 2, 3] := by
  refine weakFam23 ![1, x, y] _ (fun i => ?_)
  fin_cases i <;> simp [eFam23, Fin.sum_univ_three] <;> ring

/-- All types `(2g N m₁², 3g N m₂², 2g m₃², 3g m₄²)` with `N = 2x² + 3y²`. -/
theorem theorem_family_2_3 (g x y m1 m2 m3 m4 : ℕ) : ∃ K, ∀ n, K ≤ n →
    HasOD (4 * n) ![2 * g * (2 * x ^ 2 + 3 * y ^ 2) * m1 ^ 2,
      3 * g * (2 * x ^ 2 + 3 * y ^ 2) * m2 ^ 2, 2 * g * m3 ^ 2, 3 * g * m4 ^ 2] := by
  have hW := times_squares (OD4.Weak.closure (weak_family_2_3 x y) g) ![m1, m2, m3, m4]
  have key : (fun i => g * (![2 * (2 * x ^ 2 + 3 * y ^ 2), 3 * (2 * x ^ 2 + 3 * y ^ 2), 2, 3]
        : Fin 4 → ℕ) i * (![m1, m2, m3, m4] : Fin 4 → ℕ) i ^ 2)
      = ![2 * g * (2 * x ^ 2 + 3 * y ^ 2) * m1 ^ 2, 3 * g * (2 * x ^ 2 + 3 * y ^ 2) * m2 ^ 2,
        2 * g * m3 ^ 2, 3 * g * m4 ^ 2] := by
    funext i
    fin_cases i
    · exact show g * (2 * (2 * x ^ 2 + 3 * y ^ 2)) * m1 ^ 2
        = 2 * g * (2 * x ^ 2 + 3 * y ^ 2) * m1 ^ 2 by ring
    · exact show g * (3 * (2 * x ^ 2 + 3 * y ^ 2)) * m2 ^ 2
        = 3 * g * (2 * x ^ 2 + 3 * y ^ 2) * m2 ^ 2 by ring
    · exact show g * 2 * m3 ^ 2 = 2 * g * m3 ^ 2 by ring
    · exact show g * 3 * m4 ^ 2 = 3 * g * m4 ^ 2 by ring
  rw [key] at hW
  exact weak_large hW

/-- The type `(2, 3, 22, 33)` (`x = 2`, `y = 1`). -/
theorem od_2_3_22_33 : ∃ K, ∀ n, K ≤ n → HasOD (4 * n) ![2, 3, 22, 33] := by
  obtain ⟨K, hK⟩ := theorem_family_2_3 1 2 1 1 1 1 1
  refine ⟨K, fun n hn => ?_⟩
  -- the design has the type (22, 33, 2, 3); the variables are renamed
  let π : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  have h := (hK n hn).comp π π.injective
  have e : (![2 * 1 * (2 * 2 ^ 2 + 3 * 1 ^ 2) * 1 ^ 2, 3 * 1 * (2 * 2 ^ 2 + 3 * 1 ^ 2) * 1 ^ 2,
      2 * 1 * 1 ^ 2, 3 * 1 * 1 ^ 2] : Fin 4 → ℕ) ∘ π = ![2, 3, 22, 33] := by
    funext i
    fin_cases i <;> rfl
  rwa [e] at h

end OD4.Ratio
