import OD3.Lattice.TwoForms

/-!
# The lemma on `P Pᵀ = diag(1,1,1,1,1,2,t)`

A rational `7 × 8` matrix `P` with `P Pᵀ = diag(1, 1, 1, 1, 1, 2, t)` exists if and only if
`t = x² + 2y²` with integers `x, y`. Instead of Witt's cancellation theorem, the proof moves the
rows by reflections (Mathlib has no Witt cancellation): `p₀, …, p₄` to `e₀, …, e₄`, then
`p₅` to `e₅ + e₆`; then `p₆ = (0, …, 0, λ, -λ, μ)` and `t = 2λ² + μ²`, and the lemma of
Davenport and Cassels (`davenport_cassels`) gives integers.
-/

open Matrix

namespace OD3

/-- the reflection along `w` -/
def refl8 (w x : Fin 8 → ℚ) : Fin 8 → ℚ := x - (2 * (x ⬝ᵥ w) / (w ⬝ᵥ w)) • w

lemma refl8_dot (w : Fin 8 → ℚ) (hw : w ⬝ᵥ w ≠ 0) (x y : Fin 8 → ℚ) :
    refl8 w x ⬝ᵥ refl8 w y = x ⬝ᵥ y := by
  have hc : w ⬝ᵥ y = y ⬝ᵥ w := dotProduct_comm _ _
  simp only [refl8, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hc]
  field_simp
  ring

lemma refl8_fix (w x : Fin 8 → ℚ) (h : x ⬝ᵥ w = 0) : refl8 w x = x := by
  simp [refl8, h]

lemma refl8_map (u v : Fin 8 → ℚ) (huv : u ≠ v) (hn : u ⬝ᵥ u = v ⬝ᵥ v) :
    refl8 (u - v) u = v := by
  have hvu : v ⬝ᵥ u = u ⬝ᵥ v := dotProduct_comm _ _
  have hww : (u - v) ⬝ᵥ (u - v) = 2 * (u ⬝ᵥ (u - v)) := by
    simp only [sub_dotProduct, dotProduct_sub, hvu]
    linarith
  have hne : (u - v) ⬝ᵥ (u - v) ≠ 0 := fun h => huv (sub_eq_zero.1 (dotProduct_self_eq_zero.1 h))
  have hcoef : 2 * (u ⬝ᵥ (u - v)) / ((u - v) ⬝ᵥ (u - v)) = 1 := by
    rw [← hww]; exact div_self hne
  rw [refl8, hcoef, one_smul, sub_sub_cancel]

/-- one reflection step: a map preserving the dot product that sends `u` to `v` and fixes every
vector orthogonal to `u` and `v` -/
lemma reflect_step (u v : Fin 8 → ℚ) (hn : u ⬝ᵥ u = v ⬝ᵥ v) :
    ∃ r : (Fin 8 → ℚ) → (Fin 8 → ℚ), (∀ x y, r x ⬝ᵥ r y = x ⬝ᵥ y) ∧ r u = v ∧
      ∀ x, x ⬝ᵥ u = 0 → x ⬝ᵥ v = 0 → r x = x := by
  by_cases huv : u = v
  · exact ⟨id, fun x y => rfl, huv, fun x _ _ => rfl⟩
  · have hne : (u - v) ⬝ᵥ (u - v) ≠ 0 :=
      fun h => huv (sub_eq_zero.1 (dotProduct_self_eq_zero.1 h))
    refine ⟨refl8 (u - v), refl8_dot _ hne, refl8_map u v huv hn, fun x hxu hxv => ?_⟩
    apply refl8_fix
    rw [dotProduct_sub, hxu, hxv, sub_self]

/-- the Gram matrix `diag(1, 1, 1, 1, 1, 2, t)` -/
def gram7 (t : ℕ) (i j : Fin 7) : ℚ := if i = j then ((![1, 1, 1, 1, 1, 2, t] i : ℕ) : ℚ) else 0

lemma single_dot_single (i j : Fin 8) :
    (Pi.single i (1 : ℚ) : Fin 8 → ℚ) ⬝ᵥ Pi.single j 1 = if i = j then 1 else 0 := by
  rw [dotProduct_single, mul_one, Pi.single_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]

/-- The lemma on `P Pᵀ = diag(1,1,1,1,1,2,t)`, "only if", over the rationals: seven vectors with the
Gram matrix `diag(1, 1, 1, 1, 1, 2, t)` give `t = 2λ² + μ²`. -/
theorem alg5_core (t : ℕ) (q : Fin 7 → (Fin 8 → ℚ)) (hq : ∀ i j, q i ⬝ᵥ q j = gram7 t i j) :
    ∃ a b : ℚ, (t : ℚ) = 2 * a ^ 2 + b ^ 2 := by
  have key : ∀ k, k ≤ 5 → ∃ q' : Fin 7 → (Fin 8 → ℚ), (∀ i j, q' i ⬝ᵥ q' j = gram7 t i j) ∧
      ∀ j : Fin 7, (j : ℕ) < k → q' j = Pi.single j.castSucc 1 := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨q, hq, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨q', hq', hfix⟩ := ih (by omega)
      let kk : Fin 7 := ⟨k, by omega⟩
      have hu : q' kk ⬝ᵥ q' kk =
          (Pi.single kk.castSucc (1 : ℚ) : Fin 8 → ℚ) ⬝ᵥ Pi.single kk.castSucc 1 := by
        rw [hq', single_dot_single, gram7, if_pos rfl, if_pos rfl]
        have hk4 : k ≤ 4 := by omega
        interval_cases k <;> simp [kk]
      obtain ⟨r, hr, hru, hrfix⟩ := reflect_step _ _ hu
      refine ⟨fun i => r (q' i), fun i j => by rw [hr]; exact hq' i j, fun j hj => ?_⟩
      show r (q' j) = _
      by_cases hjk : (j : ℕ) < k
      · have hjne : j ≠ kk := fun e => by rw [e] at hjk; simp [kk] at hjk
        rw [hfix j hjk]
        apply hrfix
        · rw [← hfix j hjk, hq', gram7, if_neg hjne]
        · rw [single_dot_single, if_neg]
          intro e
          exact hjne (Fin.castSucc_injective _ e)
      · have : j = kk := Fin.ext (by simp [kk]; omega)
        rw [this]
        exact hru
  obtain ⟨q', hq', hfix⟩ := key 5 le_rfl
  have hu : q' 5 ⬝ᵥ q' 5 = (Pi.single (5 : Fin 8) (1 : ℚ) + Pi.single 6 1) ⬝ᵥ
      (Pi.single (5 : Fin 8) (1 : ℚ) + Pi.single 6 1) := by
    rw [hq', add_dotProduct, dotProduct_add, dotProduct_add, single_dot_single,
      single_dot_single, single_dot_single, single_dot_single]
    simp [gram7]
    norm_num
  obtain ⟨r, hr, hru, hrfix⟩ := reflect_step _ _ hu
  have hw0 : ∀ c : Fin 8, (c : ℕ) < 5 → r (q' 6) c = 0 := by
    intro c hc
    let j : Fin 7 := ⟨c, by omega⟩
    have hjc : j.castSucc = c := Fin.ext rfl
    have hj5 : (j : ℕ) < 5 := hc
    have h1 : r (q' j) = q' j := by
      apply hrfix
      · rw [hq', gram7, if_neg]
        intro e
        have := congrArg Fin.val e
        simp [j] at this
        omega
      · rw [hfix j hj5, dotProduct_add, single_dot_single, single_dot_single, if_neg, if_neg]
        · simp
        · intro e; have := congrArg Fin.val e; simp [j] at this; omega
        · intro e; have := congrArg Fin.val e; simp [j] at this; omega
    have h2 : r (q' j) ⬝ᵥ r (q' 6) = 0 := by
      rw [hr, hq', gram7, if_neg]
      intro e
      have := congrArg Fin.val e
      simp [j] at this
      omega
    rw [h1, hfix j hj5, single_dotProduct, hjc, one_mul] at h2
    exact h2
  have hw56 : r (q' 6) 5 + r (q' 6) 6 = 0 := by
    have h2 : r (q' 5) ⬝ᵥ r (q' 6) = 0 := by
      rw [hr, hq', gram7, if_neg (by decide)]
    rw [hru, add_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul] at h2
    exact h2
  have hwt : r (q' 6) ⬝ᵥ r (q' 6) = t := by
    rw [hr, hq', gram7, if_pos rfl]
    simp
  refine ⟨r (q' 6) 5, r (q' 6) 7, ?_⟩
  rw [← hwt]
  simp only [dotProduct, Fin.sum_univ_eight]
  rw [hw0 0 (by decide), hw0 1 (by decide), hw0 2 (by decide), hw0 3 (by decide),
    hw0 4 (by decide), show r (q' 6) 6 = -r (q' 6) 5 by linarith]
  ring

/-- The lemma on `P Pᵀ = diag(1,1,1,1,1,2,t)` (for every natural number `t`). -/
theorem alg5_iff (t : ℕ) :
    (∃ P : Matrix (Fin 7) (Fin 8) ℚ,
      P * Pᵀ = Matrix.diagonal (fun i => ((![1, 1, 1, 1, 1, 2, t] i : ℕ) : ℚ))) ↔
    ∃ x y : ℤ, (t : ℤ) = x ^ 2 + 2 * y ^ 2 := by
  constructor
  · rintro ⟨P, hP⟩
    have hq : ∀ i j, (fun k => P i k) ⬝ᵥ (fun k => P j k) = gram7 t i j := by
      intro i j
      have := congrFun (congrFun hP i) j
      rw [Matrix.mul_apply, Matrix.diagonal_apply] at this
      simpa [dotProduct, gram7] using this
    obtain ⟨a, b, hab⟩ := alg5_core t (fun i k => P i k) hq
    obtain ⟨x, y, hxy⟩ := davenport_cassels 2 (Or.inr rfl) t b a (by push_cast; rw [hab]; ring)
    exact ⟨x, y, hxy⟩
  · rintro ⟨x, y, h⟩
    have htq : (t : ℚ) = (x : ℚ) ^ 2 + 2 * (y : ℚ) ^ 2 := by exact_mod_cast h
    refine ⟨!![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0;
      0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 1, 0;
      0, 0, 0, 0, 0, (y : ℚ), -(y : ℚ), (x : ℚ)], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply, Matrix.cons_val_succ,
        Matrix.cons_val_zero]
    nlinarith [htq]

end OD3
