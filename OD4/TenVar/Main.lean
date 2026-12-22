import OD4.TenVar.Core
import OD4.TenVar.Ring

/-!
# Ten variables: the choice of the ring, the numbering of the variables, the parity
-/

open Matrix Finset

namespace OD4.TenVar

variable {p : ℕ} [hp : Fact p.Prime]

lemma isUnit_natCast_padic {a : ℕ} (ha : ¬ p ∣ a) : IsUnit (a : ℤ_[p]) := by
  apply isUnit_of_toZMod_ne
  rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff]
  exact ha

/-- A numbering of the ten variables in which `p` divides none of the first eight weights. -/
lemma exists_numbering (s : Fin 10 → ℕ) (htwo : (univ.filter fun i => p ∣ s i).card ≤ 2) :
    ∃ σ : Equiv.Perm (Fin 10), ∀ i : Fin 10, (i : ℕ) < 8 → ¬ p ∣ s (σ i) := by
  obtain ⟨T, hT, hT2⟩ := Finset.exists_superset_card_eq htwo (by simp)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hT2
  set σ1 : Equiv.Perm (Fin 10) := Equiv.swap 8 a with h1
  set b' := σ1.symm b with hb'
  set σ : Equiv.Perm (Fin 10) := (Equiv.swap 9 b').trans σ1 with hσ
  have h8b : (8 : Fin 10) ≠ b' := by
    intro h
    apply hab
    have := congrArg σ1 h
    rwa [hb', Equiv.apply_symm_apply, h1, Equiv.swap_apply_left] at this
  have s8 : σ 8 = a := by
    rw [hσ, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) h8b, h1,
      Equiv.swap_apply_left]
  have s9 : σ 9 = b := by
    rw [hσ, Equiv.trans_apply, Equiv.swap_apply_left, hb', Equiv.apply_symm_apply]
  refine ⟨σ, fun i hi hdvd => ?_⟩
  have hmem : σ i ∈ ({a, b} : Finset (Fin 10)) := hT (by simpa using hdvd)
  rw [mem_insert, mem_singleton] at hmem
  rcases hmem with h | h
  · rw [← s8] at h
    rw [σ.injective h] at hi
    exact absurd hi (by decide)
  · rw [← s9] at h
    rw [σ.injective h] at hi
    exact absurd hi (by decide)

/-- If `a^k` times a unit is a square in the ring and `k` is odd, then `p` occurs in `a` with an
even exponent. -/
lemma even_of_square {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (hirr : Irreducible (p : R)) (hunit : ∀ b : ℕ, ¬ p ∣ b → IsUnit (b : R))
    {a k : ℕ} (ha : a ≠ 0) (hk : Odd k) (w z : R) (hw : IsUnit w) (h : (a : R) ^ k * w = z ^ 2) :
    Even (padicValNat p a) := by
  obtain ⟨b, hb⟩ : p ^ padicValNat p a ∣ a := pow_padicValNat_dvd
  set n := padicValNat p a with hn
  have hpb : ¬ p ∣ b := by
    intro hd
    obtain ⟨c, hc⟩ := hd
    have : p ^ (n + 1) ∣ a := ⟨c, by rw [hb, hc, pow_succ, mul_assoc]⟩
    exact pow_succ_padicValNat_not_dvd ha this
  have hbu := hunit b hpb
  have hp0 : (p : R) ≠ 0 := hirr.ne_zero
  have e1 : (a : R) ^ k * w = (p : R) ^ (n * k) * ((b : R) ^ k * w) := by
    rw [hb]; push_cast; rw [mul_pow, ← pow_mul, mul_assoc]
  have hu : IsUnit ((b : R) ^ k * w) := (hbu.pow k).mul hw
  have hz : z ≠ 0 := by
    intro hz
    rw [e1, hz, zero_pow two_ne_zero] at h
    exact mul_ne_zero (pow_ne_zero _ hp0) hu.ne_zero h
  obtain ⟨m, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hz hirr
  have l : IsDiscreteValuationRing.addVal R ((a : R) ^ k * w) = ((n * k : ℕ) : ℕ∞) := by
    rw [e1, mul_comm]
    exact_mod_cast IsDiscreteValuationRing.addVal_def' hu.unit hirr (n * k)
  have r : IsDiscreteValuationRing.addVal R (z ^ 2) = ((m * 2 : ℕ) : ℕ∞) := by
    have e2 : z ^ 2 = ((v ^ 2 : Rˣ) : R) * (p : R) ^ (m * 2) := by
      rw [hv, mul_pow, ← pow_mul, Units.val_pow_eq_pow_val]
    rw [e2]
    exact IsDiscreteValuationRing.addVal_def' _ hirr _
  rw [h, r] at l
  have e3 : m * 2 = n * k := by exact_mod_cast l
  have e4 : Even (n * k) := ⟨m, by rw [← e3]; ring⟩
  exact (Nat.even_mul.1 e4).resolve_right (Nat.not_even_iff_odd.2 hk)

theorem main_int {k : ℕ} (hk : Odd k) (s : Fin 10 → ℕ) (hs : ∀ i, 0 < s i)
    (M : Fin 10 → Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ)
    (horth : ∀ i, M i * (M i)ᵀ = ((s i : ℕ) : ℤ) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ))
    (hanti : ∀ i j, i ≠ j → M i * (M j)ᵀ + M j * (M i)ᵀ = 0)
    (hp2 : p ≠ 2) (htwo : (univ.filter fun i => p ∣ s i).card ≤ 2) :
    Even (padicValNat p (∏ i, s i)) := by
  obtain ⟨σ, hσ⟩ := exists_numbering s htwo
  obtain ⟨u, hu⟩ := exists_nonsquare_lift (p := p) hp2
  haveI := isDomain_ext u hu
  haveI := isDVR_ext u hu
  have natR : ∀ n : ℕ, ((n : QuadraticAlgebra ℤ_[p] u 0))
      = algebraMap ℤ_[p] (QuadraticAlgebra ℤ_[p] u 0) (n : ℤ_[p]) := fun n => by
    rw [map_natCast]
  haveI : CharZero (QuadraticAlgebra ℤ_[p] u 0) := ⟨fun a b h => by
    rw [natR a, natR b] at h
    have := congrArg QuadraticAlgebra.re h
    simpa [QuadraticAlgebra.algebraMap_eq] using this⟩
  have hunit : ∀ b : ℕ, ¬ p ∣ b → IsUnit (b : QuadraticAlgebra ℤ_[p] u 0) := fun b hb => by
    rw [natR b]; exact (isUnit_natCast_padic hb).map _
  have h2 : IsUnit (2 : QuadraticAlgebra ℤ_[p] u 0) := by
    have : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h)
    exact_mod_cast hunit 2 this
  have h0 : ¬ p ∣ s (σ 0) := hσ 0 (by decide)
  have hroot : ∀ i : Fin 10, ∃ r : QuadraticAlgebra ℤ_[p] u 0, (i : ℕ) < 8 →
      IsUnit r ∧ r * r = (s (σ 0) : QuadraticAlgebra ℤ_[p] u 0) * s (σ i) := by
    intro i
    by_cases hi : (i : ℕ) < 8
    · have hv : IsUnit ((s (σ 0) : ℤ_[p]) * (s (σ i) : ℤ_[p])) :=
        (isUnit_natCast_padic h0).mul (isUnit_natCast_padic (hσ i hi))
      obtain ⟨r, hr⟩ := isSquare_of_unit u hu hp2 _ hv
      rw [map_mul, ← natR, ← natR] at hr
      refine ⟨r, fun _ => ⟨?_, hr.symm⟩⟩
      have : IsUnit (r * r) := by
        rw [← hr]; exact (hunit _ h0).mul (hunit _ (hσ i hi))
      exact isUnit_of_mul_isUnit_left this
    · exact ⟨0, fun h => absurd h hi⟩
  choose r hr using hroot
  set φ : ℤ →+* QuadraticAlgebra ℤ_[p] u 0 := Int.castRingHom _ with hφ
  set N : Fin 10 → Matrix (Fin (32 * k)) (Fin (32 * k)) (QuadraticAlgebra ℤ_[p] u 0) :=
    fun i => φ.mapMatrix (M (σ i)) with hN
  have hT : ∀ A : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ,
      (φ.mapMatrix A)ᵀ = φ.mapMatrix Aᵀ := fun A => rfl
  have Northo : ∀ i, N i * (N i)ᵀ = (s (σ i) : QuadraticAlgebra ℤ_[p] u 0) • 1 := by
    intro i
    simp only [hN, hT]
    rw [← map_mul, horth, Nat.cast_smul_eq_nsmul, map_nsmul, map_one, Nat.cast_smul_eq_nsmul]
  have Nanti : ∀ i j, i ≠ j → N i * (N j)ᵀ + N j * (N i)ᵀ = 0 := by
    intro i j hij
    simp only [hN, hT]
    rw [← map_mul, ← map_mul, ← map_add, hanti _ _ (σ.injective.ne hij), map_zero]
  obtain ⟨w, z, hw, h⟩ := core h2 (fun i => s (σ i)) (fun i => hs _) N Northo Nanti (hunit _ h0) r
    (fun i _ h8 => hr i h8)
  have key : Even (padicValNat p (s (σ 8) * s (σ 9))) := by
    refine even_of_square (irreducible_p_ext u hu) hunit
      (Nat.mul_ne_zero (hs _).ne' (hs _).ne') hk w z hw ?_
    rw [← h]; push_cast; rfl
  have hprod : ∏ i, s i = (∏ i : Fin 8, s (σ i.castSucc.castSucc)) * (s (σ 8) * s (σ 9)) := by
    rw [← Equiv.prod_comp σ s, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, mul_assoc]
    rfl
  have hrest : ¬ p ∣ ∏ i : Fin 8, s (σ i.castSucc.castSucc) :=
    hp.out.prime.not_dvd_finsetProd fun i _ => hσ _ (by simp)
  rw [hprod, padicValNat.mul (Finset.prod_ne_zero_iff.2 fun i _ => (hs _).ne')
    (Nat.mul_ne_zero (hs _).ne' (hs _).ne'), padicValNat.eq_zero_of_not_dvd hrest, zero_add]
  exact key

end OD4.TenVar
