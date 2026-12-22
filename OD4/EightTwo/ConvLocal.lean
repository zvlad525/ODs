import OD3.OctC
import OD3.EightSt
import OD4.EightTwo.ConvBase

/-!
# The two lattices, with the number `δ` fixed once

This is the argument of `OD3.octc_local`, with `δ` given by the parity of the exponent of the Gram determinant of a
basis of `lat E` that is chosen in advance.
-/

open Matrix OD4.EightTwo

namespace OD3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `-δ` is a square modulo every odd prime dividing `t` to an odd power, where `δ` is fixed by the parity of the
exponent of the Gram determinant of any one basis of `lat E`. -/
theorem octc_fixed (E E' N : Matrix ι ι ℚ) (t : ℕ) (ht : 0 < t)
    (hE : Eᵀ = E) (hE2 : E * E = E) (hEZ : ∀ a b, E a b ∈ Zh)
    (hE' : E'ᵀ = E') (hE'2 : E' * E' = E') (hE'Z : ∀ a b, E' a b ∈ Zh)
    (hNZ : ∀ a b, N a b ∈ Zh) (hNs : Nᵀ = -N) (hN2 : N * N = (-(t : ℚ)) • (1 : Matrix ι ι ℚ))
    (hNE : N * E' = E * N) (hNE' : N * E = E' * N)
    (k : ℕ) (hk : Module.finrank ℚ (rng E) = 2 * k) (hkodd : Odd k)
    {κ : Type} [Fintype κ] [DecidableEq κ] (b0 : Module.Basis κ Zh (lat E)) (j0 : ℤ)
    (hj0 : (gram fun i => (b0 i : ι → ℚ)).det = (2 : ℚ) ^ j0) :
    ∀ p : ℕ, p.Prime → p ≠ 2 → Odd (padicValNat p t) →
      IsSquare ((-((if Even j0 then 1 else 2 : ℕ) : ℤ) : ℤ) : ZMod p) := by
  obtain ⟨bf, bg, a, haZ, hNa, hat⟩ :=
    octc_bases E E' N t ht hE hE2 hEZ hE' hE'2 hE'Z hNZ hN2 hNE hNE' k hk
  obtain ⟨-, j1, hj1⟩ := (latgen E hE hE2 hEZ).2.2.2 bf
  obtain ⟨-, j2, hj2⟩ := (latgen E' hE' hE'2 hE'Z).2.2.2 bg
  have hpar : Even j1 ↔ Even j0 := by
    obtain ⟨c, hc, h⟩ := gram_det_basis_change ((latgen E hE hE2 hEZ).2.2.2 b0).1
      ((latgen E hE hE2 hEZ).2.2.2 bf).1
    rw [hj1, hj0] at h
    exact even_iff_of_sq c h
  intro p hp hp2 hβ
  haveI := Fact.mk hp
  set f : Fin (2 * k) → ι → ℚ := fun i => (bf i : ι → ℚ) with hfdef
  set g : Fin (2 * k) → ι → ℚ := fun i => (bg i : ι → ℚ) with hgdef
  have hfZ : ∀ i a, f i a ∈ Zh := fun i a => vec_mem_Zh_of_mem_lat hEZ (bf i).2 a
  have hgZ : ∀ i a, g i a ∈ Zh := fun i a => vec_mem_Zh_of_mem_lat hE'Z (bg i).2 a
  have hdotZ : ∀ v w : ι → ℚ, (∀ a, v a ∈ Zh) → (∀ a, w a ∈ Zh) → v ⬝ᵥ w ∈ Zh :=
    fun v w hv hw => Zh.sum_mem fun a _ => Zh.mul_mem (hv a) (hw a)
  -- the relation of the Gram matrices
  have hrelQ : ∀ i l, a i * a l * gram f i l = t * gram g i l := by
    intro i l
    have h := dot_mulVec_skew hNs hN2 (g i) (g l)
    have hi : N *ᵥ g i = a i • f i := hNa i
    have hl : N *ᵥ g l = a l • f l := hNa l
    rw [hi, hl, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
    simp only [gram, of_apply]
    linear_combination h
  -- numerators of the `a i`
  choose u A hA using fun i => mem_Zh.1 (haZ i)
  have hAq : ∀ i, (A i : ℚ) = a i * 2 ^ u i := by
    intro i; rw [hA i]; field_simp
  have hA0 : ∀ i, A i ≠ 0 := by
    intro i h0
    obtain ⟨c, -, hc⟩ := hat i
    have : a i = 0 := by rw [hA i, h0]; simp
    rw [this, zero_mul] at hc
    exact (Nat.cast_ne_zero.2 ht.ne') hc.symm
  have hAt : ∀ i, ∃ m : ℕ, A i ∣ (t : ℤ) * 2 ^ m := by
    intro i
    obtain ⟨c, hcZ, hc⟩ := hat i
    obtain ⟨w, C, hC⟩ := mem_Zh.1 hcZ
    refine ⟨u i + w, C, ?_⟩
    have : (((t : ℤ) * 2 ^ (u i + w) : ℤ) : ℚ) = ((A i * C : ℤ) : ℚ) := by
      push_cast
      rw [hAq i, ← hc, hC, pow_add]
      field_simp
    exact_mod_cast this
  -- common denominators of the Gram matrices
  obtain ⟨M1, hM1⟩ := zh_common_denom (fun il : Fin (2 * k) × Fin (2 * k) => gram f il.1 il.2)
    (fun il => hdotZ _ _ (hfZ il.1) (hfZ il.2))
  obtain ⟨M2, hM2⟩ := zh_common_denom (fun il : Fin (2 * k) × Fin (2 * k) => gram g il.1 il.2)
    (fun il => hdotZ _ _ (hgZ il.1) (hgZ il.2))
  choose T0 hT0 using hM1
  choose T0' hT0' using hM2
  have hT0sym : ∀ i l, T0 (l, i) = T0 (i, l) := by
    intro i l
    have h1 := hT0 (l, i)
    have h2 := hT0 (i, l)
    dsimp only at h1 h2
    have hg : gram f l i = gram f i l := by simp only [gram, of_apply]; exact dotProduct_comm _ _
    have : (T0 (l, i) : ℚ) = T0 (i, l) := by rw [← h1, ← h2, hg]
    exact_mod_cast this
  let Tz : Matrix (Fin (2 * k)) (Fin (2 * k)) ℤ := of fun i l => 2 ^ (M1 + M2) * T0 (i, l)
  let Tz' : Matrix (Fin (2 * k)) (Fin (2 * k)) ℤ := of fun i l => T0' (i, l)
  have hrel : ∀ i l, A i * A l * Tz i l = t * 2 ^ ((u i + M1) + (u l + M1)) * Tz' i l := by
    intro i l
    show A i * A l * (2 ^ (M1 + M2) * T0 (i, l)) = t * 2 ^ ((u i + M1) + (u l + M1)) * T0' (i, l)
    have h1 := hT0 (i, l)
    have h2 := hT0' (i, l)
    have h3 := hrelQ i l
    dsimp only at h1 h2
    have : ((A i * A l * (2 ^ (M1 + M2) * T0 (i, l)) : ℤ) : ℚ) =
        (((t : ℤ) * 2 ^ ((u i + M1) + (u l + M1)) * T0' (i, l) : ℤ) : ℚ) := by
      push_cast
      rw [hAq i, hAq l, ← h1, ← h2]
      linear_combination (2 ^ u i * 2 ^ u l * 2 ^ (M1 + M2) * 2 ^ M1 : ℚ) * h3
    exact_mod_cast this
  have hsymTz : Tzᵀ = Tz := by
    ext i l
    simp only [transpose_apply, Tz, of_apply, hT0sym]
  have hdetTz : ((Tz.det : ℤ) : ℚ) = (2 : ℚ) ^ ((2 * M1 + M2) * (2 * k)) * (2 : ℚ) ^ j1 := by
    have h := RingHom.map_det (Int.castRingHom ℚ) Tz
    simp only [eq_intCast] at h
    have hmap : (Int.castRingHom ℚ).mapMatrix Tz = ((2 : ℚ) ^ (2 * M1 + M2)) • gram f := by
      ext i l
      have h1 := hT0 (i, l)
      dsimp only at h1
      simp only [RingHom.mapMatrix_apply, map_apply, Tz, of_apply, eq_intCast,
        Matrix.smul_apply, smul_eq_mul]
      push_cast
      rw [← h1]
      ring
    rw [h, hmap, det_smul, Fintype.card_fin, hj1, ← pow_mul]
  have hdetTz' : ((Tz'.det : ℤ) : ℚ) = (2 : ℚ) ^ (M2 * (2 * k)) * (2 : ℚ) ^ j2 := by
    have h := RingHom.map_det (Int.castRingHom ℚ) Tz'
    simp only [eq_intCast] at h
    have hmap : (Int.castRingHom ℚ).mapMatrix Tz' = ((2 : ℚ) ^ M2) • gram g := by
      ext i l
      have h1 := hT0' (i, l)
      dsimp only at h1
      simp only [RingHom.mapMatrix_apply, map_apply, Tz', of_apply, eq_intCast,
        Matrix.smul_apply, smul_eq_mul]
      rw [← h1]
    rw [h, hmap, det_smul, Fintype.card_fin, hj2, ← pow_mul]
  obtain ⟨J, hJ, hJpar⟩ := int_two_pow hdetTz ⟨(2 * M1 + M2) * k, by ring⟩
  obtain ⟨J', hJ', -⟩ := int_two_pow hdetTz' ⟨M2 * k, by ring⟩
  refine local_square hkodd p hp2 t ht hβ A hA0 hAt Tz Tz' (fun i => u i + M1) hrel hsymTz J J'
    hJ hJ' _ ?_
  by_cases h : Even j0
  · left; exact ⟨hJpar.2 (hpar.2 h), by rw [if_pos h]⟩
  · right; exact ⟨fun h' => h (hpar.1 (hJpar.1 h')), by rw [if_neg h]⟩

end OD3
