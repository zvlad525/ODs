import OD4.TwoP.Lift
import OD4.TwoQ.CoreQ

/-!
# From integer matrices to `mat_coreQ`

`int_coreQ` is `mat_coreQ` for integer matrices of order `32 k`: `F`, `S` symmetric with `S F = F S = p`; `P² = p u₁`;
`Cᵀ S C = p W` with `W V = 1` and `C M = F`. The conditions "kernel = image" of `mat_coreQ` follow by division by `p`.
-/

open Matrix

namespace OD4.TwoQ

open OD4.TwoP

theorem int_coreQ (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) {k : ℕ} (hk : Odd k)
    (N : Fin 6 → Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ) (a : Fin 6 → ℤ) (ha : ∀ i, (a i : ZMod p) ≠ 0)
    (hN : ∀ i, N i * N i = (-(a i)) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ))
    (hac : ∀ i j, i ≠ j → AC (N i) (N j))
    (F S P T G C M W V : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ)
    (hφ : Fᵀ = F) (hψ : Sᵀ = S)
    (hSF : S * F = (p : ℤ) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ))
    (hFS : F * S = (p : ℤ) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ))
    (Nφ : ∀ i, N i * F = -(F * (N i)ᵀ)) (Nψ : ∀ i, (N i)ᵀ * S = -(S * N i))
    (cπ : ∀ i, Commute P (N i)) (ct : ∀ i, Commute T (N i)) (cg : ∀ i, Commute G (N i))
    (πφ : P * F = F * Pᵀ) (πψ : Pᵀ * S = S * P) (tφ : T * F = F * Tᵀ) (tψ : Tᵀ * S = S * T)
    (gφ : G * F = -(F * Gᵀ)) (gψ : Gᵀ * S = -(S * G))
    (u1 : ℤ) (hu1 : (u1 : ZMod p) ≠ 0)
    (hPP : P * P = ((p : ℤ) * u1) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ))
    (u : ℤ) (hu : (u : ZMod p) ≠ 0) (htt : T * T = u • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ))
    (htπ : AC T P)
    (δ : ℤ) (hgg : G * G = δ • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ)) (hgτ : AC G (T * P))
    (hC0 : Cᵀ * S * C = ((p : ℤ) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ)) * W) (hWV : W * V = 1)
    (hCM : C * M = F) (hCN : ∀ i, ∃ D, N i * C = C * D) : IsSquare ((δ : ℤ) : ZMod p) := by
  have p0 : ∀ z : ℤ, (((p : ℤ) * z : ℤ) : ZMod p) = 0 := by
    intro z
    push_cast
    rw [CharP.cast_eq_zero, zero_mul]
  have pp : red p ((p : ℤ) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ)) = 0 := by
    rw [red_smul_one]
    push_cast
    rw [CharP.cast_eq_zero, zero_smul]
  have mv : ∀ (A B : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ) (v : Fin (32 * k) → ℤ),
      A *ᵥ (B *ᵥ v) = (A * B) *ᵥ v := fun A B v => by rw [mulVec_mulVec]
  refine mat_coreQ p hp2 hk (fun i => red p (N i)) (fun i => (a i : ZMod p)) ha (fun i => ?_)
    (fun i j hij => red_ac p (hac i j hij)) (red p F) (red p S) (red p P) (red p T) (red p G) (red p C)
    ?_ ?_ ?_ ?_ (fun i => ?_) (fun i => ?_) (fun i => red_commute p (cπ i)) (fun i => red_commute p (ct i))
    (fun i => red_commute p (cg i)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (red_ker p hu1 hPP) (u : ZMod p) hu ?_ (red_ac p htπ)
    (δ : ZMod p) ?_ ?_ ?_ ?_ (fun i => ?_)
  · rw [← red_mul, hN, red_smul_one]
    push_cast
    rfl
  · rw [← red_transpose, hφ]
  · rw [← red_transpose, hψ]
  · rw [← red_mul, hSF, pp]
  · intro x hx
    obtain ⟨v, rfl⟩ := redv_surj p x
    rw [← redv_mulVec] at hx
    obtain ⟨w, hw⟩ := redv_zero p _ hx
    have h1 : F *ᵥ w = v := by
      apply cancel_p p
      rw [← mulVec_smul, ← hw, mulVec_mulVec, hFS, smul_mulVec, one_mulVec]
    exact ⟨redv p w, by rw [← redv_mulVec, h1]⟩
  · rw [← red_transpose, ← red_mul, ← red_mul, ← red_neg, Nφ i]
  · rw [← red_transpose, ← red_mul, ← red_mul, ← red_neg, Nψ i]
  · rw [← red_transpose, ← red_mul, ← red_mul, πφ]
  · rw [← red_transpose, ← red_mul, ← red_mul, πψ]
  · rw [← red_transpose, ← red_mul, ← red_mul, tφ]
  · rw [← red_transpose, ← red_mul, ← red_mul, tψ]
  · rw [← red_transpose, ← red_mul, ← red_mul, ← red_neg, gφ]
  · rw [← red_transpose, ← red_mul, ← red_mul, ← red_neg, gψ]
  · rw [← red_mul, hPP, red_smul_one, p0, zero_smul]
  · rw [← red_mul, htt, red_smul_one]
  · rw [← red_mul, hgg, red_smul_one]
  · have h := red_ac p hgτ
    rw [red_mul] at h
    exact h
  · rw [← red_transpose, ← red_mul, ← red_mul, hC0, red_mul, pp, zero_mul]
  · intro x hx
    obtain ⟨v, rfl⟩ := redv_surj p x
    rw [← red_transpose, ← red_mul, ← redv_mulVec] at hx
    obtain ⟨y, hy⟩ := redv_zero p _ hx
    have hMC : Mᵀ * Cᵀ = F := by rw [← transpose_mul, hCM, hφ]
    have e : ∀ t : Fin (32 * k) → ℤ, Mᵀ *ᵥ ((Cᵀ * S) *ᵥ t) = (p : ℤ) • t := fun t => by
      rw [mv, ← mul_assoc, hMC, hFS, smul_mulVec, one_mulVec]
    have e2 : (Cᵀ * S) *ᵥ (C *ᵥ (V *ᵥ y)) = (p : ℤ) • y := by
      rw [mv (Cᵀ * S) C (V *ᵥ y), hC0, ← mv ((p : ℤ) • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) ℤ)) W (V *ᵥ y),
        mv W V y, hWV, one_mulVec, smul_mulVec, one_mulVec]
    have h1 : C *ᵥ (V *ᵥ y) = v := by
      apply cancel_p p
      rw [← e (C *ᵥ (V *ᵥ y)), ← e v, e2, hy]
    exact ⟨redv p (V *ᵥ y), by rw [← redv_mulVec, h1]⟩
  · obtain ⟨D, hD⟩ := hCN i
    exact ⟨red p D, by rw [← red_mul, ← red_mul, hD]⟩

end OD4.TwoQ
