import OD4.TwoP.Core
import OD4.TwoP.Frame

/-!
# The matrix form over `ZMod p`

`mat_core`: matrices of order `32 k`, `k` odd, over `ZMod p`, `p` an odd prime: six skew anticommuting matrices `N i` with
nonzero scalar squares, and three symmetric matrices `P`, `Q`, `T` that commute with the `N i`, anticommute in pairs and satisfy
the conditions of `core`. Then `-ε` is a square. The theorem `core` is applied to the image `U` of the symmetric idempotent `E`
of rank `4 k` made from the `N i`, with the standard form.
-/

open Matrix Module

namespace OD4.TwoP

theorem mat_core (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) {k : ℕ} (hk : Odd k)
    (N : Fin 6 → Matrix (Fin (32 * k)) (Fin (32 * k)) (ZMod p)) (a : Fin 6 → ZMod p) (ha : ∀ i, a i ≠ 0)
    (hN : ∀ i, Sk (N i) (a i)) (hac : ∀ i j, i ≠ j → AC (N i) (N j))
    (P Q T : Matrix (Fin (32 * k)) (Fin (32 * k)) (ZMod p)) (hP : Pᵀ = P) (hQ : Qᵀ = Q) (hT : Tᵀ = T)
    (cP : ∀ i, Commute P (N i)) (cQ : ∀ i, Commute Q (N i)) (cT : ∀ i, Commute T (N i))
    (hQP : AC Q P) (hTP : AC T P) (hTQ : AC T Q) (hPP : P * P = 0) (hQQ : Q * Q = 0)
    (u : ZMod p) (hu : u ≠ 0) (hTT : T * T = u • (1 : Matrix (Fin (32 * k)) (Fin (32 * k)) (ZMod p)))
    (kP : ∀ y, P *ᵥ y = 0 → ∃ z, P *ᵥ z = y) (kQ : ∀ y, Q *ᵥ y = 0 → ∃ z, Q *ᵥ z = y)
    (ε : ZMod p) (star : ∀ y, P *ᵥ (Q *ᵥ y) = 0 → ∃ y', P *ᵥ y' = -(Q *ᵥ y) ∧ Q *ᵥ y' = ε • (P *ᵥ y)) :
    IsSquare (-ε) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h')
  obtain ⟨E, hET, hEE, hrk, hEc⟩ := exists_idem h2
    (fun a b c ha hb _ => binary_universal p hp2 a b c ha hb) N a ha hN hac
  have sw : ∀ M : Matrix (Fin (32 * k)) (Fin (32 * k)) (ZMod p), Commute M E → ∀ v,
      E *ᵥ (M *ᵥ v) = M *ᵥ (E *ᵥ v) := by
    intro M hM v
    have hM' : M * E = E * M := hM
    rw [mulVec_mulVec, mulVec_mulVec, hM']
  have sP := sw P (hEc P cP)
  have sQ := sw Q (hEc Q cQ)
  have sT := sw T (hEc T cT)
  obtain ⟨U, hU⟩ : ∃ U, U = LinearMap.range E.mulVecLin := ⟨_, rfl⟩
  have memU : ∀ x, x ∈ U ↔ E *ᵥ x = x := by
    intro x
    rw [hU]
    constructor
    · rintro ⟨v, rfl⟩
      show E *ᵥ (E *ᵥ v) = E *ᵥ v
      rw [mulVec_mulVec, hEE]
    · intro h
      exact ⟨x, h⟩
  have dimU : finrank (ZMod p) U = 4 * k := by
    have h : finrank (ZMod p) U = E.rank := by rw [hU]; rfl
    omega
  -- the maps and the form on `U`
  have res : ∀ M : Matrix (Fin (32 * k)) (Fin (32 * k)) (ZMod p), (∀ v, E *ᵥ (M *ᵥ v) = M *ᵥ (E *ᵥ v)) →
      ∃ f : U →ₗ[ZMod p] U, ∀ x : U, (f x : Fin (32 * k) → ZMod p) = M *ᵥ (x : Fin (32 * k) → ZMod p) := by
    intro M hM
    have h : ∀ x ∈ U, M.mulVecLin x ∈ U := by
      intro x hx
      rw [memU]
      show E *ᵥ (M *ᵥ x) = M *ᵥ x
      rw [hM, (memU x).1 hx]
    exact ⟨M.mulVecLin.restrict h, fun x => rfl⟩
  obtain ⟨f, hf⟩ := res P sP
  obtain ⟨g, hg⟩ := res Q sQ
  obtain ⟨t, ht⟩ := res T sT
  obtain ⟨b, hb⟩ : ∃ b : U →ₗ[ZMod p] U →ₗ[ZMod p] ZMod p,
      ∀ x y : U, b x y = (x : Fin (32 * k) → ZMod p) ⬝ᵥ (y : Fin (32 * k) → ZMod p) :=
    ⟨LinearMap.mk₂ (ZMod p) (fun x y : U => (x : Fin (32 * k) → ZMod p) ⬝ᵥ (y : Fin (32 * k) → ZMod p))
      (fun x y z => by rw [Submodule.coe_add, add_dotProduct])
      (fun c x y => by rw [Submodule.coe_smul, smul_dotProduct])
      (fun x y z => by rw [Submodule.coe_add, dotProduct_add])
      (fun c x y => by rw [Submodule.coe_smul, dotProduct_smul]), fun _ _ => rfl⟩
  have adj : ∀ M : Matrix (Fin (32 * k)) (Fin (32 * k)) (ZMod p), Mᵀ = M → ∀ x y,
      (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
    intro M hM x y
    rw [dotProduct_mulVec, ← vecMul_transpose, hM]
  have flip : ∀ M M' : Matrix (Fin (32 * k)) (Fin (32 * k)) (ZMod p), AC M M' → ∀ x,
      M *ᵥ (M' *ᵥ x) = -(M' *ᵥ (M *ᵥ x)) := by
    intro M M' h x
    unfold AC at h
    rw [mulVec_mulVec, mulVec_mulVec, h, neg_mulVec]
  refine core h2 b (fun x y => ?_) (fun x hx => ?_) f g t (fun x y => ?_) (fun x y => ?_) (fun x y => ?_)
    (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) u hu (fun x => ?_) ε (fun y hy => ?_)
    k hk dimU
  · rw [hb, hb, dotProduct_comm]
  · apply Subtype.ext
    show (x : Fin (32 * k) → ZMod p) = 0
    apply dotProduct_eq_zero
    intro w
    have hEw : E *ᵥ w ∈ U := by
      rw [memU, mulVec_mulVec, hEE]
    have h1 := hx ⟨E *ᵥ w, hEw⟩
    rw [hb] at h1
    rw [← (memU _).1 x.2, adj E hET]
    exact h1
  · rw [hb, hb, hf, hf, adj P hP]
  · rw [hb, hb, hg, hg, adj Q hQ]
  · rw [hb, hb, ht, ht, adj T hT]
  · apply Subtype.ext
    rw [Submodule.coe_neg, hg, hf, hf, hg, flip Q P hQP]
  · apply Subtype.ext
    rw [Submodule.coe_neg, ht, hf, hf, ht, flip T P hTP]
  · apply Subtype.ext
    rw [Submodule.coe_neg, ht, hg, hg, ht, flip T Q hTQ]
  · constructor
    · intro h
      have h1 : P *ᵥ (x : Fin (32 * k) → ZMod p) = 0 := by rw [← hf, h, Submodule.coe_zero]
      obtain ⟨z, hz⟩ := kP _ h1
      refine ⟨⟨E *ᵥ z, by rw [memU, mulVec_mulVec, hEE]⟩, Subtype.ext ?_⟩
      rw [hf]
      show P *ᵥ (E *ᵥ z) = x
      rw [← sP, hz, (memU _).1 x.2]
    · rintro ⟨y, rfl⟩
      apply Subtype.ext
      rw [hf, hf, mulVec_mulVec, hPP, zero_mulVec, Submodule.coe_zero]
  · constructor
    · intro h
      have h1 : Q *ᵥ (x : Fin (32 * k) → ZMod p) = 0 := by rw [← hg, h, Submodule.coe_zero]
      obtain ⟨z, hz⟩ := kQ _ h1
      refine ⟨⟨E *ᵥ z, by rw [memU, mulVec_mulVec, hEE]⟩, Subtype.ext ?_⟩
      rw [hg]
      show Q *ᵥ (E *ᵥ z) = x
      rw [← sQ, hz, (memU _).1 x.2]
    · rintro ⟨y, rfl⟩
      apply Subtype.ext
      rw [hg, hg, mulVec_mulVec, hQQ, zero_mulVec, Submodule.coe_zero]
  · apply Subtype.ext
    rw [ht, ht, mulVec_mulVec, hTT, smul_mulVec, one_mulVec, Submodule.coe_smul]
  · have h1 : P *ᵥ (Q *ᵥ (y : Fin (32 * k) → ZMod p)) = 0 := by rw [← hg, ← hf, hy, Submodule.coe_zero]
    obtain ⟨y', h3, h4⟩ := star _ h1
    have hy' := (memU _).1 y.2
    refine ⟨⟨E *ᵥ y', by rw [memU, mulVec_mulVec, hEE]⟩, Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [hf, Submodule.coe_neg, hg]
      show P *ᵥ (E *ᵥ y') = -(Q *ᵥ (y : Fin (32 * k) → ZMod p))
      rw [← sP, h3, mulVec_neg, sQ, hy']
    · rw [hg, Submodule.coe_smul, hf]
      show Q *ᵥ (E *ᵥ y') = ε • (P *ᵥ (y : Fin (32 * k) → ZMod p))
      rw [← sQ, h4, mulVec_smul, sP, hy']

end OD4.TwoP
