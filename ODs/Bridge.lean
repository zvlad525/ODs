import ODs.Basic

/-!
# From five matrices with the plain conditions to the structure `Fam`
-/

open Matrix

namespace ODs

/-- the embedding of the indices of `A₁, A₂, A₃` into the indices of `A₁, A₂, A₃, B, C` -/
def emb3 (i : Fin 3) : Fin 5 := Fin.castSucc (Fin.castSucc i)

lemma emb3_inj : ∀ i l : Fin 3, emb3 i = emb3 l → i = l := by decide
lemma emb3_ne3 : ∀ i : Fin 3, emb3 i ≠ 3 := by decide
lemma emb3_ne4 : ∀ i : Fin 3, emb3 i ≠ 4 := by decide
lemma emb3_s : ∀ i : Fin 3, (![1, 1, 1, 2, 3] : Fin 5 → ℤ) (emb3 i) = 1 := by decide

/-- a (3,3)-family given as a list `L = (A₁, A₂, A₃, B, C)` -/
def Fam.ofList {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Fin 5 → Matrix ι ι ℤ)
    (hent : ∀ p i j, L p i j = 0 ∨ L p i j = 1 ∨ L p i j = -1)
    (hsk : ∀ p, (L p)ᵀ = -L p)
    (hac : ∀ p q, p ≠ q → L p * L q = -(L q * L p))
    (hsq : ∀ p, L p * L p = -((![1, 1, 1, 2, 3] : Fin 5 → ℤ) p • (1 : Matrix ι ι ℤ)))
    (hdisj : ∀ p q, p ≠ q → ∀ i j, L p i j = 0 ∨ L q i j = 0) : Fam ι where
  A i := L (emb3 i)
  B := L 3
  C := L 4
  entA i := hent _
  entB := hent 3
  entC := hent 4
  skA i := hsk _
  skB := hsk 3
  skC := hsk 4
  acAA i l h := hac _ _ (fun h' => h (emb3_inj i l h'))
  acAB i := hac _ _ (emb3_ne3 i)
  acAC i := hac _ _ (emb3_ne4 i)
  acBC := hac 3 4 (by decide)
  sqA i := by rw [hsq, emb3_s i, one_smul]
  sqB := by
    rw [hsq 3]
    have : (![1, 1, 1, 2, 3] : Fin 5 → ℤ) 3 = 2 := by decide
    rw [this, neg_smul]
  sqC := by
    rw [hsq 4]
    have : (![1, 1, 1, 2, 3] : Fin 5 → ℤ) 4 = 3 := by decide
    rw [this, neg_smul]
  dAA i l h := hdisj _ _ (fun h' => h (emb3_inj i l h'))
  dAB i := hdisj _ _ (emb3_ne3 i)
  dAC i := hdisj _ _ (emb3_ne4 i)
  dBC := hdisj 3 4 (by decide)

end ODs
