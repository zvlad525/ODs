import ODs.Six.FamR

/-!
# From seven matrices with the plain conditions to the structure `FamR 5`
-/

open Matrix

namespace ODs

/-- the embedding of the indices of `A₁, ..., A₅` into the indices of `A₁, ..., A₅, B, C` -/
def emb5 (i : Fin 5) : Fin 7 := Fin.castSucc (Fin.castSucc i)

lemma emb5_inj : ∀ i l : Fin 5, emb5 i = emb5 l → i = l := by decide
lemma emb5_ne5 : ∀ i : Fin 5, emb5 i ≠ 5 := by decide
lemma emb5_ne6 : ∀ i : Fin 5, emb5 i ≠ 6 := by decide
lemma emb5_s : ∀ i : Fin 5, (![1, 1, 1, 1, 1, 2, 3] : Fin 7 → ℤ) (emb5 i) = 1 := by decide

/-- a (5,3)-family given as a list `L = (A₁, ..., A₅, B, C)` -/
def FamR.ofList7 {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Fin 7 → Matrix ι ι ℤ)
    (hent : ∀ p i j, L p i j = 0 ∨ L p i j = 1 ∨ L p i j = -1)
    (hsk : ∀ p, (L p)ᵀ = -L p)
    (hac : ∀ p q, p ≠ q → L p * L q = -(L q * L p))
    (hsq : ∀ p, L p * L p = -((![1, 1, 1, 1, 1, 2, 3] : Fin 7 → ℤ) p • (1 : Matrix ι ι ℤ)))
    (hdisj : ∀ p q, p ≠ q → ∀ i j, L p i j = 0 ∨ L q i j = 0) : FamR 5 ι where
  A i := L (emb5 i)
  B := L 5
  C := L 6
  entA i := hent _
  entB := hent 5
  entC := hent 6
  skA i := hsk _
  skB := hsk 5
  skC := hsk 6
  acAA i l h := hac _ _ (fun h' => h (emb5_inj i l h'))
  acAB i := hac _ _ (emb5_ne5 i)
  acAC i := hac _ _ (emb5_ne6 i)
  acBC := hac 5 6 (by decide)
  sqA i := by rw [hsq, emb5_s i, one_smul]
  sqB := by
    rw [hsq 5]
    have : (![1, 1, 1, 1, 1, 2, 3] : Fin 7 → ℤ) 5 = 2 := by decide
    rw [this, neg_smul]
  sqC := by
    rw [hsq 6]
    have : (![1, 1, 1, 1, 1, 2, 3] : Fin 7 → ℤ) 6 = 3 := by decide
    rw [this, neg_smul]
  dAA i l h := hdisj _ _ (fun h' => h (emb5_inj i l h'))
  dAB i := hdisj _ _ (emb5_ne5 i)
  dAC i := hdisj _ _ (emb5_ne6 i)
  dBC := hdisj 5 6 (by decide)

end ODs
