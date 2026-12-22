import OD3.Rational.Kron
import OD4.FiveQ.Double
import OD4.Doubling.Defs

/-!
# The four-part doubling: lemmas

* `kr_anti_of_symm`, `kr_anti_of_skew`: when `X ⊗ V` and `Y ⊗ W` satisfy the equation of a design.
* `kr_family`: one class of matrices with a common factor of order 2.
* `append_isOD`: two designs that fit together.
-/

open Matrix OD3 OD3.Statement
open scoped Kronecker

namespace OD4.Doubling

/-- the entries of an explicit matrix, by evaluation -/
lemma dec01 {m : ℕ} (V : Fin m → Fin m → ℤ)
    (h : decide (∀ i j, V i j = 0 ∨ V i j = 1 ∨ V i j = -1) = true) : Entries01 V := by
  have h1 := of_decide_eq_true h
  exact h1

/-- the supports of two explicit matrices, by evaluation -/
lemma decD {m : ℕ} (V W : Fin m → Fin m → ℤ) (h : decide (∀ i j, V i j = 0 ∨ W i j = 0) = true) :
    SuppDisjoint V W := by
  have h1 := of_decide_eq_true h
  exact h1

lemma one01 : Entries01 (1 : Matrix (Fin 2) (Fin 2) ℤ) :=
  dec01 (1 : Matrix (Fin 2) (Fin 2) ℤ) (by decide)

variable {n : ℕ}

lemma kr_mul (X Y : Matrix (Fin n) (Fin n) ℤ) (V W : Matrix (Fin 2) (Fin 2) ℤ) :
    kr X V * (kr Y W)ᵀ = kr (X * Yᵀ) (V * Wᵀ) := by
  unfold kr
  rw [transpose_submatrix, submatrix_mul_equiv, ← kroneckerMap_transpose, mul_kronecker_mul]

lemma kr_orth {X : Matrix (Fin n) (Fin n) ℤ} {V : Matrix (Fin 2) (Fin 2) ℤ} {x v : ℕ}
    (hX : X * Xᵀ = (x : ℤ) • 1) (hV : V * Vᵀ = (v : ℤ) • 1) :
    kr X V * (kr X V)ᵀ = ((v * x : ℕ) : ℤ) • 1 := by
  rw [kr_mul, hX, hV]
  unfold kr
  rw [smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul]
  ext a b
  show ((x : ℤ) * v) * (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℤ) _ _ = _
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.one_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  push_cast
  ring

/-- If `V Wᵀ` is symmetric, the equation for `X, Y` gives the equation for `X ⊗ V, Y ⊗ W`. -/
lemma kr_anti_of_symm {X Y : Matrix (Fin n) (Fin n) ℤ} {V W : Matrix (Fin 2) (Fin 2) ℤ} (h : Anti X Y)
    (hVW : W * Vᵀ = V * Wᵀ) : Anti (kr X V) (kr Y W) := by
  unfold Anti at h ⊢
  rw [kr_mul, kr_mul, hVW]
  ext a b
  have h1 := congrFun (congrFun h ((pos n).symm a).1) ((pos n).symm b).1
  show (X * Yᵀ) _ _ * (V * Wᵀ) _ _ + (Y * Xᵀ) _ _ * (V * Wᵀ) _ _ = 0
  rw [← add_mul]
  exact mul_eq_zero_of_left h1 _

/-- If `V Wᵀ` is skew, the matrices `X ⊗ V, Y ⊗ W` for amicable `X, Y` satisfy the equation of a design. -/
lemma kr_anti_of_skew {X Y : Matrix (Fin n) (Fin n) ℤ} {V W : Matrix (Fin 2) (Fin 2) ℤ} (h : Amicable X Y)
    (hVW : W * Vᵀ = -(V * Wᵀ)) : Anti (kr X V) (kr Y W) := by
  unfold Amicable at h
  unfold Anti
  rw [kr_mul, kr_mul, hVW, ← h]
  ext a b
  simp [kr]

lemma kr_entries {X : Matrix (Fin n) (Fin n) ℤ} {V : Matrix (Fin 2) (Fin 2) ℤ} (hX : Entries01 X)
    (hV : ∀ i j, V i j = 0 ∨ V i j = 1 ∨ V i j = -1) : Entries01 (kr X V) :=
  fun _ _ => E01_mul (hX _ _) (hV _ _)

/-- disjoint supports of the first factors -/
lemma kr_disj {X Y : Matrix (Fin n) (Fin n) ℤ} (V W : Matrix (Fin 2) (Fin 2) ℤ) (h : SuppDisjoint X Y) :
    SuppDisjoint (kr X V) (kr Y W) := by
  intro a b
  rcases h ((pos n).symm a).1 ((pos n).symm b).1 with e | e
  · exact Or.inl (mul_eq_zero_of_left e _)
  · exact Or.inr (mul_eq_zero_of_left e _)

/-- disjoint supports of the second factors -/
lemma kr_disj' (X Y : Matrix (Fin n) (Fin n) ℤ) {V W : Matrix (Fin 2) (Fin 2) ℤ}
    (h : ∀ i j, V i j = 0 ∨ W i j = 0) : SuppDisjoint (kr X V) (kr Y W) := by
  intro a b
  rcases h ((pos n).symm a).2 ((pos n).symm b).2 with e | e
  · exact Or.inl (mul_eq_zero_of_right _ e)
  · exact Or.inr (mul_eq_zero_of_right _ e)

/-- one class of matrices with a common factor -/
lemma kr_family {p : ℕ} {M : Fin p → Matrix (Fin n) (Fin n) ℤ} {w : Fin p → ℕ} {V : Matrix (Fin 2) (Fin 2) ℤ}
    {v : ℕ} (h1 : ∀ a, Entries01 (M a)) (h2 : ∀ a a', a ≠ a' → SuppDisjoint (M a) (M a'))
    (h3 : ∀ a, M a * (M a)ᵀ = ((w a : ℕ) : ℤ) • 1) (h4 : ∀ a a', a ≠ a' → Anti (M a) (M a'))
    (hV : ∀ i j, V i j = 0 ∨ V i j = 1 ∨ V i j = -1) (hV2 : V * Vᵀ = (v : ℤ) • 1) :
    IsOD (2 * n) p (fun a => v * w a) (fun a => kr (M a) V) :=
  ⟨fun a => kr_entries (h1 a) hV, fun a a' h => kr_disj V V (h2 a a' h), fun a => kr_orth (h3 a) hV2,
    fun a a' h => kr_anti_of_symm (h4 a a' h) rfl⟩

/-- Two designs with disjoint supports that satisfy the equations with each other are one design. -/
lemma append_isOD {m p q : ℕ} {s : Fin p → ℕ} {t : Fin q → ℕ} {D : Fin p → Matrix (Fin m) (Fin m) ℤ}
    {E : Fin q → Matrix (Fin m) (Fin m) ℤ} (hD : IsOD m p s D) (hE : IsOD m q t E)
    (h1 : ∀ a c, SuppDisjoint (D a) (E c)) (h2 : ∀ a c, Anti (D a) (E c)) :
    IsOD m (p + q) (Fin.append s t) (Fin.append D E) := by
  refine ⟨fun i => ?_, fun i j => ?_, fun i => ?_, fun i j => ?_⟩
  · refine Fin.addCases (fun a => ?_) (fun c => ?_) i
    · rw [Fin.append_left]; exact hD.entries a
    · rw [Fin.append_right]; exact hE.entries c
  · refine Fin.addCases (fun a => ?_) (fun c => ?_) i <;> refine Fin.addCases (fun a' => ?_) (fun c' => ?_) j <;>
      intro h <;> simp only [Fin.append_left, Fin.append_right]
    · exact hD.disjoint a a' fun e => h (by rw [e])
    · exact h1 a c'
    · exact fun x y => (h1 a' c x y).symm
    · exact hE.disjoint c c' fun e => h (by rw [e])
  · refine Fin.addCases (fun a => ?_) (fun c => ?_) i
    · rw [Fin.append_left, Fin.append_left]; exact hD.orth a
    · rw [Fin.append_right, Fin.append_right]; exact hE.orth c
  · refine Fin.addCases (fun a => ?_) (fun c => ?_) i <;> refine Fin.addCases (fun a' => ?_) (fun c' => ?_) j <;>
      intro h <;> simp only [Fin.append_left, Fin.append_right]
    · exact hD.anti a a' fun e => h (by rw [e])
    · exact h2 a c'
    · rw [add_comm]; exact h2 a' c
    · exact hE.anti c c' fun e => h (by rw [e])

/-- a common property of all matrices of a list that is put together from two lists -/
lemma append_all {α : Type*} {p q : ℕ} {D : Fin p → α} {E : Fin q → α} {P : α → Prop} (h1 : ∀ a, P (D a))
    (h2 : ∀ c, P (E c)) (i : Fin (p + q)) : P (Fin.append D E i) := by
  refine Fin.addCases (fun a => ?_) (fun c => ?_) i
  · rw [Fin.append_left]; exact h1 a
  · rw [Fin.append_right]; exact h2 c

end OD4.Doubling
