import OD3.Family
import OD3.Lattice.Key

/-!
# The proposition on seven variables of weight 1 or 2

`N 1, …, N u` is a rational family with `N 1, …, N 6` having entries in `Zh`,
`s 1 = … = s 5 = 1` and `s 6 ∈ {1, 2}`. We first build skew matrices
`Q 1, …, Q 6` with entries in `Zh` and square `-1`, any two of which anticommute, that commute
with every matrix commuting with `N 1, …, N 6` (`qfam`), and use the matrix `e` of
the idempotent lemma, part (a) for them.
-/

open Matrix

namespace OD3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The matrices `Q` -/

lemma pair_clifford {R R' : Matrix ι ι ℚ} (hs : Rᵀ = -R) (hs' : R'ᵀ = -R')
    (h2 : R * R = (-2 : ℚ) • (1 : Matrix ι ι ℚ)) (h2' : R' * R' = (-2 : ℚ) • (1 : Matrix ι ι ℚ))
    (ha : R * R' = -(R' * R)) :
    ((1 / 2 : ℚ) • (R + R'))ᵀ = -((1 / 2 : ℚ) • (R + R')) ∧
    ((1 / 2 : ℚ) • (R - R'))ᵀ = -((1 / 2 : ℚ) • (R - R')) ∧
    (1 / 2 : ℚ) • (R + R') * ((1 / 2 : ℚ) • (R + R')) = -1 ∧
    (1 / 2 : ℚ) • (R - R') * ((1 / 2 : ℚ) • (R - R')) = -1 ∧
    (1 / 2 : ℚ) • (R + R') * ((1 / 2 : ℚ) • (R - R')) =
      -((1 / 2 : ℚ) • (R - R') * ((1 / 2 : ℚ) • (R + R'))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [transpose_smul, transpose_add, hs, hs']; module
  · rw [transpose_smul, transpose_sub, hs, hs']; module
  · simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, h2,
      h2', ha]
    module
  · simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, h2,
      h2', ha]
    module
  · simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, h2, h2', ha]
    module

lemma anti_comb {X R R' : Matrix ι ι ℚ} (h : X * R = -(R * X)) (h' : X * R' = -(R' * X))
    (c : ℚ) :
    X * (c • (R + R')) = -((c • (R + R')) * X) ∧ X * (c • (R - R')) = -((c • (R - R')) * X) := by
  constructor
  · rw [Matrix.mul_smul, Matrix.mul_add, h, h', Matrix.smul_mul, Matrix.add_mul]; module
  · rw [Matrix.mul_smul, Matrix.mul_sub, h, h', Matrix.smul_mul, Matrix.sub_mul]; module

lemma comm_comb {X R R' : Matrix ι ι ℚ} (h : X * R = R * X) (h' : X * R' = R' * X) (c : ℚ) :
    X * (c • (R + R')) = (c • (R + R')) * X ∧ X * (c • (R - R')) = (c • (R - R')) * X := by
  constructor
  · rw [Matrix.mul_smul, Matrix.mul_add, h, h', Matrix.smul_mul, Matrix.add_mul]
  · rw [Matrix.mul_smul, Matrix.mul_sub, h, h', Matrix.smul_mul, Matrix.sub_mul]

lemma lin_skew {A B : Matrix ι ι ℚ} (hA : Aᵀ = -A) (hB : Bᵀ = -B) (α β : ℚ) :
    (α • A + β • B)ᵀ = -(α • A + β • B) := by
  rw [transpose_add, transpose_smul, transpose_smul, hA, hB]; module

lemma lin_sq {A B : Matrix ι ι ℚ} (hA2 : A * A = (-2 : ℚ) • (1 : Matrix ι ι ℚ))
    (hB2 : B * B = (-2 : ℚ) • (1 : Matrix ι ι ℚ)) (hAB : A * B = -(B * A)) (α β : ℚ)
    (h : α ^ 2 + β ^ 2 = 1 / 2) : (α • A + β • B) * (α • A + β • B) = -1 := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hA2, hB2, hAB,
    smul_smul]
  have : (α * α) • (-2 : ℚ) • (1 : Matrix ι ι ℚ) + (β * β) • (-2 : ℚ) • (1 : Matrix ι ι ℚ) =
      (-1 : ℚ) • (1 : Matrix ι ι ℚ) := by
    rw [smul_smul, smul_smul, ← add_smul]; congr 1; nlinarith
  calc _ = (α * α) • (-2 : ℚ) • (1 : Matrix ι ι ℚ) + (β * β) • (-2 : ℚ) • (1 : Matrix ι ι ℚ) := by
        module
    _ = -1 := by rw [this]; simp

lemma lin_pair_anti {A B : Matrix ι ι ℚ} (hA2 : A * A = (-2 : ℚ) • (1 : Matrix ι ι ℚ))
    (hB2 : B * B = (-2 : ℚ) • (1 : Matrix ι ι ℚ)) (hAB : A * B = -(B * A)) (α β γ δ : ℚ)
    (h : α * γ + β * δ = 0) :
    (α • A + β • B) * (γ • A + δ • B) = -((γ • A + δ • B) * (α • A + β • B)) := by
  rw [← sub_eq_zero]
  have key : (α • A + β • B) * (γ • A + δ • B) - -((γ • A + δ • B) * (α • A + β • B)) =
      (-4 * (α * γ + β * δ)) • (1 : Matrix ι ι ℚ) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hA2, hB2, hAB]
    module
  rw [key, h]; simp

lemma lin_anti {A B C D : Matrix ι ι ℚ} (hAC : A * C = -(C * A)) (hAD : A * D = -(D * A))
    (hBC : B * C = -(C * B)) (hBD : B * D = -(D * B)) (α β γ δ : ℚ) :
    (α • A + β • B) * (γ • C + δ • D) = -((γ • C + δ • D) * (α • A + β • B)) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hAC, hAD, hBC,
    hBD]
  module

lemma lin_comm {X A B : Matrix ι ι ℚ} (hA : X * A = A * X) (hB : X * B = B * X) (α β : ℚ) :
    X * (α • A + β • B) = (α • A + β • B) * X := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, hA, hB, Matrix.smul_mul,
    Matrix.smul_mul]

lemma ZhMat_sub {M M' : Matrix ι ι ℚ} (hM : ∀ a b, M a b ∈ Zh) (hM' : ∀ a b, M' a b ∈ Zh) :
    ∀ a b, (M - M') a b ∈ Zh := fun a b => Zh.sub_mem (hM a b) (hM' a b)

/-- `Q` for `s 6 = 2`: `Q (2i-1) = (R (2i-1) + R (2i))/2`, `Q (2i) = (R (2i-1) - R (2i))/2`. -/
def qR (R : ℕ → Matrix ι ι ℚ) : ℕ → Matrix ι ι ℚ
  | 1 => (1/2 : ℚ) • R 1 + (1/2 : ℚ) • R 2
  | 2 => (1/2 : ℚ) • R 1 + (-1/2 : ℚ) • R 2
  | 3 => (1/2 : ℚ) • R 3 + (1/2 : ℚ) • R 4
  | 4 => (1/2 : ℚ) • R 3 + (-1/2 : ℚ) • R 4
  | 5 => (1/2 : ℚ) • R 5 + (1/2 : ℚ) • R 6
  | 6 => (1/2 : ℚ) • R 5 + (-1/2 : ℚ) • R 6
  | _ => 0

section QR
variable {R : ℕ → Matrix ι ι ℚ}
  (Rsk : ∀ a, 1 ≤ a → a ≤ 6 → (R a)ᵀ = -R a)
  (Rsq : ∀ a, 1 ≤ a → a ≤ 6 → R a * R a = (-2 : ℚ) • (1 : Matrix ι ι ℚ))
  (Ran : ∀ a b, 1 ≤ a → a ≤ 6 → 1 ≤ b → b ≤ 6 → a ≠ b → R a * R b = -(R b * R a))

lemma qv6 {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ 6) : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  omega

include Rsk Rsq Ran in
lemma qR_skew_sq (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 6) : (qR R i)ᵀ = -qR R i ∧ qR R i * qR R i = -1 := by
  rcases qv6 h1 h2 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lin_skew (Rsk 1 (by decide) (by decide)) (Rsk 2 (by decide) (by decide)) _ _,
      lin_sq (Rsq 1 (by decide) (by decide)) (Rsq 2 (by decide) (by decide))
        (Ran 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ (by norm_num)⟩
  · exact ⟨lin_skew (Rsk 1 (by decide) (by decide)) (Rsk 2 (by decide) (by decide)) _ _,
      lin_sq (Rsq 1 (by decide) (by decide)) (Rsq 2 (by decide) (by decide))
        (Ran 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ (by norm_num)⟩
  · exact ⟨lin_skew (Rsk 3 (by decide) (by decide)) (Rsk 4 (by decide) (by decide)) _ _,
      lin_sq (Rsq 3 (by decide) (by decide)) (Rsq 4 (by decide) (by decide))
        (Ran 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ (by norm_num)⟩
  · exact ⟨lin_skew (Rsk 3 (by decide) (by decide)) (Rsk 4 (by decide) (by decide)) _ _,
      lin_sq (Rsq 3 (by decide) (by decide)) (Rsq 4 (by decide) (by decide))
        (Ran 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ (by norm_num)⟩
  · exact ⟨lin_skew (Rsk 5 (by decide) (by decide)) (Rsk 6 (by decide) (by decide)) _ _,
      lin_sq (Rsq 5 (by decide) (by decide)) (Rsq 6 (by decide) (by decide))
        (Ran 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ (by norm_num)⟩
  · exact ⟨lin_skew (Rsk 5 (by decide) (by decide)) (Rsk 6 (by decide) (by decide)) _ _,
      lin_sq (Rsq 5 (by decide) (by decide)) (Rsq 6 (by decide) (by decide))
        (Ran 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ (by norm_num)⟩

include Rsq Ran in
lemma qR_anti_1 (j : ℕ) (h3 : 1 ≤ j) (h4 : j ≤ 6) (h5 : 1 ≠ j) :
    qR R 1 * qR R j = -(qR R j * qR R 1) := by
  rcases qv6 h3 h4 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h5
  · exact lin_pair_anti (Rsq 1 (by decide) (by decide)) (Rsq 2 (by decide) (by decide))
      (Ran 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _ (by norm_num)
  · exact lin_anti (Ran 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 1 4 (by decide) (by decide) (by decide) (by decide) (by decide))
      (Ran 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _
  · exact lin_anti (Ran 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 1 4 (by decide) (by decide) (by decide) (by decide) (by decide))
      (Ran 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _
  · exact lin_anti (Ran 1 5 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 1 6 (by decide) (by decide) (by decide) (by decide) (by decide))
      (Ran 2 5 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 2 6 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _
  · exact lin_anti (Ran 1 5 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 1 6 (by decide) (by decide) (by decide) (by decide) (by decide))
      (Ran 2 5 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 2 6 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _

include Rsq Ran in
lemma qR_anti_2 (j : ℕ) (h3 : 1 ≤ j) (h4 : j ≤ 6) (h5 : 2 ≠ j) :
    qR R 2 * qR R j = -(qR R j * qR R 2) := by
  rcases qv6 h3 h4 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lin_pair_anti (Rsq 1 (by decide) (by decide)) (Rsq 2 (by decide) (by decide))
      (Ran 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _ (by norm_num)
  · exact absurd rfl h5
  · exact lin_anti (Ran 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 1 4 (by decide) (by decide) (by decide) (by decide) (by decide))
      (Ran 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _
  · exact lin_anti (Ran 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 1 4 (by decide) (by decide) (by decide) (by decide) (by decide))
      (Ran 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _
  · exact lin_anti (Ran 1 5 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 1 6 (by decide) (by decide) (by decide) (by decide) (by decide))
      (Ran 2 5 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 2 6 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _
  · exact lin_anti (Ran 1 5 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 1 6 (by decide) (by decide) (by decide) (by decide) (by decide))
      (Ran 2 5 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 2 6 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _

include Rsq Ran in
lemma qR_anti_3 (j : ℕ) (h3 : 1 ≤ j) (h4 : j ≤ 6) (h5 : 3 ≠ j) :
    qR R 3 * qR R j = -(qR R j * qR R 3) := by
  rcases qv6 h3 h4 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lin_anti (Ran 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 3 2 (by decide) (by decide) (by decide) (by decide) (by decide))
      (Ran 4 1 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 4 2 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _
  · exact lin_anti (Ran 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 3 2 (by decide) (by decide) (by decide) (by decide) (by decide))
      (Ran 4 1 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 4 2 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _
  · exact absurd rfl h5
  · exact lin_pair_anti (Rsq 3 (by decide) (by decide)) (Rsq 4 (by decide) (by decide))
      (Ran 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _ (by norm_num)
  · exact lin_anti (Ran 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 3 6 (by decide) (by decide) (by decide) (by decide) (by decide))
      (Ran 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 4 6 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _
  · exact lin_anti (Ran 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 3 6 (by decide) (by decide) (by decide) (by decide) (by decide))
      (Ran 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 4 6 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _

include Rsq Ran in
lemma qR_anti_4 (j : ℕ) (h3 : 1 ≤ j) (h4 : j ≤ 6) (h5 : 4 ≠ j) :
    qR R 4 * qR R j = -(qR R j * qR R 4) := by
  rcases qv6 h3 h4 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lin_anti (Ran 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 3 2 (by decide) (by decide) (by decide) (by decide) (by decide))
      (Ran 4 1 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 4 2 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _
  · exact lin_anti (Ran 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 3 2 (by decide) (by decide) (by decide) (by decide) (by decide))
      (Ran 4 1 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 4 2 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _
  · exact lin_pair_anti (Rsq 3 (by decide) (by decide)) (Rsq 4 (by decide) (by decide))
      (Ran 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _ (by norm_num)
  · exact absurd rfl h5
  · exact lin_anti (Ran 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 3 6 (by decide) (by decide) (by decide) (by decide) (by decide))
      (Ran 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 4 6 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _
  · exact lin_anti (Ran 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 3 6 (by decide) (by decide) (by decide) (by decide) (by decide))
      (Ran 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 4 6 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _

include Rsq Ran in
lemma qR_anti_5 (j : ℕ) (h3 : 1 ≤ j) (h4 : j ≤ 6) (h5 : 5 ≠ j) :
    qR R 5 * qR R j = -(qR R j * qR R 5) := by
  rcases qv6 h3 h4 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lin_anti (Ran 5 1 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 5 2 (by decide) (by decide) (by decide) (by decide) (by decide))
      (Ran 6 1 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 6 2 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _
  · exact lin_anti (Ran 5 1 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 5 2 (by decide) (by decide) (by decide) (by decide) (by decide))
      (Ran 6 1 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 6 2 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _
  · exact lin_anti (Ran 5 3 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 5 4 (by decide) (by decide) (by decide) (by decide) (by decide))
      (Ran 6 3 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 6 4 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _
  · exact lin_anti (Ran 5 3 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 5 4 (by decide) (by decide) (by decide) (by decide) (by decide))
      (Ran 6 3 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 6 4 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _
  · exact absurd rfl h5
  · exact lin_pair_anti (Rsq 5 (by decide) (by decide)) (Rsq 6 (by decide) (by decide))
      (Ran 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _ (by norm_num)

include Rsq Ran in
lemma qR_anti_6 (j : ℕ) (h3 : 1 ≤ j) (h4 : j ≤ 6) (h5 : 6 ≠ j) :
    qR R 6 * qR R j = -(qR R j * qR R 6) := by
  rcases qv6 h3 h4 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lin_anti (Ran 5 1 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 5 2 (by decide) (by decide) (by decide) (by decide) (by decide))
      (Ran 6 1 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 6 2 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _
  · exact lin_anti (Ran 5 1 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 5 2 (by decide) (by decide) (by decide) (by decide) (by decide))
      (Ran 6 1 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 6 2 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _
  · exact lin_anti (Ran 5 3 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 5 4 (by decide) (by decide) (by decide) (by decide) (by decide))
      (Ran 6 3 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 6 4 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _
  · exact lin_anti (Ran 5 3 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 5 4 (by decide) (by decide) (by decide) (by decide) (by decide))
      (Ran 6 3 (by decide) (by decide) (by decide) (by decide) (by decide)) (Ran 6 4 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _
  · exact lin_pair_anti (Rsq 5 (by decide) (by decide)) (Rsq 6 (by decide) (by decide))
      (Ran 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)) _ _ _ _ (by norm_num)
  · exact absurd rfl h5

include Rsk Rsq Ran in
lemma qR_clifford : CliffordFamily (qR R) 6 := by
  refine ⟨fun i h1 h2 => qR_skew_sq Rsk Rsq Ran i h1 h2, fun i j h1 h2 h3 h4 h5 => ?_⟩
  rcases qv6 h1 h2 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact qR_anti_1 Rsq Ran j h3 h4 h5
  · exact qR_anti_2 Rsq Ran j h3 h4 h5
  · exact qR_anti_3 Rsq Ran j h3 h4 h5
  · exact qR_anti_4 Rsq Ran j h3 h4 h5
  · exact qR_anti_5 Rsq Ran j h3 h4 h5
  · exact qR_anti_6 Rsq Ran j h3 h4 h5

end QR

lemma qR_Zh {R : ℕ → Matrix ι ι ℚ} (hR : ∀ a, 1 ≤ a → a ≤ 6 → ∀ x y, R a x y ∈ Zh) :
    ∀ i x y, qR R i x y ∈ Zh := by
  have h12 : (1/2 : ℚ) ∈ Zh := ⟨1, 1, by norm_num⟩
  have hm12 : (-1/2 : ℚ) ∈ Zh := ⟨1, -1, by norm_num⟩
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  · exact fun x y => Zh.zero_mem
  · exact ZhMat.add (ZhMat.smul (hR 1 (by decide) (by decide)) h12) (ZhMat.smul (hR 2 (by decide) (by decide)) h12)
  · exact ZhMat.add (ZhMat.smul (hR 1 (by decide) (by decide)) h12) (ZhMat.smul (hR 2 (by decide) (by decide)) hm12)
  · exact ZhMat.add (ZhMat.smul (hR 3 (by decide) (by decide)) h12) (ZhMat.smul (hR 4 (by decide) (by decide)) h12)
  · exact ZhMat.add (ZhMat.smul (hR 3 (by decide) (by decide)) h12) (ZhMat.smul (hR 4 (by decide) (by decide)) hm12)
  · exact ZhMat.add (ZhMat.smul (hR 5 (by decide) (by decide)) h12) (ZhMat.smul (hR 6 (by decide) (by decide)) h12)
  · exact ZhMat.add (ZhMat.smul (hR 5 (by decide) (by decide)) h12) (ZhMat.smul (hR 6 (by decide) (by decide)) hm12)
  · exact fun x y => Zh.zero_mem

lemma qR_comm {R : ℕ → Matrix ι ι ℚ} (X : Matrix ι ι ℚ)
    (hXR : ∀ a, 1 ≤ a → a ≤ 6 → X * R a = R a * X) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 6) :
    X * qR R i = qR R i * X := by
  rcases qv6 h1 h2 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lin_comm (hXR 1 (by decide) (by decide)) (hXR 2 (by decide) (by decide)) _ _
  · exact lin_comm (hXR 1 (by decide) (by decide)) (hXR 2 (by decide) (by decide)) _ _
  · exact lin_comm (hXR 3 (by decide) (by decide)) (hXR 4 (by decide) (by decide)) _ _
  · exact lin_comm (hXR 3 (by decide) (by decide)) (hXR 4 (by decide) (by decide)) _ _
  · exact lin_comm (hXR 5 (by decide) (by decide)) (hXR 6 (by decide) (by decide)) _ _
  · exact lin_comm (hXR 5 (by decide) (by decide)) (hXR 6 (by decide) (by decide)) _ _

/-- `Q` for `s 6 = 1`: `Q i = N i` for `i ≤ 6`. -/
def qOne (N : ℕ → Matrix ι ι ℚ) : ℕ → Matrix ι ι ℚ := fun i => if 1 ≤ i ∧ i ≤ 6 then N i else 0

section QFam

variable {N : ℕ → Matrix ι ι ℚ} {s : ℕ → ℕ} {u : ℕ}

/-- The matrices `Q` of the proof of the proposition on seven variables of weight 1 or 2. -/
lemma qfam (hu : 6 ≤ u) (hN : RatFam N s u) (hZ : ∀ i, 1 ≤ i → i ≤ 6 → ∀ a b, N i a b ∈ Zh)
    (hs1 : ∀ i, 1 ≤ i → i ≤ 5 → s i = 1) (hs6 : s 6 = 1 ∨ s 6 = 2) :
    ∃ Q : ℕ → Matrix ι ι ℚ, CliffordFamily Q 6 ∧ (∀ i a b, Q i a b ∈ Zh) ∧
      ∀ X : Matrix ι ι ℚ, (∀ i, 1 ≤ i → i ≤ 6 → X * N i = N i * X) →
        ∀ i, 1 ≤ i → i ≤ 6 → X * Q i = Q i * X := by
  have sk : ∀ i, 1 ≤ i → i ≤ 6 → (N i)ᵀ = -N i := fun i h1 h2 => hN.skew i h1 (by omega)
  have an : ∀ i j, 1 ≤ i → i ≤ 6 → 1 ≤ j → j ≤ 6 → i ≠ j → N i * N j = -(N j * N i) :=
    fun i j h1 h2 h3 h4 h5 => hN.anti i j h1 (by omega) h3 (by omega) h5
  have sq1 : ∀ i, 1 ≤ i → i ≤ 5 → N i * N i = -1 := by
    intro i h1 h2; rw [hN.sq i h1 (by omega), hs1 i h1 h2]; simp
  rcases hs6 with h6 | h6
  · -- Q = N
    refine ⟨qOne N, ⟨fun i h1 h2 => ?_, fun i j h1 h2 h3 h4 h5 => ?_⟩, fun i a b => ?_, ?_⟩
    · simp only [qOne, h1, h2, and_self, if_true]
      refine ⟨sk i h1 h2, ?_⟩
      rcases Nat.lt_or_ge i 6 with h | h
      · exact sq1 i h1 (by omega)
      · have : i = 6 := by omega
        subst this; rw [hN.sq 6 (by norm_num) hu, h6]; simp
    · simp only [qOne, h1, h2, h3, h4, and_self, if_true]
      exact an i j h1 h2 h3 h4 h5
    · simp only [qOne]
      split_ifs with h
      · exact hZ i h.1 h.2 a b
      · exact Zh.zero_mem
    · intro X hX i h1 h2
      simp only [qOne, h1, h2, and_self, if_true]
      exact hX i h1 h2
  · -- the matrices R and the pairs
    have sq6 : N 6 * N 6 = (-2 : ℚ) • (1 : Matrix ι ι ℚ) := by
      rw [hN.sq 6 (by norm_num) hu, h6]; simp
    let R : ℕ → Matrix ι ι ℚ := fun a => if a = 6 then N 6 else N a * N 6
    have hRa : ∀ a, a ≠ 6 → R a = N a * N 6 := fun a h => by simp [R, h]
    have hR6 : R 6 = N 6 := by simp [R]
    have Rsk : ∀ a, 1 ≤ a → a ≤ 6 → (R a)ᵀ = -R a := by
      intro a h1 h2
      by_cases h : a = 6
      · subst h; rw [hR6]; exact sk 6 (by norm_num) le_rfl
      · rw [hRa a h, transpose_mul, sk 6 (by norm_num) le_rfl, sk a h1 h2, neg_mul_neg,
          an 6 a (by norm_num) le_rfl h1 h2 (Ne.symm h)]
    have Rsq : ∀ a, 1 ≤ a → a ≤ 6 → R a * R a = (-2 : ℚ) • (1 : Matrix ι ι ℚ) := by
      intro a h1 h2
      by_cases h : a = 6
      · subst h; rw [hR6]; exact sq6
      · rw [hRa a h]
        have e : N a * N 6 * (N a * N 6) = -(N a * N a * (N 6 * N 6)) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (N 6), an 6 a (by norm_num) le_rfl h1 h2
            (Ne.symm h)]
          simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
        rw [e, sq1 a h1 (by omega), sq6]; simp
    have Ran : ∀ a b, 1 ≤ a → a ≤ 6 → 1 ≤ b → b ≤ 6 → a ≠ b → R a * R b = -(R b * R a) := by
      intro a b h1 h2 h3 h4 hab
      have a6 := an a 6 h1 h2 (by norm_num) le_rfl
      have b6 := an b 6 h3 h4 (by norm_num) le_rfl
      by_cases ha : a = 6
      · subst ha
        have hb : b ≠ 6 := Ne.symm hab
        rw [hR6, hRa b hb]
        rw [← Matrix.mul_assoc, an 6 b (by norm_num) le_rfl h3 h4 hab, Matrix.neg_mul,
          Matrix.mul_assoc]
      by_cases hb : b = 6
      · subst hb
        rw [hR6, hRa a ha]
        rw [← Matrix.mul_assoc (N 6), an 6 a (by norm_num) le_rfl h1 h2 (Ne.symm ha),
          Matrix.neg_mul, neg_neg]
      rw [hRa a ha, hRa b hb]
      have e1 : N a * N 6 * (N b * N 6) = -(N a * N b * (N 6 * N 6)) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (N 6), an 6 b (by norm_num) le_rfl h3 h4
          (Ne.symm hb)]
        simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      have e2 : N b * N 6 * (N a * N 6) = -(N b * N a * (N 6 * N 6)) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (N 6), an 6 a (by norm_num) le_rfl h1 h2
          (Ne.symm ha)]
        simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      rw [e1, e2, an a b h1 h2 h3 h4 hab]
      simp only [Matrix.neg_mul, neg_neg]
    refine ⟨qR R, qR_clifford Rsk Rsq Ran, qR_Zh fun a h1 h2 => ?_, fun X hX i h1 h2 =>
      qR_comm X (fun a g1 g2 => ?_) i h1 h2⟩
    · have hN6 : ∀ x y, N 6 x y ∈ Zh := hZ 6 (by norm_num) le_rfl
      by_cases h : a = 6
      · subst h; rw [hR6]; exact hN6
      · rw [hRa a h]; exact ZhMat.mul (hZ a h1 h2) hN6
    · by_cases h : a = 6
      · subst h; rw [hR6]; exact hX 6 (by norm_num) le_rfl
      · rw [hRa a h, ← Matrix.mul_assoc, hX a g1 g2, Matrix.mul_assoc, hX 6 (by norm_num) le_rfl,
          ← Matrix.mul_assoc]

end QFam

/-! ## The proposition on seven variables of weight 1 or 2 -/

lemma half_two_sq {s x y : ℤ} (h : 2 * s = x ^ 2 + y ^ 2) : ∃ a b : ℤ, s = a ^ 2 + b ^ 2 := by
  have hev : Even (x + y) := by
    have : Even ((x + y) ^ 2) := ⟨s + x * y, by linear_combination (-1 : ℤ) * h⟩
    exact (Int.even_pow' (by norm_num)).1 this
  obtain ⟨a, ha⟩ := hev
  refine ⟨a, a - y, ?_⟩
  have hx : x = 2 * a - y := by linarith
  subst hx
  nlinarith

lemma half_two_sq2 {s x y : ℤ} (h : 2 * s = x ^ 2 + 2 * y ^ 2) :
    ∃ a b : ℤ, s = a ^ 2 + 2 * b ^ 2 := by
  have hev : Even x := by
    have : Even (x ^ 2) := ⟨s - y ^ 2, by linear_combination (-1 : ℤ) * h⟩
    exact (Int.even_pow' (by norm_num)).1 this
  obtain ⟨a, ha⟩ := hev
  refine ⟨y, a, ?_⟩
  subst ha
  nlinarith

section Seven

variable {n u : ℕ} {N : ℕ → Matrix (Fin n) (Fin n) ℚ} {s : ℕ → ℕ}

/-- The matrix `e` of the proof of the proposition on seven variables of weight 1 or 2. -/
lemma bseven_e (hu : 6 ≤ u) (hN : RatFam N s u) (hZ : ∀ i, 1 ≤ i → i ≤ 6 → ∀ a b, N i a b ∈ Zh)
    (hs1 : ∀ i, 1 ≤ i → i ≤ 5 → s i = 1) (hs6 : s 6 = 1 ∨ s 6 = 2) :
    ∃ e : Matrix (Fin n) (Fin n) ℚ, eᵀ = e ∧ e * e = e ∧ (∀ a b, e a b ∈ Zh) ∧
      (Module.finrank ℚ (rng e) : ℚ) = n / 8 ∧
      ∀ X, (∀ i, 1 ≤ i → i ≤ 6 → X * N i = N i * X) → X * e = e * X := by
  obtain ⟨Q, hQ, hQZ, hQc⟩ := qfam hu hN hZ hs1 hs6
  obtain ⟨h1, h2, h3⟩ := eidem_a Q hQ
  refine ⟨e6 Q, h1, h2, (eidem_Zh Q hQZ).1, ?_,
    fun X hX => (eidem_commute Q 6 X (hQc X hX)).1 le_rfl⟩
  rw [finrank_rng h2, h3, Fintype.card_fin]

/-- `X_i = N 1 ⋯ N 6 N i` -/
lemma bseven_X (hN : RatFam N s u) (hs1 : ∀ i, 1 ≤ i → i ≤ 5 → s i = 1) (i : ℕ) (hi7 : 7 ≤ i)
    (hiu : i ≤ u) :
    (lprod N [1, 2, 3, 4, 5, 6, i])ᵀ = lprod N [1, 2, 3, 4, 5, 6, i] ∧
    lprod N [1, 2, 3, 4, 5, 6, i] * lprod N [1, 2, 3, 4, 5, 6, i] =
      ((s 6 * s i : ℕ) : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) ∧
    ∀ m, 1 ≤ m → m ≤ 6 → N m * lprod N [1, 2, 3, 4, 5, 6, i] = lprod N [1, 2, 3, 4, 5, 6, i] * N m := by
  set L := [1, 2, 3, 4, 5, 6, i]
  have hmem : ∀ k ∈ L, 1 ≤ k ∧ k ≤ u := by
    intro k hk
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  have hL : L.Nodup := by
    simp [L]; omega
  have hA : AntiOn N L := fun a ha b hb hab =>
    hN.anti a b (hmem a ha).1 (hmem a ha).2 (hmem b hb).1 (hmem b hb).2 hab
  have h := signs_a_list N (fun k => (s k : ℚ)) L hL (fun k hk => hN.skew k (hmem k hk).1 (hmem k hk).2)
    (fun k hk => hN.sq k (hmem k hk).1 (hmem k hk).2) hA
  have hlen : L.length = 7 := rfl
  have hsgn : (-1 : ℚ) ^ (L.length * (L.length + 1) / 2) = 1 := by rw [hlen]; norm_num
  have hprod : (L.map fun k => (s k : ℚ)).prod = ((s 6 * s i : ℕ) : ℚ) := by
    simp only [L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      hs1 1 (by norm_num) (by norm_num), hs1 2 (by norm_num) (by norm_num),
      hs1 3 (by norm_num) (by norm_num), hs1 4 (by norm_num) (by norm_num),
      hs1 5 (by norm_num) (by norm_num)]
    push_cast; ring
  rw [hsgn, one_smul, one_mul, hprod] at h
  refine ⟨h.1, h.2, fun m h1 h2 => ?_⟩
  have hm : m ∈ L := by simp only [L, List.mem_cons, List.not_mem_nil, or_false]; omega
  rw [lprod_self N L hL hA m hm, hlen]; norm_num

/-- `Y = N i N l` -/
lemma bseven_Y (hN : RatFam N s u) (i l : ℕ) (hi7 : 7 ≤ i) (hil : i < l) (hlu : l ≤ u) :
    (lprod N [i, l])ᵀ = -lprod N [i, l] ∧
    lprod N [i, l] * lprod N [i, l] = (-((s i * s l : ℕ) : ℚ)) • (1 : Matrix (Fin n) (Fin n) ℚ) ∧
    ∀ m, 1 ≤ m → m ≤ 6 → N m * lprod N [i, l] = lprod N [i, l] * N m := by
  set L := [i, l]
  have hmem : ∀ k ∈ L, 1 ≤ k ∧ k ≤ u := by
    intro k hk
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  have hL : L.Nodup := by
    simp [L]; omega
  have hA : AntiOn N L := fun a ha b hb hab =>
    hN.anti a b (hmem a ha).1 (hmem a ha).2 (hmem b hb).1 (hmem b hb).2 hab
  have h := signs_a_list N (fun k => (s k : ℚ)) L hL (fun k hk => hN.skew k (hmem k hk).1 (hmem k hk).2)
    (fun k hk => hN.sq k (hmem k hk).1 (hmem k hk).2) hA
  have hlen : L.length = 2 := rfl
  have hsgn : (-1 : ℚ) ^ (L.length * (L.length + 1) / 2) = -1 := by rw [hlen]; norm_num
  have hprod : (L.map fun k => (s k : ℚ)).prod = ((s i * s l : ℕ) : ℚ) := by
    simp only [L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast; ring
  rw [hsgn, hprod, neg_one_smul, neg_one_mul] at h
  refine ⟨h.1, h.2, fun m h1 h2 => ?_⟩
  have hmi : N m * N i = -(N i * N m) := hN.anti m i h1 (by omega) (by omega) (by omega) (by omega)
  have hml : N m * N l = -(N l * N m) := hN.anti m l h1 (by omega) (by omega) hlu (by omega)
  have := lprod_anti N L (N m) (fun k hk => by
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with hk | hk
    · rw [hk]; exact hmi
    · rw [hk]; exact hml)
  rw [this, hlen]; norm_num

end Seven

/-- The proposition on seven variables of weight 1 or 2, part (a). -/
theorem b_seven_a {n u : ℕ} (hu : 7 ≤ u) (N : ℕ → Matrix (Fin n) (Fin n) ℚ) (s : ℕ → ℕ)
    (hN : RatFam N s u) (hpos : ∀ i, 1 ≤ i → i ≤ u → 0 < s i)
    (hZ : ∀ i, 1 ≤ i → i ≤ 6 → ∀ a b, N i a b ∈ Zh)
    (hs1 : ∀ i, 1 ≤ i → i ≤ 5 → s i = 1) (hs6 : s 6 = 1 ∨ s 6 = 2)
    (hns : ¬ IsSquare (s 6 * s 7)) : 16 ∣ n := by
  obtain ⟨e, he1, he2, heZ, hdim, hcomm⟩ := bseven_e (by omega) hN hZ hs1 hs6
  obtain ⟨sb, b, j, hj⟩ := latgen_exists_basis e he1 he2 heZ
  obtain ⟨hX1, hX2, hXc⟩ := bseven_X hN hs1 7 le_rfl hu
  have hd : 0 < s 6 * s 7 := Nat.mul_pos (hpos 6 (by norm_num) (by omega)) (hpos 7 (by norm_num) hu)
  obtain ⟨k, hk, -⟩ := key_a e he1 he2 heZ b j hj (s 6 * s 7) hd hns _ hX1
    (hcomm _ fun m h1 h2 => (hXc m h1 h2).symm) hX2
  rw [hk] at hdim
  have h16 : (n : ℚ) = 16 * k := by push_cast at hdim; linarith
  exact ⟨k, by exact_mod_cast h16⟩

/-- The proposition on seven variables of weight 1 or 2, part (b). -/
theorem b_seven_b {n u : ℕ} (hu : 7 ≤ u) (N : ℕ → Matrix (Fin n) (Fin n) ℚ) (s : ℕ → ℕ)
    (hN : RatFam N s u) (hpos : ∀ i, 1 ≤ i → i ≤ u → 0 < s i)
    (hZ : ∀ i, 1 ≤ i → i ≤ 6 → ∀ a b, N i a b ∈ Zh)
    (hs1 : ∀ i, 1 ≤ i → i ≤ 5 → s i = 1) (hs6 : s 6 = 1 ∨ s 6 = 2)
    (hn : n % 32 = 16) :
    ∃ ε : ℕ, ε ≤ 1 ∧
      (∀ i, 7 ≤ i → i ≤ u → ∃ x y : ℤ, (s i : ℤ) = x ^ 2 + 2 ^ ε * y ^ 2) ∧
      (∀ i l, 7 ≤ i → i < l → l ≤ u → ∃ z : ℤ, ((s i * s l : ℕ) : ℤ) = 2 ^ ε * z ^ 2) := by
  obtain ⟨e, he1, he2, heZ, hdim, hcomm⟩ := bseven_e (by omega) hN hZ hs1 hs6
  obtain ⟨sb, b, j, hj⟩ := latgen_exists_basis e he1 he2 heZ
  have hkodd : ∀ k, Module.finrank ℚ (rng e) = 2 * k → Odd k := by
    intro k hk
    rw [hk] at hdim
    have h16 : (n : ℚ) = 16 * k := by push_cast at hdim; linarith
    have h16' : n = 16 * k := by exact_mod_cast h16
    rw [Nat.odd_iff]; omega
  refine ⟨if Even j then 0 else 1, by split_ifs <;> norm_num, fun i hi7 hiu => ?_,
    fun i l hi7 hil hlu => ?_⟩
  · -- s 6 * s i = x² + 2^ε y²
    have hform : ∃ x y : ℤ, ((s 6 * s i : ℕ) : ℤ) = x ^ 2 + 2 ^ (if Even j then 0 else 1) * y ^ 2 := by
      by_cases hsq : IsSquare (s 6 * s i)
      · obtain ⟨r, hr⟩ := hsq
        exact ⟨r, 0, by rw [hr]; push_cast; ring_nf⟩
      · obtain ⟨hX1, hX2, hXc⟩ := bseven_X hN hs1 i hi7 hiu
        have hd : 0 < s 6 * s i :=
          Nat.mul_pos (hpos 6 (by norm_num) (by omega)) (hpos i (by omega) hiu)
        obtain ⟨k, hk, hodd⟩ := key_a e he1 he2 heZ b j hj (s 6 * s i) hd hsq _ hX1
          (hcomm _ fun m h1 h2 => (hXc m h1 h2).symm) hX2
        have h := hodd (hkodd k hk)
        by_cases hje : Even j
        · obtain ⟨x, y, hxy⟩ := h.1 hje
          exact ⟨x, y, by rw [if_pos hje]; push_cast at hxy ⊢; linear_combination hxy⟩
        · obtain ⟨x, y, hxy⟩ := h.2 (Int.not_even_iff_odd.1 hje)
          exact ⟨x, y, by rw [if_neg hje]; push_cast at hxy ⊢; linear_combination hxy⟩
    obtain ⟨x, y, hxy⟩ := hform
    rcases hs6 with h6 | h6
    · exact ⟨x, y, by rw [h6, one_mul] at hxy; exact hxy⟩
    · rw [h6] at hxy
      push_cast at hxy
      by_cases hje : Even j
      · simp only [if_pos hje, pow_zero, one_mul] at hxy ⊢
        exact half_two_sq hxy
      · simp only [if_neg hje, pow_one] at hxy ⊢
        exact half_two_sq2 hxy
  · obtain ⟨hY1, hY2, hYc⟩ := bseven_Y hN i l hi7 hil hlu
    have hd : 0 < s i * s l := Nat.mul_pos (hpos i (by omega) (by omega)) (hpos l (by omega) hlu)
    obtain ⟨k, hk, hodd⟩ := key_b e he1 he2 heZ b j hj (s i * s l) hd _ hY1
      (hcomm _ fun m h1 h2 => (hYc m h1 h2).symm) hY2
    have h := hodd (hkodd k hk)
    by_cases hje : Even j
    · obtain ⟨x, hx⟩ := h.1 hje
      exact ⟨x, by rw [if_pos hje, hx]; ring⟩
    · obtain ⟨x, hx⟩ := h.2 (Int.not_even_iff_odd.1 hje)
      exact ⟨x, by rw [if_neg hje, hx]; ring⟩

end OD3
