import ODs.Statement

/-!
# Non-vacuity check: a (3,3)-family of order 16

The hypotheses of the theorems of `Statement.lean` are satisfiable: the eight anticommuting
skew signed permutation matrices `Ω_1, ..., Ω_8` of order 16 of the classical designs `OD(8; 1_8)`
and `OD(16; 1_9)` (`Ω_i = ω_i ⊗ K` for `i ≤ 7` and `Ω_8 = I_8 ⊗ L`) give the (3,3)-family
`A₁ = Ω_1, A₂ = Ω_2, A₃ = Ω_3, B = Ω_4 + Ω_5, C = Ω_6 + Ω_7 + Ω_8`.  The matrices are given by
tables (row `j` of `Ω_a` has the entry `S a j` in the column `P a j`), and the facts about the
tables are checked by `decide`.  This file is not needed for the theorems.
-/

open Matrix

namespace ODs
namespace Example

/-- the signed permutation matrix with row `j` equal to `s j` times the unit row `p j` -/
def spm (p : Fin 16 → Fin 16) (s : Fin 16 → ℤ) : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun j k => if k = p j then s j else 0

lemma spm_apply (p : Fin 16 → Fin 16) (s : Fin 16 → ℤ) (j k : Fin 16) :
    spm p s j k = if k = p j then s j else 0 := rfl

lemma spm_mul (p q : Fin 16 → Fin 16) (s t : Fin 16 → ℤ) :
    spm p s * spm q t = spm (fun j => q (p j)) (fun j => s j * t (p j)) := by
  ext j k
  rw [mul_apply, Finset.sum_eq_single (p j)]
  · simp only [spm_apply, if_true]
    split_ifs <;> simp
  · intro m _ hm
    rw [spm_apply, if_neg hm, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma spm_neg (p : Fin 16 → Fin 16) (s : Fin 16 → ℤ) : -spm p s = spm p (fun j => -s j) := by
  ext j k
  simp only [neg_apply, spm_apply]
  split_ifs <;> simp

lemma spm_one : (1 : Matrix (Fin 16) (Fin 16) ℤ) = spm (fun j => j) (fun _ => 1) := by
  ext j k
  rw [one_apply, spm_apply]
  by_cases h : j = k
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma spm_transpose (p : Fin 16 → Fin 16) (s : Fin 16 → ℤ) (hp : ∀ j, p (p j) = j) :
    (spm p s)ᵀ = spm p (fun j => s (p j)) := by
  ext j k
  rw [transpose_apply, spm_apply, spm_apply]
  by_cases h : k = p j
  · subst h; rw [if_pos (hp j).symm, if_pos rfl]
  · have h' : j ≠ p k := fun h' => h (by rw [h', hp])
    rw [if_neg h', if_neg h]

lemma spm_congr {p p' : Fin 16 → Fin 16} {s s' : Fin 16 → ℤ} (hp : ∀ j, p j = p' j)
    (hs : ∀ j, s j = s' j) : spm p s = spm p' s' := by
  rw [funext hp, funext hs]

/-- the permutations of `Ω_1, ..., Ω_8` -/
def P : Fin 8 → Fin 16 → Fin 16 :=
  ![![12, 13, 14, 15, 8, 9, 10, 11, 4, 5, 6, 7, 0, 1, 2, 3],
    ![8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7],
    ![6, 7, 4, 5, 2, 3, 0, 1, 14, 15, 12, 13, 10, 11, 8, 9],
    ![4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11],
    ![10, 11, 8, 9, 14, 15, 12, 13, 2, 3, 0, 1, 6, 7, 4, 5],
    ![2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13],
    ![14, 15, 12, 13, 10, 11, 8, 9, 6, 7, 4, 5, 2, 3, 0, 1],
    ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14]]

/-- the signs of `Ω_1, ..., Ω_8` -/
def S : Fin 8 → Fin 16 → ℤ :=
  ![![1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1],
    ![1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1],
    ![1, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1],
    ![1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1],
    ![1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1],
    ![1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1],
    ![1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1],
    ![1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1]]

lemma P_inv : ∀ a j, P a (P a j) = j := by decide
lemma S_skew : ∀ a j, S a (P a j) = -S a j := by decide
lemma S_sq : ∀ a j, S a j * S a (P a j) = -1 := by decide
lemma P_comm : ∀ a b j, P b (P a j) = P a (P b j) := by decide
lemma S_anti : ∀ a b, a ≠ b → ∀ j, S a j * S b (P a j) = -(S b j * S a (P b j)) := by decide

/-- `Ω_{a+1}` -/
def Om (a : Fin 8) : Matrix (Fin 16) (Fin 16) ℤ := spm (P a) (S a)

lemma Om_skew (a : Fin 8) : (Om a)ᵀ = -Om a := by
  unfold Om
  rw [spm_transpose _ _ (P_inv a), spm_neg]
  exact spm_congr (fun _ => rfl) (fun j => S_skew a j)

lemma Om_sq (a : Fin 8) : Om a * Om a = -1 := by
  unfold Om
  rw [spm_mul, spm_one, spm_neg]
  exact spm_congr (fun j => P_inv a j) (fun j => S_sq a j)

lemma Om_anti (a b : Fin 8) (h : a ≠ b) : Om a * Om b = -(Om b * Om a) := by
  unfold Om
  rw [spm_mul, spm_mul, spm_neg]
  exact spm_congr (fun j => P_comm a b j) (fun j => S_anti a b h j)

section Ring

variable {R : Type*} [Ring R]

lemma anti_symm' {x y : R} (h : x * y = -(y * x)) : y * x = -(x * y) := by rw [h, neg_neg]

lemma anti_add2 {x y z : R} (h1 : x * y = -(y * x)) (h2 : x * z = -(z * x)) :
    x * (y + z) = -((y + z) * x) := by
  rw [mul_add, add_mul, h1, h2, neg_add]

lemma anti_add3 {x y z w : R} (h1 : x * y = -(y * x)) (h2 : x * z = -(z * x))
    (h3 : x * w = -(w * x)) : x * (y + z + w) = -((y + z + w) * x) := by
  rw [mul_add, mul_add, add_mul, add_mul, h1, h2, h3, neg_add, neg_add]

lemma anti_add_left {y z w : R} (h1 : y * w = -(w * y)) (h2 : z * w = -(w * z)) :
    (y + z) * w = -(w * (y + z)) := by
  rw [add_mul, mul_add, h1, h2, neg_add]

lemma sq_add2 {x y : R} (hx : x * x = -1) (hy : y * y = -1) (hxy : x * y = -(y * x)) :
    (x + y) * (x + y) = -((2 : ℤ) • (1 : R)) := by
  rw [add_mul, mul_add, mul_add, hx, hy, hxy]
  abel

lemma sq_add3 {x y z : R} (hx : x * x = -1) (hy : y * y = -1) (hz : z * z = -1)
    (hxy : x * y = -(y * x)) (hxz : x * z = -(z * x)) (hyz : y * z = -(z * y)) :
    (x + y + z) * (x + y + z) = -((3 : ℤ) • (1 : R)) := by
  simp only [add_mul, mul_add]
  rw [hx, hy, hz, hxy, hxz, hyz]
  abel

end Ring

lemma sq1 (a : Fin 8) : Om a * Om a = -((1 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ)) := by
  rw [Om_sq, one_smul]

lemma anti_iB (i : Fin 8) (h3 : i ≠ 3) (h4 : i ≠ 4) :
    Om i * (Om 3 + Om 4) = -((Om 3 + Om 4) * Om i) :=
  anti_add2 (Om_anti i 3 h3) (Om_anti i 4 h4)

lemma anti_iC (i : Fin 8) (h5 : i ≠ 5) (h6 : i ≠ 6) (h7 : i ≠ 7) :
    Om i * (Om 5 + Om 6 + Om 7) = -((Om 5 + Om 6 + Om 7) * Om i) :=
  anti_add3 (Om_anti i 5 h5) (Om_anti i 6 h6) (Om_anti i 7 h7)

lemma anti_BC : (Om 3 + Om 4) * (Om 5 + Om 6 + Om 7) = -((Om 5 + Om 6 + Om 7) * (Om 3 + Om 4)) :=
  anti_add_left (anti_iC 3 (by decide) (by decide) (by decide))
    (anti_iC 4 (by decide) (by decide) (by decide))

lemma sqB : (Om 3 + Om 4) * (Om 3 + Om 4) = -((2 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ)) :=
  sq_add2 (Om_sq 3) (Om_sq 4) (Om_anti 3 4 (by decide))

lemma sqC : (Om 5 + Om 6 + Om 7) * (Om 5 + Om 6 + Om 7)
    = -((3 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ)) :=
  sq_add3 (Om_sq 5) (Om_sq 6) (Om_sq 7) (Om_anti 5 6 (by decide)) (Om_anti 5 7 (by decide))
    (Om_anti 6 7 (by decide))

/-- building `IsFamily33` from the individual facts -/
lemma isFamily33_mk {n : ℕ} {A₁ A₂ A₃ B C : Matrix (Fin n) (Fin n) ℤ}
    (e1 : Ent A₁) (e2 : Ent A₂) (e3 : Ent A₃) (e4 : Ent B) (e5 : Ent C)
    (s1 : A₁ᵀ = -A₁) (s2 : A₂ᵀ = -A₂) (s3 : A₃ᵀ = -A₃) (s4 : Bᵀ = -B) (s5 : Cᵀ = -C)
    (a12 : A₁ * A₂ = -(A₂ * A₁)) (a13 : A₁ * A₃ = -(A₃ * A₁)) (a14 : A₁ * B = -(B * A₁))
    (a15 : A₁ * C = -(C * A₁)) (a23 : A₂ * A₃ = -(A₃ * A₂)) (a24 : A₂ * B = -(B * A₂))
    (a25 : A₂ * C = -(C * A₂)) (a34 : A₃ * B = -(B * A₃)) (a35 : A₃ * C = -(C * A₃))
    (a45 : B * C = -(C * B))
    (q1 : A₁ * A₁ = -((1 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)))
    (q2 : A₂ * A₂ = -((1 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)))
    (q3 : A₃ * A₃ = -((1 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)))
    (q4 : B * B = -((2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)))
    (q5 : C * C = -((3 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)))
    (d01 : ∀ i j, (1 : Matrix (Fin n) (Fin n) ℤ) i j = 0 ∨ A₁ i j = 0)
    (d02 : ∀ i j, (1 : Matrix (Fin n) (Fin n) ℤ) i j = 0 ∨ A₂ i j = 0)
    (d03 : ∀ i j, (1 : Matrix (Fin n) (Fin n) ℤ) i j = 0 ∨ A₃ i j = 0)
    (d04 : ∀ i j, (1 : Matrix (Fin n) (Fin n) ℤ) i j = 0 ∨ B i j = 0)
    (d05 : ∀ i j, (1 : Matrix (Fin n) (Fin n) ℤ) i j = 0 ∨ C i j = 0)
    (d12 : ∀ i j, A₁ i j = 0 ∨ A₂ i j = 0) (d13 : ∀ i j, A₁ i j = 0 ∨ A₃ i j = 0)
    (d14 : ∀ i j, A₁ i j = 0 ∨ B i j = 0) (d15 : ∀ i j, A₁ i j = 0 ∨ C i j = 0)
    (d23 : ∀ i j, A₂ i j = 0 ∨ A₃ i j = 0) (d24 : ∀ i j, A₂ i j = 0 ∨ B i j = 0)
    (d25 : ∀ i j, A₂ i j = 0 ∨ C i j = 0) (d34 : ∀ i j, A₃ i j = 0 ∨ B i j = 0)
    (d35 : ∀ i j, A₃ i j = 0 ∨ C i j = 0) (d45 : ∀ i j, B i j = 0 ∨ C i j = 0) :
    IsFamily33 A₁ A₂ A₃ B C := by
  have r : ∀ {X Y : Matrix (Fin n) (Fin n) ℤ}, X * Y = -(Y * X) → Y * X = -(X * Y) :=
    fun h => anti_symm' h
  have sw : ∀ {X Y : Matrix (Fin n) (Fin n) ℤ}, (∀ i j, X i j = 0 ∨ Y i j = 0) →
      ∀ i j, Y i j = 0 ∨ X i j = 0 := fun h i j => (h i j).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p; fin_cases p
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
  · intro p; fin_cases p
    · exact s1
    · exact s2
    · exact s3
    · exact s4
    · exact s5
  · intro p q hpq
    fin_cases p <;> fin_cases q <;>
      first
      | exact absurd rfl hpq
      | exact a12 | exact r a12 | exact a13 | exact r a13 | exact a14 | exact r a14
      | exact a15 | exact r a15 | exact a23 | exact r a23 | exact a24 | exact r a24
      | exact a25 | exact r a25 | exact a34 | exact r a34 | exact a35 | exact r a35
      | exact a45 | exact r a45
  · intro p; fin_cases p
    · exact q1
    · exact q2
    · exact q3
    · exact q4
    · exact q5
  · intro p q hpq
    fin_cases p <;> fin_cases q <;>
      first
      | exact absurd rfl hpq
      | exact d01 | exact sw d01 | exact d02 | exact sw d02 | exact d03 | exact sw d03
      | exact d04 | exact sw d04 | exact d05 | exact sw d05 | exact d12 | exact sw d12
      | exact d13 | exact sw d13 | exact d14 | exact sw d14 | exact d15 | exact sw d15
      | exact d23 | exact sw d23 | exact d24 | exact sw d24 | exact d25 | exact sw d25
      | exact d34 | exact sw d34 | exact d35 | exact sw d35 | exact d45 | exact sw d45

/-! ### Entries and supports of the example -/

lemma S_pm : ∀ a j, S a j = 1 ∨ S a j = -1 := by decide

/-- the column maps: the identity and the eight permutations -/
def col : Fin 9 → Fin 16 → Fin 16 := Fin.cons (fun j => j) P

lemma col_ne : ∀ c c', c ≠ c' → ∀ j, col c j ≠ col c' j := by decide

lemma Om_apply (a : Fin 8) (i j : Fin 16) : Om a i j = if j = P a i then S a i else 0 := rfl

lemma Om_ent (a : Fin 8) (i j : Fin 16) : Om a i j = 0 ∨ Om a i j = 1 ∨ Om a i j = -1 := by
  rw [Om_apply]
  split_ifs
  · rcases S_pm a i with h | h <;> simp [h]
  · left; rfl

lemma Om_supp (a : Fin 8) {i j : Fin 16} (h : Om a i j ≠ 0) : j = col a.succ i := by
  rw [Om_apply] at h
  split_ifs at h with hj
  · exact hj
  · exact absurd rfl h

lemma ent_add2 {x y : ℤ} (hx : x = 0 ∨ x = 1 ∨ x = -1) (hy : y = 0 ∨ y = 1 ∨ y = -1)
    (h : x = 0 ∨ y = 0) : x + y = 0 ∨ x + y = 1 ∨ x + y = -1 := by
  rcases h with rfl | rfl <;> simpa using ‹_›

/-- two coordinates `j` are columns of the supports of `X` and `Y` in the row `i` -/
lemma disj_of_cols {X Y : Matrix (Fin 16) (Fin 16) ℤ} {GX GY : Finset (Fin 9)}
    (hX : ∀ i j, X i j ≠ 0 → ∃ c ∈ GX, j = col c i) (hY : ∀ i j, Y i j ≠ 0 → ∃ c ∈ GY, j = col c i)
    (hG : Disjoint GX GY) : ∀ i j, X i j = 0 ∨ Y i j = 0 := by
  intro i j
  by_contra h
  rw [not_or] at h
  obtain ⟨c, hc, hcj⟩ := hX i j h.1
  obtain ⟨c', hc', hc'j⟩ := hY i j h.2
  have hne : c ≠ c' := fun he => Finset.disjoint_left.mp hG hc (he ▸ hc')
  exact col_ne c c' hne i (hcj ▸ hc'j)

lemma supp1 : ∀ i j, (1 : Matrix (Fin 16) (Fin 16) ℤ) i j ≠ 0 → ∃ c ∈ ({0} : Finset (Fin 9)),
    j = col c i := by
  intro i j h
  refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
  by_contra hj
  exact h (one_apply_ne (Ne.symm hj))

lemma suppA (a : Fin 8) : ∀ i j, Om a i j ≠ 0 → ∃ c ∈ ({a.succ} : Finset (Fin 9)),
    j = col c i :=
  fun _ _ h => ⟨a.succ, Finset.mem_singleton_self _, Om_supp a h⟩

lemma suppB : ∀ i j, (Om 3 + Om 4) i j ≠ 0 → ∃ c ∈ ({4, 5} : Finset (Fin 9)), j = col c i := by
  intro i j h
  rw [Matrix.add_apply] at h
  by_cases h3 : Om 3 i j = 0
  · rw [h3, zero_add] at h
    exact ⟨5, by decide, Om_supp 4 h⟩
  · exact ⟨4, by decide, Om_supp 3 h3⟩

lemma suppC : ∀ i j, (Om 5 + Om 6 + Om 7) i j ≠ 0 →
    ∃ c ∈ ({6, 7, 8} : Finset (Fin 9)), j = col c i := by
  intro i j h
  rw [Matrix.add_apply, Matrix.add_apply] at h
  by_cases h5 : Om 5 i j = 0
  · by_cases h6 : Om 6 i j = 0
    · rw [h5, h6, zero_add, zero_add] at h
      exact ⟨8, by decide, Om_supp 7 h⟩
    · exact ⟨7, by decide, Om_supp 6 h6⟩
  · exact ⟨6, by decide, Om_supp 5 h5⟩

lemma entB : Ent (Om 3 + Om 4) := by
  intro i j
  rw [Matrix.add_apply]
  exact ent_add2 (Om_ent 3 i j) (Om_ent 4 i j)
    (disj_of_cols (suppA 3) (suppA 4) (by decide) i j)

lemma entC : Ent (Om 5 + Om 6 + Om 7) := by
  intro i j
  rw [Matrix.add_apply, Matrix.add_apply]
  refine ent_add2 (ent_add2 (Om_ent 5 i j) (Om_ent 6 i j)
    (disj_of_cols (suppA 5) (suppA 6) (by decide) i j)) (Om_ent 7 i j) ?_
  have h57 := disj_of_cols (suppA 5) (suppA 7) (by decide) i j
  have h67 := disj_of_cols (suppA 6) (suppA 7) (by decide) i j
  rcases h57 with h | h
  · rcases h67 with h' | h'
    · left; rw [h, h', add_zero]
    · right; exact h'
  · right; exact h

/-- a (3,3)-family of order 16 -/
theorem isFamily33_example :
    IsFamily33 (Om 0) (Om 1) (Om 2) (Om 3 + Om 4) (Om 5 + Om 6 + Om 7) :=
  isFamily33_mk (fun i j => Om_ent 0 i j) (fun i j => Om_ent 1 i j) (fun i j => Om_ent 2 i j)
    entB entC
    (Om_skew 0) (Om_skew 1) (Om_skew 2)
    (by rw [transpose_add, Om_skew, Om_skew, neg_add])
    (by rw [transpose_add, transpose_add, Om_skew, Om_skew, Om_skew, neg_add, neg_add])
    (Om_anti 0 1 (by decide)) (Om_anti 0 2 (by decide)) (anti_iB 0 (by decide) (by decide))
    (anti_iC 0 (by decide) (by decide) (by decide)) (Om_anti 1 2 (by decide))
    (anti_iB 1 (by decide) (by decide)) (anti_iC 1 (by decide) (by decide) (by decide))
    (anti_iB 2 (by decide) (by decide)) (anti_iC 2 (by decide) (by decide) (by decide))
    anti_BC
    (sq1 0) (sq1 1) (sq1 2) sqB sqC
    (disj_of_cols supp1 (suppA 0) (by decide)) (disj_of_cols supp1 (suppA 1) (by decide))
    (disj_of_cols supp1 (suppA 2) (by decide)) (disj_of_cols supp1 suppB (by decide))
    (disj_of_cols supp1 suppC (by decide))
    (disj_of_cols (suppA 0) (suppA 1) (by decide)) (disj_of_cols (suppA 0) (suppA 2) (by decide))
    (disj_of_cols (suppA 0) suppB (by decide)) (disj_of_cols (suppA 0) suppC (by decide))
    (disj_of_cols (suppA 1) (suppA 2) (by decide)) (disj_of_cols (suppA 1) suppB (by decide))
    (disj_of_cols (suppA 1) suppC (by decide)) (disj_of_cols (suppA 2) suppB (by decide))
    (disj_of_cols (suppA 2) suppC (by decide)) (disj_of_cols suppB suppC (by decide))

theorem family33_nonvacuous :
    ∃ A₁ A₂ A₃ B C : Matrix (Fin 16) (Fin 16) ℤ, IsFamily33 A₁ A₂ A₃ B C :=
  ⟨_, _, _, _, _, isFamily33_example⟩

theorem od111123_nonvacuous : ∃ M : Fin 6 → Matrix (Fin 16) (Fin 16) ℤ, IsCoeffOD111123 M :=
  od_iff_family.mpr family33_nonvacuous

end Example
end ODs
