import Mathlib

/-!
# (3,3)-families: basic facts

`Fam ι` is a (3,3)-family indexed by a finite type `ι` (instead of `ι = {1, ..., n}`):
skew matrices `A 0, A 1, A 2, B, C` with entries in `{0, 1, -1}`, pairwise anticommuting, with
`A i ^ 2 = -1`, `B ^ 2 = -2`, `C ^ 2 = -3`, and with pairwise disjoint supports (the support of
the identity is disjoint from the others because a skew matrix has a zero diagonal).

This file: the entries, the row weights, the involutions `pi i` with `A i e_j = ± e_{pi i j}`
(the group `E` and the rules for the products `A^g`), and the four-cycles of the
support graph of `B` (parts (a) and (b) of the four-cycle lemma).
-/

open Matrix Finset

namespace ODs

/-- entries in `{0, 1, -1}` -/
def Ent {ι : Type*} (X : Matrix ι ι ℤ) : Prop := ∀ j k, X j k = 0 ∨ X j k = 1 ∨ X j k = -1

structure Fam (ι : Type*) [Fintype ι] [DecidableEq ι] where
  A : Fin 3 → Matrix ι ι ℤ
  B : Matrix ι ι ℤ
  C : Matrix ι ι ℤ
  entA : ∀ i, Ent (A i)
  entB : Ent B
  entC : Ent C
  skA : ∀ i, (A i)ᵀ = -A i
  skB : Bᵀ = -B
  skC : Cᵀ = -C
  acAA : ∀ i l, i ≠ l → A i * A l = -(A l * A i)
  acAB : ∀ i, A i * B = -(B * A i)
  acAC : ∀ i, A i * C = -(C * A i)
  acBC : B * C = -(C * B)
  sqA : ∀ i, A i * A i = -1
  sqB : B * B = (-2 : ℤ) • (1 : Matrix ι ι ℤ)
  sqC : C * C = (-3 : ℤ) • (1 : Matrix ι ι ℤ)
  dAA : ∀ i l, i ≠ l → ∀ j k, A i j k = 0 ∨ A l j k = 0
  dAB : ∀ i j k, A i j k = 0 ∨ B j k = 0
  dAC : ∀ i j k, A i j k = 0 ∨ C j k = 0
  dBC : ∀ j k, B j k = 0 ∨ C j k = 0

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the support of row `j` of `X` -/
def rowS (X : Matrix ι ι ℤ) (j : ι) : Finset ι := univ.filter (fun k => X j k ≠ 0)

omit [DecidableEq ι] in
@[simp] lemma mem_rowS {X : Matrix ι ι ℤ} {j k : ι} : k ∈ rowS X j ↔ X j k ≠ 0 := by
  simp [rowS]

lemma sq_ent {x : ℤ} (h : x = 0 ∨ x = 1 ∨ x = -1) : x * x = if x ≠ 0 then 1 else 0 := by
  rcases h with h | h | h <;> simp [h]

omit [Fintype ι] [DecidableEq ι] in
lemma ent_cases {X : Matrix ι ι ℤ} (hX : Ent X) (j k : ι) (h : X j k ≠ 0) :
    X j k = 1 ∨ X j k = -1 := by
  rcases hX j k with h' | h' | h'
  · exact absurd h' h
  · exact Or.inl h'
  · exact Or.inr h'

omit [Fintype ι] [DecidableEq ι] in
lemma ent_sq_of_ne {X : Matrix ι ι ℤ} (hX : Ent X) {j k : ι} (h : X j k ≠ 0) :
    X j k * X j k = 1 := by
  rcases ent_cases hX j k h with h' | h' <;> simp [h']

omit [DecidableEq ι] in
/-- the diagonal of `X Xᵀ` counts the nonzero entries of a row -/
lemma mul_transpose_diag {X : Matrix ι ι ℤ} (hX : Ent X) (j : ι) :
    (X * Xᵀ) j j = ((rowS X j).card : ℤ) := by
  rw [mul_apply, rowS, Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl (fun k _ => by rw [transpose_apply]; exact sq_ent (hX j k))

omit [Fintype ι] [DecidableEq ι] in
lemma skew_diag {X : Matrix ι ι ℤ} (hX : Xᵀ = -X) (j : ι) : X j j = 0 := by
  have h := congrFun (congrFun hX j) j
  simp only [transpose_apply, neg_apply] at h
  linarith

omit [Fintype ι] [DecidableEq ι] in
lemma skew_apply {X : Matrix ι ι ℤ} (hX : Xᵀ = -X) (j k : ι) : X k j = -X j k := by
  have h := congrFun (congrFun hX j) k
  simpa [transpose_apply, neg_apply] using h

omit [Fintype ι] [DecidableEq ι] in
lemma skew_ne_zero_iff {X : Matrix ι ι ℤ} (hX : Xᵀ = -X) (j k : ι) : X k j ≠ 0 ↔ X j k ≠ 0 := by
  rw [skew_apply hX j k, neg_ne_zero]

/-- the row weight of a skew matrix with `X^2 = -c` -/
lemma rowS_card_of_sq {X : Matrix ι ι ℤ} (hX : Ent X) (hs : Xᵀ = -X) {c : ℤ}
    (hsq : X * X = (-c) • (1 : Matrix ι ι ℤ)) (j : ι) : ((rowS X j).card : ℤ) = c := by
  rw [← mul_transpose_diag hX, hs, Matrix.mul_neg, hsq, neg_apply, Matrix.smul_apply, one_apply_eq,
    smul_eq_mul, mul_one, neg_neg]

end General

namespace Fam

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Fam ι)

/-! ### Row weights -/

lemma sqA' (i : Fin 3) : F.A i * F.A i = (-1 : ℤ) • (1 : Matrix ι ι ℤ) := by
  rw [F.sqA i]; simp

lemma card_rowA (i : Fin 3) (j : ι) : (rowS (F.A i) j).card = 1 := by
  have h := rowS_card_of_sq (F.entA i) (F.skA i) (c := 1) (by rw [F.sqA' i]) j
  exact_mod_cast h

lemma card_rowB (j : ι) : (rowS F.B j).card = 2 := by
  have h := rowS_card_of_sq F.entB F.skB (c := 2) (by rw [F.sqB]) j
  exact_mod_cast h

lemma card_rowC (j : ι) : (rowS F.C j).card = 3 := by
  have h := rowS_card_of_sq F.entC F.skC (c := 3) (by rw [F.sqC]) j
  exact_mod_cast h

/-! ### The involutions `pi i` -/

/-- `A i e_j = ± e_{pi i j}` -/
def pi (i : Fin 3) (j : ι) : ι :=
  (Finset.card_eq_one.mp (F.card_rowA i j)).choose

lemma rowA_eq (i : Fin 3) (j : ι) : rowS (F.A i) j = {F.pi i j} :=
  (Finset.card_eq_one.mp (F.card_rowA i j)).choose_spec

lemma A_ne_zero_iff (i : Fin 3) (j k : ι) : F.A i j k ≠ 0 ↔ k = F.pi i j := by
  rw [← mem_rowS, F.rowA_eq i j, Finset.mem_singleton]

lemma A_pi_ne_zero (i : Fin 3) (j : ι) : F.A i j (F.pi i j) ≠ 0 :=
  (F.A_ne_zero_iff i j _).mpr rfl

lemma A_eq_zero_of_ne (i : Fin 3) {j k : ι} (h : k ≠ F.pi i j) : F.A i j k = 0 := by
  by_contra h'
  exact h ((F.A_ne_zero_iff i j k).mp h')

/-- the sign `A i j (pi i j)` -/
def sg (i : Fin 3) (j : ι) : ℤ := F.A i j (F.pi i j)

lemma A_apply (i : Fin 3) (j k : ι) : F.A i j k = if k = F.pi i j then F.sg i j else 0 := by
  split_ifs with h
  · rw [h]; rfl
  · exact F.A_eq_zero_of_ne i h

lemma sg_sq (i : Fin 3) (j : ι) : F.sg i j * F.sg i j = 1 :=
  ent_sq_of_ne (F.entA i) (F.A_pi_ne_zero i j)

lemma pi_pi (i : Fin 3) (j : ι) : F.pi i (F.pi i j) = j := by
  have h : F.A i (F.pi i j) j ≠ 0 := by
    rw [skew_ne_zero_iff (F.skA i)]; exact F.A_pi_ne_zero i j
  exact ((F.A_ne_zero_iff i _ _).mp h).symm

lemma pi_injective (i : Fin 3) : Function.Injective (F.pi i) := by
  intro a b h
  rw [← F.pi_pi i a, h, F.pi_pi i b]

lemma pi_ne (i : Fin 3) (j : ι) : F.pi i j ≠ j := by
  intro h
  have := F.A_pi_ne_zero i j
  rw [h, skew_diag (F.skA i)] at this
  exact this rfl

lemma sg_pi (i : Fin 3) (j : ι) : F.sg i (F.pi i j) = -F.sg i j := by
  unfold sg
  rw [F.pi_pi i j]
  exact skew_apply (F.skA i) j (F.pi i j)

lemma pi_ne_pi {i l : Fin 3} (h : i ≠ l) (j : ι) : F.pi i j ≠ F.pi l j := by
  intro he
  rcases F.dAA i l h j (F.pi i j) with h1 | h1
  · exact F.A_pi_ne_zero i j h1
  · rw [he] at h1; exact F.A_pi_ne_zero l j h1

/-- row `j` of `A i * X` -/
lemma A_mul_apply (i : Fin 3) (X : Matrix ι ι ℤ) (j k : ι) :
    (F.A i * X) j k = F.sg i j * X (F.pi i j) k := by
  rw [mul_apply, Finset.sum_eq_single (F.pi i j)]
  · rfl
  · intro b _ hb; rw [F.A_eq_zero_of_ne i hb, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- column `k` of `X * A i` -/
lemma mul_A_apply (i : Fin 3) (X : Matrix ι ι ℤ) (j k : ι) :
    (X * F.A i) j k = X j (F.pi i k) * F.sg i (F.pi i k) := by
  rw [mul_apply, Finset.sum_eq_single (F.pi i k)]
  · congr 1
    unfold sg
    rw [F.pi_pi i k]
  · intro b _ hb
    have : k ≠ F.pi i b := by
      intro h'; apply hb; rw [h', F.pi_pi]
    rw [F.A_eq_zero_of_ne i this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- the signed conjugation by `A i` of a matrix that anticommutes with `A i` -/
lemma conj_apply (i : Fin 3) {X : Matrix ι ι ℤ} (hX : F.A i * X = -(X * F.A i)) (j k : ι) :
    X (F.pi i j) (F.pi i k) = -(F.sg i j * F.sg i k) * X j k := by
  have h := congrFun (congrFun hX j) (F.pi i k)
  rw [neg_apply, F.A_mul_apply, F.mul_A_apply, F.pi_pi] at h
  have hs := F.sg_sq i j
  calc X (F.pi i j) (F.pi i k) = F.sg i j * (F.sg i j * X (F.pi i j) (F.pi i k)) := by
        rw [← mul_assoc, hs, one_mul]
    _ = -(F.sg i j * F.sg i k) * X j k := by rw [h]; ring

lemma conj_ne_zero_iff (i : Fin 3) {X : Matrix ι ι ℤ} (hX : F.A i * X = -(X * F.A i)) (j k : ι) :
    X (F.pi i j) (F.pi i k) ≠ 0 ↔ X j k ≠ 0 := by
  rw [F.conj_apply i hX]
  have h1 : F.sg i j * F.sg i j = 1 := F.sg_sq i j
  have h2 : F.sg i k * F.sg i k = 1 := F.sg_sq i k
  constructor
  · intro h h0; rw [h0, mul_zero] at h; exact h rfl
  · intro h h0
    have : F.sg i j ≠ 0 := by intro h3; rw [h3] at h1; simp at h1
    have : F.sg i k ≠ 0 := by intro h3; rw [h3] at h2; simp at h2
    simp_all

lemma acAB' (i : Fin 3) : F.A i * F.B = -(F.B * F.A i) := F.acAB i
lemma acAC' (i : Fin 3) : F.A i * F.C = -(F.C * F.A i) := F.acAC i

lemma B_conj_ne_zero_iff (i : Fin 3) (j k : ι) :
    F.B (F.pi i j) (F.pi i k) ≠ 0 ↔ F.B j k ≠ 0 := F.conj_ne_zero_iff i (F.acAB i) j k

lemma C_conj_ne_zero_iff (i : Fin 3) (j k : ι) :
    F.C (F.pi i j) (F.pi i k) ≠ 0 ↔ F.C j k ≠ 0 := F.conj_ne_zero_iff i (F.acAC i) j k

lemma C_conj_sq (i : Fin 3) (j k : ι) :
    F.C (F.pi i j) (F.pi i k) * F.C (F.pi i j) (F.pi i k) = F.C j k * F.C j k := by
  rw [F.conj_apply i (F.acAC i)]
  have h1 := F.sg_sq i j
  have h2 := F.sg_sq i k
  linear_combination (F.C j k * F.C j k * F.sg i k * F.sg i k) * h1 + (F.C j k * F.C j k) * h2

lemma pi_comm (i l : Fin 3) (j : ι) : F.pi i (F.pi l j) = F.pi l (F.pi i j) := by
  by_cases hil : i = l
  · rw [hil]
  · have h : F.A l (F.pi i j) (F.pi i (F.pi l j)) ≠ 0 := by
      rw [F.conj_ne_zero_iff i (F.acAA i l hil)]
      exact F.A_pi_ne_zero l j
    exact (F.A_ne_zero_iff l _ _).mp h

/-! ### The support graph of `B` -/

/-- the neighbours of `j` in the support graph of `B` -/
def N (j : ι) : Finset ι := rowS F.B j

@[simp] lemma mem_N {j k : ι} : k ∈ F.N j ↔ F.B j k ≠ 0 := mem_rowS

lemma card_N (j : ι) : (F.N j).card = 2 := F.card_rowB j

lemma mem_N_comm {j k : ι} : k ∈ F.N j ↔ j ∈ F.N k := by
  simp only [mem_N]; rw [skew_ne_zero_iff F.skB]

lemma not_mem_N_self (j : ι) : j ∉ F.N j := by
  simp [skew_diag F.skB]

lemma N_pi (i : Fin 3) (j : ι) : F.N (F.pi i j) = (F.N j).image (F.pi i) := by
  ext k
  simp only [mem_N, Finset.mem_image]
  constructor
  · intro h
    refine ⟨F.pi i k, ?_, F.pi_pi i k⟩
    rw [← F.B_conj_ne_zero_iff i, F.pi_pi]; exact h
  · rintro ⟨m, hm, rfl⟩
    rw [F.B_conj_ne_zero_iff i]; exact hm

/-- `ZMod 2` image of a product of entries -/
lemma zmod_ent_mul {x y : ℤ} (hx : x = 0 ∨ x = 1 ∨ x = -1) (hy : y = 0 ∨ y = 1 ∨ y = -1) :
    ((x : ZMod 2) * (y : ZMod 2)) = if x ≠ 0 ∧ y ≠ 0 then 1 else 0 := by
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> subst hx <;> subst hy <;> decide

/-- two different vertices have an even number of common neighbours -/
lemma even_common (j k : ι) (hjk : j ≠ k) : Even ((F.N j ∩ F.N k).card) := by
  have h0 : (F.B * F.Bᵀ) j k = 0 := by
    rw [F.skB, Matrix.mul_neg, F.sqB, neg_apply, Matrix.smul_apply, one_apply_ne hjk, smul_zero,
      neg_zero]
  rw [mul_apply] at h0
  simp only [transpose_apply] at h0
  have h1 : ((∑ m, F.B j m * F.B k m : ℤ) : ZMod 2) = 0 := by rw [h0]; simp
  push_cast at h1
  rw [Finset.sum_congr rfl (fun m _ => zmod_ent_mul (F.entB j m) (F.entB k m))] at h1
  rw [Finset.sum_boole] at h1
  have h2 : (univ.filter (fun m => F.B j m ≠ 0 ∧ F.B k m ≠ 0)) = F.N j ∩ F.N k := by
    ext m; simp [N, rowS]
  rw [h2] at h1
  exact (ZMod.natCast_eq_zero_iff_even).mp (by exact_mod_cast h1)

/-- two different vertices with a common neighbour have the same neighbours -/
lemma N_eq_of_common {j c a : ι} (hc : c ≠ j) (ha : a ∈ F.N j) (ha' : a ∈ F.N c) :
    F.N c = F.N j := by
  have hev := F.even_common j c hc.symm
  have hpos : 0 < (F.N j ∩ F.N c).card :=
    Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨ha, ha'⟩⟩
  have hle : (F.N j ∩ F.N c).card ≤ 2 := by
    rw [← F.card_N j]; exact Finset.card_le_card Finset.inter_subset_left
  have h2 : (F.N j ∩ F.N c).card = 2 := by
    rcases hev with ⟨r, hr⟩; omega
  have hsub1 : F.N j ∩ F.N c = F.N j :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h2, F.card_N])
  have hsub2 : F.N j ∩ F.N c = F.N c :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h2, F.card_N])
  rw [← hsub2, hsub1]

lemma exists_star (j : ι) : ∃ c, c ≠ j ∧ F.N c = F.N j := by
  obtain ⟨a, ha⟩ : (F.N j).Nonempty := by
    rw [← Finset.card_pos, F.card_N]; norm_num
  have hja : j ∈ F.N a := F.mem_N_comm.mp ha
  obtain ⟨x, y, hxy, hNa⟩ := Finset.card_eq_two.mp (F.card_N a)
  have hj : j = x ∨ j = y := by rw [hNa] at hja; simpa using hja
  have key : ∀ c, c ∈ F.N a → c ≠ j → ∃ c, c ≠ j ∧ F.N c = F.N j := by
    intro c hc hcj
    exact ⟨c, hcj, F.N_eq_of_common hcj ha (F.mem_N_comm.mp hc)⟩
  rcases hj with rfl | rfl
  · exact key y (by rw [hNa]; simp) (Ne.symm hxy)
  · exact key x (by rw [hNa]; simp) hxy

/-- the vertex opposite to `j` in its four-cycle -/
def star (j : ι) : ι := (F.exists_star j).choose

lemma star_ne (j : ι) : F.star j ≠ j := (F.exists_star j).choose_spec.1

lemma N_star (j : ι) : F.N (F.star j) = F.N j := (F.exists_star j).choose_spec.2

lemma star_unique {j c : ι} (hc : c ≠ j) (hN : F.N c = F.N j) : c = F.star j := by
  obtain ⟨a, ha⟩ : (F.N j).Nonempty := by
    rw [← Finset.card_pos, F.card_N]; norm_num
  by_contra hcs
  have h1 : j ∈ F.N a := F.mem_N_comm.mp ha
  have h2 : c ∈ F.N a := F.mem_N_comm.mp (by rw [hN]; exact ha)
  have h3 : F.star j ∈ F.N a := F.mem_N_comm.mp (by rw [F.N_star]; exact ha)
  have hsub : ({j, c, F.star j} : Finset ι) ⊆ F.N a := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard := Finset.card_le_card hsub
  rw [F.card_N, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton] at hcard
  · omega
  · simpa using hcs
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hc, Ne.symm (F.star_ne j)⟩

lemma star_star (j : ι) : F.star (F.star j) = j := by
  by_contra h
  have := F.star_unique h (by rw [F.N_star, F.N_star])
  exact F.star_ne (F.star j) this

lemma star_not_mem_N (j : ι) : F.star j ∉ F.N j := by
  intro h
  rw [← F.N_star] at h
  exact F.not_mem_N_self _ h

lemma N_of_mem_N {j a : ι} (ha : a ∈ F.N j) : F.N a = {j, F.star j} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact F.mem_N_comm.mp ha
    · exact F.mem_N_comm.mp (by rw [F.N_star]; exact ha)
  · rw [F.card_N, Finset.card_pair (Ne.symm (F.star_ne j))]

lemma N_eq_pair {j a : ι} (ha : a ∈ F.N j) : F.N j = {a, F.star a} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · apply F.mem_N_comm.mpr
      rw [F.N_star, F.N_of_mem_N ha]; simp
  · rw [F.card_N, Finset.card_pair (Ne.symm (F.star_ne a))]

lemma star_pi (i : Fin 3) (j : ι) : F.star (F.pi i j) = F.pi i (F.star j) := by
  symm
  apply F.star_unique
  · intro h; exact F.star_ne j (F.pi_injective i h)
  · rw [F.N_pi, F.N_pi, F.N_star]

lemma pi_star (i : Fin 3) (j : ι) : F.pi i (F.star j) = F.star (F.pi i j) := (F.star_pi i j).symm

/-! ### Four-cycles -/

/-- the four-cycle of `j` -/
def cyc (j : ι) : Finset ι := insert j (insert (F.star j) (F.N j))

lemma mem_cyc {j k : ι} : k ∈ F.cyc j ↔ k = j ∨ k = F.star j ∨ k ∈ F.N j := by
  simp [cyc]

lemma self_mem_cyc (j : ι) : j ∈ F.cyc j := by simp [cyc]

lemma card_cyc (j : ι) : (F.cyc j).card = 4 := by
  unfold cyc
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, F.card_N]
  · exact F.star_not_mem_N j
  · simp only [Finset.mem_insert, not_or]
    exact ⟨Ne.symm (F.star_ne j), F.not_mem_N_self j⟩

lemma cyc_star (j : ι) : F.cyc (F.star j) = F.cyc j := by
  ext k; simp only [mem_cyc, F.star_star, F.N_star]; tauto

lemma cyc_of_mem_N {j a : ι} (ha : a ∈ F.N j) : F.cyc a = F.cyc j := by
  ext k
  simp only [mem_cyc, F.N_of_mem_N ha, Finset.mem_insert, Finset.mem_singleton]
  rw [F.N_eq_pair ha]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

lemma cyc_eq_of_mem {j k : ι} (h : k ∈ F.cyc j) : F.cyc k = F.cyc j := by
  rcases F.mem_cyc.mp h with rfl | rfl | hk
  · rfl
  · exact F.cyc_star j
  · exact F.cyc_of_mem_N hk

lemma mem_cyc_iff {j k : ι} : k ∈ F.cyc j ↔ F.cyc k = F.cyc j :=
  ⟨F.cyc_eq_of_mem, fun h => h ▸ F.self_mem_cyc k⟩

lemma cyc_pi (i : Fin 3) (j : ι) : F.cyc (F.pi i j) = (F.cyc j).image (F.pi i) := by
  unfold cyc
  rw [Finset.image_insert, Finset.image_insert, F.N_pi, F.pi_star]

/-- a function that does not change along the edges of the support graph of `B` is constant on
four-cycles -/
lemma const_on_cyc {α : Type*} (f : ι → α) (hf : ∀ j k, F.B j k ≠ 0 → f k = f j) {j k : ι}
    (h : k ∈ F.cyc j) : f k = f j := by
  rcases F.mem_cyc.mp h with rfl | rfl | hk
  · rfl
  · obtain ⟨a, ha⟩ : (F.N j).Nonempty := by
      rw [← Finset.card_pos, F.card_N]; norm_num
    have h1 : F.star j ∈ F.N a := F.mem_N_comm.mp (by rw [F.N_star]; exact ha)
    rw [hf a _ ((F.mem_N).mp h1), hf j a ((F.mem_N).mp ha)]
  · exact hf j k ((F.mem_N).mp hk)

end

end Fam

end ODs
