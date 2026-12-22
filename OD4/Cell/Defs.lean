import ODs.Basic
import ODs.Sub
import OD3.Lattice.Eidem

/-!
# m-lists, cells and four-cycles: common definitions

`MList ι r` is an `m`-list with `m = r + 1`, indexed by a finite type `ι`: skew matrices
`A 0, ..., A (r-1), B, C` with entries in `{0, 1, -1}`, pairwise anticommuting, with
`A i ^ 2 = -1`, `B ^ 2 = -2`, `C ^ 2 = -3`, and with pairwise disjoint supports (the support of the
identity is disjoint from the others because a skew matrix has a zero diagonal).

* `F.pi i j`, `F.sg i j`: `A i` has in row `j` the one nonzero entry `sg i j`, in the column
  `pi i j`.
* `F.N j`, `F.star j`: the two neighbours of `j` in the support graph of `B`, and the coordinate
  opposite to `j` in its four-cycle.
* `F.Adj j k`: some `A i` or `C` has a nonzero entry in the position `(j, k)`. `F.Closed S`: no such
  entry leaves `S`. `F.cell j`: the cell of `j` (connected component of `Adj`), a `Finset`.
* `toQ X`: the integer matrix `X` read as a rational matrix. `seqQ X`: the matrices
  `X 0, ..., X (r-1)` as rational matrices, numbered `1, ..., r`, as `OD3.CliffordFamily` wants them
  (`clifford_seqQ`, `MList.clifford`, `MList.clifford_on`).
* `dd r = 2 ^ ((r + 3) / 2)`: the number `d`; for `m = r + 1` even, `2 * dd r = 2 ^ (m / 2 + 2)`.
-/

open Matrix Finset ODs

set_option linter.unusedSectionVars false

namespace OD4.Cell

/-- the number `d = 2 ^ ((m + 2) / 2)`, `m = r + 1` -/
def dd (r : ℕ) : ℕ := 2 ^ ((r + 3) / 2)

lemma dd_pos (r : ℕ) : 0 < dd r := by unfold dd; positivity

/-! ## Integer matrices read as rational matrices -/

section ToQ

variable {κ κ' κ'' : Type*}

/-- an integer matrix read as a rational matrix -/
def toQ (X : Matrix κ κ' ℤ) : Matrix κ κ' ℚ := X.map (Int.castRingHom ℚ)

@[simp] lemma toQ_apply (X : Matrix κ κ' ℤ) (j : κ) (k : κ') : toQ X j k = (X j k : ℚ) := rfl

lemma toQ_mul [Fintype κ'] (X : Matrix κ κ' ℤ) (Y : Matrix κ' κ'' ℤ) :
    toQ (X * Y) = toQ X * toQ Y := Matrix.map_mul

lemma toQ_neg (X : Matrix κ κ' ℤ) : toQ (-X) = -toQ X := by ext j k; simp

lemma toQ_add (X Y : Matrix κ κ' ℤ) : toQ (X + Y) = toQ X + toQ Y := by ext j k; simp

lemma toQ_sub (X Y : Matrix κ κ' ℤ) : toQ (X - Y) = toQ X - toQ Y := by ext j k; simp

lemma toQ_zero : toQ (0 : Matrix κ κ' ℤ) = 0 := by ext j k; simp

lemma toQ_smul (c : ℤ) (X : Matrix κ κ' ℤ) : toQ (c • X) = (c : ℚ) • toQ X := by ext j k; simp

lemma toQ_one [DecidableEq κ] : toQ (1 : Matrix κ κ ℤ) = 1 := by
  ext j k
  rw [toQ_apply, one_apply, one_apply]
  split_ifs <;> simp

lemma toQ_transpose (X : Matrix κ κ' ℤ) : (toQ X)ᵀ = toQ Xᵀ := rfl

lemma toQ_inj {X Y : Matrix κ κ' ℤ} (h : toQ X = toQ Y) : X = Y := by
  ext j k
  have := congrFun (congrFun h j) k
  simpa using this

end ToQ

/-- the matrices `X 0, ..., X (r-1)` as rational matrices with the numbers `1, ..., r` -/
def seqQ {κ : Type*} {r : ℕ} (X : Fin r → Matrix κ κ ℤ) : ℕ → Matrix κ κ ℚ :=
  fun i => if h : 1 ≤ i ∧ i ≤ r then toQ (X ⟨i - 1, by omega⟩) else 0

lemma seqQ_forall {κ : Type*} {r : ℕ} {X : Fin r → Matrix κ κ ℤ} {P : Matrix κ κ ℚ → Prop}
    (h : ∀ i, P (toQ (X i))) : ∀ i, 1 ≤ i → i ≤ r → P (seqQ X i) := by
  intro i h1 h2
  simp only [seqQ, dif_pos (show 1 ≤ i ∧ i ≤ r from ⟨h1, h2⟩)]
  exact h _

lemma seqQ_succ {κ : Type*} {r : ℕ} (X : Fin r → Matrix κ κ ℤ) (i : Fin r) :
    seqQ X (i + 1) = toQ (X i) := by
  have hi := i.isLt
  simp only [seqQ, dif_pos (show 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ r from ⟨by omega, by omega⟩)]
  rfl

theorem clifford_seqQ {κ : Type*} [Fintype κ] [DecidableEq κ] {r : ℕ} (X : Fin r → Matrix κ κ ℤ)
    (hsk : ∀ i, (X i)ᵀ = -X i) (hsq : ∀ i, X i * X i = -1)
    (hac : ∀ i l, i ≠ l → X i * X l = -(X l * X i)) : OD3.CliffordFamily (seqQ X) r := by
  refine ⟨seqQ_forall (P := fun M => Mᵀ = -M ∧ M * M = -1) fun i => ⟨?_, ?_⟩, ?_⟩
  · rw [toQ_transpose, hsk i, toQ_neg]
  · rw [← toQ_mul, hsq i, toQ_neg, toQ_one]
  · intro i j h1 h2 h3 h4 hij
    simp only [seqQ, dif_pos (show 1 ≤ i ∧ i ≤ r from ⟨h1, h2⟩),
      dif_pos (show 1 ≤ j ∧ j ≤ r from ⟨h3, h4⟩)]
    rw [← toQ_mul, ← toQ_mul, ← toQ_neg, hac]
    intro h
    have := congrArg Fin.val h
    simp only at this
    omega

/-! ## m-lists -/

/-- An `m`-list with `m = r + 1`, indexed by `ι`. -/
structure MList (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℕ) where
  A : Fin r → Matrix ι ι ℤ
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

namespace MList

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (F : MList ι r)

/-- the matrices `A i` as a Clifford family of rational matrices (numbers `1, ..., r`) -/
theorem clifford : OD3.CliffordFamily (seqQ F.A) r := clifford_seqQ F.A F.skA F.sqA F.acAA

/-! ### Row weights -/

lemma sqA' (i : Fin r) : F.A i * F.A i = (-1 : ℤ) • (1 : Matrix ι ι ℤ) := by
  rw [F.sqA i]; simp

lemma card_rowA (i : Fin r) (j : ι) : (rowS (F.A i) j).card = 1 := by
  have h := rowS_card_of_sq (F.entA i) (F.skA i) (c := 1) (by rw [F.sqA' i]) j
  exact_mod_cast h

lemma card_rowB (j : ι) : (rowS F.B j).card = 2 := by
  have h := rowS_card_of_sq F.entB F.skB (c := 2) (by rw [F.sqB]) j
  exact_mod_cast h

lemma card_rowC (j : ι) : (rowS F.C j).card = 3 := by
  have h := rowS_card_of_sq F.entC F.skC (c := 3) (by rw [F.sqC]) j
  exact_mod_cast h

/-! ### The involutions `pi i` -/

/-- the column of the nonzero entry of `A i` in the row `j` -/
def pi (i : Fin r) (j : ι) : ι := (Finset.card_eq_one.mp (F.card_rowA i j)).choose

lemma rowA_eq (i : Fin r) (j : ι) : rowS (F.A i) j = {F.pi i j} :=
  (Finset.card_eq_one.mp (F.card_rowA i j)).choose_spec

lemma A_ne_zero_iff (i : Fin r) (j k : ι) : F.A i j k ≠ 0 ↔ k = F.pi i j := by
  rw [← mem_rowS, F.rowA_eq i j, Finset.mem_singleton]

lemma A_pi_ne_zero (i : Fin r) (j : ι) : F.A i j (F.pi i j) ≠ 0 := (F.A_ne_zero_iff i j _).mpr rfl

lemma A_eq_zero_of_ne (i : Fin r) {j k : ι} (h : k ≠ F.pi i j) : F.A i j k = 0 := by
  by_contra h'
  exact h ((F.A_ne_zero_iff i j k).mp h')

/-- the sign `A i j (pi i j)` -/
def sg (i : Fin r) (j : ι) : ℤ := F.A i j (F.pi i j)

lemma A_apply (i : Fin r) (j k : ι) : F.A i j k = if k = F.pi i j then F.sg i j else 0 := by
  split_ifs with h
  · rw [h]; rfl
  · exact F.A_eq_zero_of_ne i h

lemma sg_sq (i : Fin r) (j : ι) : F.sg i j * F.sg i j = 1 :=
  ent_sq_of_ne (F.entA i) (F.A_pi_ne_zero i j)

lemma sg_ne (i : Fin r) (j : ι) : F.sg i j ≠ 0 := F.A_pi_ne_zero i j

lemma pi_pi (i : Fin r) (j : ι) : F.pi i (F.pi i j) = j := by
  have h : F.A i (F.pi i j) j ≠ 0 := by
    rw [skew_ne_zero_iff (F.skA i)]; exact F.A_pi_ne_zero i j
  exact ((F.A_ne_zero_iff i _ _).mp h).symm

lemma pi_injective (i : Fin r) : Function.Injective (F.pi i) := by
  intro a b h
  rw [← F.pi_pi i a, h, F.pi_pi i b]

lemma pi_ne (i : Fin r) (j : ι) : F.pi i j ≠ j := by
  intro h
  have := F.A_pi_ne_zero i j
  rw [h, skew_diag (F.skA i)] at this
  exact this rfl

lemma sg_pi (i : Fin r) (j : ι) : F.sg i (F.pi i j) = -F.sg i j := by
  unfold sg
  rw [F.pi_pi i j]
  exact skew_apply (F.skA i) j (F.pi i j)

lemma pi_ne_pi {i l : Fin r} (h : i ≠ l) (j : ι) : F.pi i j ≠ F.pi l j := by
  intro he
  rcases F.dAA i l h j (F.pi i j) with h1 | h1
  · exact F.A_pi_ne_zero i j h1
  · rw [he] at h1; exact F.A_pi_ne_zero l j h1

/-- row `j` of `A i * X` -/
lemma A_mul_apply (i : Fin r) (X : Matrix ι ι ℤ) (j k : ι) :
    (F.A i * X) j k = F.sg i j * X (F.pi i j) k := by
  rw [mul_apply, Finset.sum_eq_single (F.pi i j)]
  · rfl
  · intro b _ hb; rw [F.A_eq_zero_of_ne i hb, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- column `k` of `X * A i` -/
lemma mul_A_apply (i : Fin r) (X : Matrix ι ι ℤ) (j k : ι) :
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

/-- the entries of a matrix that anticommutes with `A i`, moved by `pi i` -/
lemma conj_apply (i : Fin r) {X : Matrix ι ι ℤ} (hX : F.A i * X = -(X * F.A i)) (j k : ι) :
    X (F.pi i j) (F.pi i k) = -(F.sg i j * F.sg i k) * X j k := by
  have h := congrFun (congrFun hX j) (F.pi i k)
  rw [neg_apply, F.A_mul_apply, F.mul_A_apply, F.pi_pi] at h
  have hs := F.sg_sq i j
  calc X (F.pi i j) (F.pi i k) = F.sg i j * (F.sg i j * X (F.pi i j) (F.pi i k)) := by
        rw [← mul_assoc, hs, one_mul]
    _ = -(F.sg i j * F.sg i k) * X j k := by rw [h]; ring

lemma conj_ne_zero_iff (i : Fin r) {X : Matrix ι ι ℤ} (hX : F.A i * X = -(X * F.A i)) (j k : ι) :
    X (F.pi i j) (F.pi i k) ≠ 0 ↔ X j k ≠ 0 := by
  rw [F.conj_apply i hX]
  have h1 := F.sg_ne i j
  have h2 := F.sg_ne i k
  constructor
  · intro h h0; rw [h0, mul_zero] at h; exact h rfl
  · intro h
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero h1 h2)) h

lemma B_conj_ne_zero_iff (i : Fin r) (j k : ι) :
    F.B (F.pi i j) (F.pi i k) ≠ 0 ↔ F.B j k ≠ 0 := F.conj_ne_zero_iff i (F.acAB i) j k

lemma C_conj_ne_zero_iff (i : Fin r) (j k : ι) :
    F.C (F.pi i j) (F.pi i k) ≠ 0 ↔ F.C j k ≠ 0 := F.conj_ne_zero_iff i (F.acAC i) j k

lemma pi_comm (i l : Fin r) (j : ι) : F.pi i (F.pi l j) = F.pi l (F.pi i j) := by
  by_cases hil : i = l
  · rw [hil]
  · have h : F.A l (F.pi i j) (F.pi i (F.pi l j)) ≠ 0 := by
      rw [F.conj_ne_zero_iff i (F.acAA i l hil)]
      exact F.A_pi_ne_zero l j
    exact (F.A_ne_zero_iff l _ _).mp h

/-! ### The four-cycles of `B` -/

/-- the neighbours of `j` in the support graph of `B` -/
def N (j : ι) : Finset ι := rowS F.B j

@[simp] lemma mem_N {j k : ι} : k ∈ F.N j ↔ F.B j k ≠ 0 := mem_rowS

lemma card_N (j : ι) : (F.N j).card = 2 := F.card_rowB j

lemma mem_N_comm {j k : ι} : k ∈ F.N j ↔ j ∈ F.N k := by
  simp only [mem_N]; rw [skew_ne_zero_iff F.skB]

lemma not_mem_N_self (j : ι) : j ∉ F.N j := by
  simp [skew_diag F.skB]

lemma N_nonempty (j : ι) : (F.N j).Nonempty := by
  rw [← Finset.card_pos, F.card_N]; norm_num

lemma N_pi (i : Fin r) (j : ι) : F.N (F.pi i j) = (F.N j).image (F.pi i) := by
  ext k
  simp only [mem_N, Finset.mem_image]
  constructor
  · intro h
    refine ⟨F.pi i k, ?_, F.pi_pi i k⟩
    rw [← F.B_conj_ne_zero_iff i, F.pi_pi]; exact h
  · rintro ⟨m, hm, rfl⟩
    rw [F.B_conj_ne_zero_iff i]; exact hm

/-- `X X^T` counts common nonzero positions modulo 2: two orthogonal rows with entries in
`{0, 1, -1}` have an even number of common nonzero positions -/
lemma even_common_of_orth {X : Matrix ι ι ℤ} (hX : Ent X) {j k : ι} (h : (X * Xᵀ) j k = 0) :
    Even (rowS X j ∩ rowS X k).card := by
  rw [mul_apply] at h
  simp only [transpose_apply] at h
  have h1 : ((∑ m, X j m * X k m : ℤ) : ZMod 2) = 0 := by rw [h]; simp
  push_cast at h1
  rw [Finset.sum_congr rfl (fun m _ => ODs.Fam.zmod_ent_mul (hX j m) (hX k m))] at h1
  rw [Finset.sum_boole] at h1
  have h2 : (univ.filter (fun m => X j m ≠ 0 ∧ X k m ≠ 0)) = rowS X j ∩ rowS X k := by
    ext m; simp [rowS]
  rw [h2] at h1
  exact (ZMod.natCast_eq_zero_iff_even).mp (by exact_mod_cast h1)

lemma even_common_B {j k : ι} (hjk : j ≠ k) : Even ((F.N j ∩ F.N k).card) := by
  apply even_common_of_orth F.entB
  rw [F.skB, Matrix.mul_neg, F.sqB, neg_apply, Matrix.smul_apply, one_apply_ne hjk, smul_zero,
    neg_zero]

/-- two different rows of `C` have an even number of common nonzero positions -/
lemma even_common_C {j k : ι} (hjk : j ≠ k) : Even ((rowS F.C j ∩ rowS F.C k).card) := by
  apply even_common_of_orth F.entC
  rw [F.skC, Matrix.mul_neg, F.sqC, neg_apply, Matrix.smul_apply, one_apply_ne hjk, smul_zero,
    neg_zero]

lemma N_eq_of_common {j c a : ι} (hc : c ≠ j) (ha : a ∈ F.N j) (ha' : a ∈ F.N c) :
    F.N c = F.N j := by
  have hev := F.even_common_B hc.symm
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
  obtain ⟨a, ha⟩ := F.N_nonempty j
  have hja : j ∈ F.N a := F.mem_N_comm.mp ha
  obtain ⟨x, y, hxy, hNa⟩ := Finset.card_eq_two.mp (F.card_N a)
  have hj : j = x ∨ j = y := by rw [hNa] at hja; simpa using hja
  have key : ∀ c, c ∈ F.N a → c ≠ j → ∃ c, c ≠ j ∧ F.N c = F.N j := by
    intro c hc hcj
    exact ⟨c, hcj, F.N_eq_of_common hcj ha (F.mem_N_comm.mp hc)⟩
  rcases hj with rfl | rfl
  · exact key y (by rw [hNa]; simp) (Ne.symm hxy)
  · exact key x (by rw [hNa]; simp) hxy

/-- the coordinate opposite to `j` in its four-cycle -/
def star (j : ι) : ι := (F.exists_star j).choose

lemma star_ne (j : ι) : F.star j ≠ j := (F.exists_star j).choose_spec.1

lemma N_star (j : ι) : F.N (F.star j) = F.N j := (F.exists_star j).choose_spec.2

lemma N_of_mem_N {j a : ι} (ha : a ∈ F.N j) : F.N a = {j, F.star j} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact F.mem_N_comm.mp ha
    · exact F.mem_N_comm.mp (by rw [F.N_star]; exact ha)
  · rw [F.card_N, Finset.card_pair (Ne.symm (F.star_ne j))]

lemma star_unique {j c : ι} (hc : c ≠ j) (hN : F.N c = F.N j) : c = F.star j := by
  obtain ⟨a, ha⟩ := F.N_nonempty j
  have h2 : c ∈ F.N a := F.mem_N_comm.mp (by rw [hN]; exact ha)
  rw [F.N_of_mem_N ha, Finset.mem_insert, Finset.mem_singleton] at h2
  exact h2.resolve_left hc

lemma star_star (j : ι) : F.star (F.star j) = j :=
  (F.star_unique (Ne.symm (F.star_ne j)) (F.N_star j).symm).symm

lemma star_injective : Function.Injective F.star := by
  intro a b h
  rw [← F.star_star a, h, F.star_star]

lemma star_mem_N {j k : ι} (hk : k ∈ F.N j) : F.star k ∈ F.N j := by
  rw [F.mem_N_comm, F.N_star]; exact F.mem_N_comm.mp hk

lemma N_eq_pair {j a : ι} (ha : a ∈ F.N j) : F.N j = {a, F.star a} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact F.star_mem_N ha
  · rw [F.card_N, Finset.card_pair (Ne.symm (F.star_ne a))]

lemma star_pi (i : Fin r) (j : ι) : F.star (F.pi i j) = F.pi i (F.star j) := by
  symm
  apply F.star_unique
  · intro h; exact F.star_ne j (F.pi_injective i h)
  · rw [F.N_pi, F.N_pi, F.N_star]

/-- the rows `j` and `star j` of `B` are orthogonal -/
lemma B_star_orth {j a : ι} (ha : a ∈ F.N j) :
    F.B j a * F.B (F.star j) a + F.B j (F.star a) * F.B (F.star j) (F.star a) = 0 := by
  have h0 : (F.B * F.Bᵀ) j (F.star j) = 0 := by
    rw [F.skB, Matrix.mul_neg, F.sqB, neg_apply, Matrix.smul_apply,
      one_apply_ne (Ne.symm (F.star_ne j)), smul_zero, neg_zero]
  rw [mul_apply] at h0
  simp only [transpose_apply] at h0
  rw [← h0, ← Finset.sum_pair (f := fun k => F.B j k * F.B (F.star j) k) (Ne.symm (F.star_ne a)),
    ← F.N_eq_pair ha]
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
  have : F.B j k = 0 := by
    by_contra h; exact hk (F.mem_N.mpr h)
  rw [this, zero_mul]

/-! ### Cells -/

/-- `j` and `k` are joined by a nonzero entry of some `A i` or of `C` -/
def Adj (j k : ι) : Prop := (∃ i, F.A i j k ≠ 0) ∨ F.C j k ≠ 0

lemma adj_symm {j k : ι} (h : F.Adj j k) : F.Adj k j := by
  rcases h with ⟨i, h⟩ | h
  · exact Or.inl ⟨i, (skew_ne_zero_iff (F.skA i) j k).mpr h⟩
  · exact Or.inr ((skew_ne_zero_iff F.skC j k).mpr h)

lemma adj_pi (i : Fin r) (j : ι) : F.Adj j (F.pi i j) := Or.inl ⟨i, F.A_pi_ne_zero i j⟩

lemma adj_C {j k : ι} (h : F.C j k ≠ 0) : F.Adj j k := Or.inr h

/-- no nonzero entry of the `A i` and of `C` leaves `S` -/
def Closed (S : Finset ι) : Prop := ∀ j ∈ S, ∀ k, F.Adj j k → k ∈ S

lemma closed_iff (S : Finset ι) :
    F.Closed S ↔ (∀ i, ∀ j ∈ S, F.pi i j ∈ S) ∧ ∀ j ∈ S, ∀ k, F.C j k ≠ 0 → k ∈ S := by
  constructor
  · intro h
    exact ⟨fun i j hj => h j hj _ (F.adj_pi i j), fun j hj k hk => h j hj k (F.adj_C hk)⟩
  · rintro ⟨h1, h2⟩ j hj k (⟨i, hk⟩ | hk)
    · rw [(F.A_ne_zero_iff i j k).mp hk]; exact h1 i j hj
    · exact h2 j hj k hk

variable {F} in
/-- a closed set is entered by no nonzero entry either -/
lemma Closed.mem_iff {S : Finset ι} (hS : F.Closed S) {j k : ι} (h : F.Adj j k) :
    j ∈ S ↔ k ∈ S := ⟨fun hj => hS j hj k h, fun hk => hS k hk j (F.adj_symm h)⟩

variable {F} in
lemma Closed.pi_mem {S : Finset ι} (hS : F.Closed S) (i : Fin r) {j : ι} : F.pi i j ∈ S ↔ j ∈ S :=
  (hS.mem_iff (F.adj_pi i j)).symm

open scoped Classical in
/-- the cell of `j`: the coordinates that are connected with `j` by nonzero entries of the `A i`
and of `C` -/
def cell (j : ι) : Finset ι := univ.filter (fun k => Relation.ReflTransGen F.Adj j k)

lemma mem_cell {j k : ι} : k ∈ F.cell j ↔ Relation.ReflTransGen F.Adj j k := by
  simp [cell]

lemma self_mem_cell (j : ι) : j ∈ F.cell j := F.mem_cell.mpr Relation.ReflTransGen.refl

lemma cell_closed (j : ι) : F.Closed (F.cell j) := fun _ ha _ h =>
  F.mem_cell.mpr ((F.mem_cell.mp ha).tail h)

lemma cell_subset {S : Finset ι} (hS : F.Closed S) {j : ι} (hj : j ∈ S) : F.cell j ⊆ S := by
  intro k hk
  have h := F.mem_cell.mp hk
  clear hk
  induction h with
  | refl => exact hj
  | tail _ hbc ih => exact hS _ ih _ hbc

lemma cell_symm {j k : ι} (h : k ∈ F.cell j) : j ∈ F.cell k := by
  have h' := F.mem_cell.mp h
  clear h
  induction h' with
  | refl => exact F.self_mem_cell j
  | tail _ hbc ih =>
    exact F.mem_cell.mpr (Relation.ReflTransGen.head (F.adj_symm hbc) (F.mem_cell.mp ih))

lemma cell_eq_of_mem {j k : ι} (h : k ∈ F.cell j) : F.cell k = F.cell j :=
  Finset.Subset.antisymm (F.cell_subset (F.cell_closed j) h)
    (F.cell_subset (F.cell_closed k) (F.cell_symm h))

lemma mem_cell_iff {j k : ι} : k ∈ F.cell j ↔ F.cell k = F.cell j :=
  ⟨F.cell_eq_of_mem, fun h => h ▸ F.self_mem_cell k⟩

lemma cell_pi (i : Fin r) (j : ι) : F.cell (F.pi i j) = F.cell j :=
  F.cell_eq_of_mem ((F.cell_closed j) j (F.self_mem_cell j) _ (F.adj_pi i j))

lemma cell_of_C {j k : ι} (h : F.C j k ≠ 0) : F.cell k = F.cell j :=
  F.cell_eq_of_mem ((F.cell_closed j) j (F.self_mem_cell j) _ (F.adj_C h))

/-- a closed subset of a cell is empty or the whole cell -/
lemma eq_cell_of_closed {S : Finset ι} (hS : F.Closed S) {j : ι} (hsub : S ⊆ F.cell j)
    (hne : S.Nonempty) : S = F.cell j := by
  obtain ⟨k, hk⟩ := hne
  refine Finset.Subset.antisymm hsub ?_
  rw [← F.cell_eq_of_mem (hsub hk)]
  exact F.cell_subset hS hk

/-! ### The matrices `A i` on a set that the `pi i` map into itself -/

lemma A_cross {S : Finset ι} (hS : ∀ i, ∀ j ∈ S, F.pi i j ∈ S) (i : Fin r) {j k : ι} (hj : j ∈ S)
    (hk : k ∉ S) : F.A i j k = 0 :=
  F.A_eq_zero_of_ne i fun h => hk (h ▸ hS i j hj)

lemma subA_mul {S : Finset ι} (hS : ∀ i, ∀ j ∈ S, F.pi i j ∈ S) (i : Fin r) (X : Matrix ι ι ℤ)
    (T : Finset ι) : sub (F.A i * X) S T = sub (F.A i) S S * sub X S T :=
  sub_mul_eq _ _ _ _ _ fun j hj k _ m hm => by rw [F.A_cross hS i hj hm, zero_mul]

/-- if the `pi i` map `S` into itself, the submatrices of the `A i` on `S` are a Clifford family -/
theorem clifford_on {S : Finset ι} (hS : ∀ i, ∀ j ∈ S, F.pi i j ∈ S) :
    OD3.CliffordFamily (seqQ fun i => sub (F.A i) S S) r := by
  apply clifford_seqQ
  · intro i; exact sub_transpose_of_skew (F.skA i) S S
  · intro i; rw [← F.subA_mul hS, F.sqA i, sub_neg, sub_one]
  · intro i l h; rw [← F.subA_mul hS, ← F.subA_mul hS, F.acAA i l h, sub_neg]

end

end MList

end OD4.Cell
