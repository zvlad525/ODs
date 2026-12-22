import OD4.FiveQ.Group

/-!
# The size of the orbits

`F` is a list of `8q+4` anticommuting skew signed permutation matrices. The rational matrices
`Q 1, ..., Q (8q+4)` are the `A i`, and `EO S` is the projection onto the coordinates in `S`. The bound
for traces, applied to the projection onto an orbit, gives `5 ≤ |orb j| / 16^q`; since `|orb j|` is a
power of 2, it is divisible by `8 * 16^q` (`dvd_card_orb`).
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace OD4.FiveQ

open OD3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- an integer matrix as a rational matrix -/
def toQ : Matrix ι ι ℤ →+* Matrix ι ι ℚ := (Int.castRingHom ℚ).mapMatrix

lemma toQ_apply (X : Matrix ι ι ℤ) (p q : ι) : toQ X p q = (X p q : ℚ) := rfl

lemma toQ_transpose (X : Matrix ι ι ℤ) : (toQ X)ᵀ = toQ Xᵀ := rfl

lemma toQ_skew {X : Matrix ι ι ℤ} (h : Xᵀ = -X) : (toQ X)ᵀ = -toQ X := by
  rw [toQ_transpose, h, map_neg]

lemma toQ_anti {X Y : Matrix ι ι ℤ} (h : X * Y = -(Y * X)) : toQ X * toQ Y = -(toQ Y * toQ X) := by
  rw [← map_mul, h, map_neg, map_mul]

lemma toQ_comm {X Y : Matrix ι ι ℤ} (h : X * Y = Y * X) : toQ X * toQ Y = toQ Y * toQ X := by
  rw [← map_mul, h, map_mul]

/-- the projection onto the coordinates in `S`, over the integers -/
def PO (S : Finset ι) : Matrix ι ι ℤ := Matrix.diagonal fun i => if i ∈ S then 1 else 0

/-- the projection onto the coordinates in `S`, over the rational numbers -/
def EO (S : Finset ι) : Matrix ι ι ℚ := toQ (PO S)

lemma PO_transpose (S : Finset ι) : (PO S)ᵀ = PO S := by simp [PO]

lemma PO_sq (S : Finset ι) : PO S * PO S = PO S := by
  unfold PO
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : i ∈ S <;> simp [h]

lemma PO_mul_apply (S : Finset ι) (X : Matrix ι ι ℤ) (p q : ι) :
    (PO S * X) p q = if p ∈ S then X p q else 0 := by
  unfold PO
  rw [diagonal_mul]
  by_cases h : p ∈ S <;> simp [h]

lemma mul_PO_apply (S : Finset ι) (X : Matrix ι ι ℤ) (p q : ι) :
    (X * PO S) p q = if q ∈ S then X p q else 0 := by
  unfold PO
  rw [mul_diagonal]
  by_cases h : q ∈ S <;> simp [h]

/-- A matrix commutes with the projection onto `S` if its nonzero entries do not link `S` to its
complement. -/
lemma PO_comm {S : Finset ι} {X : Matrix ι ι ℤ} (h : ∀ p q, X p q ≠ 0 → (p ∈ S ↔ q ∈ S)) :
    PO S * X = X * PO S := by
  ext p q
  rw [PO_mul_apply, mul_PO_apply]
  by_cases hX : X p q = 0
  · simp [hX]
  · have := h p q hX
    by_cases hp : p ∈ S
    · rw [if_pos hp, if_pos (this.1 hp)]
    · rw [if_neg hp, if_neg (fun hq => hp (this.2 hq))]

lemma EO_transpose (S : Finset ι) : (EO S)ᵀ = EO S := by
  unfold EO; rw [toQ_transpose, PO_transpose]

lemma EO_sq (S : Finset ι) : EO S * EO S = EO S := by
  unfold EO; rw [← map_mul, PO_sq]

lemma EO_trace (S : Finset ι) : (EO S).trace = (S.card : ℚ) := by
  simp only [trace, diag_apply, EO, toQ_apply, PO, diagonal_apply_eq]
  push_cast
  rw [Finset.sum_boole]
  congr 2
  ext i; simp

namespace AFam

variable {r : ℕ} (F : AFam ι r)

/-- the rational matrices `Q 1, ..., Q r` -/
noncomputable def Q (i : ℕ) : Matrix ι ι ℚ := if h : i - 1 < r then toQ (F.A ⟨i - 1, h⟩) else 0

lemma Q_eq {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ r) : ∃ l : Fin r, (l : ℕ) = i - 1 ∧ F.Q i = toQ (F.A l) :=
  ⟨⟨i - 1, by omega⟩, rfl, by unfold Q; rw [dif_pos (by omega)]⟩

lemma Q_cliff : CliffordFamily F.Q r := by
  constructor
  · intro i h1 h2
    obtain ⟨l, -, hl⟩ := F.Q_eq h1 h2
    rw [hl]
    refine ⟨toQ_skew (F.skewA l), ?_⟩
    rw [← map_mul, F.sqA l, map_neg, map_one]
  · intro i j h1 h2 h3 h4 hij
    obtain ⟨l, hl', hl⟩ := F.Q_eq h1 h2
    obtain ⟨m, hm', hm⟩ := F.Q_eq h3 h4
    rw [hl, hm]
    apply toQ_anti
    apply F.antiAA
    intro h
    have := congrArg Fin.val h
    omega

lemma A_supp_orb (i : Fin r) (j p q : ι) (h : F.A i p q ≠ 0) : p ∈ F.orb j ↔ q ∈ F.orb j := by
  rw [(F.A_ne_zero_iff i p q).1 h, F.pi_mem_orb_iff]

lemma PO_comm_A (j : ι) (i : Fin r) : PO (F.orb j) * F.A i = F.A i * PO (F.orb j) :=
  PO_comm (F.A_supp_orb i j)

/-- An integer matrix that commutes with all `A i` commutes with all `Q i`. -/
lemma comm_Q {X : Matrix ι ι ℤ} (hX : ∀ i, X * F.A i = F.A i * X) (i : ℕ) (h1 : 1 ≤ i)
    (h2 : i ≤ r) : toQ X * F.Q i = F.Q i * toQ X := by
  obtain ⟨l, -, hl⟩ := F.Q_eq h1 h2
  rw [hl]
  exact toQ_comm (hX l)

lemma anti_Q {X : Matrix ι ι ℤ} (hX : ∀ i, F.A i * X = -(X * F.A i)) (i : ℕ) (h1 : 1 ≤ i)
    (h2 : i ≤ r) : toQ X * F.Q i = -(F.Q i * toQ X) := by
  obtain ⟨l, -, hl⟩ := F.Q_eq h1 h2
  rw [hl]
  apply toQ_anti
  rw [hX l, neg_neg]

lemma card_orb_pos (j : ι) : 0 < (F.orb j).card := card_pos.2 ⟨j, F.self_mem_orb j⟩

end AFam

/-- Every orbit has a number of elements that is divisible by `8 * 16^q`. -/
theorem AFam.dvd_card_orb {q : ℕ} (F : AFam ι (8 * q + 4)) (j : ι) :
    8 * 16 ^ q ∣ (F.orb j).card := by
  have hpos := F.card_orb_pos j
  have h := trace_bound q F.Q F.Q_cliff (EO (F.orb j)) (EO_transpose _) (EO_sq _)
    (by rw [EO_trace]; exact_mod_cast hpos.ne')
    (fun i h1 h2 => F.comm_Q (F.PO_comm_A j) i h1 h2)
    (κ := Fin 0) (fun a => a.elim0) (fun a => a.elim0) (fun a => a.elim0) (fun a => a.elim0)
    (fun a => a.elim0) (fun a => a.elim0)
  rw [EO_trace, Fintype.card_fin, le_div_iff₀ (by positivity)] at h
  have h' : 5 * 16 ^ q ≤ (F.orb j).card := by exact_mod_cast h
  obtain ⟨a, ha⟩ := F.card_orb_pow j
  rw [ha] at h' ⊢
  have e16 : (16 : ℕ) ^ q = 2 ^ (4 * q) := by rw [pow_mul]; norm_num
  have e8 : 8 * 16 ^ q = 2 ^ (4 * q + 3) := by rw [e16, pow_add]; ring
  rw [e8]
  apply pow_dvd_pow
  by_contra hlt
  have h3 : a ≤ 4 * q + 2 := by omega
  have h4 : 2 ^ a ≤ 2 ^ (4 * q + 2) := Nat.pow_le_pow_right (by norm_num) h3
  rw [pow_add, ← e16] at h4
  have h5 : 0 < 16 ^ q := by positivity
  omega

lemma AFam.le_card_orb {q : ℕ} (F : AFam ι (8 * q + 4)) (j : ι) :
    8 * 16 ^ q ≤ (F.orb j).card := Nat.le_of_dvd (F.card_orb_pos j) (F.dvd_card_orb j)

end OD4.FiveQ
