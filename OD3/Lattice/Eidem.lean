import OD3.Lattice.Signs

/-!
# The idempotent lemma

The maps `Q_1, …, Q_r` are rational matrices `Q i` (indices from 1), and
`lprod Q [a, b, c]` is the product `Q a * Q b * Q c`. `e6 Q` is the map of (a), `e7 Q` the map
of (b), `eQ Q q` the map `e` of (c), and `eplus Q q` the map `e⁺` of (c) (the product of
`eQ Q q` and of `e7` for `Q_{8q+1}, …, Q_{8q+7}`). The trace statements are also given in the
form `trace (A * e) = trace A / 8` (or `/ 16`) for a matrix `A` that commutes with the matrices
`Q_i` (and with the invertible map of (b)); with `A = 1` this is the trace statement of the
lemma, and for a symmetric idempotent `A` it is the trace statement for the space `V = A ℚ^ι`
(this is how the lemma is used for restrictions to subspaces).

The proof does not expand the product into a sum: all maps are products of factors
`(1/2)(1 + P)` for commuting symmetric matrices `P` with `P² = 1` (`hp`), and for the trace we
use, for each factor, an invertible matrix that anticommutes with its `P` and commutes with the
later `P`'s (`Flippable`).
-/

open Matrix

namespace OD3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Q 1, …, Q r` are skew, any two of them anticommute, and `Q i ^ 2 = -1`. -/
def CliffordFamily (Q : ℕ → Matrix ι ι ℚ) (r : ℕ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ r → (Q i)ᵀ = -Q i ∧ Q i * Q i = -1) ∧
  ∀ i j, 1 ≤ i → i ≤ r → 1 ≤ j → j ≤ r → i ≠ j → Q i * Q j = -(Q j * Q i)

/-- The map of the idempotent lemma, part (a): `(1/8)(1 + P₁)(1 + P₂)(1 + P₃)`. -/
def e6 (Q : ℕ → Matrix ι ι ℚ) : Matrix ι ι ℚ :=
  (1 / 8 : ℚ) • ((1 + lprod Q [1, 2, 3]) * (1 + lprod Q [1, 4, 5]) * (1 + lprod Q [2, 4, 6]))

/-- The map of the idempotent lemma, part (b): `(1/16)(1 + P₁)(1 + P₂)(1 + P₃)(1 + P₄)`. -/
def e7 (Q : ℕ → Matrix ι ι ℚ) : Matrix ι ι ℚ :=
  (1 / 16 : ℚ) • ((1 + lprod Q [1, 2, 3]) * (1 + lprod Q [1, 4, 5]) * (1 + lprod Q [2, 4, 6]) *
    (1 + lprod Q [1, 2, 4, 7]))

/-- The four factors of `e` in the idempotent lemma, part (c) for the sets `{1,2,3,8}`, `{1,4,5,8}`,
`{2,4,6,8}`, `{1,2,4,7}`. -/
def b8 (Q : ℕ → Matrix ι ι ℚ) : Matrix ι ι ℚ :=
  (1 / 16 : ℚ) • ((1 + lprod Q [1, 2, 3, 8]) * (1 + lprod Q [1, 4, 5, 8]) *
    (1 + lprod Q [2, 4, 6, 8]) * (1 + lprod Q [1, 2, 4, 7]))

/-- The four factors of `e` in the idempotent lemma, part (c) for one value of `l` (with
`o = 8l - 8`): the sets `o + {1,2,3,8}`, `o + {1,4,5,8}`, `o + {2,4,6,8}`, `o + {1,2,4,7}`. -/
def blk8 (Q : ℕ → Matrix ι ι ℚ) (o : ℕ) : Matrix ι ι ℚ := b8 (fun i => Q (o + i))

/-- The map `e` of the idempotent lemma, part (c). -/
def eQ (Q : ℕ → Matrix ι ι ℚ) (q : ℕ) : Matrix ι ι ℚ :=
  ((List.range q).map fun l => blk8 Q (8 * l)).prod

/-- The map `e⁺` of the idempotent lemma, part (c). -/
def eplus (Q : ℕ → Matrix ι ι ℚ) (q : ℕ) : Matrix ι ι ℚ :=
  eQ Q q * e7 (fun i => Q (8 * q + i))

/-! ## Products of factors `(1/2)(1 + P)` -/

/-- the product of the factors `(1/2)(1 + P)` for `P` in the list -/
def hp (Ps : List (Matrix ι ι ℚ)) : Matrix ι ι ℚ := (Ps.map fun P => (1 / 2 : ℚ) • (1 + P)).prod

lemma hp_cons (P : Matrix ι ι ℚ) (Ps : List (Matrix ι ι ℚ)) :
    hp (P :: Ps) = ((1 / 2 : ℚ) • (1 + P)) * hp Ps := by
  simp [hp]

lemma hp_commute (Ps : List (Matrix ι ι ℚ)) (X : Matrix ι ι ℚ) (hX : ∀ P ∈ Ps, X * P = P * X) :
    X * hp Ps = hp Ps * X := by
  have : Commute X (hp Ps) := by
    apply Commute.list_prod_right
    intro y hy
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hy
    have h := hX P hP
    show X * ((1 / 2 : ℚ) • (1 + P)) = ((1 / 2 : ℚ) • (1 + P)) * X
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, h]
    simp
  exact this.eq

lemma hp_props (Ps : List (Matrix ι ι ℚ)) (hsym : ∀ P ∈ Ps, Pᵀ = P) (hsq : ∀ P ∈ Ps, P * P = 1)
    (hcomm : ∀ P ∈ Ps, ∀ P' ∈ Ps, P * P' = P' * P) :
    (hp Ps)ᵀ = hp Ps ∧ hp Ps * hp Ps = hp Ps := by
  induction Ps with
  | nil => simp [hp]
  | cons P Ps ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun P' h => hsym P' (List.mem_cons_of_mem _ h))
      (fun P' h => hsq P' (List.mem_cons_of_mem _ h))
      (fun P' h P'' h' => hcomm P' (List.mem_cons_of_mem _ h) P'' (List.mem_cons_of_mem _ h'))
    have hc : ((1 / 2 : ℚ) • (1 + P)) * hp Ps = hp Ps * ((1 / 2 : ℚ) • (1 + P)) := by
      have := hp_commute Ps ((1 / 2 : ℚ) • (1 + P)) (fun P' h' => by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
          hcomm P List.mem_cons_self P' (List.mem_cons_of_mem _ h')]
        simp)
      exact this
    have hP2 : ((1 / 2 : ℚ) • (1 + P)) * ((1 / 2 : ℚ) • (1 + P)) = (1 / 2 : ℚ) • (1 + P) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_add, hsq P List.mem_cons_self]
      simp only [Matrix.one_mul, Matrix.mul_one]
      rw [show (1 : Matrix ι ι ℚ) + P + (P + 1) = (2 : ℚ) • (1 + P) by
        rw [two_smul]; abel]
      rw [smul_smul]; norm_num
    refine ⟨?_, ?_⟩
    · rw [hp_cons, transpose_mul, ih1, transpose_smul, transpose_add, transpose_one,
        hsym P List.mem_cons_self, ← hc]
    · rw [hp_cons, Matrix.mul_assoc, ← Matrix.mul_assoc (hp Ps), ← hc, Matrix.mul_assoc, ih2,
        ← Matrix.mul_assoc, hP2]

lemma trace_eq_zero_of_anti (X Y : Matrix ι ι ℚ) (hY : IsUnit Y) (h : Y * X = -(X * Y)) :
    X.trace = 0 := by
  obtain ⟨u, rfl⟩ := hY
  have h1 : X.trace = -X.trace := by
    calc X.trace = ((↑u⁻¹ : Matrix ι ι ℚ) * ((u : Matrix ι ι ℚ) * X)).trace := by
          rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ = -((↑u⁻¹ : Matrix ι ι ℚ) * (X * u)).trace := by rw [h, Matrix.mul_neg, trace_neg]
      _ = -((X * u) * (↑u⁻¹ : Matrix ι ι ℚ)).trace := by rw [trace_mul_comm]
      _ = -X.trace := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  linarith

/-- For each factor `P` an invertible `Y` that anticommutes with `P`, commutes with the later
factors and with `A`. -/
def Flippable (A : Matrix ι ι ℚ) : List (Matrix ι ι ℚ × Matrix ι ι ℚ) → Prop
  | [] => True
  | (P, Y) :: L => IsUnit Y ∧ Y * P = -(P * Y) ∧ Y * A = A * Y ∧
      (∀ x ∈ L, Y * x.1 = x.1 * Y) ∧ Flippable A L

lemma hp_trace (A : Matrix ι ι ℚ) :
    ∀ L : List (Matrix ι ι ℚ × Matrix ι ι ℚ), Flippable A L →
      (A * hp (L.map Prod.fst)).trace = A.trace / 2 ^ L.length
  | [], _ => by simp [hp]
  | (P, Y) :: L, h => by
    obtain ⟨hY, hYP, hYA, hYL, hL⟩ := h
    have ih := hp_trace A L hL
    have hYH : Y * hp (L.map Prod.fst) = hp (L.map Prod.fst) * Y :=
      hp_commute _ Y (fun P' hP' => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hP'
        exact hYL x hx)
    have h0 : (A * P * hp (L.map Prod.fst)).trace = 0 := by
      apply trace_eq_zero_of_anti _ Y hY
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hYA, Matrix.mul_assoc A Y P, hYP,
        Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, hYH,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    show (A * hp (P :: L.map Prod.fst)).trace = A.trace / 2 ^ (L.length + 1)
    rw [hp_cons, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_add, trace_smul, trace_add, ← Matrix.mul_assoc A P, h0, ih, pow_succ]
    simp only [smul_eq_mul, add_zero]
    field_simp

/-! ## Facts about the products of the matrices `Q i` -/

section Facts

variable {Q : ℕ → Matrix ι ι ℚ} {r : ℕ}

lemma CliffordFamily.antiOn (hQ : CliffordFamily Q r) (L : List ℕ)
    (hL : ∀ i ∈ L, 1 ≤ i ∧ i ≤ r) : AntiOn Q L :=
  fun i hi j hj hij => hQ.2 i j (hL i hi).1 (hL i hi).2 (hL j hj).1 (hL j hj).2 hij

lemma CliffordFamily.mono (hQ : CliffordFamily Q r) {r' : ℕ} (h : r' ≤ r) :
    CliffordFamily Q r' :=
  ⟨fun i h1 h2 => hQ.1 i h1 (le_trans h2 h), fun i j h1 h2 h3 h4 h5 =>
    hQ.2 i j h1 (le_trans h2 h) h3 (le_trans h4 h) h5⟩

lemma CliffordFamily.shift (hQ : CliffordFamily Q r) (o r' : ℕ) (h : o + r' ≤ r) :
    CliffordFamily (fun i => Q (o + i)) r' :=
  ⟨fun i h1 h2 => hQ.1 (o + i) (by omega) (by omega), fun i j h1 h2 h3 h4 h5 =>
    hQ.2 (o + i) (o + j) (by omega) (by omega) (by omega) (by omega) (by omega)⟩

lemma CliffordFamily.isUnit (hQ : CliffordFamily Q r) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ r) :
    IsUnit (Q i) := by
  have h := (hQ.1 i h1 h2).2
  exact ⟨⟨Q i, -Q i, by rw [Matrix.mul_neg, h, neg_neg], by rw [Matrix.neg_mul, h, neg_neg]⟩, rfl⟩

/-- A product of three or four different `Q i` is symmetric with square `1`. -/
lemma CliffordFamily.prod_sym (hQ : CliffordFamily Q r) (L : List ℕ) (hL : L.Nodup)
    (hr : ∀ i ∈ L, 1 ≤ i ∧ i ≤ r) (hlen : L.length = 3 ∨ L.length = 4) :
    (lprod Q L)ᵀ = lprod Q L ∧ lprod Q L * lprod Q L = 1 := by
  have h := signs_a_list Q (fun _ => 1) L hL (fun i hi => (hQ.1 i (hr i hi).1 (hr i hi).2).1)
    (fun i hi => by rw [(hQ.1 i (hr i hi).1 (hr i hi).2).2]; simp) (hQ.antiOn L hr)
  have hs : (-1 : ℚ) ^ (L.length * (L.length + 1) / 2) = 1 := by
    rcases hlen with h3 | h4
    · rw [h3]; norm_num
    · rw [h4]; norm_num
  rw [hs, one_smul] at h
  refine ⟨h.1, ?_⟩
  rw [h.2]; simp

lemma CliffordFamily.prod_comm (hQ : CliffordFamily Q r) (L M : List ℕ) (hM : M.Nodup)
    (hr : ∀ i ∈ L ++ M, 1 ≤ i ∧ i ≤ r)
    (he : Even (L.length * M.length + (L.filter (· ∈ M)).length)) :
    lprod Q L * lprod Q M = lprod Q M * lprod Q L := by
  rw [lprod_comm Q L M hM (hQ.antiOn _ hr), he.neg_one_pow, one_smul]

lemma CliffordFamily.single_comm (hQ : CliffordFamily Q r) (L : List ℕ) (hL : L.Nodup) (i : ℕ)
    (hr : ∀ j ∈ i :: L, 1 ≤ j ∧ j ≤ r) (he : Even (L.length + if i ∈ L then 1 else 0)) :
    Q i * lprod Q L = lprod Q L * Q i := by
  rw [lprod_comm_single Q L hL i (hQ.antiOn _ hr), he.neg_one_pow, one_smul]

lemma CliffordFamily.single_anti (hQ : CliffordFamily Q r) (L : List ℕ) (hL : L.Nodup) (i : ℕ)
    (hr : ∀ j ∈ i :: L, 1 ≤ j ∧ j ≤ r) (ho : Odd (L.length + if i ∈ L then 1 else 0)) :
    Q i * lprod Q L = -(lprod Q L * Q i) := by
  rw [lprod_comm_single Q L hL i (hQ.antiOn _ hr), ho.neg_one_pow, neg_one_smul]

end Facts

/-! ## The three products -/

lemma e6_eq (Q : ℕ → Matrix ι ι ℚ) :
    e6 Q = hp [lprod Q [1, 2, 3], lprod Q [1, 4, 5], lprod Q [2, 4, 6]] := by
  simp only [e6, hp, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  norm_num

lemma e7_eq (Q : ℕ → Matrix ι ι ℚ) :
    e7 Q = hp [lprod Q [1, 2, 3], lprod Q [1, 4, 5], lprod Q [2, 4, 6], lprod Q [1, 2, 4, 7]] := by
  simp only [e7, hp, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  norm_num

lemma b8_eq (Q : ℕ → Matrix ι ι ℚ) :
    b8 Q = hp [lprod Q [1, 2, 3, 8], lprod Q [1, 4, 5, 8], lprod Q [2, 4, 6, 8],
      lprod Q [1, 2, 4, 7]] := by
  simp only [b8, hp, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  norm_num

/-! ## Signs of products of two maps -/

lemma mul_anti_comm {X X' P : Matrix ι ι ℚ} (h : X * P = -(P * X)) (h' : X' * P = P * X') :
    (X * X') * P = -(P * (X * X')) := by
  rw [Matrix.mul_assoc, h', ← Matrix.mul_assoc, h, Matrix.neg_mul, Matrix.mul_assoc]

lemma mul_comm_anti {X X' P : Matrix ι ι ℚ} (h : X * P = P * X) (h' : X' * P = -(P * X')) :
    (X * X') * P = -(P * (X * X')) := by
  rw [Matrix.mul_assoc, h', Matrix.mul_neg, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

lemma mul_anti_anti {X X' P : Matrix ι ι ℚ} (h : X * P = -(P * X)) (h' : X' * P = -(P * X')) :
    (X * X') * P = P * (X * X') := by
  rw [Matrix.mul_assoc, h', Matrix.mul_neg, ← Matrix.mul_assoc, h, Matrix.neg_mul, neg_neg,
    Matrix.mul_assoc]

lemma mul_comm_comm {X X' P : Matrix ι ι ℚ} (h : X * P = P * X) (h' : X' * P = P * X') :
    (X * X') * P = P * (X * X') := by
  rw [Matrix.mul_assoc, h', ← Matrix.mul_assoc, h, Matrix.mul_assoc]

lemma sym_idem_mul {E F : Matrix ι ι ℚ} (hE : Eᵀ = E ∧ E * E = E) (hF : Fᵀ = F ∧ F * F = F)
    (hc : E * F = F * E) : (E * F)ᵀ = E * F ∧ (E * F) * (E * F) = E * F := by
  refine ⟨by rw [transpose_mul, hE.1, hF.1, hc], ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc F, ← hc, Matrix.mul_assoc, hF.2, ← Matrix.mul_assoc,
    hE.2]

lemma commute_lprod (N : ℕ → Matrix ι ι ℚ) (L : List ℕ) (X : Matrix ι ι ℚ)
    (hX : ∀ i ∈ L, X * N i = N i * X) : X * lprod N L = lprod N L * X := by
  have : Commute X (lprod N L) := by
    apply Commute.list_prod_right
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    exact hX i hi
  exact this.eq

/-! ## Part (a) -/

/-- The flippers for the three factors of (a): `Q 4`, `Q 2`, `Q 1`. -/
theorem eidem_a_trace (Q : ℕ → Matrix ι ι ℚ) (hQ : CliffordFamily Q 6) (A : Matrix ι ι ℚ)
    (hA : ∀ i, 1 ≤ i → i ≤ 6 → A * Q i = Q i * A) :
    (A * e6 Q).trace = A.trace / 8 := by
  rw [e6_eq]
  have h := hp_trace A [(lprod Q [1, 2, 3], Q 4), (lprod Q [1, 4, 5], Q 2), (lprod Q [2, 4, 6], Q 1)]
    ⟨hQ.isUnit (by norm_num) (by norm_num),
     hQ.single_anti [1, 2, 3] (by decide) 4 (by decide) (by decide),
     (hA 4 (by norm_num) (by norm_num)).symm,
     by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl)
      · exact hQ.single_comm [1, 4, 5] (by decide) 4 (by decide) (by decide)
      · exact hQ.single_comm [2, 4, 6] (by decide) 4 (by decide) (by decide),
     hQ.isUnit (by norm_num) (by norm_num),
     hQ.single_anti [1, 4, 5] (by decide) 2 (by decide) (by decide),
     (hA 2 (by norm_num) (by norm_num)).symm,
     by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x rfl
      exact hQ.single_comm [2, 4, 6] (by decide) 2 (by decide) (by decide),
     hQ.isUnit (by norm_num) (by norm_num),
     hQ.single_anti [2, 4, 6] (by decide) 1 (by decide) (by decide),
     (hA 1 (by norm_num) (by norm_num)).symm,
     by simp,
     trivial⟩
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil] at h
  rw [h]; norm_num

lemma e6_sym_idem (Q : ℕ → Matrix ι ι ℚ) (hQ : CliffordFamily Q 6) :
    (e6 Q)ᵀ = e6 Q ∧ e6 Q * e6 Q = e6 Q := by
  rw [e6_eq]
  apply hp_props
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro P (rfl | rfl | rfl) <;> exact (hQ.prod_sym _ (by decide) (by decide) (by decide)).1
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro P (rfl | rfl | rfl) <;> exact (hQ.prod_sym _ (by decide) (by decide) (by decide)).2
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro P (rfl | rfl | rfl) P' (rfl | rfl | rfl) <;>
      exact hQ.prod_comm _ _ (by decide) (by decide) (by decide)

/-- The idempotent lemma, part (a). -/
theorem eidem_a (Q : ℕ → Matrix ι ι ℚ) (hQ : CliffordFamily Q 6) :
    (e6 Q)ᵀ = e6 Q ∧ e6 Q * e6 Q = e6 Q ∧ (e6 Q).trace = (Fintype.card ι : ℚ) / 8 := by
  refine ⟨(e6_sym_idem Q hQ).1, (e6_sym_idem Q hQ).2, ?_⟩
  have h := eidem_a_trace Q hQ 1 (fun i _ _ => by simp)
  simpa [Matrix.trace_one] using h

/-! ## Part (b) -/

/-- The idempotent lemma, part (b), trace on the space `A ℚ^ι` (case `r = 7`; for `r = 8` take
`Y = Q 8`). The flippers are `Y Q 3`, `Y Q 5`, `Y Q 6`, `Q 7 Y`. -/
theorem eidem_b_trace (Q : ℕ → Matrix ι ι ℚ) (hQ : CliffordFamily Q 7) (Y : Matrix ι ι ℚ)
    (hY : IsUnit Y) (hYQ : ∀ i, 1 ≤ i → i ≤ 7 → Y * Q i = -(Q i * Y)) (A : Matrix ι ι ℚ)
    (hA : ∀ i, 1 ≤ i → i ≤ 7 → A * Q i = Q i * A) (hAY : A * Y = Y * A) :
    (A * e7 Q).trace = A.trace / 16 := by
  have yanti : ∀ L : List ℕ, (∀ i ∈ L, 1 ≤ i ∧ i ≤ 7) →
      Y * lprod Q L = (-1 : ℚ) ^ L.length • (lprod Q L * Y) :=
    fun L hL => lprod_anti Q L Y (fun j hj => hYQ j (hL j hj).1 (hL j hj).2)
  have y3 : ∀ L : List ℕ, (∀ i ∈ L, 1 ≤ i ∧ i ≤ 7) → L.length = 3 →
      Y * lprod Q L = -(lprod Q L * Y) := by
    intro L hL h3; rw [yanti L hL, h3]; norm_num
  have y4 : ∀ L : List ℕ, (∀ i ∈ L, 1 ≤ i ∧ i ≤ 7) → L.length = 4 →
      Y * lprod Q L = lprod Q L * Y := by
    intro L hL h4; rw [yanti L hL, h4]; norm_num
  have hAc : ∀ i, 1 ≤ i → i ≤ 7 → Q i * A = A * Q i := fun i h1 h2 => (hA i h1 h2).symm
  rw [e7_eq]
  have h := hp_trace A [(lprod Q [1, 2, 3], Y * Q 3), (lprod Q [1, 4, 5], Y * Q 5),
      (lprod Q [2, 4, 6], Y * Q 6), (lprod Q [1, 2, 4, 7], Q 7 * Y)]
    ⟨hY.mul (hQ.isUnit (by norm_num) (by norm_num)),
     mul_anti_comm (y3 _ (by decide) rfl) (hQ.single_comm [1, 2, 3] (by decide) 3 (by decide)
       (by decide)),
     by rw [Matrix.mul_assoc, hAc 3 (by norm_num) (by norm_num), ← Matrix.mul_assoc, ← hAY,
       Matrix.mul_assoc],
     by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl)
      · exact mul_anti_anti (y3 _ (by decide) rfl)
          (hQ.single_anti [1, 4, 5] (by decide) 3 (by decide) (by decide))
      · exact mul_anti_anti (y3 _ (by decide) rfl)
          (hQ.single_anti [2, 4, 6] (by decide) 3 (by decide) (by decide))
      · exact mul_comm_comm (y4 _ (by decide) rfl)
          (hQ.single_comm [1, 2, 4, 7] (by decide) 3 (by decide) (by decide)),
     hY.mul (hQ.isUnit (by norm_num) (by norm_num)),
     mul_anti_comm (y3 _ (by decide) rfl) (hQ.single_comm [1, 4, 5] (by decide) 5 (by decide)
       (by decide)),
     by rw [Matrix.mul_assoc, hAc 5 (by norm_num) (by norm_num), ← Matrix.mul_assoc, ← hAY,
       Matrix.mul_assoc],
     by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl)
      · exact mul_anti_anti (y3 _ (by decide) rfl)
          (hQ.single_anti [2, 4, 6] (by decide) 5 (by decide) (by decide))
      · exact mul_comm_comm (y4 _ (by decide) rfl)
          (hQ.single_comm [1, 2, 4, 7] (by decide) 5 (by decide) (by decide)),
     hY.mul (hQ.isUnit (by norm_num) (by norm_num)),
     mul_anti_comm (y3 _ (by decide) rfl) (hQ.single_comm [2, 4, 6] (by decide) 6 (by decide)
       (by decide)),
     by rw [Matrix.mul_assoc, hAc 6 (by norm_num) (by norm_num), ← Matrix.mul_assoc, ← hAY,
       Matrix.mul_assoc],
     by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x rfl
      exact mul_comm_comm (y4 _ (by decide) rfl)
        (hQ.single_comm [1, 2, 4, 7] (by decide) 6 (by decide) (by decide)),
     (hQ.isUnit (by norm_num) (by norm_num)).mul hY,
     mul_anti_comm (hQ.single_anti [1, 2, 4, 7] (by decide) 7 (by decide) (by decide))
       (y4 _ (by decide) rfl),
     by rw [Matrix.mul_assoc, ← hAY, ← Matrix.mul_assoc, hAc 7 (by norm_num) (by norm_num),
       Matrix.mul_assoc],
     by simp,
     trivial⟩
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil] at h
  rw [h]; norm_num

lemma e7_sym_idem (Q : ℕ → Matrix ι ι ℚ) (hQ : CliffordFamily Q 7) :
    (e7 Q)ᵀ = e7 Q ∧ e7 Q * e7 Q = e7 Q := by
  rw [e7_eq]
  apply hp_props
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro P (rfl | rfl | rfl | rfl) <;>
      exact (hQ.prod_sym _ (by decide) (by decide) (by decide)).1
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro P (rfl | rfl | rfl | rfl) <;>
      exact (hQ.prod_sym _ (by decide) (by decide) (by decide)).2
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro P (rfl | rfl | rfl | rfl) P' (rfl | rfl | rfl | rfl) <;>
      exact hQ.prod_comm _ _ (by decide) (by decide) (by decide)

/-- The idempotent lemma, part (b). -/
theorem eidem_b (Q : ℕ → Matrix ι ι ℚ)
    (hQ : CliffordFamily Q 8 ∨ (CliffordFamily Q 7 ∧ ∃ Y : Matrix ι ι ℚ, IsUnit Y ∧
      ∀ i, 1 ≤ i → i ≤ 7 → Y * Q i = -(Q i * Y))) :
    (e7 Q)ᵀ = e7 Q ∧ e7 Q * e7 Q = e7 Q ∧ (e7 Q).trace = (Fintype.card ι : ℚ) / 16 := by
  obtain ⟨hQ7, Y, hY, hYQ⟩ : CliffordFamily Q 7 ∧ ∃ Y : Matrix ι ι ℚ, IsUnit Y ∧
      ∀ i, 1 ≤ i → i ≤ 7 → Y * Q i = -(Q i * Y) := by
    rcases hQ with h8 | h7
    · exact ⟨h8.mono (by norm_num), Q 8, h8.isUnit (by norm_num) (by norm_num),
        fun i h1 h2 => h8.2 8 i (by norm_num) (by norm_num) h1 (by omega) (by omega)⟩
    · exact h7
  refine ⟨(e7_sym_idem Q hQ7).1, (e7_sym_idem Q hQ7).2, ?_⟩
  have h := eidem_b_trace Q hQ7 Y hY hYQ 1 (fun i _ _ => by simp) (by simp)
  simpa [Matrix.trace_one] using h

/-! ## Part (c) -/

lemma b8_sym_idem (Q : ℕ → Matrix ι ι ℚ) (hQ : CliffordFamily Q 8) :
    (b8 Q)ᵀ = b8 Q ∧ b8 Q * b8 Q = b8 Q := by
  rw [b8_eq]
  apply hp_props
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro P (rfl | rfl | rfl | rfl) <;>
      exact (hQ.prod_sym _ (by decide) (by decide) (by decide)).1
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro P (rfl | rfl | rfl | rfl) <;>
      exact (hQ.prod_sym _ (by decide) (by decide) (by decide)).2
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro P (rfl | rfl | rfl | rfl) P' (rfl | rfl | rfl | rfl) <;>
      exact hQ.prod_comm _ _ (by decide) (by decide) (by decide)

/-- The trace of `A * b8 Q`; the flippers are `Q 3`, `Q 5`, `Q 6`, `Q 7`. -/
lemma b8_trace (Q : ℕ → Matrix ι ι ℚ) (hQ : CliffordFamily Q 8) (A : Matrix ι ι ℚ)
    (hA : ∀ i, 1 ≤ i → i ≤ 8 → A * Q i = Q i * A) :
    (A * b8 Q).trace = A.trace / 16 := by
  rw [b8_eq]
  have h := hp_trace A [(lprod Q [1, 2, 3, 8], Q 3), (lprod Q [1, 4, 5, 8], Q 5),
      (lprod Q [2, 4, 6, 8], Q 6), (lprod Q [1, 2, 4, 7], Q 7)]
    ⟨hQ.isUnit (by norm_num) (by norm_num),
     hQ.single_anti _ (by decide) 3 (by decide) (by decide),
     (hA 3 (by norm_num) (by norm_num)).symm,
     by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl) <;> exact hQ.single_comm _ (by decide) 3 (by decide) (by decide),
     hQ.isUnit (by norm_num) (by norm_num),
     hQ.single_anti _ (by decide) 5 (by decide) (by decide),
     (hA 5 (by norm_num) (by norm_num)).symm,
     by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl) <;> exact hQ.single_comm _ (by decide) 5 (by decide) (by decide),
     hQ.isUnit (by norm_num) (by norm_num),
     hQ.single_anti _ (by decide) 6 (by decide) (by decide),
     (hA 6 (by norm_num) (by norm_num)).symm,
     by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x rfl
      exact hQ.single_comm _ (by decide) 6 (by decide) (by decide),
     hQ.isUnit (by norm_num) (by norm_num),
     hQ.single_anti _ (by decide) 7 (by decide) (by decide),
     (hA 7 (by norm_num) (by norm_num)).symm,
     by simp,
     trivial⟩
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil] at h
  rw [h]; norm_num

/-- A matrix that anticommutes with `Q 1, …, Q 8` commutes with `b8 Q`. -/
lemma b8_commute_anti (Q : ℕ → Matrix ι ι ℚ) (X : Matrix ι ι ℚ)
    (hX : ∀ i, 1 ≤ i → i ≤ 8 → X * Q i = -(Q i * X)) : X * b8 Q = b8 Q * X := by
  rw [b8_eq]
  apply hp_commute
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro P (rfl | rfl | rfl | rfl) <;>
  · rw [lprod_anti Q _ X (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> exact hX _ (by norm_num) (by norm_num))]
    norm_num

lemma eQ_succ (Q : ℕ → Matrix ι ι ℚ) (q : ℕ) : eQ Q (q + 1) = eQ Q q * blk8 Q (8 * q) := by
  simp [eQ, List.range_succ]

lemma eQ_commute_anti (Q : ℕ → Matrix ι ι ℚ) (q : ℕ) (X : Matrix ι ι ℚ)
    (hX : ∀ i, 1 ≤ i → i ≤ 8 * q → X * Q i = -(Q i * X)) : X * eQ Q q = eQ Q q * X := by
  induction q with
  | zero => simp [eQ]
  | succ q ih =>
    rw [eQ_succ, ← Matrix.mul_assoc, ih (fun i h1 h2 => hX i h1 (by omega)), Matrix.mul_assoc,
      blk8, b8_commute_anti _ X (fun i h1 h2 => hX (8 * q + i) (by omega) (by omega)),
      Matrix.mul_assoc]

lemma eQ_commute_Q (Q : ℕ → Matrix ι ι ℚ) (r q : ℕ) (hQ : CliffordFamily Q r) (i : ℕ)
    (hi1 : 8 * q < i) (hi2 : i ≤ r) : eQ Q q * Q i = Q i * eQ Q q :=
  (eQ_commute_anti Q q (Q i) (fun j hj1 hj2 =>
    hQ.2 _ _ (by omega) hi2 hj1 (by omega) (by omega))).symm

lemma blk8_commute (Q : ℕ → Matrix ι ι ℚ) (o : ℕ) (X : Matrix ι ι ℚ)
    (hX : ∀ i, 1 ≤ i → i ≤ 8 → X * Q (o + i) = Q (o + i) * X) : X * blk8 Q o = blk8 Q o * X := by
  rw [blk8, b8_eq]
  apply hp_commute
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro P (rfl | rfl | rfl | rfl) <;>
  · apply commute_lprod
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> exact hX _ (by norm_num) (by norm_num)

/-- The idempotent lemma, part (c), first statement. -/
theorem eidem_c (Q : ℕ → Matrix ι ι ℚ) (r q : ℕ) (hQ : CliffordFamily Q r) (hq : 8 * q ≤ r) :
    (eQ Q q)ᵀ = eQ Q q ∧ eQ Q q * eQ Q q = eQ Q q ∧
    (eQ Q q).trace = (Fintype.card ι : ℚ) / 16 ^ q ∧
    ∀ X : Matrix ι ι ℚ, (∀ i, 1 ≤ i → i ≤ 8 * q → X * Q i = -(Q i * X)) →
      X * eQ Q q = eQ Q q * X := by
  induction q with
  | zero => exact ⟨by simp [eQ], by simp [eQ], by simp [eQ, Matrix.trace_one],
      fun X _ => by simp [eQ]⟩
  | succ q ih =>
    obtain ⟨ih1, ih2, ih3, -⟩ := ih (by omega)
    have hQ' : CliffordFamily (fun i => Q (8 * q + i)) 8 := hQ.shift (8 * q) 8 (by omega)
    have hB := b8_sym_idem _ hQ'
    have hQe : ∀ i, 1 ≤ i → i ≤ 8 → eQ Q q * Q (8 * q + i) = Q (8 * q + i) * eQ Q q :=
      fun i h1 h2 => eQ_commute_Q Q r q hQ (8 * q + i) (by omega) (by omega)
    have hc : eQ Q q * blk8 Q (8 * q) = blk8 Q (8 * q) * eQ Q q :=
      blk8_commute Q (8 * q) _ hQe
    have hsi := sym_idem_mul ⟨ih1, ih2⟩ hB hc
    have hX := eQ_commute_anti Q (q + 1)
    rw [eQ_succ] at hX ⊢
    refine ⟨hsi.1, hsi.2, ?_, hX⟩
    rw [blk8, b8_trace _ hQ' _ hQe, ih3, pow_succ]
    field_simp

/-- The idempotent lemma, part (c), the map `e⁺`. -/
theorem eidem_c_plus (Q : ℕ → Matrix ι ι ℚ) (q : ℕ) (hQ : CliffordFamily Q (8 * q + 7))
    (Y : Matrix ι ι ℚ) (hY : IsUnit Y) (hYQ : ∀ i, 1 ≤ i → i ≤ 8 * q + 7 → Y * Q i = -(Q i * Y)) :
    (eplus Q q)ᵀ = eplus Q q ∧ eplus Q q * eplus Q q = eplus Q q ∧
    (eplus Q q).trace = (Fintype.card ι : ℚ) / 16 ^ (q + 1) := by
  obtain ⟨h1, h2, h3, -⟩ := eidem_c Q (8 * q + 7) q hQ (by omega)
  have hQ' : CliffordFamily (fun i => Q (8 * q + i)) 7 := hQ.shift (8 * q) 7 (by omega)
  have hE := e7_sym_idem _ hQ'
  have hQe : ∀ i, 1 ≤ i → i ≤ 7 → eQ Q q * Q (8 * q + i) = Q (8 * q + i) * eQ Q q :=
    fun i h1 h2 => eQ_commute_Q Q (8 * q + 7) q hQ (8 * q + i) (by omega) (by omega)
  have hc : eQ Q q * e7 (fun i => Q (8 * q + i)) = e7 (fun i => Q (8 * q + i)) * eQ Q q := by
    rw [e7_eq]
    apply hp_commute
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro P (rfl | rfl | rfl | rfl) <;>
    · apply commute_lprod
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> exact hQe _ (by norm_num) (by norm_num)
  have hsi := sym_idem_mul ⟨h1, h2⟩ hE hc
  refine ⟨hsi.1, hsi.2, ?_⟩
  have hYe : eQ Q q * Y = Y * eQ Q q :=
    (eQ_commute_anti Q q Y (fun i h1 h2 => hYQ i h1 (by omega))).symm
  rw [eplus, eidem_b_trace _ hQ' Y hY (fun i h1 h2 => hYQ (8 * q + i) (by omega) (by omega))
    (eQ Q q) hQe hYe, h3, pow_succ]
  field_simp

/-- The idempotent lemma, last statement: the maps commute with every matrix that commutes with
all the `Q i` (`i ≤ r`). -/
theorem eidem_commute (Q : ℕ → Matrix ι ι ℚ) (r : ℕ) (X : Matrix ι ι ℚ)
    (hX : ∀ i, 1 ≤ i → i ≤ r → X * Q i = Q i * X) :
    (6 ≤ r → X * e6 Q = e6 Q * X) ∧ (7 ≤ r → X * e7 Q = e7 Q * X) ∧
    (∀ q, 8 * q ≤ r → X * eQ Q q = eQ Q q * X) ∧
    (∀ q, 8 * q + 7 ≤ r → X * eplus Q q = eplus Q q * X) := by
  have h6 : 6 ≤ r → X * e6 Q = e6 Q * X := by
    intro hr
    rw [e6_eq]
    apply hp_commute
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro P (rfl | rfl | rfl) <;>
    · apply commute_lprod
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> exact hX _ (by norm_num) (by omega)
  have h7 : ∀ o, o + 7 ≤ r → X * e7 (fun i => Q (o + i)) = e7 (fun i => Q (o + i)) * X := by
    intro o hr
    rw [e7_eq]
    apply hp_commute
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro P (rfl | rfl | rfl | rfl) <;>
    · apply commute_lprod
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> exact hX _ (by omega) (by omega)
  have hq : ∀ q, 8 * q ≤ r → X * eQ Q q = eQ Q q * X := by
    intro q
    induction q with
    | zero => intro _; simp [eQ]
    | succ q ih =>
      intro hr
      rw [eQ_succ, ← Matrix.mul_assoc, ih (by omega), Matrix.mul_assoc,
        blk8_commute Q (8 * q) X (fun i h1 h2 => hX _ (by omega) (by omega)), Matrix.mul_assoc]
  refine ⟨h6, fun hr => ?_, hq, fun q hr => ?_⟩
  · have := h7 0 (by omega)
    simpa using this
  · rw [eplus, ← Matrix.mul_assoc, hq q (by omega), Matrix.mul_assoc, h7 (8 * q) hr,
      Matrix.mul_assoc]

/-! ## Entries in `Zh` -/

/-- all entries of `M` lie in `Zh` -/
def ZhMat (M : Matrix ι ι ℚ) : Prop := ∀ a b, M a b ∈ Zh

lemma ZhMat.one : ZhMat (1 : Matrix ι ι ℚ) := by
  intro a b
  by_cases h : a = b
  · subst h; simp only [one_apply_eq]; exact Zh.one_mem
  · rw [one_apply_ne h]; exact Zh.zero_mem

lemma ZhMat.add {M N : Matrix ι ι ℚ} (hM : ZhMat M) (hN : ZhMat N) : ZhMat (M + N) :=
  fun a b => Zh.add_mem (hM a b) (hN a b)

lemma ZhMat.mul {M N : Matrix ι ι ℚ} (hM : ZhMat M) (hN : ZhMat N) : ZhMat (M * N) := by
  intro a b
  rw [mul_apply]
  exact Zh.sum_mem fun c _ => Zh.mul_mem (hM a c) (hN c b)

lemma ZhMat.smul {M : Matrix ι ι ℚ} (hM : ZhMat M) {c : ℚ} (hc : c ∈ Zh) : ZhMat (c • M) :=
  fun a b => by rw [Matrix.smul_apply, smul_eq_mul]; exact Zh.mul_mem hc (hM a b)

lemma ZhMat.list_prod (L : List (Matrix ι ι ℚ)) (h : ∀ M ∈ L, ZhMat M) : ZhMat L.prod := by
  induction L with
  | nil => exact ZhMat.one
  | cons M L ih =>
    rw [List.prod_cons]
    exact (h M List.mem_cons_self).mul (ih fun N hN => h N (List.mem_cons_of_mem _ hN))

lemma ZhMat.lprod {Q : ℕ → Matrix ι ι ℚ} (hZ : ∀ i, ZhMat (Q i)) (L : List ℕ) :
    ZhMat (lprod Q L) :=
  ZhMat.list_prod _ (fun M hM => by obtain ⟨i, _, rfl⟩ := List.mem_map.1 hM; exact hZ i)

lemma inv_two_pow_mem_Zh (k : ℕ) : (1 / 2 ^ k : ℚ) ∈ Zh := ⟨k, 1, by simp⟩

/-- The idempotent lemma, last statement: if the `Q i` have entries in `Zh`, so do the maps. -/
theorem eidem_Zh (Q : ℕ → Matrix ι ι ℚ) (hZ : ∀ i a b, Q i a b ∈ Zh) :
    (∀ a b, e6 Q a b ∈ Zh) ∧ (∀ a b, e7 Q a b ∈ Zh) ∧ (∀ q a b, eQ Q q a b ∈ Zh) ∧
    (∀ q a b, eplus Q q a b ∈ Zh) := by
  have hZ' : ∀ i, ZhMat (Q i) := hZ
  have h8 : (1 / 8 : ℚ) ∈ Zh := ⟨3, 1, by norm_num⟩
  have h16 : (1 / 16 : ℚ) ∈ Zh := ⟨4, 1, by norm_num⟩
  have f : ∀ L, ZhMat (1 + lprod Q L) := fun L => ZhMat.one.add (ZhMat.lprod hZ' L)
  have he7 : ∀ o, ZhMat (e7 fun i => Q (o + i)) := fun o =>
    (((((ZhMat.one.add (ZhMat.lprod (fun i => hZ' (o + i)) _)).mul
      (ZhMat.one.add (ZhMat.lprod (fun i => hZ' (o + i)) _))).mul
      (ZhMat.one.add (ZhMat.lprod (fun i => hZ' (o + i)) _))).mul
      (ZhMat.one.add (ZhMat.lprod (fun i => hZ' (o + i)) _))).smul h16)
  have hb : ∀ o, ZhMat (blk8 Q o) := fun o =>
    (((((ZhMat.one.add (ZhMat.lprod (fun i => hZ' (o + i)) _)).mul
      (ZhMat.one.add (ZhMat.lprod (fun i => hZ' (o + i)) _))).mul
      (ZhMat.one.add (ZhMat.lprod (fun i => hZ' (o + i)) _))).mul
      (ZhMat.one.add (ZhMat.lprod (fun i => hZ' (o + i)) _))).smul h16)
  have hq : ∀ q, ZhMat (eQ Q q) := fun q =>
    ZhMat.list_prod _ (fun M hM => by obtain ⟨l, _, rfl⟩ := List.mem_map.1 hM; exact hb _)
  refine ⟨(((f _).mul (f _)).mul (f _)).smul h8, ?_, hq, fun q => (hq q).mul (he7 _)⟩
  have := he7 0
  simp only [zero_add] at this
  exact this

end OD3
