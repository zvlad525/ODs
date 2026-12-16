import OD3.Lattice.Basic

/-!
# The sign lemma (products of anticommuting skew matrices)

The linear maps of the lemma are rational matrices here (`V = ℚ^ι` with the standard inner
product, so the adjoint is the transpose). The product `N_1 N_2 ⋯ N_r` is
`(List.ofFn N).prod` for `N : Fin r → Matrix ι ι ℚ`. The general forms (`lprod`, products
over a list of indices) are used later for products `Q^g` over sets `g`.
-/

open Matrix

namespace OD3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `lprod N L`: the product `N l₁ * N l₂ * ⋯` over the list `L = [l₁, l₂, …]`. -/
def lprod (N : ℕ → Matrix ι ι ℚ) (L : List ℕ) : Matrix ι ι ℚ := (L.map N).prod

/-- Any two of the matrices with different indices in `L` anticommute. -/
def AntiOn (N : ℕ → Matrix ι ι ℚ) (L : List ℕ) : Prop :=
  ∀ i ∈ L, ∀ j ∈ L, i ≠ j → N i * N j = -(N j * N i)

lemma lprod_nil (N : ℕ → Matrix ι ι ℚ) : lprod N [] = 1 := rfl

lemma lprod_cons (N : ℕ → Matrix ι ι ℚ) (a : ℕ) (L : List ℕ) :
    lprod N (a :: L) = N a * lprod N L := by
  simp [lprod]

lemma lprod_append (N : ℕ → Matrix ι ι ℚ) (L M : List ℕ) :
    lprod N (L ++ M) = lprod N L * lprod N M := by
  simp [lprod]

lemma lprod_singleton (N : ℕ → Matrix ι ι ℚ) (a : ℕ) : lprod N [a] = N a := by
  simp [lprod]

lemma AntiOn.mono {N : ℕ → Matrix ι ι ℚ} {L M : List ℕ} (h : AntiOn N M) (hLM : ∀ x ∈ L, x ∈ M) :
    AntiOn N L :=
  fun i hi j hj hij => h i (hLM i hi) j (hLM j hj) hij

/-- A matrix that anticommutes with every factor (the sign lemma, part (b), second statement,
general form). -/
theorem lprod_anti (N : ℕ → Matrix ι ι ℚ) (L : List ℕ) (X : Matrix ι ι ℚ)
    (hX : ∀ j ∈ L, X * N j = -(N j * X)) :
    X * lprod N L = (-1 : ℚ) ^ L.length • (lprod N L * X) := by
  induction L with
  | nil => simp [lprod]
  | cons a L ih =>
    have h1 := ih (fun j hj => hX j (List.mem_cons_of_mem a hj))
    have h2 := hX a List.mem_cons_self
    rw [lprod_cons, ← Matrix.mul_assoc, h2, Matrix.neg_mul, Matrix.mul_assoc, h1,
      Matrix.mul_smul, List.length_cons, pow_succ]
    simp only [mul_neg, mul_one, neg_smul, Matrix.mul_assoc]

/-- A factor of the product (the sign lemma, part (b), first statement, general form). -/
theorem lprod_self (N : ℕ → Matrix ι ι ℚ) (L : List ℕ) (hL : L.Nodup) (hanti : AntiOn N L)
    (i : ℕ) (hi : i ∈ L) :
    N i * lprod N L = (-1 : ℚ) ^ (L.length + 1) • (lprod N L * N i) := by
  induction L with
  | nil => simp at hi
  | cons a L ih =>
    have hL' : L.Nodup := (List.nodup_cons.1 hL).2
    have haL : a ∉ L := (List.nodup_cons.1 hL).1
    rw [lprod_cons, List.length_cons]
    by_cases hia : i = a
    · subst hia
      have h1 := lprod_anti N L (N i) (fun j hj => hanti i List.mem_cons_self j
        (List.mem_cons_of_mem i hj) (fun e => haL (e ▸ hj)))
      calc N i * (N i * lprod N L) = N i * ((-1 : ℚ) ^ L.length • (lprod N L * N i)) := by
            rw [h1]
        _ = (-1 : ℚ) ^ (L.length + 1 + 1) • (N i * lprod N L * N i) := by
            rw [Matrix.mul_smul, ← Matrix.mul_assoc, pow_succ, pow_succ]; simp
    · have hiL : i ∈ L := by
        rcases List.mem_cons.1 hi with h | h
        · exact absurd h hia
        · exact h
      have h1 := ih hL' (hanti.mono fun x hx => List.mem_cons_of_mem a hx) hiL
      have h2 := hanti i hi a List.mem_cons_self hia
      rw [← Matrix.mul_assoc, h2, Matrix.neg_mul, Matrix.mul_assoc, h1, Matrix.mul_smul,
        pow_succ (-1 : ℚ) (L.length + 1)]
      simp only [mul_neg, mul_one, neg_smul, Matrix.mul_assoc]

/-- Moving one factor past a product: the sign is `(-1)^(|L| + [i ∈ L])`. -/
theorem lprod_comm_single (N : ℕ → Matrix ι ι ℚ) (L : List ℕ) (hL : L.Nodup) (i : ℕ)
    (hanti : AntiOn N (i :: L)) :
    N i * lprod N L =
      (-1 : ℚ) ^ (L.length + if i ∈ L then 1 else 0) • (lprod N L * N i) := by
  by_cases hi : i ∈ L
  · rw [if_pos hi]
    exact lprod_self N L hL (hanti.mono fun x hx => List.mem_cons_of_mem i hx) i hi
  · rw [if_neg hi, add_zero]
    exact lprod_anti N L (N i) (fun j hj => hanti i List.mem_cons_self j
      (List.mem_cons_of_mem i hj) (fun e => hi (e ▸ hj)))

/-- Two products commute up to the sign `(-1)^(|L||M| + |L ∩ M|)`. -/
theorem lprod_comm (N : ℕ → Matrix ι ι ℚ) (L M : List ℕ) (hM : M.Nodup)
    (hanti : AntiOn N (L ++ M)) :
    lprod N L * lprod N M =
      (-1 : ℚ) ^ (L.length * M.length + (L.filter (· ∈ M)).length) •
        (lprod N M * lprod N L) := by
  induction L with
  | nil => simp [lprod]
  | cons a L ih =>
    have h1 := ih (hanti.mono fun x hx => by
      rcases List.mem_append.1 hx with h | h
      · exact List.mem_append_left _ (List.mem_cons_of_mem a h)
      · exact List.mem_append_right _ h)
    have h2 := lprod_comm_single N M hM a (hanti.mono fun x hx => by
      rcases List.mem_cons.1 hx with h | h
      · exact h ▸ List.mem_append_left _ List.mem_cons_self
      · exact List.mem_append_right _ h)
    rw [lprod_cons, Matrix.mul_assoc, h1, Matrix.mul_smul, ← Matrix.mul_assoc, h2,
      Matrix.smul_mul, smul_smul, Matrix.mul_assoc, ← lprod_cons, ← pow_add]
    congr 2
    simp only [List.length_cons, List.filter_cons]
    by_cases ha : a ∈ M
    · simp [ha]; ring
    · simp [ha]; ring

lemma tri_eq (n : ℕ) : n * (n + 1) / 2 = n + n * (n - 1) / 2 := by
  have h : n * (n + 1) = n * (n - 1) + 2 * n := by
    cases n with
    | zero => rfl
    | succ k => simp only [Nat.add_sub_cancel]; ring
  omega

lemma lprod_transpose (N : ℕ → Matrix ι ι ℚ) (L : List ℕ) (hskew : ∀ i ∈ L, (N i)ᵀ = -N i) :
    (lprod N L)ᵀ = (-1 : ℚ) ^ L.length • lprod N L.reverse := by
  induction L with
  | nil => simp [lprod]
  | cons a L ih =>
    rw [lprod_cons, transpose_mul, ih (fun i hi => hskew i (List.mem_cons_of_mem a hi)),
      hskew a List.mem_cons_self, List.reverse_cons, lprod_append, lprod_singleton,
      List.length_cons, pow_succ]
    simp

lemma lprod_reverse (N : ℕ → Matrix ι ι ℚ) (L : List ℕ) (hL : L.Nodup) (hanti : AntiOn N L) :
    lprod N L.reverse = (-1 : ℚ) ^ (L.length * (L.length - 1) / 2) • lprod N L := by
  induction L with
  | nil => simp [lprod]
  | cons a L ih =>
    have hL' : L.Nodup := (List.nodup_cons.1 hL).2
    have haL : a ∉ L := (List.nodup_cons.1 hL).1
    have h1 := ih hL' (hanti.mono fun x hx => List.mem_cons_of_mem a hx)
    have h2 := lprod_anti N L (N a) (fun j hj => hanti a List.mem_cons_self j
      (List.mem_cons_of_mem a hj) (fun e => haL (e ▸ hj)))
    -- lprod L * N a = (-1)^|L| • (N a * lprod L)
    have h3 : lprod N L * N a = (-1 : ℚ) ^ L.length • (N a * lprod N L) := by
      rw [h2, smul_smul, ← pow_add, ← two_mul, pow_mul]; simp
    rw [List.reverse_cons, lprod_append, lprod_singleton, h1, Matrix.smul_mul, h3, smul_smul,
      ← pow_add, ← lprod_cons, List.length_cons]
    congr 2
    have := tri_eq L.length
    rw [Nat.add_sub_cancel, mul_comm (L.length + 1) L.length, this]
    ring

lemma lprod_mul_transpose (N : ℕ → Matrix ι ι ℚ) (c : ℕ → ℚ) (L : List ℕ)
    (hskew : ∀ i ∈ L, (N i)ᵀ = -N i) (hsq : ∀ i ∈ L, N i * N i = -(c i) • (1 : Matrix ι ι ℚ)) :
    lprod N L * (lprod N L)ᵀ = (L.map c).prod • (1 : Matrix ι ι ℚ) := by
  induction L with
  | nil => simp [lprod]
  | cons a L ih =>
    have h1 := ih (fun i hi => hskew i (List.mem_cons_of_mem a hi))
      (fun i hi => hsq i (List.mem_cons_of_mem a hi))
    rw [lprod_cons, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (lprod N L), h1,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hskew a List.mem_cons_self,
      Matrix.mul_neg, hsq a List.mem_cons_self, List.map_cons, List.prod_cons]
    simp [smul_smul, mul_comm]

/-- The sign lemma, part (a), general form. -/
theorem signs_a_list (N : ℕ → Matrix ι ι ℚ) (c : ℕ → ℚ) (L : List ℕ) (hL : L.Nodup)
    (hskew : ∀ i ∈ L, (N i)ᵀ = -N i) (hsq : ∀ i ∈ L, N i * N i = -(c i) • (1 : Matrix ι ι ℚ))
    (hanti : AntiOn N L) :
    (lprod N L)ᵀ = (-1 : ℚ) ^ (L.length * (L.length + 1) / 2) • lprod N L ∧
    lprod N L * lprod N L =
      ((-1 : ℚ) ^ (L.length * (L.length + 1) / 2) * (L.map c).prod) • (1 : Matrix ι ι ℚ) := by
  have ht : (lprod N L)ᵀ = (-1 : ℚ) ^ (L.length * (L.length + 1) / 2) • lprod N L := by
    rw [lprod_transpose N L hskew, lprod_reverse N L hL hanti, smul_smul, ← pow_add,
      tri_eq L.length]
  refine ⟨ht, ?_⟩
  have hs : ((-1 : ℚ) ^ (L.length * (L.length + 1) / 2)) *
      ((-1 : ℚ) ^ (L.length * (L.length + 1) / 2)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  have hP : lprod N L = (-1 : ℚ) ^ (L.length * (L.length + 1) / 2) • (lprod N L)ᵀ := by
    rw [ht, smul_smul, hs, one_smul]
  have hm := lprod_mul_transpose N c L hskew hsq
  calc lprod N L * lprod N L
      = lprod N L * ((-1 : ℚ) ^ (L.length * (L.length + 1) / 2) • (lprod N L)ᵀ) := by
        rw [← hP]
    _ = _ := by rw [Matrix.mul_smul, hm, smul_smul]

/-- The function `Fin r → Matrix` as a function of the indices `0, …, r-1`. -/
private def ext0 {r : ℕ} (N : Fin r → Matrix ι ι ℚ) : ℕ → Matrix ι ι ℚ :=
  fun k => if h : k < r then N ⟨k, h⟩ else 0

private lemma ofFn_eq {r : ℕ} (N : Fin r → Matrix ι ι ℚ) :
    (List.ofFn N).prod = lprod (ext0 N) (List.range r) := by
  unfold lprod
  congr 1
  apply List.ext_get
  · simp
  · intro k h1 h2
    have hk : k < r := by simpa using h1
    simp [ext0, hk]

/-- The sign lemma, part (a). -/
theorem signs_a {r : ℕ} (N : Fin r → Matrix ι ι ℚ) (c : Fin r → ℚ)
    (hskew : ∀ i, (N i)ᵀ = -N i) (hsq : ∀ i, N i * N i = -(c i) • (1 : Matrix ι ι ℚ))
    (hanti : ∀ i j, i ≠ j → N i * N j = -(N j * N i)) :
    ((List.ofFn N).prod)ᵀ = (-1 : ℚ) ^ (r * (r + 1) / 2) • (List.ofFn N).prod ∧
    (List.ofFn N).prod * (List.ofFn N).prod =
      ((-1 : ℚ) ^ (r * (r + 1) / 2) * ∏ i, c i) • (1 : Matrix ι ι ℚ) := by
  let c0 : ℕ → ℚ := fun k => if h : k < r then c ⟨k, h⟩ else 0
  have h := signs_a_list (ext0 N) c0 (List.range r) (List.nodup_range)
    (fun i hi => by
      have hi' := List.mem_range.1 hi
      simp [ext0, hi', hskew])
    (fun i hi => by
      have hi' := List.mem_range.1 hi
      simp [ext0, c0, hi', hsq])
    (fun i hi j hj hij => by
      have hi' := List.mem_range.1 hi
      have hj' := List.mem_range.1 hj
      simp only [ext0, hi', hj', dif_pos]
      exact hanti _ _ (fun e => hij (congrArg Fin.val e)))
  rw [List.length_range] at h
  have hc : ((List.range r).map c0).prod = ∏ i, c i := by
    rw [← List.prod_ofFn]
    congr 1
    apply List.ext_get
    · simp
    · intro k h1 h2
      have hk : k < r := by simpa using h1
      simp [c0, hk]
  rw [ofFn_eq, h.1, hc.symm]
  exact ⟨rfl, h.2⟩

/-- The sign lemma, part (b). -/
theorem signs_b {r : ℕ} (N : Fin r → Matrix ι ι ℚ)
    (hanti : ∀ i j, i ≠ j → N i * N j = -(N j * N i)) :
    (∀ i, N i * (List.ofFn N).prod = (-1 : ℚ) ^ (r - 1) • ((List.ofFn N).prod * N i)) ∧
    ∀ X : Matrix ι ι ℚ, (∀ i, X * N i = -(N i * X)) →
      X * (List.ofFn N).prod = (-1 : ℚ) ^ r • ((List.ofFn N).prod * X) := by
  have hA : AntiOn (ext0 N) (List.range r) := fun i hi j hj hij => by
    have hi' := List.mem_range.1 hi
    have hj' := List.mem_range.1 hj
    simp only [ext0, hi', hj', dif_pos]
    exact hanti _ _ (fun e => hij (congrArg Fin.val e))
  refine ⟨fun i => ?_, fun X hX => ?_⟩
  · have h := lprod_self (ext0 N) (List.range r) List.nodup_range hA i (List.mem_range.2 i.2)
    have hi : ext0 N i = N i := by simp [ext0]
    rw [hi, List.length_range] at h
    rw [ofFn_eq, h]
    have hr : 1 ≤ r := by have := i.2; omega
    congr 1
    rw [show r + 1 = (r - 1) + 2 by omega, pow_add]
    simp
  · have h := lprod_anti (ext0 N) (List.range r) X (fun j hj => by
      have hj' := List.mem_range.1 hj
      simp only [ext0, hj', dif_pos]
      exact hX _)
    rw [List.length_range] at h
    rw [ofFn_eq, h]

end OD3
