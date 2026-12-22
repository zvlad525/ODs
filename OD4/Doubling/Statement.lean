import OD4.Doubling.Lemmas

/-!
# The four-part doubling

Four lists of matrices of order `n` give an orthogonal design of order `2n`. `kr X V` is the Kronecker product `X ⊗ V`, and
`1, G, K, L` are the four matrices of order 2 with the entries `(1 0; 0 1)`, `(1 0; 0 -1)`, `(0 1; 1 0)`, `(0 1; -1 0)`.

* `four_part_a`: version A, the weights stay the same.
* `four_part_b`: version B, the weights of the last two lists are doubled.
* `first_doubling`: `OD(n; s_0, s_1, ..., s_u)` gives `OD(2n; s_0, s_0, e s_1, ..., e s_u)` for `e = 1` and `e = 2`.
* `second_doubling`: `OD(n; s_1, ..., s_u)` gives `OD(2n; e_1 s_1, ..., e_u s_u)`, every `e_i` is 1 or 2.
* `example_a`, `example_b`: small examples with four lists that are not empty.
The two doublings are the standard ones. The list of a design of order `2n` is written with `Fin.append`: first the `M_a`, then
the `M'_b`, the `N_c` and the `N'_d`.
-/

open Matrix OD3.Statement

namespace OD4.Doubling

section FourParts

variable {n p p' q q' : ℕ} {M : Fin p → Matrix (Fin n) (Fin n) ℤ} {M' : Fin p' → Matrix (Fin n) (Fin n) ℤ}
  {N : Fin q → Matrix (Fin n) (Fin n) ℤ} {N' : Fin q' → Matrix (Fin n) (Fin n) ℤ}
  {w : Fin p → ℕ} {w' : Fin p' → ℕ} {v : Fin q → ℕ} {v' : Fin q' → ℕ}

/-- **Version A.** Let the supports of all `M_a` and `N_c` together be disjoint, and those of all `M'_b` and `N'_d` together. Then
the matrices `M_a ⊗ 1`, `M'_b ⊗ L`, `N_c ⊗ G`, `N'_d ⊗ K` are the coefficient matrices of an orthogonal design of order `2n`
with the weights `w(M_a)`, `w(M'_b)`, `w(N_c)`, `w(N'_d)`. -/
theorem four_part_a (h : FourParts M M' N N' w w' v v')
    (dMM : ∀ a a', a ≠ a' → SuppDisjoint (M a) (M a')) (dNN : ∀ c c', c ≠ c' → SuppDisjoint (N c) (N c'))
    (dMN : ∀ a c, SuppDisjoint (M a) (N c))
    (dM'M' : ∀ b b', b ≠ b' → SuppDisjoint (M' b) (M' b')) (dN'N' : ∀ d d', d ≠ d' → SuppDisjoint (N' d) (N' d'))
    (dM'N' : ∀ b d, SuppDisjoint (M' b) (N' d)) :
    IsOD (2 * n) (p + p' + (q + q')) (Fin.append (Fin.append w w') (Fin.append v v'))
      (Fin.append (Fin.append (fun a => kr (M a) 1) (fun b => kr (M' b) L))
        (Fin.append (fun c => kr (N c) G) (fun d => kr (N' d) K))) := by
  have hM := kr_family (V := 1) (v := 1) h.entM dMM h.orthM h.r2MM one01 (by decide)
  have hM' := kr_family (V := L) (v := 1) h.entM' dM'M' h.orthM' h.r2M'M' (dec01 L (by decide)) (by decide)
  have hN := kr_family (V := G) (v := 1) h.entN dNN h.orthN h.r2NN (dec01 G (by decide)) (by decide)
  have hN' := kr_family (V := K) (v := 1) h.entN' dN'N' h.orthN' h.r2N'N' (dec01 K (by decide)) (by decide)
  simp only [one_mul] at hM hM' hN hN'
  refine append_isOD
    (append_isOD hM hM' (fun a b => kr_disj' _ _ (decD _ _ (by decide))) fun a b => kr_anti_of_skew (h.r1M a b) (by decide))
    (append_isOD hN hN' (fun c d => kr_disj' _ _ (decD _ _ (by decide))) fun c d => kr_anti_of_skew (h.r1N c d) (by decide))
    (fun i j => ?_) (fun i j => ?_)
  · refine append_all (P := fun X => SuppDisjoint X _) (fun a => ?_) (fun b => ?_) i
    · refine append_all (P := fun Y => SuppDisjoint _ Y) (fun c => ?_) (fun d => ?_) j
      · exact kr_disj _ _ (dMN a c)
      · exact kr_disj' _ _ (decD _ _ (by decide))
    · refine append_all (P := fun Y => SuppDisjoint _ Y) (fun c => ?_) (fun d => ?_) j
      · exact kr_disj' _ _ (decD _ _ (by decide))
      · exact kr_disj _ _ (dM'N' b d)
  · refine append_all (P := fun X => Anti X _) (fun a => ?_) (fun b => ?_) i
    · refine append_all (P := fun Y => Anti _ Y) (fun c => ?_) (fun d => ?_) j
      · exact kr_anti_of_symm (h.r2MN a c) (by decide)
      · exact kr_anti_of_symm (h.r2MN' a d) (by decide)
    · refine append_all (P := fun Y => Anti _ Y) (fun c => ?_) (fun d => ?_) j
      · exact kr_anti_of_symm (h.r2M'N b c) (by decide)
      · exact kr_anti_of_symm (h.r2M'N' b d) (by decide)

/-- **Version B.** Let the support of every `N_c` and of every `N'_d` be disjoint from the supports of all other matrices of the
list, and let the supports of the `M_a` be disjoint and those of the `M'_b`. (An `M_a` and an `M'_b` may overlap.) Then the
matrices `M_a ⊗ 1`, `M'_b ⊗ L`, `N_c ⊗ (G + K)`, `N'_d ⊗ (G - K)` are the coefficient matrices of an orthogonal design of order
`2n` with the weights `w(M_a)`, `w(M'_b)`, `2 w(N_c)`, `2 w(N'_d)`. -/
theorem four_part_b (h : FourParts M M' N N' w w' v v')
    (dMM : ∀ a a', a ≠ a' → SuppDisjoint (M a) (M a')) (dM'M' : ∀ b b', b ≠ b' → SuppDisjoint (M' b) (M' b'))
    (dNN : ∀ c c', c ≠ c' → SuppDisjoint (N c) (N c')) (dN'N' : ∀ d d', d ≠ d' → SuppDisjoint (N' d) (N' d'))
    (dNN' : ∀ c d, SuppDisjoint (N c) (N' d))
    (dMN : ∀ a c, SuppDisjoint (M a) (N c)) (dMN' : ∀ a d, SuppDisjoint (M a) (N' d))
    (dM'N : ∀ b c, SuppDisjoint (M' b) (N c)) (dM'N' : ∀ b d, SuppDisjoint (M' b) (N' d)) :
    IsOD (2 * n) (p + p' + (q + q'))
      (Fin.append (Fin.append w w') (Fin.append (fun c => 2 * v c) (fun d => 2 * v' d)))
      (Fin.append (Fin.append (fun a => kr (M a) 1) (fun b => kr (M' b) L))
        (Fin.append (fun c => kr (N c) (G + K)) (fun d => kr (N' d) (G - K)))) := by
  have hM := kr_family (V := 1) (v := 1) h.entM dMM h.orthM h.r2MM one01 (by decide)
  have hM' := kr_family (V := L) (v := 1) h.entM' dM'M' h.orthM' h.r2M'M' (dec01 L (by decide)) (by decide)
  have hN := kr_family (V := G + K) (v := 2) h.entN dNN h.orthN h.r2NN (dec01 (G + K) (by decide)) (by decide)
  have hN' := kr_family (V := G - K) (v := 2) h.entN' dN'N' h.orthN' h.r2N'N' (dec01 (G - K) (by decide)) (by decide)
  simp only [one_mul] at hM hM'
  refine append_isOD
    (append_isOD hM hM' (fun a b => kr_disj' _ _ (decD _ _ (by decide))) fun a b => kr_anti_of_skew (h.r1M a b) (by decide))
    (append_isOD hN hN' (fun c d => kr_disj _ _ (dNN' c d)) fun c d => kr_anti_of_skew (h.r1N c d) (by decide))
    (fun i j => ?_) (fun i j => ?_)
  · refine append_all (P := fun X => SuppDisjoint X _) (fun a => ?_) (fun b => ?_) i
    · refine append_all (P := fun Y => SuppDisjoint _ Y) (fun c => ?_) (fun d => ?_) j
      · exact kr_disj _ _ (dMN a c)
      · exact kr_disj _ _ (dMN' a d)
    · refine append_all (P := fun Y => SuppDisjoint _ Y) (fun c => ?_) (fun d => ?_) j
      · exact kr_disj _ _ (dM'N b c)
      · exact kr_disj _ _ (dM'N' b d)
  · refine append_all (P := fun X => Anti X _) (fun a => ?_) (fun b => ?_) i
    · refine append_all (P := fun Y => Anti _ Y) (fun c => ?_) (fun d => ?_) j
      · exact kr_anti_of_symm (h.r2MN a c) (by decide)
      · exact kr_anti_of_symm (h.r2MN' a d) (by decide)
    · refine append_all (P := fun Y => Anti _ Y) (fun c => ?_) (fun d => ?_) j
      · exact kr_anti_of_symm (h.r2M'N b c) (by decide)
      · exact kr_anti_of_symm (h.r2M'N' b d) (by decide)

end FourParts

/-! ## The two standard doublings -/

/-- the first variable of a design in the lists `M` and `M'`, the other variables in the list `N` -/
lemma fourParts_first {n u : ℕ} {s : Fin (u + 1) → ℕ} {M : Fin (u + 1) → Matrix (Fin n) (Fin n) ℤ}
    (h : IsOD n (u + 1) s M) :
    FourParts (fun _ : Fin 1 => M 0) (fun _ : Fin 1 => M 0) (fun i : Fin u => M i.succ)
      (fun _ : Fin 0 => (0 : Matrix (Fin n) (Fin n) ℤ)) (fun _ => s 0) (fun _ => s 0) (fun i => s i.succ)
      (fun _ => 0) where
  entM _ := h.entries 0
  entM' _ := h.entries 0
  entN c := h.entries c.succ
  entN' d := d.elim0
  orthM _ := h.orth 0
  orthM' _ := h.orth 0
  orthN c := h.orth c.succ
  orthN' d := d.elim0
  r1M _ _ := rfl
  r1N _ d := d.elim0
  r2MM a a' e := absurd (Subsingleton.elim a a') e
  r2M'M' a a' e := absurd (Subsingleton.elim a a') e
  r2NN _ _ e := h.anti _ _ fun e' => e (Fin.succ_injective _ e')
  r2N'N' d := d.elim0
  r2MN _ c := h.anti _ _ (Fin.succ_ne_zero c).symm
  r2MN' _ d := d.elim0
  r2M'N _ c := h.anti _ _ (Fin.succ_ne_zero c).symm
  r2M'N' _ d := d.elim0

/-- **First doubling.** From an `OD(n; s_0, s_1, ..., s_u)` we get an `OD(2n; s_0, s_0, e s_1, ..., e s_u)` for `e = 1` and for
`e = 2`: version A and version B with `M = M' = (M_0)`, `N = (M_1, ..., M_u)` and an empty list `N'`. -/
theorem first_doubling {n u : ℕ} {s : Fin (u + 1) → ℕ} (h : ∃ M, IsOD n (u + 1) s M) (e : ℕ)
    (he : e = 1 ∨ e = 2) :
    ∃ D, IsOD (2 * n) (u + 2) (Fin.cons (s 0) (Fin.cons (s 0) fun i : Fin u => e * s i.succ) : Fin (u + 2) → ℕ) D := by
  obtain ⟨M, hM⟩ := h
  have h1 := fourParts_first hM
  have d0 : ∀ a a' : Fin 1, a ≠ a' → SuppDisjoint (M 0) (M 0) := fun a a' e =>
    absurd (Subsingleton.elim a a') e
  have dN : ∀ c c' : Fin u, c ≠ c' → SuppDisjoint (M c.succ) (M c'.succ) := fun _ _ e =>
    hM.disjoint _ _ fun e' => e (Fin.succ_injective _ e')
  have dMN : ∀ (_ : Fin 1) (c : Fin u), SuppDisjoint (M 0) (M c.succ) := fun _ c =>
    hM.disjoint _ _ (Fin.succ_ne_zero c).symm
  have hu : u + 2 = 1 + 1 + (u + 0) := by omega
  rcases he with rfl | rfl
  · have h2 := four_part_a h1 d0 dN dMN d0 (fun d => d.elim0) (fun _ d => d.elim0)
    refine ⟨_, h2.restrict (Fin.cast hu) (Fin.cast_injective hu) _ fun i => ?_⟩
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [Fin.append, Fin.addCases]
    exact congrArg s (Fin.ext (by simp))
  · have h2 := four_part_b h1 d0 d0 dN (fun d => d.elim0) (fun _ d => d.elim0) dMN (fun _ d => d.elim0) dMN
      (fun _ d => d.elim0)
    refine ⟨_, h2.restrict (Fin.cast hu) (Fin.cast_injective hu) _ fun i => ?_⟩
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [Fin.append, Fin.addCases]
    exact congrArg s (Fin.ext (by simp))

/-- **Second doubling.** From an `OD(n; s_1, ..., s_u)` we get an `OD(2n; e_1 s_1, ..., e_u s_u)`, where every `e_i` is 1 or 2,
chosen independently. (This is version B with two empty lists `M'` and `N'`; the proof keeps the order of the variables and
uses the factors `1` and `G + K` directly.) -/
theorem second_doubling {n u : ℕ} {s : Fin u → ℕ} (h : ∃ M, IsOD n u s M) (e : Fin u → ℕ)
    (he : ∀ i, e i = 1 ∨ e i = 2) : ∃ D, IsOD (2 * n) u (fun i => e i * s i) D := by
  obtain ⟨M, hM⟩ := h
  let V : Fin u → Matrix (Fin 2) (Fin 2) ℤ := fun i => if e i = 1 then 1 else G + K
  have hV : ∀ i, V i = 1 ∨ V i = G + K := fun i => by
    by_cases hi : e i = 1
    · exact Or.inl (if_pos hi)
    · exact Or.inr (if_neg hi)
  refine ⟨fun i => kr (M i) (V i), fun i => ?_, fun i j hij => kr_disj _ _ (hM.disjoint i j hij), fun i => ?_,
    fun i j hij => kr_anti_of_symm (hM.anti i j hij) ?_⟩
  · refine kr_entries (hM.entries i) ?_
    rcases hV i with h1 | h1 <;> rw [h1] <;> exact dec01 _ (by decide)
  · refine kr_orth (hM.orth i) ?_
    rcases he i with h1 | h1
    · rw [show V i = 1 from if_pos h1, h1]; decide
    · rw [show V i = G + K from if_neg (by rw [h1]; decide), h1]; decide
  · rcases hV i with h1 | h1 <;> rcases hV j with h2 | h2 <;> rw [h1, h2] <;> decide

/-! ## Examples with four lists that are not empty -/

/-- With `n = 2`, `M = M' = (1)`, `N = N' = (L)` version A gives an `OD(4; 1, 1, 1, 1)`. -/
theorem example_a : ∃ D, IsOD 4 4 (fun _ => 1) D := by
  have h : FourParts (fun _ : Fin 1 => (1 : Matrix (Fin 2) (Fin 2) ℤ)) (fun _ : Fin 1 => 1) (fun _ : Fin 1 => L)
      (fun _ : Fin 1 => L) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) := by
    constructor <;> first | exact fun _ => dec01 _ (by decide) | decide | (unfold Amicable; decide) |
      (unfold Anti; decide)
  have d0 : ∀ (X : Matrix (Fin 2) (Fin 2) ℤ) (a a' : Fin 1), a ≠ a' → SuppDisjoint X X := fun X a a' e =>
    absurd (Subsingleton.elim a a') e
  have d1 : ∀ a c : Fin 1, SuppDisjoint (1 : Matrix (Fin 2) (Fin 2) ℤ) L := fun _ _ =>
    decD _ _ (by decide)
  have h2 := four_part_a h (d0 _) (d0 _) d1 (d0 _) (d0 _) d1
  exact ⟨_, h2.restrict id Function.injective_id _ fun i => by fin_cases i <;> rfl⟩

/-- the skew matrix `1 ⊗ L` of order 4 -/
def N4 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

/-- the skew matrix `L ⊗ 1` of order 4 -/
def N4' : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]

/-- With `n = 4`, `M = M' = (1)`, `N = (1 ⊗ L)`, `N' = (L ⊗ 1)` version B gives an `OD(8; 1, 1, 2, 2)`. -/
theorem example_b : ∃ D, IsOD 8 4 ![1, 1, 2, 2] D := by
  have h : FourParts (fun _ : Fin 1 => (1 : Matrix (Fin 4) (Fin 4) ℤ)) (fun _ : Fin 1 => 1) (fun _ : Fin 1 => N4)
      (fun _ : Fin 1 => N4') (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) := by
    constructor <;> first | exact fun _ => dec01 _ (by decide) | decide | (unfold Amicable; decide) |
      (unfold Anti; decide)
  have d0 : ∀ (X : Matrix (Fin 4) (Fin 4) ℤ) (a a' : Fin 1), a ≠ a' → SuppDisjoint X X := fun X a a' e =>
    absurd (Subsingleton.elim a a') e
  have d1 : ∀ a c : Fin 1, SuppDisjoint (1 : Matrix (Fin 4) (Fin 4) ℤ) N4 := fun _ _ =>
    decD _ _ (by decide)
  have d2 : ∀ a c : Fin 1, SuppDisjoint (1 : Matrix (Fin 4) (Fin 4) ℤ) N4' := fun _ _ =>
    decD _ _ (by decide)
  have d3 : ∀ a c : Fin 1, SuppDisjoint N4 N4' := fun _ _ => decD _ _ (by decide)
  have h2 := four_part_b h (d0 _) (d0 _) (d0 _) (d0 _) d3 d1 d2 d1 d2
  exact ⟨_, h2.restrict id Function.injective_id _ fun i => by fin_cases i <;> rfl⟩

end OD4.Doubling
