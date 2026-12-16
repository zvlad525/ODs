import OD2.Main

/-!
# The theorem on `OD(n;1,1,1,1,1,2,t)` with `n ≡ 8 (mod 16)`: statements

This file contains every definition that the statements use, and the statements themselves.
The proofs are in the other files of the folder `OD2`; here each theorem is only connected to
them. All matrices are `n × n` integer matrices `Matrix (Fin n) (Fin n) ℤ`; `Mᵀ` is the
transpose, `1` is the identity matrix and `(c : ℤ) • 1` is the scalar matrix `c I`.

* `family4_mod4`: a (4,t)-family of order `n` with `n % 16 = 8` has `t % 4 = 0` or `1`.
* `od_1111112t_mod4`: if an `OD(n;1,1,1,1,1,2,t)` exists and `n % 16 = 8`, then
  `t % 4 = 0` or `1`.
* `no_od_1111123`: there is no `OD(n;1,1,1,1,1,2,3)` with `n % 16 = 8`, and
  `no_od_56_11111122`: there is no `OD(56;1,1,1,1,1,1,2,2)`.
* `od_1111112t_x2_8y2`: if an `OD(n;1,1,1,1,1,2,t)` exists and `n % 16 = 8`, then
  `t = x² + 8y²`, under the classical condition `t = x² + 2y²` as a hypothesis (not proved here).

The weights are natural numbers. Apart from the hypothesis `t > 0` of `od_1111112t_x2_8y2`, which is
not used in the proof, the statements do not need them to be positive.
-/

open Matrix

namespace OD2.Statement

/-- The entries of `M` lie in {0, 1, -1}. -/
def Entries01 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ j k, M j k = 0 ∨ M j k = 1 ∨ M j k = -1

/-- The supports of `M` and `N` are disjoint: no position holds a nonzero entry of both. -/
def SuppDisjoint {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ j k, M j k = 0 ∨ N j k = 0

/-- A (4,t)-family of order `n`: skew matrices
`A 0, A 1, A 2, A 3, B, C` with entries in {0,1,-1}, such that the supports of
`I, A 0, ..., A 3, B, C` are pairwise disjoint, any two of `A 0, ..., A 3, B, C` anticommute,
and `A i ^ 2 = -I`, `B ^ 2 = -2 I`, `C ^ 2 = -t I`. -/
structure IsFamily4 (n t : ℕ) (A : Fin 4 → Matrix (Fin n) (Fin n) ℤ)
    (B C : Matrix (Fin n) (Fin n) ℤ) : Prop where
  entries_A : ∀ i, Entries01 (A i)
  entries_B : Entries01 B
  entries_C : Entries01 C
  skew_A : ∀ i, (A i)ᵀ = -A i
  skew_B : Bᵀ = -B
  skew_C : Cᵀ = -C
  sq_A : ∀ i, A i * A i = -1
  sq_B : B * B = (-2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)
  sq_C : C * C = (-(t : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ)
  anti_AA : ∀ i i', i ≠ i' → A i * A i' = -(A i' * A i)
  anti_AB : ∀ i, A i * B = -(B * A i)
  anti_AC : ∀ i, A i * C = -(C * A i)
  anti_BC : B * C = -(C * B)
  disj_IA : ∀ i, SuppDisjoint 1 (A i)
  disj_IB : SuppDisjoint 1 B
  disj_IC : SuppDisjoint 1 C
  disj_AA : ∀ i i', i ≠ i' → SuppDisjoint (A i) (A i')
  disj_AB : ∀ i, SuppDisjoint (A i) B
  disj_AC : ∀ i, SuppDisjoint (A i) C
  disj_BC : SuppDisjoint B C

/-- `M 0, ..., M (u-1)` are the coefficient matrices of an orthogonal design
`OD(n; s 0, ..., s (u-1))`: entries in {0,1,-1}, pairwise disjoint supports,
`M i (M i)ᵀ = s i I` and `M i (M i')ᵀ + M i' (M i)ᵀ = 0` for `i ≠ i'`
(the equations of the coefficient matrices). -/
structure IsOD (n u : ℕ) (s : Fin u → ℕ) (M : Fin u → Matrix (Fin n) (Fin n) ℤ) : Prop where
  entries : ∀ i, Entries01 (M i)
  disjoint : ∀ i i', i ≠ i' → SuppDisjoint (M i) (M i')
  orth : ∀ i, M i * (M i)ᵀ = ((s i : ℕ) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)
  anti : ∀ i i', i ≠ i' → M i * (M i')ᵀ + M i' * (M i)ᵀ = 0

/-- A (4,t)-family of order `n ≡ 8 (mod 16)` has `t ≡ 0` or `1 (mod 4)`. -/
theorem family4_mod4 (n t : ℕ) (A : Fin 4 → Matrix (Fin n) (Fin n) ℤ)
    (B C : Matrix (Fin n) (Fin n) ℤ) (h : IsFamily4 n t A B C) (hn : n % 16 = 8) :
    t % 4 = 0 ∨ t % 4 = 1 :=
  Fam.main
    { A := A, B := B, C := C
      entA := h.entries_A, entB := h.entries_B, entC := h.entries_C
      skewA := h.skew_A, skewB := h.skew_B, skewC := h.skew_C
      sqA := h.sq_A, sqB := h.sq_B, sqC := h.sq_C
      antiAA := h.anti_AA, antiAB := h.anti_AB, antiAC := h.anti_AC, antiBC := h.anti_BC
      disjAA := h.disj_AA, disjAB := h.disj_AB, disjAC := h.disj_AC, disjBC := h.disj_BC }
    (by simpa using hn)

/-- If an `OD(n;1,1,1,1,1,2,t)` exists with `n ≡ 8 (mod 16)`, then `t ≡ 0` or `1 (mod 4)`. -/
theorem od_1111112t_mod4 (n t : ℕ) (M : Fin 7 → Matrix (Fin n) (Fin n) ℤ)
    (h : IsOD n 7 ![1, 1, 1, 1, 1, 2, t] M) (hn : n % 16 = 8) :
    t % 4 = 0 ∨ t % 4 = 1 := by
  obtain ⟨F⟩ := normal_form (t := t) M h.entries h.disjoint h.orth h.anti
  exact F.main (by simpa using hn)

/-- There is no `OD(n;1,1,1,1,1,2,3)` with `n ≡ 8 (mod 16)`. -/
theorem no_od_1111123 (n : ℕ) (hn : n % 16 = 8) :
    ¬ ∃ M : Fin 7 → Matrix (Fin n) (Fin n) ℤ, IsOD n 7 ![1, 1, 1, 1, 1, 2, 3] M := by
  rintro ⟨M, h⟩
  have := od_1111112t_mod4 n 3 M h hn
  omega

/-- There is no `OD(56;1,1,1,1,1,1,2,2)`. -/
theorem no_od_56_11111122 :
    ¬ ∃ M : Fin 8 → Matrix (Fin 56) (Fin 56) ℤ, IsOD 56 8 ![1, 1, 1, 1, 1, 1, 2, 2] M := by
  rintro ⟨M, h⟩
  -- leave out the first matrix of weight 1
  have h7 : IsOD 56 7 ![1, 1, 1, 1, 1, 2, 2] (fun i => M i.succ) :=
    { entries := fun i => h.entries i.succ
      disjoint := fun i i' hii => h.disjoint i.succ i'.succ (fun e => hii (Fin.succ_injective _ e))
      orth := fun i => by simpa using h.orth i.succ
      anti := fun i i' hii => h.anti i.succ i'.succ (fun e => hii (Fin.succ_injective _ e)) }
  have := od_1111112t_mod4 56 2 (fun i => M i.succ) h7 (by norm_num)
  omega

/-- If an `OD(n;1,1,1,1,1,2,t)` exists with `n ≡ 8 (mod 16)` and `t > 0`, and `t = x² + 2y²` for
some integers `x, y`, then `t = x'² + 8y'²` for some integers `x', y'`. The hypothesis
`hclass : t = x² + 2y²` is a classical necessary condition: by the theory of Shapiro and Wolfe, a
design of this type and order gives a rational `7 × 8` matrix `P` with `P Pᵀ = diag(1,1,1,1,1,2,t)`,
and such a `P` exists only if `t = x² + 2y²` (`alg5` in `OD3/StatementRat2.lean`). The step from the
design to `P` is taken from the literature and is not proved here. The step proved here: `t ≡ 0` or
`1 (mod 4)` by `od_1111112t_mod4`, so `y` is even. -/
theorem od_1111112t_x2_8y2 (n t : ℕ) (M : Fin 7 → Matrix (Fin n) (Fin n) ℤ)
    (h : IsOD n 7 ![1, 1, 1, 1, 1, 2, t] M) (hn : n % 16 = 8) (_ht : 0 < t)
    (hclass : ∃ x y : ℤ, (t : ℤ) = x ^ 2 + 2 * y ^ 2) :
    ∃ x' y' : ℤ, (t : ℤ) = x' ^ 2 + 8 * y' ^ 2 := by
  have h4 := od_1111112t_mod4 n t M h hn
  have h4' : (t : ℤ) % 4 = 0 ∨ (t : ℤ) % 4 = 1 := by omega
  obtain ⟨x, y, hxy⟩ := hclass
  rcases Int.even_or_odd y with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact ⟨x, r, by rw [hxy, hr]; ring⟩
  · exfalso
    subst hr
    rcases Int.even_or_odd x with ⟨j, hj⟩ | ⟨j, hj⟩
    · subst hj
      obtain ⟨A, hA⟩ : ∃ A : ℤ, (t : ℤ) = 4 * A + 2 :=
        ⟨j ^ 2 + 2 * r ^ 2 + 2 * r, by rw [hxy]; ring⟩
      omega
    · subst hj
      obtain ⟨A, hA⟩ : ∃ A : ℤ, (t : ℤ) = 4 * A + 3 :=
        ⟨j ^ 2 + j + 2 * r ^ 2 + 2 * r, by rw [hxy]; ring⟩
      omega

end OD2.Statement
