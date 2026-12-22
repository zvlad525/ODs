import OD4.EightTwo.Main
import OD4.EightTwo.Numbers
import OD4.FiveQ.Exist
import OD4.FiveQ.Shift

/-!
# The designs for all `q`
-/

open Matrix OD3 OD3.Statement
open scoped Kronecker

namespace OD4.EightTwo

open OD4.FiveQ

/-- two commuting symmetric matrices with the squares `x² I`, `y² I`, for integers `x`, `y` -/
lemma pair_int (x y : ℤ) : ∃ (v : ℕ) (a b : Matrix (Fin v) (Fin v) ℤ), Odd v ∧
    (∀ i j, a i j = 0 ∨ a i j = 1 ∨ a i j = -1) ∧ (∀ i j, b i j = 0 ∨ b i j = 1 ∨ b i j = -1) ∧
    aᵀ = a ∧ bᵀ = b ∧ a * b = b * a ∧ a * a = x ^ 2 • 1 ∧ b * b = y ^ 2 • 1 := by
  obtain ⟨v, a, b, hv, h1, h2, h3, h4, h5, h6, h7⟩ := exists_pair x.natAbs y.natAbs
  rw [Int.natAbs_sq] at h6 h7
  exact ⟨v, a, b, hv, h1, h2, h3, h4, h5, h6, h7⟩

/-- an order `2 * 16 * k` from the order of the general construction -/
lemma hasEight_zero {s t v : ℕ} (hv : Odd v)
    (h : ∃ M : Fin 10 → Matrix (Fin (6 * 8 * v + 6 * 8 * v)) (Fin (6 * 8 * v + 6 * 8 * v)) ℤ,
      IsOD (6 * 8 * v + 6 * 8 * v) 10 (ty 0 s t) M) : HasEight 0 s t := by
  refine ⟨3 * v, (by decide : Odd 3).mul hv, ?_⟩
  rw [show 2 * 16 ^ (0 + 1) * (3 * v) = 6 * 8 * v + 6 * 8 * v by ring]
  exact h

lemma base_two (x y : ℤ) (N M : ℕ) (hN : (N : ℤ) = x ^ 2 + 2 * y ^ 2) (hM : M = 2 * N) : HasEight 0 N M := by
  obtain ⟨v, a, b, hv, h1, h2, h3, h4, h5, h6, h7⟩ := pair_int x y
  refine hasEight_zero hv (glue sixCells 1 2 2 4 six11 (by exact six11b) six11x six22 six22b six22x six12
    six12b six12x v a b h1 h2 h3 h4 h5 x y h6 h7 N M ?_ ?_) <;> subst hM <;> push_cast <;> rw [hN] <;> ring
  where
  six11 : comp cc pA1 pA1 = (1 : ℤ) • 1 := by rw [one_smul]; exact OD4.EightTwo.six11

lemma base_one (x y : ℤ) (N : ℕ) (hN : (N : ℤ) = x ^ 2 + y ^ 2) : HasEight 0 N N := by
  obtain ⟨v, a, b, hv, h1, h2, h3, h4, h5, h6, h7⟩ := pair_int x y
  have o : ∀ p q : Matrix (Fin 6) (Fin 6) ℤ, comp c1 p q = 1 → comp c1 p q = (1 : ℤ) • 1 :=
    fun p q h => by rw [one_smul]; exact h
  refine hasEight_zero hv (glue oneCells 1 1 1 1 (o _ _ one11) (o _ _ one11b) one11x (o _ _ one22)
    (o _ _ one22b) one22x one12 one12b one12x v a b h1 h2 h3 h4 h5 x y h6 h7 N N ?_ ?_) <;> rw [hN] <;> ring

/-- the product step for the two last variables -/
lemma scale {w1 w2 : ℕ} (h : HasEight 0 w1 w2) (d e : ℕ) : HasEight 0 (d ^ 2 * w1) (e ^ 2 * w2) := by
  obtain ⟨k, hk, M, hM⟩ := h
  obtain ⟨v, U, U', hv, h1, h2, h3, h4, h5, h6, h7⟩ := exists_pair d e
  let W : Fin (8 * 0 + 10) → Matrix (Fin v) (Fin v) ℤ :=
    fun i => if (i : ℕ) < 8 then 1 else if (i : ℕ) = 8 then U else U'
  have one01 : ∀ i j : Fin v, (1 : Matrix (Fin v) (Fin v) ℤ) i j = 0 ∨
      (1 : Matrix (Fin v) (Fin v) ℤ) i j = 1 ∨ (1 : Matrix (Fin v) (Fin v) ℤ) i j = -1 := by
    intro i j; rw [one_apply]; split_ifs <;> simp
  have key := IsOD.kron hM W (ty 0 (d ^ 2) (e ^ 2))
    (fun i a b => by
      simp only [W]; split_ifs
      · exact one01 a b
      · exact h1 a b
      · exact h2 a b)
    (fun i => by simp only [W]; split_ifs <;> first | exact transpose_one | exact h3 | exact h4)
    (fun i j => by
      simp only [W]
      split_ifs <;> first
        | rfl
        | exact h5
        | exact h5.symm
        | rw [Matrix.one_mul, Matrix.mul_one])
    (fun i => by
      simp only [W, ty]
      split_ifs <;> first
        | (rw [Matrix.one_mul, Nat.cast_one, one_smul])
        | omega
        | (rw [h6, Nat.cast_pow])
        | (rw [h7, Nat.cast_pow]))
  have ew : (fun i => ty 0 w1 w2 i * ty 0 (d ^ 2) (e ^ 2) i) = ty 0 (d ^ 2 * w1) (e ^ 2 * w2) := by
    funext i
    simp only [ty]
    split_ifs <;> ring
  rw [ew] at key
  refine ⟨k * v, hk.mul hv, ?_⟩
  rw [show 2 * 16 ^ (0 + 1) * (k * v) = 2 * 16 ^ (0 + 1) * k * v by ring]
  exact ⟨_, key⟩

/-- eight more ones -/
lemma step {q s t : ℕ} (h : HasEight q s t) : HasEight (q + 1) s t := by
  obtain ⟨k, hk, h⟩ := h
  refine ⟨k, hk, ?_⟩
  refine shift_exists (u := 8 * q + 9) (ty q s t) h (by rw [pow_succ 16 (q + 1)]; ring) (by omega) _
    (fun i => ?_)
  have := i.isLt
  simp only [ty, Fin.val_zero]
  split_ifs <;> first | rfl | omega

lemma all_q {s t : ℕ} (h : HasEight 0 s t) : ∀ q, HasEight q s t
  | 0 => h
  | q + 1 => step (all_q h q)

/-- the last two variables change places -/
lemma swap {q s t : ℕ} (h : HasEight q s t) : HasEight q t s := by
  obtain ⟨k, hk, M, hM⟩ := h
  let i8 : Fin (8 * q + 10) := ⟨8 * q + 8, by omega⟩
  let i9 : Fin (8 * q + 10) := ⟨8 * q + 9, by omega⟩
  refine ⟨k, hk, _, IsOD.restrict hM (Equiv.swap i8 i9) (Equiv.injective _) (ty q t s) (fun i => ?_)⟩
  have v8 : (i8 : ℕ) = 8 * q + 8 := rfl
  have v9 : (i9 : ℕ) = 8 * q + 9 := rfl
  rcases eq_or_ne i i8 with rfl | h8
  · rw [Equiv.swap_apply_left]
    simp only [ty, v8, v9]
    split_ifs <;> first | rfl | omega
  rcases eq_or_ne i i9 with rfl | h9
  · rw [Equiv.swap_apply_right]
    simp only [ty, v8, v9]
    split_ifs <;> first | rfl | omega
  · rw [Equiv.swap_apply_of_ne_of_ne h8 h9]
    have a8 : (i : ℕ) ≠ 8 * q + 8 := fun hc => h8 (Fin.ext hc)
    have a9 : (i : ℕ) ≠ 8 * q + 9 := fun hc => h9 (Fin.ext hc)
    have := i.isLt
    simp only [ty]
    split_ifs <;> first | rfl | omega

theorem exists_two_all (q : ℕ) (x y : ℤ) (d e s t : ℕ) (hs : (s : ℤ) = d ^ 2 * (x ^ 2 + 2 * y ^ 2))
    (ht : (t : ℤ) = 2 * e ^ 2 * (x ^ 2 + 2 * y ^ 2)) : HasEight q s t := by
  have h0 : (0 : ℤ) ≤ x ^ 2 + 2 * y ^ 2 := by positivity
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le h0
  have es : s = d ^ 2 * N := by
    have : (s : ℤ) = ((d ^ 2 * N : ℕ) : ℤ) := by rw [hs, hN]; push_cast; ring
    exact_mod_cast this
  have et : t = e ^ 2 * (2 * N) := by
    have : (t : ℤ) = ((e ^ 2 * (2 * N) : ℕ) : ℤ) := by rw [ht, hN]; push_cast; ring
    exact_mod_cast this
  subst es et
  exact all_q (scale (base_two x y N _ hN.symm rfl) d e) q

theorem exists_one_all (q : ℕ) (x y : ℤ) (d e s t : ℕ) (hs : (s : ℤ) = d ^ 2 * (x ^ 2 + y ^ 2))
    (ht : (t : ℤ) = e ^ 2 * (x ^ 2 + y ^ 2)) : HasEight q s t := by
  have h0 : (0 : ℤ) ≤ x ^ 2 + y ^ 2 := by positivity
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le h0
  have es : s = d ^ 2 * N := by
    have : (s : ℤ) = ((d ^ 2 * N : ℕ) : ℤ) := by rw [hs, hN]; push_cast; ring
    exact_mod_cast this
  have et : t = e ^ 2 * N := by
    have : (t : ℤ) = ((e ^ 2 * N : ℕ) : ℤ) := by rw [ht, hN]; push_cast; ring
    exact_mod_cast this
  subst es et
  exact all_q (scale (base_one x y N hN.symm) d e) q

theorem exists_weights (q s t : ℕ) (hs : 0 < s) (ht : 0 < t)
    (h : ((∃ z : ℕ, s * t = z ^ 2) ∧ ∃ x y : ℕ, s = x ^ 2 + y ^ 2) ∨
      ((∃ z : ℕ, s * t = 2 * z ^ 2) ∧ ∃ x y : ℕ, s = x ^ 2 + 2 * y ^ 2)) : HasEight q s t := by
  obtain ⟨N, d, hNd, hN⟩ := Nat.sq_mul_squarefree s
  obtain ⟨M, e, hMe, hM⟩ := Nat.sq_mul_squarefree t
  rcases h with ⟨⟨z, hz⟩, x, y, hxy⟩ | ⟨⟨z, hz⟩, x, y, hxy⟩
  · have hMN : M = N := (same_part hs ht hNd hMe hN hM hz).symm
    obtain ⟨a, b, hab⟩ := rep_one hs hNd hN hxy
    refine exists_one_all q a b d e s t ?_ ?_
    · rw [← hNd]; push_cast; rw [hab]
    · rw [← hMe, hMN]; push_cast; rw [hab]
  · obtain ⟨a, b, hab⟩ := rep_two hs hNd hN hxy
    rcases twice_part hs ht hNd hMe hN hM hz with h2 | h2
    · refine exists_two_all q a b d e s t ?_ ?_
      · rw [← hNd]; push_cast; rw [hab]
      · rw [← hMe, h2]; push_cast; rw [hab]; ring
    · obtain ⟨c, hc⟩ := halve a b M (by rw [← hab, h2]; push_cast; ring)
      refine swap (exists_two_all q b c e d t s ?_ ?_)
      · rw [← hMe]; push_cast; rw [hc]
      · rw [← hNd, h2]; push_cast; rw [hc]; ring

theorem od96_all : ∃ M : Fin 10 → Matrix (Fin 96) (Fin 96) ℤ, IsOD 96 10 (ty 0 3 6) M := by
  have one01 : ∀ i j : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℤ) i j = 0 ∨
      (1 : Matrix (Fin 1) (Fin 1) ℤ) i j = 1 ∨ (1 : Matrix (Fin 1) (Fin 1) ℤ) i j = -1 := by
    intro i j; rw [one_apply]; split_ifs <;> simp
  have h := glue sixCells 1 2 2 4 (by rw [one_smul]; exact six11) six11b six11x six22 six22b six22x six12
    six12b six12x 1 1 1 one01 one01 transpose_one transpose_one rfl 1 1 (by simp) (by simp) 3 6
    (by norm_num) (by norm_num)
  exact h

end OD4.EightTwo
