import OD4.Two.Statement
import OD4.Ratio.Statement2
import OD4.Ratio.Statement4
import OD4.Ratio.Statement5
import OD4.Ratio.Statement7
import OD4.Ratio.Types26
import OD4.Ratio.Types38
import OD4.Ratio.Types62
import OD4.Ratio.Types86

/-!
# Two weights with small sum: the general steps

`Settled a b`: designs of the types `(g a m², g b k²)` in all large orders `4 n`. It follows from a
four-weight type by setting variables equal (`settled_of_four`), from Theorem A and from Theorem B.
`not_three`: a number `n d²` with `n ≡ 7 (mod 8)` is not a sum of three squares.
-/

open Finset OD4.Weak OD4.Pairs

namespace OD4.Two

def Settled (a b : ℕ) : Prop :=
  ∀ g m k : ℕ, 0 < g → 0 < m → 0 < k →
    ∃ N, ∀ n, N ≤ n → OD4.HasOD (4 * n) ![g * a * m ^ 2, g * b * k ^ 2]

/-- all types `(g t_j m_j²)` in all large orders -/
def Four (t : Fin 4 → ℕ) : Prop :=
  ∀ (g : ℕ) (m : Fin 4 → ℕ), ∃ N, ∀ n, N ≤ n → OD4.HasOD (4 * n) (fun j => g * t j * m j ^ 2)

lemma four_of_weak {t : Fin 4 → ℕ} (h : HasWeak t) : Four t := fun g m =>
  weak_large (times_squares (OD4.Weak.closure h g) m)

lemma four_pairs (r r' : ℕ) (hr : ∃ a b : ℕ, r = a ^ 2 + b ^ 2)
    (hr' : ∃ c d : ℕ, r' = c ^ 2 + d ^ 2) : Four ![r, r, r', r'] := by
  intro g m
  have h := pair_explicit g r r' (m 0) (m 1) (m 2) (m 3) hr hr'
  have e : (fun j => g * (![r, r, r', r'] : Fin 4 → ℕ) j * m j ^ 2)
      = ![g * r * m 0 ^ 2, g * r * m 1 ^ 2, g * r' * m 2 ^ 2, g * r' * m 3 ^ 2] := by
    funext j
    fin_cases j <;> rfl
  rw [e]
  exact h

/-- `a` and `b` are sums over disjoint sets of variables. -/
lemma settled_of_four {t : Fin 4 → ℕ} (h : Four t) (f : Fin 4 → Option (Fin 2)) (x : Fin 4 → ℕ)
    (a b : ℕ) (ha : (∑ j, if f j = some 0 then t j * x j ^ 2 else 0) = a)
    (hb : (∑ j, if f j = some 1 then t j * x j ^ 2 else 0) = b) : Settled a b := by
  intro g m k _ _ _
  obtain ⟨N, hN⟩ := h g (fun j => x j * (if f j = some 0 then m else k))
  refine ⟨N, fun n hn => (hN n hn).of_contains ⟨f, fun i => ?_⟩⟩
  fin_cases i
  · show g * a * m ^ 2 = ∑ j, if f j = some 0 then
      g * t j * (x j * (if f j = some 0 then m else k)) ^ 2 else 0
    rw [← ha, mul_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    by_cases h0 : f j = some 0
    · simp only [if_pos h0]
      ring
    · simp only [if_neg h0, mul_zero, zero_mul]
  · show g * b * k ^ 2 = ∑ j, if f j = some 1 then
      g * t j * (x j * (if f j = some 0 then m else k)) ^ 2 else 0
    rw [← hb, mul_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    by_cases h1 : f j = some 1
    · have h0 : ¬ f j = some 0 := by
        rw [h1]
        decide
      simp only [if_pos h1, if_neg h0]
      ring
    · simp only [if_neg h1, mul_zero, zero_mul]

lemma settled_A (a b x y z : ℕ)
    (hab : (a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 6) ∨ (b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 5 ∨ b = 6))
    (h : a * b = x ^ 2 + y ^ 2 + z ^ 2) : Settled a b := fun g m k _ _ _ =>
  theorem_A g a b m k hab ⟨x, y, z, h⟩

lemma settled_sq (a b x y : ℕ) (ha : 0 < a) (hb : 0 < b) (h : a * b = x ^ 2 + y ^ 2) :
    Settled a b := by
  intro g m k hg hm hk
  refine theorem_B _ _ (Nat.mul_pos (Nat.mul_pos hg ha) (pow_pos hm 2))
    (Nat.mul_pos (Nat.mul_pos hg hb) (pow_pos hk 2)) (Or.inl ⟨g * m * k * x, g * m * k * y, ?_⟩)
  calc g * a * m ^ 2 * (g * b * k ^ 2) = (g * m * k) ^ 2 * (a * b) := by ring
    _ = _ := by rw [h]; ring

lemma settled_sq2 (a b x y : ℕ) (ha : 0 < a) (hb : 0 < b) (h : a * b = x ^ 2 + 2 * y ^ 2) :
    Settled a b := by
  intro g m k hg hm hk
  refine theorem_B _ _ (Nat.mul_pos (Nat.mul_pos hg ha) (pow_pos hm 2))
    (Nat.mul_pos (Nat.mul_pos hg hb) (pow_pos hk 2)) (Or.inr ⟨g * m * k * x, g * m * k * y, ?_⟩)
  calc g * a * m ^ 2 * (g * b * k ^ 2) = (g * m * k) ^ 2 * (a * b) := by ring
    _ = _ := by rw [h]; ring

lemma settled_swap {a b : ℕ} (h : Settled a b) : Settled b a := by
  intro g m k hg hm hk
  obtain ⟨N, hN⟩ := h g k m hg hk hm
  refine ⟨N, fun n hn => ?_⟩
  have h' := (hN n hn).comp (Equiv.swap (0 : Fin 2) 1) (Equiv.injective _)
  have e : (![g * a * k ^ 2, g * b * m ^ 2] : Fin 2 → ℕ) ∘ (Equiv.swap (0 : Fin 2) 1)
      = ![g * b * m ^ 2, g * a * k ^ 2] := by
    funext i
    fin_cases i <;> rfl
  rwa [e] at h'

def AllSettled (l : List (ℕ × ℕ)) : Prop := ∀ p ∈ l, Settled p.1 p.2

lemma all_nil : AllSettled [] := fun p hp => by simp at hp

lemma all_cons {a b : ℕ} {l : List (ℕ × ℕ)} (h : Settled a b) (hl : AllSettled l) :
    AllSettled ((a, b) :: l) := fun p hp => by
  rcases List.mem_cons.1 hp with rfl | hp
  · exact h
  · exact hl p hp

lemma all_append {l l' : List (ℕ × ℕ)} (h : AllSettled l) (h' : AllSettled l') :
    AllSettled (l ++ l') := fun p hp => by
  rcases List.mem_append.1 hp with hp | hp
  · exact h p hp
  · exact h' p hp

lemma squares_mod8 : ∀ x y z : ZMod 8, x ^ 2 + y ^ 2 + z ^ 2 ≠ 7 := by decide

lemma not_three (n : ℕ) (hn : n % 8 = 7) :
    ∀ d : ℕ, 0 < d → ∀ x y z : ℕ, n * d ^ 2 ≠ x ^ 2 + y ^ 2 + z ^ 2 := by
  have sq4 : ∀ t : ℕ, t ^ 2 % 4 = t % 2 := by
    intro t
    rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
    · have e : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      omega
    · have e : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
      omega
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro hd x y z h
  rcases Nat.even_or_odd' d with ⟨e, rfl | rfl⟩
  · have h4 : n * (2 * e) ^ 2 = 4 * (n * e ^ 2) := by ring
    have hx := sq4 x
    have hy := sq4 y
    have hz := sq4 z
    obtain ⟨x', rfl⟩ : 2 ∣ x := by omega
    obtain ⟨y', rfl⟩ : 2 ∣ y := by omega
    obtain ⟨z', rfl⟩ : 2 ∣ z := by omega
    have e2 : (2 * x') ^ 2 + (2 * y') ^ 2 + (2 * z') ^ 2 = 4 * (x' ^ 2 + y' ^ 2 + z' ^ 2) := by
      ring
    exact ih e (by omega) (by omega) x' y' z' (by omega)
  · have h8 : n * (2 * e + 1) ^ 2 = 8 * (n * (e * (e + 1) / 2)) + n := by
      have e2 : 2 * (e * (e + 1) / 2) = e * (e + 1) := by
        have := Nat.even_mul_succ_self e
        exact Nat.two_mul_div_two_of_even this
      have e3 : (2 * e + 1) ^ 2 = 8 * (e * (e + 1) / 2) + 1 := by
        have : (2 * e + 1) ^ 2 = 4 * (e * (e + 1)) + 1 := by ring
        omega
      rw [e3]
      ring
    have h7 : (x ^ 2 + y ^ 2 + z ^ 2) % 8 = 7 := by omega
    have : ((x ^ 2 + y ^ 2 + z ^ 2 : ℕ) : ZMod 8) = 7 := by
      rw [← ZMod.natCast_mod, h7]
      rfl
    push_cast at this
    exact squares_mod8 _ _ _ this

end OD4.Two
