import OD4.FiveQ.Double
import OD4.FiveQ.Example

/-!
# From one order `2^a b`, `b` odd, to all large orders `2^a k`

* `exists_pow2`: for every type `s` there is an orthogonal design of order `2^c` and type `s` for all large `c`.
* `exists_large`: if an `OD(2^a b;s)` with `b` odd exists, then an `OD(2^a k;s)` exists for all large `k`.
* `odd_iff_large`: so "for some odd `k`" and "for all large `k`" say the same.
-/

open Matrix OD3.Statement

namespace OD4.FiveQ

/-- There is an `OD(2^c;1_{c+1})`. -/
lemma exists_ones_pow2 (c : ℕ) : ∃ M, IsOD (2 ^ c) (c + 1) (fun _ => 1) M := by
  induction c with
  | zero =>
    change ∃ M, IsOD 1 1 (fun _ => 1) M
    refine ⟨fun _ => 1, fun _ a b => ?_, fun i i' h => absurd (Subsingleton.elim i i') h, fun _ => ?_,
      fun i i' h => absurd (Subsingleton.elim i i') h⟩
    · rw [Subsingleton.elim a b, Matrix.one_apply_eq]; simp
    · simp
  | succ c ih => exact exists_double ih (by rw [pow_succ]; ring) _ rfl (fun _ => rfl)

/-- For every type `s` there is an orthogonal design of order `2^c` and type `s` for all large `c`. -/
lemma exists_pow2 {u : ℕ} (s : Fin u → ℕ) : ∀ c, ∑ i, s i ≤ c + 1 → ∃ M, IsOD (2 ^ c) u s M := by
  intro c hc
  obtain ⟨M, hM⟩ := exists_ones_pow2 c
  have h1 := hM.restrict (Fin.castLE hc) (Fin.castLE_injective hc) (fun _ => 1) (fun _ => rfl)
  refine ⟨_, IsOD.merge h1 (fun j => (finSigmaFinEquiv.symm j).1) s (fun a => ?_)⟩
  rw [Finset.sum_filter, Equiv.sum_comp finSigmaFinEquiv.symm
    (fun x : (i : Fin u) × Fin (s i) => if x.1 = a then 1 else 0), Fintype.sum_sigma, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- If an `OD(2^a b;s)` with `b` odd exists, then an `OD(2^a k;s)` exists for all large `k`. -/
theorem exists_large {a b u : ℕ} {s : Fin u → ℕ} (hb : Odd b) (h : ∃ M, IsOD (2 ^ a * b) u s M) :
    ∃ N, ∀ k, N ≤ k → ∃ M, IsOD (2 ^ a * k) u s M := by
  let c := a + ∑ i, s i
  let r := 2 ^ (c - a)
  have hr : 0 < r := by positivity
  have hrc : 2 ^ a * r = 2 ^ c := by
    show 2 ^ a * 2 ^ (c - a) = 2 ^ c
    rw [← pow_add]
    congr 1
    simp only [c]
    omega
  have hcop : Nat.Coprime b r := Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 hb)
  refine ⟨b * r, fun k hk => ?_⟩
  haveI : NeZero r := ⟨hr.ne'⟩
  -- `h` copies of the given design, `b h ≡ k (mod r)`
  let m : ℕ := ((b : ZMod r)⁻¹ * (k : ZMod r)).val
  have hm : m < r := ZMod.val_lt _
  have hmod : b * m ≡ k [MOD r] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    show ((b * m : ℕ) : ZMod r) = (k : ZMod r)
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc, ZMod.coe_mul_inv_eq_one b hcop, one_mul]
  have hle : b * m ≤ k := le_trans (Nat.mul_le_mul_left b hm.le) hk
  obtain ⟨l, hl⟩ := (Nat.modEq_iff_dvd' hle).1 hmod
  have hkl : k = b * m + r * l := by omega
  have h2 := exists_add (exists_mult h m) (exists_mult (exists_pow2 s c (by simp only [c]; omega)) l)
  have e : 2 ^ a * k = m * (2 ^ a * b) + l * 2 ^ c := by rw [hkl, ← hrc]; ring
  rw [e]
  exact h2

/-- A design of type `s` exists in some order `2^a k` with `k` odd if and only if designs of this type exist in all
large orders `2^a k`. -/
theorem odd_iff_large (a : ℕ) {u : ℕ} (s : Fin u → ℕ) :
    (∃ k, Odd k ∧ ∃ M, IsOD (2 ^ a * k) u s M) ↔ ∃ N, ∀ k, N ≤ k → ∃ M, IsOD (2 ^ a * k) u s M := by
  constructor
  · rintro ⟨k, hk, h⟩
    exact exists_large hk h
  · rintro ⟨N, h⟩
    exact ⟨2 * N + 1, ⟨N, rfl⟩, h _ (by omega)⟩

end OD4.FiveQ
