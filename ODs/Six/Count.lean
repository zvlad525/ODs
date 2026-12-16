import Mathlib

/-!
# The counting lemma (a statement about rational matrices)

The indices of the first and of the second kind (`ν = 1`, `ν = 2`); for an index
`i`, `p i` and `q i` count the indices `l` of the same and of the other kind with `φ_il ≠ 0`, and
the diagonal of `φ²` gives `4 p + 2 q = 6 - 2 λ`.  The matrix `Θ = (φ_ki / 2)` (`k` of the first
kind, `i` of the second kind) has orthogonal rows and columns, so it is square and
`(det Θ)² = ∏ q_i` over the second kind.
-/

open Matrix Finset

namespace ODs

namespace CountAux

lemma sq_ne_two_pow_odd (x : ℚ) (k : ℕ) : x ^ 2 ≠ 2 ^ (2 * k + 1) := by
  intro h
  have hx : x ≠ 0 := by
    rintro rfl
    have : (0 : ℚ) < 2 ^ (2 * k + 1) := by positivity
    rw [← h] at this; norm_num at this
  have hv := congrArg (padicValRat 2) h
  rw [padicValRat.pow, padicValRat.pow] at hv
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    have := padicValRat.self (p := 2) (by norm_num)
    simpa using this
  rw [h2] at hv
  push_cast at hv
  omega

lemma even_card_of_invol {α : Type*} [DecidableEq α] (f : α → α) :
    ∀ (n : ℕ) (s : Finset α), s.card = n → (∀ x ∈ s, f x ∈ s) → (∀ x ∈ s, f (f x) = x) →
      (∀ x ∈ s, f x ≠ x) → Even s.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn hs hinv hne
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hfx : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne x hx, hs x hx⟩
      have h2 : 2 ≤ s.card := by
        have hsub : ({x, f x} : Finset α) ⊆ s := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact hx
          · exact hs x hx
        have := Finset.card_le_card hsub
        rwa [Finset.card_pair (hne x hx).symm] at this
      have hc : ((s.erase x).erase (f x)).card + 2 = s.card := by
        rw [Finset.card_erase_of_mem hfx, Finset.card_erase_of_mem hx]
        omega
      have hs' : ∀ y ∈ (s.erase x).erase (f x), f y ∈ (s.erase x).erase (f x) := by
        intro y hy
        obtain ⟨hy1, hy2⟩ := Finset.mem_erase.mp hy
        obtain ⟨hy3, hy4⟩ := Finset.mem_erase.mp hy2
        refine Finset.mem_erase.mpr ⟨fun h => hy3 ?_, Finset.mem_erase.mpr ⟨fun h => hy1 ?_,
          hs y hy4⟩⟩
        · rw [← hinv y hy4, h, hinv x hx]
        · rw [← h, hinv y hy4]
      have hsub : ∀ y ∈ (s.erase x).erase (f x), y ∈ s := fun y hy =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
      obtain ⟨k, hk⟩ := ih _ (by omega) _ rfl hs' (fun y hy => hinv y (hsub y hy))
        (fun y hy => hne y (hsub y hy))
      exact ⟨k + 1, by omega⟩

lemma even_of_three_pow (m : ℕ) (d : ℚ) (h : (3 : ℚ) ^ m = d ^ 2) : Even m := by
  have hd : d ≠ 0 := by
    rintro rfl
    have : (0 : ℚ) < 3 ^ m := by positivity
    rw [h] at this; norm_num at this
  have hv := congrArg (padicValRat 3) h
  rw [padicValRat.pow, padicValRat.pow] at hv
  have h3 : padicValRat 3 (3 : ℚ) = 1 := by
    have := padicValRat.self (p := 3) (by norm_num)
    simpa using this
  rw [h3] at hv
  push_cast at hv
  exact ⟨(padicValRat 3 d).toNat, by omega⟩

end CountAux

open CountAux in
/-- the counting lemma -/
theorem a6_count {I : Type*} [Fintype I] [DecidableEq I] (ν : I → ℚ)
    (hν : ∀ i, ν i = 1 ∨ ν i = 2)
    (φ : Matrix I I ℚ) (lam : I → ℚ) (hlam : ∀ i, lam i = 0 ∨ lam i = 2)
    (h1 : ∀ i k, ν k * φ k i = ν i * φ i k) (h1' : ∀ i, φ i i = 0)
    (h2 : ∀ i k, i ≠ k → φ i k * φ k i = 0 ∨ φ i k * φ k i = 2 ∨ φ i k * φ k i = 4)
    (h3 : φ * φ = Matrix.diagonal (fun i => 6 - 2 * lam i)) :
    Even (Finset.univ.filter (fun i => ν i = 2 ∧ lam i = 0)).card := by
  have hν0 : ∀ i, ν i ≠ 0 := fun i => by rcases hν i with h | h <;> rw [h] <;> norm_num
  have hsw : ∀ i l, φ l i = ν i * φ i l / ν l := fun i l => by
    rw [eq_div_iff (hν0 l)]; linarith [h1 i l]
  have hnz : ∀ i l, φ i l ≠ 0 → φ l i ≠ 0 := fun i l h => by
    rw [hsw i l]; exact div_ne_zero (mul_ne_zero (hν0 i) h) (hν0 l)
  have hne_of : ∀ i l, φ i l ≠ 0 → i ≠ l := fun i l h hil => by rw [hil, h1'] at h; exact h rfl
  -- the products `φ_il φ_li`
  have hsame : ∀ i l, ν l = ν i → φ i l ≠ 0 → φ i l * φ l i = 4 := by
    intro i l hk h
    have hp : φ i l * φ l i = φ i l ^ 2 := by
      rw [hsw i l, hk, mul_div_cancel_left₀ _ (hν0 i), sq]
    rcases h2 i l (hne_of i l h) with h0 | h0 | h0
    · rw [hp] at h0; exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0) h
    · rw [hp] at h0; exact absurd h0 (by simpa using sq_ne_two_pow_odd (φ i l) 0)
    · exact h0
  have hmixed : ∀ i l, ν l ≠ ν i → φ i l ≠ 0 → φ i l * φ l i = 2 := by
    intro i l hk h
    have hp : φ i l * φ l i = ν i * φ i l ^ 2 / ν l := by rw [hsw i l]; ring
    rcases h2 i l (hne_of i l h) with h0 | h0 | h0
    · rw [hp] at h0
      have : φ i l ^ 2 = 0 := by
        rcases div_eq_zero_iff.mp h0 with h0 | h0
        · exact (mul_eq_zero.mp h0).resolve_left (hν0 i)
        · exact absurd h0 (hν0 l)
      exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this) h
    · exact h0
    · exfalso
      rw [hp] at h0
      rcases hν i with hi | hi <;> rcases hν l with hl | hl <;> rw [hi, hl] at hk h0
      · exact hk rfl
      · exact sq_ne_two_pow_odd (φ i l) 1 (by norm_num at h0 ⊢; linarith)
      · exact sq_ne_two_pow_odd (φ i l) 0 (by norm_num at h0 ⊢; linarith)
      · exact hk rfl
  -- `p` and `q`
  set p : I → ℕ := fun i => (univ.filter (fun l => ν l = ν i ∧ φ i l ≠ 0)).card with hpdef
  set q : I → ℕ := fun i => (univ.filter (fun l => ν l ≠ ν i ∧ φ i l ≠ 0)).card with hqdef
  have hdiag : ∀ i, (4 * p i + 2 * q i : ℚ) = 6 - 2 * lam i := by
    intro i
    have h := congrFun (congrFun h3 i) i
    rw [mul_apply, diagonal_apply_eq] at h
    rw [← h]
    have hpt : ∀ l, φ i l * φ l i = (if ν l = ν i ∧ φ i l ≠ 0 then 4 else 0) +
        (if ν l ≠ ν i ∧ φ i l ≠ 0 then 2 else 0) := by
      intro l
      by_cases hil : φ i l = 0
      · simp [hil]
      · by_cases hk : ν l = ν i
        · simp [hk, hil, hsame i l hk hil]
        · simp [hk, hil, hmixed i l hk hil]
    rw [Finset.sum_congr rfl (fun l _ => hpt l), Finset.sum_add_distrib, Finset.sum_ite,
      Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const_zero, add_zero, add_zero,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hpq : ∀ i, p i ≤ 1 ∧ (q i = 1 ∨ q i = 3) ∧ (lam i = 0 ↔ (q i = 3 ∨ p i = 1)) ∧
      (q i = 3 → p i = 0) := by
    intro i
    have h := hdiag i
    rcases hlam i with hl | hl <;> rw [hl] at h
    · have h' : 2 * p i + q i = 3 := by exact_mod_cast (by linarith : (2 * p i + q i : ℚ) = 3)
      refine ⟨by omega, by omega, ⟨fun _ => by omega, fun _ => hl⟩, fun _ => by omega⟩
    · have h' : 2 * p i + q i = 1 := by exact_mod_cast (by linarith : (2 * p i + q i : ℚ) = 1)
      refine ⟨by omega, by omega, ⟨fun h0 => by rw [h0] at hl; norm_num at hl, fun _ => by omega⟩,
        fun _ => by omega⟩
  -- no index has two neighbours of its own kind
  have hnotwo : ∀ l k k', k ≠ k' → ν k = ν l → ν k' = ν l → φ l k ≠ 0 → φ l k' ≠ 0 → False := by
    intro l k k' hkk' hk hk' h h'
    have hsub : ({k, k'} : Finset I) ⊆ univ.filter (fun m => ν m = ν l ∧ φ l m ≠ 0) := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, h⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk', h'⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hkk'] at this
    have := (hpq l).1
    simp only [hpdef] at this
    omega
  -- the second kind with `p = 1` has an even number of elements
  set K2 : Finset I := univ.filter (fun i => ν i = 2) with hK2
  set K1 : Finset I := univ.filter (fun i => ν i = 1) with hK1
  have hK12 : ∀ i, i ∈ K1 ∨ i ∈ K2 := fun i => by
    rcases hν i with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hA1 : Even (K2.filter (fun i => p i = 1)).card := by
    have hex : ∀ i ∈ K2.filter (fun i => p i = 1), ∃ l, ν l = ν i ∧ φ i l ≠ 0 := by
      intro i hi
      have h1i := (Finset.mem_filter.mp hi).2
      obtain ⟨l, hl⟩ := Finset.card_pos.mp (by simp only [hpdef] at h1i; omega :
        0 < (univ.filter (fun l => ν l = ν i ∧ φ i l ≠ 0)).card)
      exact ⟨l, (Finset.mem_filter.mp hl).2⟩
    classical
    let f : I → I := fun i => if h : ∃ l, ν l = ν i ∧ φ i l ≠ 0 then h.choose else i
    have hf : ∀ i ∈ K2.filter (fun i => p i = 1), ν (f i) = ν i ∧ φ i (f i) ≠ 0 := by
      intro i hi
      simp only [f, dif_pos (hex i hi)]
      exact (hex i hi).choose_spec
    have huniq : ∀ i l, ν l = ν i → φ i l ≠ 0 → ∀ l', ν l' = ν i → φ i l' ≠ 0 → l = l' := by
      intro i l hl h l' hl' h'
      by_contra hne
      exact hnotwo i l l' hne hl hl' h h'
    refine even_card_of_invol f _ _ rfl (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
    · obtain ⟨hk, hφ⟩ := hf i hi
      have hiK := (Finset.mem_filter.mp hi).1
      have hν2 : ν i = 2 := (Finset.mem_filter.mp hiK).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hk, hν2]⟩, ?_⟩
      -- `f i` has the neighbour `i` of its kind, and no other
      have hφ' : φ (f i) i ≠ 0 := hnz _ _ hφ
      have : (univ.filter (fun l => ν l = ν (f i) ∧ φ (f i) l ≠ 0)) = {i} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hm, hm'⟩
          exact huniq (f i) m hm hm' i hk.symm hφ'
        · rintro rfl; exact ⟨hk.symm, hφ'⟩
      simp only [hpdef]
      rw [this, Finset.card_singleton]
    · obtain ⟨hk, hφ⟩ := hf i hi
      have hφ' : φ (f i) i ≠ 0 := hnz _ _ hφ
      have hex' : ∃ l, ν l = ν (f i) ∧ φ (f i) l ≠ 0 := ⟨i, hk.symm, hφ'⟩
      simp only [f, dif_pos hex']
      have hs := hex'.choose_spec
      exact huniq (f i) _ hs.1 hs.2 i hk.symm hφ'
    · obtain ⟨-, hφ⟩ := hf i hi
      exact (hne_of i (f i) hφ).symm
  -- the matrix `Θ`
  have hK1ν : ∀ k ∈ K1, ν k = 1 := fun k hk => (Finset.mem_filter.mp hk).2
  have hK2ν : ∀ i ∈ K2, ν i = 2 := fun i hi => (Finset.mem_filter.mp hi).2
  have hsq4 : ∀ k i, ν k = 1 → ν i = 2 → φ k i ≠ 0 → φ k i * φ k i = 4 := by
    intro k i hk hi h
    have := hmixed k i (by rw [hk, hi]; norm_num) h
    rw [hsw k i, hk, hi] at this
    linarith
  have hK2c : univ.filter (fun l => ¬ ν l = 1) = K2 := by
    ext l
    simp only [hK2, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hν l with h | h <;> simp [h]
  have hsplit : ∀ g : I → ℚ, ∑ l, g l = ∑ l ∈ K1, g l + ∑ l ∈ K2, g l := by
    intro g
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun l => ν l = 1), hK2c]
  have horow : ∀ k ∈ K1, ∀ k' ∈ K1, k ≠ k' → ∑ i ∈ K2, φ k i * φ k' i = 0 := by
    intro k hk k' hk' hkk'
    have h := congrFun (congrFun h3 k) k'
    rw [mul_apply, diagonal_apply_ne _ hkk', hsplit] at h
    have hz1 : ∑ l ∈ K1, φ k l * φ l k' = 0 := Finset.sum_eq_zero (fun l hl => by
      by_contra hne
      exact hnotwo l k k' hkk' (by rw [hK1ν k hk, hK1ν l hl]) (by rw [hK1ν k' hk', hK1ν l hl])
        (hnz k l (left_ne_zero_of_mul hne)) (right_ne_zero_of_mul hne))
    rw [hz1, zero_add] at h
    have e : ∑ l ∈ K2, φ k l * φ l k' = ∑ l ∈ K2, (1 / 2) * (φ k l * φ k' l) :=
      Finset.sum_congr rfl (fun l hl => by rw [hsw k' l, hK1ν k' hk', hK2ν l hl]; ring)
    rw [e, ← Finset.mul_sum] at h
    linarith
  have hocol : ∀ i ∈ K2, ∀ i' ∈ K2, i ≠ i' → ∑ k ∈ K1, φ k i * φ k i' = 0 := by
    intro i hi i' hi' hii'
    have h := congrFun (congrFun h3 i) i'
    rw [mul_apply, diagonal_apply_ne _ hii', hsplit] at h
    have hz2 : ∑ l ∈ K2, φ i l * φ l i' = 0 := Finset.sum_eq_zero (fun l hl => by
      by_contra hne
      exact hnotwo l i i' hii' (by rw [hK2ν i hi, hK2ν l hl]) (by rw [hK2ν i' hi', hK2ν l hl])
        (hnz i l (left_ne_zero_of_mul hne)) (right_ne_zero_of_mul hne))
    rw [hz2, add_zero] at h
    have e : ∑ l ∈ K1, φ i l * φ l i' = ∑ l ∈ K1, (1 / 2) * (φ l i * φ l i') :=
      Finset.sum_congr rfl (fun l hl => by rw [hsw l i, hK1ν l hl, hK2ν i hi]; ring)
    rw [e, ← Finset.mul_sum] at h
    linarith
  have hqrow : ∀ k ∈ K1, q k = (K2.filter (fun i => φ k i ≠ 0)).card := by
    intro k hk
    simp only [hqdef]
    congr 1
    ext l
    simp only [hK2, Finset.mem_filter, Finset.mem_univ, true_and, hK1ν k hk]
    rcases hν l with h | h <;> simp [h]
  have hqcol : ∀ i ∈ K2, q i = (K1.filter (fun k => φ k i ≠ 0)).card := by
    intro i hi
    simp only [hqdef]
    congr 1
    ext l
    simp only [hK1, Finset.mem_filter, Finset.mem_univ, true_and, hK2ν i hi]
    constructor
    · rintro ⟨h1, h2⟩
      rcases hν l with h | h
      · exact ⟨h, hnz i l h2⟩
      · exact absurd h h1
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1]; norm_num, hnz l i h2⟩
  have hnrow : ∀ k ∈ K1, ∑ i ∈ K2, φ k i * φ k i = 4 * q k := by
    intro k hk
    rw [hqrow k hk]
    rw [show ∑ i ∈ K2, φ k i * φ k i = ∑ i ∈ K2, (if φ k i ≠ 0 then (4 : ℚ) else 0) from
      Finset.sum_congr rfl (fun i hi => by
        by_cases h : φ k i = 0
        · simp [h]
        · rw [if_pos h, hsq4 k i (hK1ν k hk) (hK2ν i hi) h])]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  have hncol : ∀ i ∈ K2, ∑ k ∈ K1, φ k i * φ k i = 4 * q i := by
    intro i hi
    rw [hqcol i hi]
    rw [show ∑ k ∈ K1, φ k i * φ k i = ∑ k ∈ K1, (if φ k i ≠ 0 then (4 : ℚ) else 0) from
      Finset.sum_congr rfl (fun k hk => by
        by_cases h : φ k i = 0
        · simp [h]
        · rw [if_pos h, hsq4 k i (hK1ν k hk) (hK2ν i hi) h])]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  have hq0 : ∀ i, (q i : ℚ) ≠ 0 := fun i => by
    rcases (hpq i).2.1 with h | h <;> rw [h] <;> norm_num
  let Θ : Matrix K1 K2 ℚ := Matrix.of fun k i => φ k i / 2
  have hΘΘt : Θ * Θᵀ = diagonal (fun k : K1 => (q k : ℚ)) := by
    ext k k'
    rw [mul_apply]
    simp only [Θ, transpose_apply, of_apply]
    rw [show (∑ x : K2, φ k x / 2 * (φ k' x / 2)) = ∑ i ∈ K2, φ k i / 2 * (φ k' i / 2) from
      Finset.sum_coe_sort K2 (fun i => φ k i / 2 * (φ k' i / 2))]
    by_cases hkk : k = k'
    · subst hkk
      rw [diagonal_apply_eq]
      have hn := hnrow k k.2
      rw [show ∑ i ∈ K2, φ k i / 2 * (φ k i / 2) = (1 / 4) * ∑ i ∈ K2, φ k i * φ k i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring), hn]
      ring
    · rw [diagonal_apply_ne _ hkk]
      have := horow k k.2 k' k'.2 (fun h => hkk (Subtype.ext h))
      have e : ∑ i ∈ K2, φ k i / 2 * (φ k' i / 2) = (1 / 4) * ∑ i ∈ K2, φ k i * φ k' i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [e, this, mul_zero]
  have hΘtΘ : Θᵀ * Θ = diagonal (fun i : K2 => (q i : ℚ)) := by
    ext i i'
    rw [mul_apply]
    simp only [Θ, transpose_apply, of_apply]
    rw [show (∑ x : K1, φ x i / 2 * (φ x i' / 2)) = ∑ k ∈ K1, φ k i / 2 * (φ k i' / 2) from
      Finset.sum_coe_sort K1 (fun k => φ k i / 2 * (φ k i' / 2))]
    by_cases hii : i = i'
    · subst hii
      rw [diagonal_apply_eq]
      have hn := hncol i i.2
      rw [show ∑ k ∈ K1, φ k i / 2 * (φ k i / 2) = (1 / 4) * ∑ k ∈ K1, φ k i * φ k i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring), hn]
      ring
    · rw [diagonal_apply_ne _ hii]
      have := hocol i i.2 i' i'.2 (fun h => hii (Subtype.ext h))
      have e : ∑ k ∈ K1, φ k i / 2 * (φ k i' / 2) = (1 / 4) * ∑ k ∈ K1, φ k i * φ k i' := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [e, this, mul_zero]
  -- `Θ` is square
  have hle1 : Fintype.card K1 ≤ Fintype.card K2 := by
    have hinj : Function.Injective (Matrix.toLin' Θᵀ) := by
      intro x y hxy
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply] at hxy
      have h := congrArg (fun z => Θ *ᵥ z) hxy
      simp only [mulVec_mulVec, hΘΘt] at h
      funext k
      have hk := congrFun h k
      rw [mulVec_diagonal, mulVec_diagonal] at hk
      exact mul_left_cancel₀ (hq0 k) hk
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simpa using this
  have hle2 : Fintype.card K2 ≤ Fintype.card K1 := by
    have hinj : Function.Injective (Matrix.toLin' Θ) := by
      intro x y hxy
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply] at hxy
      have h := congrArg (fun z => Θᵀ *ᵥ z) hxy
      simp only [mulVec_mulVec, hΘtΘ] at h
      funext i
      have hi := congrFun h i
      rw [mulVec_diagonal, mulVec_diagonal] at hi
      exact mul_left_cancel₀ (hq0 i) hi
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simpa using this
  let e : K1 ≃ K2 := Fintype.equivOfCardEq (le_antisymm hle1 hle2)
  let Θs : Matrix K1 K1 ℚ := Θ.submatrix id e
  have hdet : Θs.det ^ 2 = ∏ i ∈ K2, (q i : ℚ) := by
    have h1 : Θsᵀ * Θs = (Θᵀ * Θ).submatrix e e := by
      ext a b; simp [Θs, mul_apply, submatrix_apply, transpose_apply]
    have h2 := congrArg det h1
    rw [det_mul, det_transpose, hΘtΘ, submatrix_diagonal_equiv, det_diagonal] at h2
    rw [sq, h2]
    exact (Equiv.prod_comp e (fun i : K2 => (q i : ℚ))).trans
      (Finset.prod_coe_sort K2 (fun i => (q i : ℚ)))
  have hprod : ∏ i ∈ K2, (q i : ℚ) = 3 ^ (K2.filter (fun i => q i = 3)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rcases (hpq i).2.1 with h | h <;> simp [h]
  have hA3 : Even (K2.filter (fun i => q i = 3)).card :=
    even_of_three_pow _ Θs.det (by rw [hdet, hprod])
  -- the count
  have hA : univ.filter (fun i => ν i = 2 ∧ lam i = 0) =
      K2.filter (fun i => q i = 3) ∪ K2.filter (fun i => p i = 1) := by
    ext i
    simp only [hK2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [(hpq i).2.2.1]
    tauto
  have hdisj : Disjoint (K2.filter (fun i => q i = 3)) (K2.filter (fun i => p i = 1)) := by
    rw [Finset.disjoint_filter]
    intro i _ h3 h1
    rw [(hpq i).2.2.2 h3] at h1
    exact absurd h1 (by norm_num)
  rw [hA, Finset.card_union_of_disjoint hdisj]
  exact hA3.add hA1

end ODs
