import OD4.Cell.F0

/-!
# Lemma F, one orbit: the parts of `B` and `C`

The group is transitive here (`htr`). Then an element of the group is determined by its value at one
coordinate. `Deg g X`: all nonzero entries of `X` are in positions `(g k, k)`. A matrix `X` that
anticommutes with the `A i` is the sum of its parts of different degrees; if `X` is skew with entries
`0, 1, -1`, the parts are skew signed permutation matrices that anticommute with the `A i`
(`decomp`). If moreover `X ^ 2` is a multiple of `1` and there are at most three parts, then the parts
anticommute in pairs (`parts_anti`).
-/

open Matrix Finset ODs

set_option linter.unusedSectionVars false

namespace OD4.Cell

/-- all nonzero entries of `X` are in positions `(g k, k)` -/
def Deg {ι : Type*} (g : Equiv.Perm ι) (X : Matrix ι ι ℤ) : Prop := ∀ j k, X j k ≠ 0 → j = g k

lemma Deg.mul {ι : Type*} [Fintype ι] {g h : Equiv.Perm ι} {X Y : Matrix ι ι ℤ} (hX : Deg g X)
    (hY : Deg h Y) : Deg (g * h) (X * Y) := by
  intro j k hjk
  rw [mul_apply] at hjk
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hjk
  rw [hX j m (left_ne_zero_of_mul hm), hY m k (right_ne_zero_of_mul hm)]
  rfl

lemma Deg.add {ι : Type*} {g : Equiv.Perm ι} {X Y : Matrix ι ι ℤ} (hX : Deg g X)
    (hY : Deg g Y) : Deg g (X + Y) := by
  intro j k hjk
  by_cases h : X j k = 0
  · apply hY
    intro h'
    rw [Matrix.add_apply, h, h', add_zero] at hjk
    exact hjk rfl
  · exact hX j k h

lemma Deg.neg {ι : Type*} {g : Equiv.Perm ι} {X : Matrix ι ι ℤ} (hX : Deg g X) : Deg g (-X) := by
  intro j k hjk
  apply hX
  rwa [neg_apply, neg_ne_zero] at hjk

namespace MList

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} {F : MList ι r}

/-- a skew signed permutation matrix with the permutation `g` that anticommutes with the `A i` -/
structure SPm (F : MList ι r) (g : Equiv.Perm ι) (X : Matrix ι ι ℤ) : Prop where
  ac : F.AC X
  deg : Deg g X
  sk : Xᵀ = -X
  one : ∀ k, X (g k) k = 1 ∨ X (g k) k = -1

lemma deg_mul_apply {g : Equiv.Perm ι} (hg : g ∈ F.GG) {X : Matrix ι ι ℤ} (hX : Deg g X)
    (Y : Matrix ι ι ℤ) (j k : ι) : (X * Y) j k = X j (g j) * Y (g j) k := by
  rw [mul_apply, Finset.sum_eq_single (g j)]
  · intro m _ hm
    have : X j m = 0 := by
      by_contra h
      apply hm
      rw [hX j m h, g_g hg]
    rw [this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma SPm.sq {g : Equiv.Perm ι} (hg : g ∈ F.GG) {X : Matrix ι ι ℤ} (hX : F.SPm g X) :
    X * X = -1 := by
  ext j k
  rw [deg_mul_apply hg hX.deg, neg_apply]
  by_cases hjk : j = k
  · subst hjk
    rw [one_apply_eq, skew_apply hX.sk (g j) j]
    rcases hX.one j with h | h <;> rw [h] <;> norm_num
  · have : X (g j) k = 0 := by
      by_contra h
      exact hjk (g.injective (hX.deg _ _ h))
    rw [this, mul_zero, one_apply_ne hjk, neg_zero]

lemma SPm.ne {g : Equiv.Perm ι} {X : Matrix ι ι ℤ} (hX : F.SPm g X) (k : ι) : X (g k) k ≠ 0 := by
  rcases hX.one k with h | h <;> rw [h] <;> norm_num

/-- the entry of a product of two signed permutation matrices -/
lemma SPm.mul_entry {g h : Equiv.Perm ι} (hg : g ∈ F.GG) {X Y : Matrix ι ι ℤ} (hX : F.SPm g X)
    (hY : F.SPm h Y) (k : ι) : (X * Y) (g (h k)) k = 1 ∨ (X * Y) (g (h k)) k = -1 := by
  rw [deg_mul_apply hg hX.deg, g_g hg]
  rcases hX.one (h k) with h1 | h1 <;> rcases hY.one k with h2 | h2 <;> rw [h1, h2] <;> norm_num

variable (htr : ∀ j k : ι, ∃ g ∈ F.GG, g j = k)

include htr

lemma free {g h : Equiv.Perm ι} (hg : g ∈ F.GG) (hh : h ∈ F.GG) {l : ι} (e : g l = h l) : g = h := by
  ext k
  obtain ⟨t, ht, rfl⟩ := htr l k
  rw [g_comm hg ht, g_comm hh ht, e]

/-- a matrix with a degree that commutes with the `A i` and has one entry `0` in this degree is `0` -/
lemma co_zero {Z : Matrix ι ι ℤ} (hZ : F.CO Z) {g : Equiv.Perm ι} (hg : g ∈ F.GG) (hd : Deg g Z)
    {o : ι} (h0 : Z (g o) o = 0) : Z = 0 := by
  ext j k
  rw [Matrix.zero_apply]
  by_contra h
  obtain ⟨t, ht, rfl⟩ := htr o k
  have h1 := hd _ _ h
  rw [h1, g_comm hg ht] at h
  exact (hZ.inv.g ht _ _).1 h h0

/-- two parts commute or anticommute -/
lemma SPm.pm {g h : Equiv.Perm ι} (hg : g ∈ F.GG) (hh : h ∈ F.GG) {X Y : Matrix ι ι ℤ}
    (hX : F.SPm g X) (hY : F.SPm h Y) (o : ι) : X * Y = Y * X ∨ X * Y = -(Y * X) := by
  have d1 : Deg (g * h) (X * Y) := hX.deg.mul hY.deg
  have d2 : Deg (g * h) (Y * X) := by
    rw [g_mul_comm hg hh]; exact hY.deg.mul hX.deg
  have c1 : F.CO (X * Y) := hX.ac.neg_mul hY.ac
  have c2 : F.CO (Y * X) := hY.ac.neg_mul hX.ac
  have hgh := mul_mem hg hh
  have e1 := hX.mul_entry hg hY o
  have e2 := hY.mul_entry hh hX o
  rw [g_comm hh hg] at e2
  have key : (X * Y) (g (h o)) o = (Y * X) (g (h o)) o ∨
      (X * Y) (g (h o)) o = -(Y * X) (g (h o)) o := by
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rw [e1, e2] <;> norm_num
  rcases key with h1 | h1
  · left
    rw [← sub_eq_zero]
    refine co_zero htr (c1.sub c2) hgh (by rw [sub_eq_add_neg]; exact d1.add d2.neg) (o := o) ?_
    rw [Matrix.sub_apply, Equiv.Perm.mul_apply, h1, sub_self]
  · right
    rw [← sub_eq_zero, sub_neg_eq_add]
    refine co_zero htr (c1.add c2) hgh (d1.add d2) (o := o) ?_
    rw [Matrix.add_apply, Equiv.Perm.mul_apply, h1, neg_add_cancel]

/-- the part of degree `g` of a matrix -/
lemma part_spm {X : Matrix ι ι ℤ} (hX : F.AC X) (hE : Ent X) (hs : Xᵀ = -X) {g : Equiv.Perm ι}
    (hg : g ∈ F.GG) {o : ι} (h0 : X (g o) o ≠ 0) : F.SPm g (mask (fun j k => j = g k) X) := by
  have hP : ∀ j k, j = g k ↔ k = g j := by
    intro j k
    constructor
    · rintro rfl; rw [g_g hg]
    · rintro rfl; rw [g_g hg]
  refine ⟨hX.mask fun i j k => ?_, fun j k h => (mask_ne_zero.1 h).1, mask_skew hs hP, fun k => ?_⟩
  · rw [g_pi hg]
    exact (F.pi_injective i).eq_iff
  · rw [mask_pos (P := fun j k => j = g k) rfl]
    apply ent_cases hE
    obtain ⟨t, ht, rfl⟩ := htr o k
    rw [g_comm hg ht, hX.inv.g ht]
    exact h0

/-- `X` is the sum of its parts -/
lemma decomp {n : ℕ} {X : Matrix ι ι ℤ} (hX : F.AC X) (hE : Ent X) (hs : Xᵀ = -X) (o : ι)
    (hn : (rowS X o).card = n) :
    ∃ (h : Fin n → Equiv.Perm ι) (P : Fin n → Matrix ι ι ℤ), (∀ a, h a ∈ F.GG) ∧
      Function.Injective h ∧ (∀ a, F.SPm (h a) (P a)) ∧ X = ∑ a, P a ∧ ∀ a, X (h a o) o ≠ 0 := by
  let e : rowS X o ≃ Fin n := Finset.equivFinOfCardEq hn
  choose u hu huo using fun a : Fin n => htr o (e.symm a).1
  have hne : ∀ a, X (u a o) o ≠ 0 := by
    intro a
    rw [huo, skew_ne_zero_iff hs]
    exact mem_rowS.1 (e.symm a).2
  have hinj : Function.Injective u := by
    intro a b hab
    apply e.symm.injective
    apply Subtype.ext
    rw [← huo a, ← huo b, hab]
  refine ⟨u, fun a => mask (fun j k => j = u a k) X, hu, hinj,
    fun a => part_spm htr hX hE hs (hu a) (hne a), ?_, hne⟩
  ext j k
  rw [Matrix.sum_apply]
  by_cases h0 : X j k = 0
  · rw [h0]
    symm
    apply Finset.sum_eq_zero
    intro a _
    by_contra h
    exact (mask_ne_zero.1 h).2 h0
  · obtain ⟨t, ht, rfl⟩ := htr o k
    have h1 : X (t j) o ≠ 0 := by
      have := (hX.inv.g ht j (t o)).2 h0
      rwa [g_g ht] at this
    have h2 : t j ∈ rowS X o := mem_rowS.2 ((skew_ne_zero_iff hs _ _).1 h1)
    set a := e ⟨t j, h2⟩ with ha
    have h3 : u a o = t j := by rw [huo, ha, Equiv.symm_apply_apply]
    have h4 : j = u a (t o) := by rw [g_comm (hu a) ht, h3, g_g ht]
    rw [Finset.sum_eq_single a]
    · rw [mask_pos (P := fun j k => j = u a k) h4]
    · intro b _ hb
      apply mask_neg
      intro h5
      apply hb
      apply hinj
      exact free htr (hu b) (hu a) (h5.symm.trans h4)
    · intro h; exact absurd (Finset.mem_univ _) h

/-- the pair of factors is determined by the product, for at most three different elements -/
lemma pair_unique {n : ℕ} (hn : n ≤ 3) {h : Fin n → Equiv.Perm ι} (hG : ∀ a, h a ∈ F.GG)
    (hinj : Function.Injective h) {a b c d : Fin n} (hab : a ≠ b)
    (e : h c * h d = h a * h b) : (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  have hc := fun x y => g_mul_comm (hG x) (hG y)
  by_cases hca : c = a
  · subst hca
    exact Or.inl ⟨rfl, hinj (mul_left_cancel e)⟩
  by_cases hcb : c = b
  · subst hcb
    rw [hc a c] at e
    exact Or.inr ⟨rfl, hinj (mul_left_cancel e)⟩
  exfalso
  by_cases hda : d = a
  · subst hda
    rw [hc c d] at e
    exact hcb (hinj (mul_left_cancel e))
  by_cases hdb : d = b
  · subst hdb
    exact hca (hinj (mul_right_cancel e))
  have hdc : d = c := by
    have := a.2; have := b.2; have := c.2; have := d.2
    have k1 : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
    have k2 : (c : ℕ) ≠ a := fun h => hca (Fin.ext h)
    have k3 : (c : ℕ) ≠ b := fun h => hcb (Fin.ext h)
    have k4 : (d : ℕ) ≠ a := fun h => hda (Fin.ext h)
    have k5 : (d : ℕ) ≠ b := fun h => hdb (Fin.ext h)
    apply Fin.ext
    omega
  rw [hdc, g_mul_self (hG c)] at e
  apply hab
  apply hinj
  have h2 := g_mul_self (hG b)
  rw [← h2] at e
  exact (mul_right_cancel e).symm

/-- the parts of `X` anticommute in pairs if `X ^ 2` is a multiple of `1` and there are at most three
parts -/
lemma parts_anti {n : ℕ} (hn : n ≤ 3) {X : Matrix ι ι ℤ} {c : ℤ}
    (hXX : X * X = c • (1 : Matrix ι ι ℤ)) {h : Fin n → Equiv.Perm ι}
    {P : Fin n → Matrix ι ι ℤ} (hG : ∀ a, h a ∈ F.GG) (hinj : Function.Injective h)
    (hP : ∀ a, F.SPm (h a) (P a)) (hX : X = ∑ a, P a) {a b : Fin n} (hab : a ≠ b) :
    P a * P b = -(P b * P a) := by
  rw [← sub_eq_zero, sub_neg_eq_add]
  ext j k
  rw [Matrix.zero_apply]
  by_contra hne
  have hd : Deg (h a * h b) (P a * P b + P b * P a) := by
    refine ((hP a).deg.mul (hP b).deg).add ?_
    rw [g_mul_comm (hG a) (hG b)]
    exact (hP b).deg.mul (hP a).deg
  have hj := hd j k hne
  have hjk : j ≠ k := by
    intro h1
    have h2 : (h a * h b) k = (1 : Equiv.Perm ι) k := by rw [← hj, h1]; rfl
    have h3 := free htr (mul_mem (hG a) (hG b)) (one_mem _) h2
    apply hab
    apply hinj
    rw [← g_mul_self (hG b)] at h3
    exact mul_right_cancel h3
  apply hne
  have h1 : (X * X) j k = 0 := by
    rw [hXX, Matrix.smul_apply, one_apply_ne hjk, smul_zero]
  have h2 : X * X = ∑ p : Fin n × Fin n, P p.1 * P p.2 := by
    rw [hX, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  rw [h2, Matrix.sum_apply] at h1
  have h3 : ∑ p ∈ ({(a, b), (b, a)} : Finset (Fin n × Fin n)), (P p.1 * P p.2) j k =
      ∑ p : Fin n × Fin n, (P p.1 * P p.2) j k := by
    apply Finset.sum_subset (Finset.subset_univ _)
    rintro ⟨x, y⟩ _ hxy
    by_contra h4
    have h5 := ((hP x).deg.mul (hP y).deg) j k h4
    have h6 := free htr (mul_mem (hG x) (hG y)) (mul_mem (hG a) (hG b)) (h5.symm.trans hj)
    apply hxy
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    exact pair_unique htr hn hG hinj hab h6
  rw [← h3, Finset.sum_pair (by simp [hab])] at h1
  rw [Matrix.add_apply]
  exact h1

end

end MList

end OD4.Cell
