import OD4.Full.ArrayDesign
import Mathlib.Data.ZMod.Basic

/-!
# Designs in layers

`G` is the cyclic group of order `k`, written as `ZMod k`; `X e` is its element number `e` in the group ring. The four
elements for the array are
`z_a = (1+i) h_a + (β_a + i β_a*) + (ω_a - i ω_a*)`,
where `h_a` is an integer, `β_a` has the exponents `1, ..., r` and `ω_a` has the exponents `r+1, ..., r+m`. The first two parts
are the inner half design, the last part is the outer half design. `layers` is the design that belongs to an inner and an
outer half design, for every `k ≥ 2(r+m)+1`.
-/

open Matrix OD3.Statement AddMonoidAlgebra

namespace OD4.Full

/-! ## The norm of a sum of an inner and an outer element -/

lemma layer_norm {R : Type*} [CommRing R] (σ : R →+* R) (hσ : ∀ w, σ (σ w) = w) (ι : R) (hι : ι * ι = -1)
    (hs : σ ι = -ι) (h β ω : R) (hh : σ h = h) :
    ((1 + ι) * h + (β + ι * σ β) + (ω - ι * σ ω)) * σ ((1 + ι) * h + (β + ι * σ β) + (ω - ι * σ ω)) =
      2 * (h * h) + 2 * (β * σ β) + 2 * (ω * σ ω) + 2 * (1 - ι) * (h * β) + 2 * (1 + ι) * σ (h * β) -
        ι * (β * β) + ι * σ (β * β) + ι * (ω * ω) - ι * σ (ω * ω) := by
  simp only [map_add, map_sub, map_mul, map_one, hσ, hs, hh]
  linear_combination (-(h + σ β - σ ω) * (h + β - ω)) * hι

lemma layer_norm_sum {R : Type*} [CommRing R] (σ : R →+* R) (hσ : ∀ w, σ (σ w) = w) (ι : R)
    (hι : ι * ι = -1) (hs : σ ι = -ι) (h β ω : Fin 4 → R) (hh : ∀ a, σ (h a) = h a) (N : R)
    (e1 : ∑ a, β a * β a = 0) (e2 : ∑ a, h a * β a = 0) (e3 : ∑ a, ω a * ω a = 0)
    (e4 : 2 * ∑ a, h a * h a + 2 * ∑ a, β a * σ (β a) + 2 * ∑ a, ω a * σ (ω a) = N) :
    ∑ a, ((1 + ι) * h a + (β a + ι * σ (β a)) + (ω a - ι * σ (ω a))) *
      σ ((1 + ι) * h a + (β a + ι * σ (β a)) + (ω a - ι * σ (ω a))) = N := by
  have g1 := congrArg σ e1
  have g2 := congrArg σ e2
  have g3 := congrArg σ e3
  rw [map_zero, map_sum] at g1 g2 g3
  rw [Finset.sum_congr rfl fun a _ => layer_norm σ hσ ι hι hs (h a) (β a) (ω a) (hh a), ← e4]
  simp only [Fin.sum_univ_four] at e1 e2 e3 g1 g2 g3 ⊢
  linear_combination 2 * (1 - ι) * e2 + 2 * (1 + ι) * g2 - ι * e1 + ι * g1 + ι * e3 - ι * g3

/-! ## Coordinates -/

section Coord

variable {u : ℕ}

/-- both coordinates of the Gaussian integer `c x` are `0` or plus or minus a variable -/
def IsC (c : (Fin u → ℤ) → GaussianInt) : Prop := ∀ e, IsCoord fun x => part e (c x)

lemma IsCoord.neg {y : (Fin u → ℤ) → ℤ} (h : IsCoord y) : IsCoord fun x => -y x := by
  rcases h with h | ⟨p, h | h⟩
  · exact Or.inl fun x => by simp [h]
  · exact Or.inr ⟨p, Or.inr fun x => by simp [h]⟩
  · exact Or.inr ⟨p, Or.inl fun x => by simp [h]⟩

lemma isCoord_var (p : Fin u) : IsCoord fun x : Fin u → ℤ => x p := Or.inr ⟨p, Or.inl fun _ => rfl⟩

lemma isC_mk {y y' : (Fin u → ℤ) → ℤ} (h : IsCoord y) (h' : IsCoord y') : IsC fun x => ⟨y x, y' x⟩ := by
  intro e
  fin_cases e
  · exact h
  · exact h'

lemma IsC.re {c : (Fin u → ℤ) → GaussianInt} (h : IsC c) : IsCoord fun x => (c x).re := h 0

lemma IsC.im {c : (Fin u → ℤ) → GaussianInt} (h : IsC c) : IsCoord fun x => (c x).im := h 1

lemma IsC.star {c : (Fin u → ℤ) → GaussianInt} (h : IsC c) : IsC fun x => star (c x) :=
  isC_mk h.re h.im.neg

lemma IsC.neg {c : (Fin u → ℤ) → GaussianInt} (h : IsC c) : IsC fun x => -c x := isC_mk h.re.neg h.im.neg

lemma IsC.quarter {c : (Fin u → ℤ) → GaussianInt} (h : IsC c) {ε : GaussianInt} (hε : IsQuarter ε) :
    IsC fun x => ε * c x := by
  have hI : IsC fun x => (⟨0, 1⟩ : GaussianInt) * c x := by
    have h1 := isC_mk h.im.neg h.re
    have h2 : (fun x => (⟨0, 1⟩ : GaussianInt) * c x) = fun x => ⟨-(c x).im, (c x).re⟩ := by
      funext x
      ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
    rw [h2]; exact h1
  rcases hε with rfl | rfl | rfl | rfl
  · simpa only [one_mul] using h
  · simpa only [neg_mul, one_mul] using h.neg
  · exact hI
  · have h2 : (fun x => (⟨0, -1⟩ : GaussianInt) * c x) = fun x => -((⟨0, 1⟩ : GaussianInt) * c x) := by
      funext x
      ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
    rw [h2]; exact hI.neg

/-- An element with different exponents has the coordinates of its coefficients. -/
lemma isC_sum {G : Type} [AddCommGroup G] {I : Type*} [Fintype I] (pos : I → G)
    (hpos : Function.Injective pos) (F : I → (Fin u → ℤ) → GaussianInt) (hF : ∀ i, IsC (F i)) (g : G) :
    IsC fun x => (∑ i, (single (pos i) (F i x) : GR G)).coeff g := by
  classical
  have h1 : ∀ x, (∑ i, (single (pos i) (F i x) : GR G)).coeff g = ∑ i, if pos i = g then F i x else 0 := by
    intro x
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_single, Finsupp.single_apply]
  simp only [h1]
  by_cases hg : ∃ i, pos i = g
  · obtain ⟨i, rfl⟩ := hg
    have h2 : ∀ x, (∑ j, if pos j = pos i then F j x else 0) = F i x := by
      intro x
      rw [Finset.sum_eq_single i, if_pos rfl]
      · intro j _ hj; rw [if_neg (fun e => hj (hpos e))]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [h2]
    exact hF i
  · have h2 : ∀ x, (∑ j, if pos j = g then F j x else 0) = 0 := by
      intro x
      exact Finset.sum_eq_zero fun j _ => if_neg fun e => hg ⟨j, e⟩
    simp only [h2]
    intro e
    exact Or.inl fun x => by unfold part; split_ifs <;> rfl

end Coord

/-! ## The exponents -/

section Layers

variable {k : ℕ}

/-- the Gaussian integers in the group ring -/
noncomputable def CC : GaussianInt →+* GR (ZMod k) := singleZeroRingHom

/-- the powers of the generator -/
noncomputable def X (e : ℤ) : GR (ZMod k) := single (e : ZMod k) 1

/-- the imaginary unit -/
def I4 : GaussianInt := ⟨0, 1⟩

lemma CC_def (c : GaussianInt) : (CC c : GR (ZMod k)) = single 0 c := rfl

lemma single_eq (e : ℤ) (c : GaussianInt) : (single (e : ZMod k) c : GR (ZMod k)) = CC c * X e := by
  rw [CC_def, X, single_mul_single, zero_add, mul_one]

lemma X_add (e f : ℤ) : (X (e + f) : GR (ZMod k)) = X e * X f := by
  unfold X
  rw [single_mul_single, mul_one]
  push_cast
  rfl

lemma X_zero : (X 0 : GR (ZMod k)) = 1 := by
  unfold X
  rw [AddMonoidAlgebra.one_def, Int.cast_zero]

lemma X_mul_neg (e : ℤ) : (X e * X (-e) : GR (ZMod k)) = 1 := by
  rw [← X_add, add_neg_cancel, X_zero]

lemma sig_X (e : ℤ) : sig (X e : GR (ZMod k)) = X (-e) := by
  unfold X
  rw [sig_single, star_one]
  push_cast
  rfl

lemma sig_CC (c : GaussianInt) : sig (CC c : GR (ZMod k)) = CC (star c) := by
  rw [CC_def, CC_def, sig_single, neg_zero]

lemma CC_I4 : (CC I4 * CC I4 : GR (ZMod k)) = -1 := by
  rw [← map_mul, ← map_one CC, ← map_neg]
  congr 1

lemma sig_I4 : sig (CC I4 : GR (ZMod k)) = -CC I4 := by
  rw [sig_CC, ← map_neg]
  congr 1

/-- the element `c_0 x^(p+1) + ... + c_(m-1) x^(p+m)` -/
noncomputable def poly (p m : ℕ) (c : ℕ → GaussianInt) : GR (ZMod k) :=
  ∑ j ∈ Finset.range m, single (((p + 1 + j : ℕ) : ℤ) : ZMod k) (c j)

lemma sig_poly (p m : ℕ) (c : ℕ → GaussianInt) : sig (poly p m c : GR (ZMod k)) =
    ∑ j ∈ Finset.range m, single ((-((p + 1 + j : ℕ) : ℤ) : ℤ) : ZMod k) (star (c j)) := by
  unfold poly
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sig_single, Int.cast_neg]

/-- the index set of the exponents: `0`, `±1, ..., ±r`, `±(r+1), ..., ±(r+m)` -/
abbrev LI (r m : ℕ) := Unit ⊕ (Fin r ⊕ Fin r) ⊕ (Fin m ⊕ Fin m)

/-- the exponents -/
def lv (r m : ℕ) : LI r m → ℤ := Sum.elim (fun _ => 0) (Sum.elim
  (Sum.elim (fun j => ((0 + 1 + j : ℕ) : ℤ)) (fun j => -((0 + 1 + j : ℕ) : ℤ)))
  (Sum.elim (fun j => ((r + 1 + j : ℕ) : ℤ)) (fun j => -((r + 1 + j : ℕ) : ℤ))))

/-- the coefficients -/
def lF (r m : ℕ) (h : ℤ) (b w : ℕ → GaussianInt) : LI r m → GaussianInt := Sum.elim (fun _ => ⟨h, h⟩)
  (Sum.elim (Sum.elim (fun j => b j) (fun j => I4 * star (b j)))
    (Sum.elim (fun j => w j) (fun j => -(I4 * star (w j)))))

lemma lv_le (r m : ℕ) (i : LI r m) : |lv r m i| ≤ (r + m : ℕ) := by
  rcases i with _ | (j | j) | (j | j) <;> simp only [lv, Sum.elim_inl, Sum.elim_inr] <;> rw [abs_le] <;>
    constructor <;> omega

lemma lv_inj (r m : ℕ) : Function.Injective (lv r m) := by
  intro i j h3
  rcases i with _ | (i | i) | (i | i) <;> rcases j with _ | (j | j) | (j | j) <;>
    simp only [lv, Sum.elim_inl, Sum.elim_inr] at h3 <;>
    first
      | rfl
      | (exfalso; have := i.2; have := j.2; omega)
      | (exfalso; have := i.2; omega)
      | (exfalso; have := j.2; omega)
      | (have h5 : i = j := Fin.ext (by omega)
         rw [h5])

/-- The exponents are different modulo `k`. -/
lemma lv_inj_mod (r m : ℕ) (hk : 2 * (r + m) + 1 ≤ k) :
    Function.Injective fun i => (lv r m i : ZMod k) := by
  intro i j hij
  have h1 : (k : ℤ) ∣ lv r m j - lv r m i := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hij
  have h2 : lv r m j - lv r m i = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd h1 ?_
    have h3 := abs_le.1 (lv_le r m i)
    have h4 := abs_le.1 (lv_le r m j)
    rw [abs_lt]
    constructor <;> omega
  exact lv_inj r m (by omega)

/-- The element with these exponents and coefficients in the form of the text. -/
lemma layer_sum (r m : ℕ) (h : ℤ) (b w : ℕ → GaussianInt) :
    (∑ i, single ((lv r m i : ℤ) : ZMod k) (lF r m h b w i) : GR (ZMod k)) =
      (1 + CC I4) * CC (h : GaussianInt) + (poly 0 r b + CC I4 * sig (poly 0 r b)) +
        (poly r m w - CC I4 * sig (poly r m w)) := by
  have hc : (single ((0 : ℤ) : ZMod k) (⟨h, h⟩ : GaussianInt) : GR (ZMod k)) =
      (1 + CC I4) * CC (h : GaussianInt) := by
    rw [Int.cast_zero, ← CC_def, ← map_one CC, ← map_add, ← map_mul]
    congr 1
    ext <;> simp [I4, Zsqrtd.re_mul, Zsqrtd.im_mul]
  have hm : ∀ (e : ℤ) (c : GaussianInt),
      (single (e : ZMod k) (I4 * c) : GR (ZMod k)) = CC I4 * single (e : ZMod k) c := by
    intro e c
    rw [single_eq, single_eq, map_mul, mul_assoc]
  have hn : ∀ (e : ℤ) (c : GaussianInt),
      (single (e : ZMod k) (-c) : GR (ZMod k)) = -single (e : ZMod k) c := by
    intro e c
    rw [single_eq, single_eq, map_neg, neg_mul]
  rw [sig_poly, sig_poly]
  unfold poly
  simp only [lF, lv, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl,
    Sum.elim_inr]
  rw [hc, Finset.mul_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp only [hm, hn, Finset.sum_neg_distrib]
  ring

/-- **Layers.** Data of an inner half design (`h`, `b`) of width `2r+1` and of an outer half design (`w`) of width `m` give a
design of order `8k` for every `k ≥ 2(r+m)+1`. -/
theorem layers (r m : ℕ) (hk : 2 * (r + m) + 1 ≤ k) {u : ℕ} (s : Fin u → ℕ) (h : Fin 4 → (Fin u → ℤ) → ℤ)
    (b w : Fin 4 → ℕ → (Fin u → ℤ) → GaussianInt) (hh : ∀ a, IsCoord (h a)) (hb : ∀ a, ∀ j < r, IsC (b a j))
    (hw : ∀ a, ∀ j < m, IsC (w a j))
    (e1 : ∀ x, ∑ a, (poly 0 r fun j => b a j x) * (poly 0 r fun j => b a j x) = (0 : GR (ZMod k)))
    (e2 : ∀ x, ∑ a, CC (h a x : GaussianInt) * (poly 0 r fun j => b a j x) = (0 : GR (ZMod k)))
    (e3 : ∀ x, ∑ a, (poly r m fun j => w a j x) * (poly r m fun j => w a j x) = (0 : GR (ZMod k)))
    (e4 : ∀ x, 2 * ∑ a, CC (h a x : GaussianInt) * CC (h a x : GaussianInt) +
      2 * ∑ a, (poly 0 r fun j => b a j x) * sig (poly 0 r fun j => b a j x) +
      2 * ∑ a, (poly r m fun j => w a j x) * sig (poly r m fun j => w a j x) =
        (CC ((∑ j, (s j : ℤ) * x j ^ 2 : ℤ) : GaussianInt) : GR (ZMod k))) :
    HasOD (8 * k) s := by
  classical
  haveI : NeZero k := ⟨by omega⟩
  have hI : IsQuarter I4 := Or.inr (Or.inr (Or.inl rfl))
  have hF : ∀ a i, IsC fun x => lF r m (h a x) (fun j => b a j x) (fun j => w a j x) i := by
    rintro a (_ | (j | j) | (j | j))
    · exact isC_mk (hh a) (hh a)
    · exact hb a j j.2
    · exact (hb a j j.2).star.quarter hI
    · exact hw a j j.2
    · exact ((hw a j j.2).star.quarter hI).neg
  obtain ⟨Z, hZ⟩ : ∃ Z : Fin 4 → (Fin u → ℤ) → GR (ZMod k), ∀ a x, Z a x =
      ∑ i, single ((lv r m i : ℤ) : ZMod k) (lF r m (h a x) (fun j => b a j x) (fun j => w a j x) i) :=
    ⟨_, fun _ _ => rfl⟩
  have hC : ∀ a g, IsC fun x => (Z a x).coeff g := by
    intro a g
    simp only [hZ]
    exact isC_sum _ (lv_inj_mod r m hk) _ (hF a) g
  have h1 : ∀ x, ∑ a, Z a x * sig (Z a x) =
      (CC ((∑ j, (s j : ℤ) * x j ^ 2 : ℤ) : GaussianInt) : GR (ZMod k)) := by
    intro x
    have h2 : ∀ a, Z a x = _ := fun a => (hZ a x).trans (layer_sum r m (h a x) _ _)
    have h3 := layer_norm_sum sig sig_sig (CC I4 : GR (ZMod k)) CC_I4 sig_I4 (fun a => CC (h a x : GaussianInt))
      (fun a => poly 0 r fun j => b a j x) (fun a => poly r m fun j => w a j x)
      (fun a => by
        have : star ((h a x : ℤ) : GaussianInt) = (h a x : ℤ) := by simp
        rw [sig_CC, this]) _ (e1 x) (e2 x) (e3 x) (e4 x)
    rw [← h3]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h2 a]
  have key := array_exists (G := ZMod k) s (fun a g x => (Z a x).coeff g)
    (fun a g => (hC a g).re) (fun a g => (hC a g).im) ?_
  · rw [ZMod.card] at key
    obtain ⟨M, hM, -⟩ := key
    exact ⟨M, hM⟩
  · intro x g
    have h3 := congrArg (fun y : GR (ZMod k) => y.coeff g) (h1 x)
    simp only [CC_def, coeff_single, Finsupp.single_apply] at h3
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h3
    simp only [coeff_mul_sig] at h3
    rw [h3]
    simp only [eq_comm]

end Layers

end OD4.Full
