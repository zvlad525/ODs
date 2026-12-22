import OD4.FiveQ.Double
import OD4.Full.Ring

/-!
# The array for four elements of the group ring

For `z = (z_0, z_1, z_2, z_3)` the map `u ↦ o z u` of four elements `u_0, ..., u_3` multiplies the norm `∑ u_c u_c*` by
`∑ z_a z_a*` (`arr_polar` is this identity in its bilinear form). The rows of the design are the coordinates of the images
of the unit vectors.
-/

open Matrix OD3.Statement AddMonoidAlgebra

namespace OD4.Full

section Identity

variable {R : Type*} [CommRing R] (σ : R →+* R)

/-- the array -/
def arr (z u : Fin 4 → R) : Fin 4 → R :=
  ![z 0 * u 0 - z 1 * σ (u 1) - z 2 * σ (u 2) - z 3 * σ (u 3),
    z 1 * σ (u 0) + z 0 * u 1 - σ (z 3) * σ (u 2) + σ (z 2) * σ (u 3),
    z 2 * σ (u 0) + σ (z 3) * σ (u 1) + z 0 * u 2 - σ (z 1) * σ (u 3),
    z 3 * σ (u 0) - σ (z 2) * σ (u 1) + σ (z 1) * σ (u 2) + z 0 * u 3]

/-- the bilinear form that belongs to the norm `∑ z_a z_a*` -/
def nrm (z z' : Fin 4 → R) : R := ∑ a, (z a * σ (z' a) + z' a * σ (z a))

lemma arr_polar (hσ : ∀ w, σ (σ w) = w) (z z' u u' : Fin 4 → R) :
    ∑ r, (arr σ z u r * σ (arr σ z' u' r) + σ (arr σ z u r * σ (arr σ z' u' r)) +
      (arr σ z' u r * σ (arr σ z u' r) + σ (arr σ z' u r * σ (arr σ z u' r)))) =
    nrm σ z z' * nrm σ u u' := by
  simp only [Fin.sum_univ_four, nrm, arr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_add, map_sub, map_mul, hσ]
  ring

end Identity

variable {G : Type} [AddCommGroup G]

/-- the real part of the coefficient of the unit of the group -/
def ct (w : GR G) : ℤ := (w.coeff 0).re

lemma ct_add (v w : GR G) : ct (v + w) = ct v + ct w := by simp [ct]

lemma ct_sig (w : GR G) : ct (sig w) = ct w := by
  unfold ct
  rw [coeff_sig, neg_zero]
  simp

lemma ct_sum {ι : Type*} (s : Finset ι) (f : ι → GR G) : ct (∑ i ∈ s, f i) = ∑ i ∈ s, ct (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ct]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ct_add, ih]

/-- real part and imaginary part -/
def part (e : Fin 2) (c : GaussianInt) : ℤ := if e = 0 then c.re else c.im

/-- the units `1` and `i` -/
def iu (e : Fin 2) : GaussianInt := if e = 0 then 1 else ⟨0, 1⟩

lemma part_sum (a b : GaussianInt) : ∑ e, part e a * part e b = (a * star b).re := by
  simp [Fin.sum_univ_two, part, Zsqrtd.re_mul]

lemma gi_re_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.re_add, ih]

/-- the unit vectors -/
noncomputable def uv (p : Fin 4 × Fin 2 × G) : Fin 4 → GR G :=
  fun c => if c = p.1 then single p.2.2 (iu p.2.1) else 0

/-- the matrix of the map `u ↦ arr z u` for the basis of the unit vectors -/
noncomputable def arrM (z : Fin 4 → GR G) : Matrix (Fin 4 × Fin 2 × G) (Fin 4 × Fin 2 × G) ℤ :=
  Matrix.of fun p q => part q.2.1 ((arr sig z (uv p) q.1).coeff q.2.2)

section Orth

variable [Fintype G] [DecidableEq G]

lemma arrM_mul (z z' : Fin 4 → GR G) (p p' : Fin 4 × Fin 2 × G) :
    (arrM z * (arrM z')ᵀ) p p' = ∑ r, ct (arr sig z (uv p) r * sig (arr sig z' (uv p') r)) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type_right]
  unfold ct
  rw [coeff_mul_sig, gi_re_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [add_zero, ← part_sum]
  rfl

lemma ct_nrm_uv (p p' : Fin 4 × Fin 2 × G) :
    ct (nrm sig (uv p) (uv p')) = if p = p' then 2 else 0 := by
  have h1 : ∀ p p' : Fin 4 × Fin 2 × G, ∑ c, ct (uv p c * sig (uv p' c)) = if p = p' then 1 else 0 := by
    rintro ⟨c, e, g⟩ ⟨c', e', g'⟩
    rw [Finset.sum_eq_single c]
    · by_cases hc : c = c'
      · subst hc
        simp only [uv, if_true, sig_single, single_mul_single, ct, coeff_single, Finsupp.single_apply]
        by_cases hg : g = g'
        · subst hg
          fin_cases e <;> fin_cases e' <;> simp [iu]
        · rw [if_neg (fun h => hg (add_neg_eq_zero.1 h)), if_neg (fun h => hg (by simp_all))]
          rfl
      · rw [if_neg (fun h => hc (congrArg Prod.fst h))]
        simp [uv, hc, ct]
    · intro b _ hb
      simp [uv, hb, ct]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold nrm
  rw [Finset.sum_add_distrib, ct_add, ct_sum, ct_sum, h1, h1]
  by_cases h : p = p'
  · rw [if_pos h, if_pos h.symm, if_pos h]; rfl
  · rw [if_neg h, if_neg (fun e => h e.symm), if_neg h]; rfl

/-- If the bilinear norm of `z` and `z'` is the integer `2c`, the matrices satisfy the equation of an orthogonal design. -/
lemma arrM_orth (z z' : Fin 4 → GR G) (c : ℤ) (h : nrm sig z z' = single 0 ((2 * c : ℤ) : GaussianInt)) :
    arrM z * (arrM z')ᵀ + arrM z' * (arrM z)ᵀ = (2 * c) • 1 := by
  ext p p'
  have h1 := congrArg ct (arr_polar sig sig_sig z z' (uv p) (uv p'))
  rw [ct_sum] at h1
  simp only [ct_add, ct_sig] at h1
  have h2 : ct (nrm sig z z' * nrm sig (uv p) (uv p')) = 2 * c * if p = p' then 2 else 0 := by
    rw [← ct_nrm_uv, h, mul_comm]
    unfold ct
    rw [coeff_mul_single, sub_zero, Zsqrtd.re_mul]
    simp [mul_comm]
  rw [h2] at h1
  rw [Matrix.add_apply, arrM_mul, arrM_mul, ← Finset.sum_add_distrib, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  have h3 : ∑ r, (ct (arr sig z (uv p) r * sig (arr sig z' (uv p') r)) +
      ct (arr sig z (uv p) r * sig (arr sig z' (uv p') r)) +
      (ct (arr sig z' (uv p) r * sig (arr sig z (uv p') r)) +
        ct (arr sig z' (uv p) r * sig (arr sig z (uv p') r)))) =
      2 * ∑ r, (ct (arr sig z (uv p) r * sig (arr sig z' (uv p') r)) +
        ct (arr sig z' (uv p) r * sig (arr sig z (uv p') r))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [h3] at h1
  split_ifs at h1 ⊢ <;> linarith

end Orth

/-! ## The entries -/

/-- `f w` is a coordinate of `w`, up to the sign -/
def Good (f : GR G → ℤ) : Prop :=
  ∃ (e : Fin 2) (g : G) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ ∀ w, f w = ε * part e (w.coeff g)

lemma Good.neg {f : GR G → ℤ} (h : Good f) : Good fun w => -f w := by
  obtain ⟨e, g, ε, hε, h⟩ := h
  refine ⟨e, g, -ε, ?_, fun w => by beta_reduce; rw [h w]; ring⟩
  rcases hε with rfl | rfl <;> simp

lemma Good.comp_sig {f : GR G → ℤ} (h : Good f) : Good fun w => f (sig w) := by
  obtain ⟨e, g, ε, hε, h⟩ := h
  fin_cases e
  · exact ⟨0, -g, ε, hε, fun w => by beta_reduce; rw [h, coeff_sig]; simp [part]⟩
  · refine ⟨1, -g, -ε, ?_, fun w => by beta_reduce; rw [h, coeff_sig]; simp [part]⟩
    rcases hε with rfl | rfl <;> simp

lemma good_mul (e e' : Fin 2) (g h : G) : Good fun w => part e' ((w * single g (iu e)).coeff h) := by
  fin_cases e <;> fin_cases e'
  · exact ⟨0, h - g, 1, Or.inl rfl, fun w => by beta_reduce; rw [coeff_mul_single]; simp [part, iu]⟩
  · exact ⟨1, h - g, 1, Or.inl rfl, fun w => by beta_reduce; rw [coeff_mul_single]; simp [part, iu]⟩
  · exact ⟨1, h - g, -1, Or.inr rfl, fun w => by
      beta_reduce; rw [coeff_mul_single]; simp [part, iu, Zsqrtd.re_mul]⟩
  · exact ⟨0, h - g, 1, Or.inl rfl, fun w => by
      beta_reduce; rw [coeff_mul_single]; simp [part, iu, Zsqrtd.im_mul]⟩

lemma part_neg (e : Fin 2) (c : GaussianInt) : part e (-c) = -part e c := by
  unfold part; split_ifs <;> simp

lemma good_mul_sig (e e' : Fin 2) (g h : G) :
    Good fun w => part e' ((w * sig (single g (iu e))).coeff h) := by
  fin_cases e
  · have h1 : sig (single g (iu 0)) = single (-g) (iu 0) := by rw [sig_single]; simp [iu]
    simpa only [Fin.zero_eta, h1] using good_mul 0 e' (-g) h
  · have h1 : ∀ w : GR G, part e' ((w * sig (single g (iu 1))).coeff h) =
        -part e' ((w * single (-g) (iu 1)).coeff h) := by
      intro w
      rw [sig_single, coeff_mul_single, coeff_mul_single, ← part_neg]
      congr 1
      rw [← mul_neg]
      congr 1
    simpa only [Fin.mk_one, h1] using (good_mul 1 e' (-g) h).neg

/-- Every entry of the matrix is a coordinate of one of the four elements, up to the sign; the place and the sign do not
depend on the elements. -/
lemma arrM_entry (p q : Fin 4 × Fin 2 × G) :
    ∃ (a : Fin 4) (e : Fin 2) (g : G) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      ∀ z, arrM z p q = ε * part e ((z a).coeff g) := by
  obtain ⟨c, e, g⟩ := p
  obtain ⟨r, e', h⟩ := q
  have key : ∃ a, ∃ f : GR G → ℤ, Good f ∧ ∀ z, arrM z (c, e, g) (r, e', h) = f (z a) := by
    have g1 := good_mul e e' g h
    have g2 := good_mul_sig e e' g h
    fin_cases r <;> fin_cases c
    · exact ⟨0, _, g1, fun z => by simp [arrM, arr, uv]⟩
    · exact ⟨1, _, g2.neg, fun z => by simp [arrM, arr, uv, part_neg]⟩
    · exact ⟨2, _, g2.neg, fun z => by simp [arrM, arr, uv, part_neg]⟩
    · exact ⟨3, _, g2.neg, fun z => by simp [arrM, arr, uv, part_neg]⟩
    · exact ⟨1, _, g2, fun z => by simp [arrM, arr, uv]⟩
    · exact ⟨0, _, g1, fun z => by simp [arrM, arr, uv]⟩
    · exact ⟨3, _, g2.comp_sig.neg, fun z => by simp [arrM, arr, uv, part_neg]⟩
    · exact ⟨2, _, g2.comp_sig, fun z => by simp [arrM, arr, uv]⟩
    · exact ⟨2, _, g2, fun z => by simp [arrM, arr, uv]⟩
    · exact ⟨3, _, g2.comp_sig, fun z => by simp [arrM, arr, uv]⟩
    · exact ⟨0, _, g1, fun z => by simp [arrM, arr, uv]⟩
    · exact ⟨1, _, g2.comp_sig.neg, fun z => by simp [arrM, arr, uv, part_neg]⟩
    · exact ⟨3, _, g2, fun z => by simp [arrM, arr, uv]⟩
    · exact ⟨2, _, g2.comp_sig.neg, fun z => by simp [arrM, arr, uv, part_neg]⟩
    · exact ⟨1, _, g2.comp_sig, fun z => by simp [arrM, arr, uv]⟩
    · exact ⟨0, _, g1, fun z => by simp [arrM, arr, uv]⟩
  obtain ⟨a, f, ⟨e1, g1, ε, hε, hf⟩, h1⟩ := key
  exact ⟨a, e1, g1, ε, hε, fun z => by rw [h1, hf]⟩

/-- the row of the first unit vector holds the coordinates themselves -/
lemma arrM_first (z : Fin 4 → GR G) (a : Fin 4) (e : Fin 2) (g : G) :
    arrM z (0, 0, 0) (a, e, g) = part e ((z a).coeff g) := by
  have h1 : (single 0 (iu 0) : GR G) = 1 := by rw [AddMonoidAlgebra.one_def]; simp [iu]
  fin_cases a <;> simp [arrM, arr, uv, h1]

end OD4.Full
