import OD4.Cell.F1

/-!
# Lemma F, one orbit: the contradiction

* `no_eight`: there are no `r + 5` anticommuting maps with squares `-1` on a space of dimension `d`.
* `no_split`: no matrix `T` different from `1` and `-1` with `T ^ 2 = 1` commutes with the `A i` and
  with `C`, if the order is `d`.
* `one_orbit`: there is no `m`-list of order `d` such that the group is transitive.
-/

open Matrix Finset ODs

set_option linter.unusedSectionVars false

namespace OD4.Cell

section Snoc

variable {R : Type*} [Ring R] {a : ℕ → R} {n : ℕ} {X : R}

lemma snoc_forall {P : R → Prop} (h : ∀ i < n, P (a i)) (hX : P X) :
    ∀ i < n + 1, P (Function.update a n X i) := by
  intro i hi
  by_cases h1 : i = n
  · subst h1; rw [Function.update_self]; exact hX
  · rw [Function.update_of_ne h1]; exact h i (by omega)

lemma Cl.snoc (h : Cl a n) (hXX : X * X = -1) (hXa : ∀ i < n, X * a i = -(a i * X)) :
    Cl (Function.update a n X) (n + 1) := by
  refine ⟨snoc_forall (P := fun Y => Y * Y = -1) h.1 hXX, ?_⟩
  intro i hi j hj hij
  by_cases h1 : i = n
  · subst h1
    rw [Function.update_self, Function.update_of_ne (Ne.symm hij)]
    exact hXa j (by omega)
  · by_cases h2 : j = n
    · subst h2
      rw [Function.update_self, Function.update_of_ne h1, hXa i (by omega), neg_neg]
    · rw [Function.update_of_ne h1, Function.update_of_ne h2]
      exact h.2 i (by omega) j (by omega) hij

end Snoc

/-- there are no `r + 5` anticommuting maps with squares `-1` on a space of dimension `d` -/
theorem no_eight {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {a : ℕ → Module.End ℚ V} {r : ℕ} (hr : r % 8 = 3 ∨ r % 8 = 5) (h : Cl a (r + 5)) :
    Module.finrank ℚ V ≠ dd r := by
  intro hd
  obtain ⟨q, rfl | rfl⟩ := cases_r hr
  · have e := core_finrank (U := ⊤) h (fun i _ => Stab.top _) (q + 1) (by omega)
    rw [finrank_top, hd, dd_three, pow_succ] at e
    have hp : 0 < 16 ^ q := by positivity
    have e2 : 16 ^ q * 8 = 16 ^ q * (16 * Module.finrank ℚ (core a ⊤ (q + 1))) := by
      rw [← mul_assoc, ← e, mul_comm]
    have := Nat.eq_of_mul_eq_mul_left hp e2
    omega
  · have e := core_finrank (U := ⊤) h (fun i _ => Stab.top _) (q + 1) (by omega)
    rw [finrank_top, hd, dd_five, pow_succ] at e
    have hp : 0 < 16 ^ q := by positivity
    have e2 : 16 ^ q * 16 = 16 ^ q * (16 * Module.finrank ℚ (core a ⊤ (q + 1))) := by
      rw [← mul_assoc, ← e, mul_comm]
    have e3 := Nat.eq_of_mul_eq_mul_left hp e2
    have e4 := even_finrank (h.stab_core (U := ⊤) (fun i _ => Stab.top _) (q + 1)
      (i := 8 * (q + 1)) le_rfl (by omega)) fun v _ => apply_sq (h.1 _ (by omega)) v
    omega

namespace MList

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} {F : MList ι r}

theorem no_split (hr : r % 8 = 3 ∨ r % 8 = 5) (hd : Fintype.card ι = dd r) {T : Matrix ι ι ℤ}
    (hT : F.CO T) (hTC : T * F.C = F.C * T) (hTT : T * T = 1) (h1 : T ≠ 1) (h2 : T ≠ -1) :
    False := by
  have hTv : ∀ v, L T (L T v) = v := by
    intro v
    have h := L_mul T T
    rw [hTT, L_one] at h
    exact (LinearMap.congr_fun h v).symm
  have hdim : Module.finrank ℚ (ι → ℚ) = dd r := by
    rw [Module.finrank_fintype_fun_eq_card, hd]
  have hK := dvd_of_three (U := fixS ⊤ (L T)) hr F.acl_cl
    (fun i hi => (Stab.top _).fix (hT.acl i hi).symm) (X := L F.C)
    ((Stab.top _).fix (L_comm hTC).symm) (AC.acl F.acAC)
    (by rw [← L_mul, F.sqC, L_smul, L_one]; norm_num)
  have hne : fixS ⊤ (L T) ≠ ⊥ := by
    intro h0
    apply h2
    apply L_inj
    rw [L_neg, L_one]
    apply LinearMap.ext
    intro v
    have h3 : v + L T v ∈ fixS ⊤ (L T) := by
      rw [mem_fixS]
      exact ⟨Submodule.mem_top, by rw [map_add, hTv, add_comm]⟩
    rw [h0, Submodule.mem_bot] at h3
    rw [LinearMap.neg_apply, Module.End.one_apply]
    exact (neg_eq_of_add_eq_zero_right h3).symm
  have hpos : 0 < Module.finrank ℚ (fixS ⊤ (L T)) := by
    rw [Nat.pos_iff_ne_zero]
    exact fun h0 => hne (Submodule.finrank_eq_zero.1 h0)
  have hle := Submodule.finrank_le (fixS ⊤ (L T))
  have hge := Nat.le_of_dvd hpos hK
  have htop : fixS ⊤ (L T) = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  apply h1
  apply L_inj
  rw [L_one]
  apply LinearMap.ext
  intro v
  have h3 : v ∈ fixS ⊤ (L T) := by rw [htop]; exact Submodule.mem_top
  exact (mem_fixS.1 h3).2

theorem one_orbit (hr : r % 8 = 3 ∨ r % 8 = 5) (hd : Fintype.card ι = dd r)
    (htr : ∀ j k : ι, ∃ g ∈ F.GG, g j = k) : False := by
  have hpos : 0 < Fintype.card ι := by rw [hd]; exact dd_pos r
  obtain ⟨o⟩ := Fintype.card_pos_iff.1 hpos
  obtain ⟨h, P, hG, hinj, hP, hC, hCo⟩ := decomp htr (n := 3) F.acAC F.entC F.skC o (F.card_rowC o)
  obtain ⟨p, R, pG, pinj, hR, hB, hBo⟩ := decomp htr (n := 2) F.acAB F.entB F.skB o (F.card_rowB o)
  have PP : ∀ a b, a ≠ b → P a * P b = -(P b * P a) := fun a b hab =>
    parts_anti htr le_rfl F.sqC hG hinj hP hC hab
  have RR : ∀ a b, a ≠ b → R a * R b = -(R b * R a) := fun a b hab =>
    parts_anti htr (by norm_num) F.sqB pG pinj hR hB hab
  have hdis : ∀ a b, p a ≠ h b := by
    intro a b e
    have h1 := hBo a
    rw [e] at h1
    rcases F.dBC (h b o) o with h2 | h2
    · exact h1 h2
    · exact hCo b h2
  have pm : ∀ a b, R a * P b = P b * R a ∨ R a * P b = -(P b * R a) := fun a b =>
    (hR a).pm htr (pG a) (hG b) (hP b) o
  have hBC : F.B * F.C + F.C * F.B = 0 := by rw [F.acBC, neg_add_cancel]
  -- a pair that commutes has a partner
  have partner : ∀ a b, R a * P b = P b * R a → ∃ a' b', a' ≠ a ∧ b' ≠ b ∧
      R a' * P b' = P b' * R a' ∧ p a * p a' = h b * h b' := by
    intro a b hab
    by_contra hno
    have hsum : F.B * F.C + F.C * F.B =
        ∑ x : Fin 2 × Fin 3, (R x.1 * P x.2 + P x.2 * R x.1) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [hB, hC, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
      · rw [hB, hC, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product_right]
    have h1 : (F.B * F.C + F.C * F.B) (p a (h b o)) o = 0 := by rw [hBC]; rfl
    rw [hsum, Matrix.sum_apply, Finset.sum_eq_single (a, b)] at h1
    · simp only [Matrix.add_apply, ← hab] at h1
      rcases (hR a).mul_entry (pG a) (hP b) o with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1
    · rintro ⟨x, y⟩ _ hxy
      by_contra h2
      have hcom : R x * P y = P y * R x := by
        rcases pm x y with h3 | h3
        · exact h3
        · exfalso
          apply h2
          simp only [h3, neg_add_cancel, Matrix.zero_apply]
      have hdeg : Deg (p x * h y) (R x * P y + P y * R x) := by
        refine ((hR x).deg.mul (hP y).deg).add ?_
        rw [g_mul_comm (pG x) (hG y)]
        exact (hP y).deg.mul (hR x).deg
      have e : p a * h b = p x * h y :=
        free htr (mul_mem (pG a) (hG b)) (mul_mem (pG x) (hG y)) (l := o) (hdeg _ _ h2)
      have hxa : x ≠ a := by
        rintro rfl
        exact hxy (by rw [hinj (mul_left_cancel e)])
      have hyb : y ≠ b := by
        rintro rfl
        exact hxy (by rw [pinj (mul_right_cancel e)])
      refine hno ⟨x, y, hxa, hyb, hcom, ?_⟩
      calc p a * p x = (p a * (h b * h b)) * p x := by rw [g_mul_self (hG b), mul_one]
        _ = (p a * h b) * (h b * p x) := by simp only [mul_assoc]
        _ = (h y * p x) * (p x * h b) := by
            rw [e, g_mul_comm (hG b) (pG x), g_mul_comm (pG x) (hG y)]
        _ = h y * (p x * p x) * h b := by simp only [mul_assoc]
        _ = h b * h y := by rw [g_mul_self (pG x), mul_one, g_mul_comm (hG y) (hG b)]
    · intro h2; exact absurd (Finset.mem_univ _) h2
  by_cases hex : ∃ a b, R a * P b = P b * R a
  · obtain ⟨a, b, hab⟩ := hex
    obtain ⟨a', b', ha', hb', hab', e⟩ := partner a b hab
    have fin2 : ∀ x : Fin 2, x ≠ a → x = a' := by
      intro x hx
      have := a.2; have := a'.2; have := x.2
      rw [ne_eq, Fin.ext_iff] at hx ha'
      rw [Fin.ext_iff]; omega
    have no3 : ∀ c, c ≠ b → c ≠ b' → R a * P c ≠ P c * R a ∧ R a' * P c ≠ P c * R a' := by
      intro c h1 h2
      constructor
      · intro hc
        obtain ⟨x, y, hx, -, -, e'⟩ := partner a c hc
        rw [fin2 x hx, e] at e'
        rcases pair_unique htr le_rfl hG hinj (Ne.symm hb') e'.symm with h3 | h3
        · exact h1 h3.1
        · exact h2 h3.1
      · intro hc
        obtain ⟨x, y, hx, -, -, e'⟩ := partner a' c hc
        have hxa : x = a := by
          by_contra h3; exact hx (fin2 x h3)
        rw [hxa, g_mul_comm (pG a') (pG a), e] at e'
        rcases pair_unique htr le_rfl hG hinj (Ne.symm hb') e'.symm with h3 | h3
        · exact h1 h3.1
        · exact h2 h3.1
    by_cases h2 : R a * P b' = P b' * R a
    · -- both parts of `B` commute with `P b` and `P b'`
      have h3 : R a' * P b = P b * R a' := by
        obtain ⟨x, y, hx, -, hxy, e'⟩ := partner a b' h2
        rw [fin2 x hx, e] at e'
        rcases pair_unique htr le_rfl hG hinj (Ne.symm hb') e'.symm with h3 | h3
        · exact absurd h3.1 hb'
        · rw [fin2 x hx, h3.2] at hxy; exact hxy
      have comB : ∀ c, R a * P c = P c * R a → R a' * P c = P c * R a' →
          F.B * P c = P c * F.B := by
        intro c h4 h5
        rw [hB, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x = a
        · rw [hx]; exact h4
        · rw [fin2 x hx]; exact h5
      have antB : ∀ c, c ≠ b → c ≠ b' → F.B * P c + P c * F.B = 0 := by
        intro c h4 h5
        rw [hB, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun x _ => ?_
        have h6 := no3 c h4 h5
        by_cases hx : x = a
        · rw [hx, (pm a c).resolve_left h6.1, neg_add_cancel]
        · rw [fin2 x hx, (pm a' c).resolve_left h6.2, neg_add_cancel]
      have h4 : F.B * (P b + P b') = 0 := by
        have h5 : F.B * F.C + F.C * F.B = ∑ c, (F.B * P c + P c * F.B) := by
          rw [hC, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
        have h6 : ∑ c ∈ ({b, b'} : Finset (Fin 3)), (F.B * P c + P c * F.B) =
            ∑ c, (F.B * P c + P c * F.B) := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro c _ hc
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
          exact antB c hc.1 hc.2
        rw [hBC, ← h6, Finset.sum_pair (Ne.symm hb'), ← comB b hab h3, ← comB b' h2 hab'] at h5
        ext j k
        have h7 := congrFun (congrFun h5 j) k
        simp only [Matrix.mul_add, Matrix.add_apply, Matrix.zero_apply] at h7 ⊢
        omega
      have h5 : P b + P b' = 0 := by
        have h6 : F.B * (F.B * (P b + P b')) = 0 := by rw [h4, Matrix.mul_zero]
        rw [← Matrix.mul_assoc, F.sqB, Matrix.smul_mul, Matrix.one_mul] at h6
        exact (smul_eq_zero.1 h6).resolve_left (by norm_num)
      have h6 : (P b + P b') * (P b + P b') = (-2 : ℤ) • (1 : Matrix ι ι ℤ) := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, (hP b).sq (hG b), (hP b').sq (hG b'),
          PP b b' (Ne.symm hb')]
        rw [neg_smul, two_smul]
        abel
      rw [h5, Matrix.mul_zero] at h6
      have h7 := congrFun (congrFun h6 o) o
      rw [Matrix.zero_apply, Matrix.smul_apply, one_apply_eq] at h7
      norm_num at h7
    · -- `R a` commutes only with `P b`
      have anti : ∀ c, c ≠ b → R a * P c = -(P c * R a) := by
        intro c hc
        by_cases h3 : c = b'
        · rw [h3]; exact (pm a b').resolve_left h2
        · exact (pm a c).resolve_left (no3 c hc h3).1
      have hTT : (R a * P b) * (R a * P b) = 1 := by
        rw [sq_comm hab, (hR a).sq (pG a), (hP b).sq (hG b)]
        simp
      have hTC : (R a * P b) * F.C = F.C * (R a * P b) := by
        rw [hC, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : c = b
        · rw [hc, ← Matrix.mul_assoc (P b), ← hab]
        · rw [Matrix.mul_assoc, PP b c (Ne.symm hc), Matrix.mul_neg, ← Matrix.mul_assoc,
            anti c hc, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      have hent := (hR a).mul_entry (pG a) (hP b) o
      have hoff : p a (h b o) ≠ o := by
        intro h3
        have h4 : p a * h b = 1 := free htr (mul_mem (pG a) (hG b)) (one_mem _) (l := o) h3
        apply hdis a b
        rw [← g_mul_self (hG b)] at h4
        exact mul_right_cancel h4
      refine no_split hr hd ((hR a).ac.neg_mul (hP b).ac) hTC hTT ?_ ?_
      · intro h3
        rw [h3, one_apply_ne hoff] at hent
        norm_num at hent
      · intro h3
        rw [h3, neg_apply, one_apply_ne hoff] at hent
        norm_num at hent
  · -- everything anticommutes
    have anti : ∀ a b, R a * P b = -(P b * R a) := fun a b =>
      (pm a b).resolve_left fun h1 => hex ⟨a, b, h1⟩
    have sqP : ∀ b, L (P b) * L (P b) = -1 := fun b => by
      rw [← L_mul, (hP b).sq (hG b), L_neg, L_one]
    have sqR : ∀ a, L (R a) * L (R a) = -1 := fun a => by
      rw [← L_mul, (hR a).sq (pG a), L_neg, L_one]
    have c1 := F.acl_cl.snoc (sqP 0) (hP 0).ac.acl
    have c2 := c1.snoc (sqP 1) (snoc_forall (P := fun Y => L (P 1) * Y = -(Y * L (P 1)))
      (hP 1).ac.acl (L_anti (PP 1 0 (by decide))))
    have c3 := c2.snoc (sqP 2) (snoc_forall (P := fun Y => L (P 2) * Y = -(Y * L (P 2)))
      (snoc_forall (P := fun Y => L (P 2) * Y = -(Y * L (P 2)))
      (hP 2).ac.acl (L_anti (PP 2 0 (by decide)))) (L_anti (PP 2 1 (by decide))))
    have c4 := c3.snoc (sqR 0) (snoc_forall (P := fun Y => L (R 0) * Y = -(Y * L (R 0)))
      (snoc_forall (P := fun Y => L (R 0) * Y = -(Y * L (R 0)))
      (snoc_forall (P := fun Y => L (R 0) * Y = -(Y * L (R 0)))
      (hR 0).ac.acl (L_anti (anti 0 0))) (L_anti (anti 0 1))) (L_anti (anti 0 2)))
    have c5 := c4.snoc (sqR 1) (snoc_forall (P := fun Y => L (R 1) * Y = -(Y * L (R 1)))
      (snoc_forall (P := fun Y => L (R 1) * Y = -(Y * L (R 1)))
      (snoc_forall (P := fun Y => L (R 1) * Y = -(Y * L (R 1)))
      (snoc_forall (P := fun Y => L (R 1) * Y = -(Y * L (R 1)))
      (hR 1).ac.acl (L_anti (anti 1 0))) (L_anti (anti 1 1))) (L_anti (anti 1 2)))
      (L_anti (RR 1 0 (by decide))))
    exact no_eight hr c5 (by rw [Module.finrank_fintype_fun_eq_card, hd])

end

end MList

end OD4.Cell
