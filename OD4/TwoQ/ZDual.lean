import OD4.TwoQ.ZInt

/-!
# Lattices in `ℚⁿ`, dual lattices, and a pair of lattices

`Zn n` is the lattice of the integer vectors, `dualL M` the set of all `y` with `y · x` an integer for all `x` in `M`,
`scaleL c M` the set of all `c x`, `Stab g M` says that the matrix `g` maps `M` to itself.

`exists_pair`: `A` is a finitely generated lattice that contains `ℤⁿ`, and `p² (x · y)` is an integer for all `x`, `y` in `A`.
Then there are lattices `L ⊆ F₁` with basis matrices, `p` times the dual of `L` is in `L`, `F₁` is its own dual, and
the matrices that stabilise `A` (and `ℤⁿ`) together with their transposes stabilise `L` (and `F₁`).
-/

open Matrix

namespace OD4.TwoQ.Z

variable {n : ℕ}

/-- the matrix `g` as a map of `ℤ`-modules -/
def actQ (g : Matrix (Fin n) (Fin n) ℚ) : (Fin n → ℚ) →ₗ[ℤ] (Fin n → ℚ) where
  toFun := fun x => g *ᵥ x
  map_add' := fun x y => Matrix.mulVec_add g x y
  map_smul' := fun c x => Matrix.mulVec_smul g c x

lemma mulVec_zsmul (g : Matrix (Fin n) (Fin n) ℚ) (c : ℤ) (x : Fin n → ℚ) : g *ᵥ (c • x) = c • (g *ᵥ x) :=
  (actQ g).map_smul c x

/-- the lattice of the integer vectors -/
def Zn (n : ℕ) : Submodule ℤ (Fin n → ℚ) where
  carrier := {x | ∃ z : Fin n → ℤ, cst z = x}
  add_mem' := by
    rintro _ _ ⟨z, rfl⟩ ⟨w, rfl⟩
    exact ⟨z + w, cst_add z w⟩
  zero_mem' := ⟨0, by funext i; simp [cst]⟩
  smul_mem' := by
    rintro c _ ⟨z, rfl⟩
    exact ⟨c • z, cst_zsmul c z⟩

lemma mem_Zn {x : Fin n → ℚ} : x ∈ Zn n ↔ ∃ z : Fin n → ℤ, cst z = x := Iff.rfl

lemma Zn_fg : (Zn n).FG := by
  obtain ⟨f, hf⟩ : ∃ f : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℚ), ∀ z, f z = cst z :=
    ⟨{ toFun := cst, map_add' := cst_add, map_smul' := fun c z => cst_zsmul c z }, fun _ => rfl⟩
  have h : Zn n = (⊤ : Submodule ℤ (Fin n → ℤ)).map f := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, trivial, hf z⟩
    · rintro ⟨z, _, rfl⟩
      exact ⟨z, (hf z).symm⟩
  rw [h]
  exact Submodule.FG.map _ Module.Finite.fg_top

/-- the dual lattice -/
def dualL (M : Submodule ℤ (Fin n → ℚ)) : Submodule ℤ (Fin n → ℚ) where
  carrier := {y | ∀ x ∈ M, IsZ (y ⬝ᵥ x)}
  add_mem' := by
    intro a b ha hb x hx
    rw [add_dotProduct]
    exact (ha x hx).add (hb x hx)
  zero_mem' := by
    intro x _
    rw [zero_dotProduct]
    exact ⟨0, Int.cast_zero⟩
  smul_mem' := by
    intro c a ha x hx
    rw [smul_dotProduct]
    exact (ha x hx).zmul c

lemma dualL_anti {M M' : Submodule ℤ (Fin n → ℚ)} (h : M ≤ M') : dualL M' ≤ dualL M := fun _ hy x hx => hy x (h hx)

lemma le_dualL_comm {M M' : Submodule ℤ (Fin n → ℚ)} (h : M ≤ dualL M') : M' ≤ dualL M := by
  intro y hy x hx
  rw [dotProduct_comm]
  exact h hx y hy

lemma mem_dualL_sup {M M' : Submodule ℤ (Fin n → ℚ)} {y : Fin n → ℚ} (h : y ∈ dualL M) (h' : y ∈ dualL M') :
    y ∈ dualL (M ⊔ M') := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  rw [dotProduct_add]
  exact (h a ha).add (h' b hb)

lemma le_dualL_sup {K M M' : Submodule ℤ (Fin n → ℚ)} (h : K ≤ dualL M) (h' : K ≤ dualL M') : K ≤ dualL (M ⊔ M') :=
  fun _ hy => mem_dualL_sup (h hy) (h' hy)

/-- the lattice of all `c x`, `x` in `M` -/
def scaleL (c : ℤ) (M : Submodule ℤ (Fin n → ℚ)) : Submodule ℤ (Fin n → ℚ) := M.map (LinearMap.lsmul ℤ (Fin n → ℚ) c)

lemma smul_mem_scaleL {c : ℤ} {M : Submodule ℤ (Fin n → ℚ)} {y : Fin n → ℚ} (h : y ∈ M) : c • y ∈ scaleL c M :=
  ⟨y, h, rfl⟩

lemma scaleL_mono {c : ℤ} {M M' : Submodule ℤ (Fin n → ℚ)} (h : M ≤ M') : scaleL c M ≤ scaleL c M' := Submodule.map_mono h

lemma scaleL_le (c : ℤ) (M : Submodule ℤ (Fin n → ℚ)) : scaleL c M ≤ M := by
  rintro _ ⟨y, hy, rfl⟩
  exact M.smul_mem c hy

/-- `y` is in the dual of `c M` if and only if `c y` is in the dual of `M` -/
lemma mem_dualL_scaleL {c : ℤ} {M : Submodule ℤ (Fin n → ℚ)} {y : Fin n → ℚ} :
    y ∈ dualL (scaleL c M) ↔ c • y ∈ dualL M := by
  constructor
  · intro h x hx
    have h1 := h (c • x) (smul_mem_scaleL hx)
    rw [dotProduct_smul] at h1
    rwa [smul_dotProduct]
  · rintro h _ ⟨x, hx, rfl⟩
    have h1 := h x hx
    rw [smul_dotProduct] at h1
    show IsZ (y ⬝ᵥ (c • x))
    rwa [dotProduct_smul]

lemma Zn_le_dualL : Zn n ≤ dualL (Zn n) := by
  rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩
  exact ⟨z ⬝ᵥ w, by simp [dotProduct, cst]⟩

lemma cst_single_dot (y : Fin n → ℚ) (i : Fin n) : y ⬝ᵥ cst (Pi.single i 1) = y i := by
  simp [dotProduct, cst, Pi.single_apply]

lemma dualL_Zn_le : dualL (Zn n) ≤ Zn n := by
  intro y hy
  have h : ∀ i, IsZ (y i) := fun i => by
    have h1 := hy _ ⟨Pi.single i 1, rfl⟩
    rwa [cst_single_dot] at h1
  choose z hz using h
  exact ⟨z, funext hz⟩

/-- `B` is a basis matrix of the lattice `M` -/
def IsBas (M : Submodule ℤ (Fin n → ℚ)) (B : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  IsUnit B.det ∧ ∀ x, x ∈ M ↔ ∃ z : Fin n → ℤ, B *ᵥ cst z = x

lemma exists_bas {M : Submodule ℤ (Fin n → ℚ)} (hfg : M.FG) (c : ℤ) (hc : c ≠ 0) (h : scaleL c (Zn n) ≤ M) :
    ∃ B, IsBas M B := by
  refine exists_basis_matrix M hfg (c : ℚ) (Int.cast_ne_zero.2 hc) fun i => ?_
  have h1 := h (smul_mem_scaleL (c := c) (mem_Zn.2 ⟨Pi.single i 1, rfl⟩))
  have e : (c : ℚ) • (Pi.single i 1 : Fin n → ℚ) = c • cst (Pi.single i 1) := by
    funext k
    simp [cst, Pi.single_apply]
  rw [e]
  exact h1

lemma IsBas.fg {M : Submodule ℤ (Fin n → ℚ)} {B : Matrix (Fin n) (Fin n) ℚ} (h : IsBas M B) : M.FG := by
  have e : M = (Zn n).map (actQ B) := by
    ext x
    rw [h.2]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨cst z, ⟨z, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
  rw [e]
  exact Submodule.FG.map _ Zn_fg

lemma transpose_dot (g : Matrix (Fin n) (Fin n) ℚ) (x y : Fin n → ℚ) : (gᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (g *ᵥ y) := by
  rw [mulVec_transpose, dotProduct_mulVec]

lemma IsBas.dual {M : Submodule ℤ (Fin n → ℚ)} {B : Matrix (Fin n) (Fin n) ℚ} (h : IsBas M B) :
    IsBas (dualL M) (B⁻¹)ᵀ := by
  refine ⟨?_, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · rw [det_transpose]
    exact isUnit_nonsing_inv_det B h.1
  · have h1 : ∀ i, IsZ ((Bᵀ *ᵥ y) i) := fun i => by
      have h2 := hy _ ((h.2 _).2 ⟨Pi.single i 1, rfl⟩)
      rw [← transpose_dot, cst_single_dot] at h2
      exact h2
    choose z hz using h1
    refine ⟨z, ?_⟩
    have h3 : cst z = Bᵀ *ᵥ y := funext hz
    rw [h3, mulVec_mulVec, ← transpose_mul, mul_nonsing_inv B h.1, transpose_one, one_mulVec]
  · rintro ⟨z, rfl⟩ x hx
    obtain ⟨w, rfl⟩ := (h.2 x).1 hx
    rw [transpose_dot, mulVec_mulVec, nonsing_inv_mul B h.1, one_mulVec]
    exact Zn_le_dualL ⟨z, rfl⟩ _ ⟨w, rfl⟩

lemma IsBas.dual_dual {M : Submodule ℤ (Fin n → ℚ)} {B : Matrix (Fin n) (Fin n) ℚ} (h : IsBas M B) :
    dualL (dualL M) = M := by
  have e : (((B⁻¹)ᵀ)⁻¹)ᵀ = B := by
    rw [transpose_nonsing_inv (B⁻¹)ᵀ, transpose_transpose, nonsing_inv_nonsing_inv B h.1]
  have h2 := h.dual.dual
  rw [e] at h2
  ext x
  rw [h2.2, h.2]

/-- the matrix `g` maps `M` to itself -/
def Stab (g : Matrix (Fin n) (Fin n) ℚ) (M : Submodule ℤ (Fin n → ℚ)) : Prop := ∀ x ∈ M, g *ᵥ x ∈ M

lemma IsInt.stab {X : Matrix (Fin n) (Fin n) ℚ} (h : IsInt X) : Stab X (Zn n) := by
  obtain ⟨X', rfl⟩ := h
  rintro _ ⟨z, rfl⟩
  exact ⟨X' *ᵥ z, (toQ_mulVec X' z).symm⟩

lemma Stab.neg {g : Matrix (Fin n) (Fin n) ℚ} {M : Submodule ℤ (Fin n → ℚ)} (h : Stab g M) : Stab (-g) M := by
  intro x hx
  rw [neg_mulVec]
  exact M.neg_mem (h x hx)

lemma Stab.sup {g : Matrix (Fin n) (Fin n) ℚ} {M M' : Submodule ℤ (Fin n → ℚ)} (h : Stab g M) (h' : Stab g M') :
    Stab g (M ⊔ M') := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  rw [mulVec_add]
  exact Submodule.add_mem_sup (h a ha) (h' b hb)

lemma Stab.scale {g : Matrix (Fin n) (Fin n) ℚ} {M : Submodule ℤ (Fin n → ℚ)} (h : Stab g M) (c : ℤ) :
    Stab g (scaleL c M) := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨g *ᵥ y, h y hy, (mulVec_zsmul g c y).symm⟩

lemma Stab.dual {g : Matrix (Fin n) (Fin n) ℚ} {M : Submodule ℤ (Fin n → ℚ)} (h : Stab gᵀ M) : Stab g (dualL M) := by
  intro y hy x hx
  have e := transpose_dot gᵀ y x
  rw [transpose_transpose] at e
  rw [e]
  exact hy _ (h x hx)

theorem exists_pair (p : ℤ) (hp : p ≠ 0) (A : Submodule ℤ (Fin n → ℚ)) (hfg : A.FG) (h1 : Zn n ≤ A)
    (h2 : A ≤ dualL (scaleL (p ^ 2) A)) :
    ∃ (L F1 : Submodule ℤ (Fin n → ℚ)) (B B1 : Matrix (Fin n) (Fin n) ℚ), IsBas L B ∧ IsBas F1 B1 ∧ L ≤ F1 ∧
      scaleL p (dualL L) ≤ L ∧ F1 ≤ dualL F1 ∧ dualL F1 ≤ F1 ∧
      (∀ g, Stab g A → Stab gᵀ A → Stab g L) ∧
      (∀ g, Stab g A → Stab gᵀ A → Stab g (Zn n) → Stab gᵀ (Zn n) → Stab g F1) := by
  -- `A`, its dual, `ℤⁿ + p A` and its dual
  obtain ⟨BA, hBA⟩ := exists_bas hfg 1 one_ne_zero ((scaleL_le _ _).trans h1)
  obtain ⟨L0, hL0⟩ : ∃ L0, L0 = dualL A := ⟨_, rfl⟩
  have bL0 : IsBas L0 (BA⁻¹)ᵀ := by rw [hL0]; exact hBA.dual
  have fpA : (scaleL p A).FG := Submodule.FG.map _ hfg
  obtain ⟨Ms, hMs⟩ : ∃ Ms, Ms = Zn n ⊔ scaleL p A := ⟨_, rfl⟩
  have ZM : Zn n ≤ Ms := by rw [hMs]; exact le_sup_left
  have pM : scaleL p A ≤ Ms := by rw [hMs]; exact le_sup_right
  obtain ⟨BM, hBM⟩ : ∃ B, IsBas Ms B := by
    refine exists_bas ?_ 1 one_ne_zero ((scaleL_le _ _).trans ZM)
    rw [hMs]
    exact Submodule.FG.sup Zn_fg fpA
  obtain ⟨Dm, hDm⟩ : ∃ Dm, Dm = dualL Ms := ⟨_, rfl⟩
  have bDm : IsBas Dm (BM⁻¹)ᵀ := by rw [hDm]; exact hBM.dual
  have pZ : scaleL p (Zn n) ≤ scaleL p A := scaleL_mono h1
  -- inclusions
  have L0Z : L0 ≤ Zn n := by rw [hL0]; exact (dualL_anti h1).trans dualL_Zn_le
  have ppA : ∀ x ∈ A, p • (p • x) ∈ L0 := by
    intro x hx
    have h := mem_dualL_scaleL.1 (h2 hx)
    rw [hL0, smul_smul, ← pow_two]
    exact h
  have pp : scaleL p A ≤ dualL (scaleL p A) := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_dualL_scaleL.2 ?_
    have h := ppA x hx
    rw [hL0] at h
    exact h
  have L0D : L0 ≤ Dm := by
    rw [hDm, hMs, hL0]
    exact le_dualL_sup (dualL_anti h1) (dualL_anti (scaleL_le p A))
  have DZ : Dm ≤ Zn n := by rw [hDm]; exact (dualL_anti ZM).trans dualL_Zn_le
  have DD : Dm ≤ dualL Dm := by
    have h : dualL Ms ≤ dualL Dm := dualL_anti (DZ.trans ZM)
    rwa [← hDm] at h
  have Dp : Dm ≤ dualL (scaleL p A) := by rw [hDm]; exact dualL_anti pM
  obtain ⟨B, hB⟩ : ∃ B, IsBas (L0 ⊔ scaleL p A) B :=
    exists_bas (Submodule.FG.sup bL0.fg fpA) p hp (pZ.trans le_sup_right)
  obtain ⟨B1, hB1⟩ : ∃ B, IsBas (Dm ⊔ scaleL p A) B :=
    exists_bas (Submodule.FG.sup bDm.fg fpA) p hp (pZ.trans le_sup_right)
  refine ⟨L0 ⊔ scaleL p A, Dm ⊔ scaleL p A, B, B1, hB, hB1, sup_le_sup_right L0D _, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine Submodule.mem_sup_left ?_
    rw [hL0]
    exact mem_dualL_scaleL.1 (dualL_anti le_sup_right hy)
  · exact sup_le (le_dualL_sup DD Dp) (le_dualL_sup (le_dualL_comm Dp) pp)
  · intro y hy
    have hy1 : y ∈ Ms := by
      have h : y ∈ dualL Dm := dualL_anti le_sup_left hy
      rwa [hDm, hBM.dual_dual] at h
    have hy2 : p • y ∈ L0 := by
      rw [hL0]
      exact mem_dualL_scaleL.1 (dualL_anti le_sup_right hy)
    rw [hMs] at hy1
    obtain ⟨f, hf, _, ⟨w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy1
    change p • (f + p • w) ∈ L0 at hy2
    have hf2 : p • f ∈ L0 := by
      have h := L0.sub_mem hy2 (ppA w hw)
      rwa [smul_add, add_sub_cancel_right] at h
    have hf3 : f ∈ Dm := by
      rw [hDm, hMs]
      refine mem_dualL_sup (Zn_le_dualL hf) (mem_dualL_scaleL.2 ?_)
      rwa [hL0] at hf2
    exact Submodule.add_mem_sup hf3 (smul_mem_scaleL hw)
  · intro g hg hg'
    refine Stab.sup ?_ (hg.scale p)
    rw [hL0]
    exact Stab.dual hg'
  · intro g hg hg' hz hz'
    refine Stab.sup ?_ (hg.scale p)
    rw [hDm]
    refine Stab.dual ?_
    rw [hMs]
    exact hz'.sup (hg'.scale p)

end OD4.TwoQ.Z
