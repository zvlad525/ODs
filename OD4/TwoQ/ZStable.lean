import OD4.TwoQ.ZCore

/-!
# A lattice that is stable under three matrices

`exists_stable`: `a`, `b`, `c` are rational matrices whose squares are integers and which commute or anticommute;
`A = ∑ aⁱ bʲ cˡ ℤⁿ` (`i, j, l ∈ {0, 1}`) is mapped to itself by `a`, `b`, `c` and by all integer matrices that commute with them, and
`p² (x · y)` is an integer for `x`, `y` in `A` if the matrices `a`, `p² b`, `p² c`, `p² b c` are integral.
-/

open Matrix

namespace OD4.TwoQ.Z

open OD4.TwoP

variable {n : ℕ}

/-- `M + a M` -/
def adj (a : Matrix (Fin n) (Fin n) ℚ) (M : Submodule ℤ (Fin n → ℚ)) : Submodule ℤ (Fin n → ℚ) := M ⊔ M.map (actQ a)

lemma mem_adj {a : Matrix (Fin n) (Fin n) ℚ} {M : Submodule ℤ (Fin n → ℚ)} {x : Fin n → ℚ} :
    x ∈ adj a M ↔ ∃ y ∈ M, ∃ z ∈ M, y + a *ᵥ z = x := by
  constructor
  · intro hx
    obtain ⟨y, hy, _, ⟨z, hz, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    exact ⟨y, hy, z, hz, rfl⟩
  · rintro ⟨y, hy, z, hz, rfl⟩
    exact Submodule.add_mem_sup hy ⟨z, hz, rfl⟩

lemma le_adj (a : Matrix (Fin n) (Fin n) ℚ) (M : Submodule ℤ (Fin n → ℚ)) : M ≤ adj a M := le_sup_left

lemma adj_fg {a : Matrix (Fin n) (Fin n) ℚ} {M : Submodule ℤ (Fin n → ℚ)} (h : M.FG) : (adj a M).FG :=
  Submodule.FG.sup h (Submodule.FG.map _ h)

lemma adj_le {a : Matrix (Fin n) (Fin n) ℚ} {M K : Submodule ℤ (Fin n → ℚ)} (h : M ≤ K) (ha : Stab a K) :
    adj a M ≤ K := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_adj.1 hx
  exact K.add_mem (h hy) (ha _ (h hz))

lemma smul_one_mulVec (α : ℤ) (z : Fin n → ℚ) : ((α : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)) *ᵥ z = α • z := by
  rw [smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]

lemma stab_adj_self {a : Matrix (Fin n) (Fin n) ℚ} {α : ℤ} (ha : a * a = (α : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ))
    (M : Submodule ℤ (Fin n → ℚ)) : Stab a (adj a M) := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_adj.1 hx
  refine mem_adj.2 ⟨α • z, M.smul_mem α hz, y, hy, ?_⟩
  rw [mulVec_add, mulVec_mulVec, ha, smul_one_mulVec, add_comm]

lemma stab_adj_commute {a g : Matrix (Fin n) (Fin n) ℚ} {M : Submodule ℤ (Fin n → ℚ)} (h : Commute g a)
    (hg : Stab g M) : Stab g (adj a M) := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_adj.1 hx
  refine mem_adj.2 ⟨g *ᵥ y, hg y hy, g *ᵥ z, hg z hz, ?_⟩
  have h' : g * a = a * g := h
  rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, h']

lemma stab_adj_ac {a g : Matrix (Fin n) (Fin n) ℚ} {M : Submodule ℤ (Fin n → ℚ)} (h : AC g a)
    (hg : Stab g M) : Stab g (adj a M) := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_adj.1 hx
  refine mem_adj.2 ⟨g *ᵥ y, hg y hy, -(g *ᵥ z), M.neg_mem (hg z hz), ?_⟩
  have h' : g * a = -(a * g) := h
  rw [mulVec_add, mulVec_neg, mulVec_mulVec, mulVec_mulVec, h', neg_mulVec]

lemma stab_adj {a g : Matrix (Fin n) (Fin n) ℚ} {M : Submodule ℤ (Fin n → ℚ)} (h : Commute g a ∨ AC g a)
    (hg : Stab g M) : Stab g (adj a M) := by
  rcases h with h | h
  · exact stab_adj_commute h hg
  · exact stab_adj_ac h hg

theorem exists_stable {ι : Type*} (q : ℤ) (a b c : Matrix (Fin n) (Fin n) ℚ) (α β γ : ℤ)
    (ha : a * a = (α : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)) (hb : b * b = (β : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ))
    (hc : c * c = (γ : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ))
    (hba : Commute b a ∨ AC b a) (hca : Commute c a ∨ AC c a) (hcb : Commute c b ∨ AC c b)
    (at' : aᵀ = a) (bt : bᵀ = b) (ct : cᵀ = -c)
    (N : ι → Matrix (Fin n) (Fin n) ℚ) (iN : ∀ i, IsInt (N i)) (Na : ∀ i, Commute (N i) a) (Nb : ∀ i, Commute (N i) b)
    (Nc : ∀ i, Commute (N i) c)
    (ia : IsInt a) (ib : IsInt ((q : ℚ) • b)) (ic : IsInt ((q : ℚ) • c)) (ibc : IsInt ((q : ℚ) • (b * c))) :
    ∃ A : Submodule ℤ (Fin n → ℚ), A.FG ∧ Zn n ≤ A ∧ A ≤ dualL (scaleL q A) ∧ Stab a A ∧ Stab b A ∧ Stab c A ∧
      ∀ i, Stab (N i) A := by
  obtain ⟨E1, h1⟩ : ∃ E, E = adj c (Zn n) := ⟨_, rfl⟩
  obtain ⟨E2, h2⟩ : ∃ E, E = adj b E1 := ⟨_, rfl⟩
  obtain ⟨A, h3⟩ : ∃ E, E = adj a E2 := ⟨_, rfl⟩
  have c1 : Stab c E1 := by rw [h1]; exact stab_adj_self hc _
  have c2 : Stab c E2 := by rw [h2]; exact stab_adj hcb c1
  have c3 : Stab c A := by rw [h3]; exact stab_adj hca c2
  have b2 : Stab b E2 := by rw [h2]; exact stab_adj_self hb _
  have b3 : Stab b A := by rw [h3]; exact stab_adj hba b2
  have a3 : Stab a A := by rw [h3]; exact stab_adj_self ha _
  have N3 : ∀ i, Stab (N i) A := by
    intro i
    rw [h3, h2, h1]
    exact stab_adj (Or.inl (Na i)) (stab_adj (Or.inl (Nb i)) (stab_adj (Or.inl (Nc i)) (iN i).stab))
  have Z1 : Zn n ≤ E1 := by rw [h1]; exact le_adj _ _
  have Z2 : Zn n ≤ E2 := Z1.trans (by rw [h2]; exact le_adj _ _)
  have Z3 : Zn n ≤ A := Z2.trans (by rw [h3]; exact le_adj _ _)
  have fgA : A.FG := by rw [h3, h2, h1]; exact adj_fg (adj_fg (adj_fg Zn_fg))
  have mv : ∀ (g : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ), q • (g *ᵥ x) = ((q : ℚ) • g) *ᵥ x := fun g x => by
    rw [smul_mulVec, Int.cast_smul_eq_zsmul]
  -- `q A` is in `ℤⁿ`
  have q1 : ∀ x ∈ E1, q • x ∈ Zn n := by
    intro x hx
    rw [h1] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_adj.1 hx
    rw [smul_add, mv]
    exact (Zn n).add_mem ((Zn n).smul_mem q hy) (ic.stab z hz)
  have q1b : ∀ x ∈ E1, q • (b *ᵥ x) ∈ Zn n := by
    intro x hx
    rw [h1] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_adj.1 hx
    rw [mulVec_add, smul_add, mulVec_mulVec, mv, mv]
    exact (Zn n).add_mem (ib.stab y hy) (ibc.stab z hz)
  have q2 : ∀ x ∈ E2, q • x ∈ Zn n := by
    intro x hx
    rw [h2] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_adj.1 hx
    rw [smul_add]
    exact (Zn n).add_mem (q1 y hy) (q1b z hz)
  have q3 : scaleL q A ≤ Zn n := by
    rintro _ ⟨x, hx, rfl⟩
    rw [h3] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_adj.1 hx
    show q • (y + a *ᵥ z) ∈ Zn n
    rw [smul_add, ← mulVec_zsmul]
    exact (Zn n).add_mem (q2 y hy) (ia.stab _ (q2 z hz))
  -- the dual of `q A` contains `ℤⁿ` and is stable
  have sa : Stab a (dualL (scaleL q A)) := Stab.dual (by rw [at']; exact a3.scale q)
  have sb : Stab b (dualL (scaleL q A)) := Stab.dual (by rw [bt]; exact b3.scale q)
  have sc : Stab c (dualL (scaleL q A)) := Stab.dual (by rw [ct]; exact (c3.scale q).neg)
  have s0 : Zn n ≤ dualL (scaleL q A) := Zn_le_dualL.trans (dualL_anti q3)
  refine ⟨A, fgA, Z3, ?_, a3, b3, c3, N3⟩
  have s1 : E1 ≤ dualL (scaleL q A) := by
    have h := adj_le s0 sc
    rwa [← h1] at h
  have s2 : E2 ≤ dualL (scaleL q A) := by
    have h := adj_le s1 sb
    rwa [← h2] at h
  have h := adj_le s2 sa
  rwa [← h3] at h

end OD4.TwoQ.Z
