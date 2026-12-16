import ODs.Six.Glue

/-!
# Part (a) of the lemma on odd blocks of dimension `16`: the matrix `Ξ`

The statement contains what part (b) uses: a symmetric equivariant matrix `Ξ` in
`U × U` with entries in `ℤ[1/2]`, `Ξ² = I_U`, zero diagonal and `tr(Z_UU Ξ) = 0`.
It is `Ξ = ½ J K B` with `K = M' - M''`.

The proof splits on whether some `ρ ∈ E` maps `u` to a neighbour.
* If none does (`even_of_no_rho`), the classes `O` (images of `u`, `u*`) and `O'` (images of the
  neighbours) are separated by every edge, `Δ = I_O - I_O'` commutes with the `A_i` and
  anticommutes with `B`, and `ΔJ` is a skew equivariant matrix with square `-I_U`; so `U` is
  even (part (a) of the even block lemma).
* If `ρ` maps `u` to a neighbour, it maps every coordinate of `U` to a neighbour (`rho_nbr`),
  and `M'` is the part of `B_U` on the pairs `(l, ρ(l))`; `K = M' - M''` is the matrix `Km` with
  the sign `+1` on these pairs and `-1` on the other edges.  `K` is skew, anticommutes with the
  `A_i` (`Km_A`) and with `B` (`Km_B`), and `K² = -2 I_U` (`Km_sq`), by the four-cycle
  sign rule `sigma_path`.
The matrix `Ξ` is symmetric and equivariant, `Ξ² = I_U` (`ring_sq`), the diagonal is zero because `g_0` does not map a four-cycle of `U` to itself
(`XiS_diag`, part (c) of the even block lemma), and `tr(Z_UU Ξ) = tr(C K) = 0` because the supports
of `B` and `C` are disjoint (`XiS_trace`).
-/

open Matrix Finset

namespace ODs
namespace Set53

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

/-! ### `E` and the four-cycles -/

lemma pw_star (i : Fin 5) (b : ZMod 2) (j : ι) : S.pw i b (S.star j) = S.star (S.pw i b j) := by
  rcases FamR.zmod2_cases b with rfl | rfl
  · simp [FamR.pw_zero]
  · simp [FamR.pw_one, S.pi_star]

lemma act_star (g : FamR.E5) (j : ι) : S.act g (S.star j) = S.star (S.act g j) := by
  unfold FamR.act; simp only [S.pw_star]

lemma pw_N (i : Fin 5) (b : ZMod 2) {j k : ι} (hk : k ∈ S.N j) : S.pw i b k ∈ S.N (S.pw i b j) := by
  rcases FamR.zmod2_cases b with rfl | rfl
  · simpa [FamR.pw_zero] using hk
  · simp only [FamR.pw_one]; rw [S.N_pi]; exact Finset.mem_image_of_mem _ hk

lemma act_N (g : FamR.E5) {j k : ι} (hk : k ∈ S.N j) : S.act g k ∈ S.N (S.act g j) := by
  unfold FamR.act
  exact S.pw_N _ _ (S.pw_N _ _ (S.pw_N _ _ (S.pw_N _ _ (S.pw_N _ _ hk))))

lemma act_comm (g h : FamR.E5) (j : ι) : S.act g (S.act h j) = S.act h (S.act g j) := by
  rw [← S.act_add, ← S.act_add, add_comm]

lemma act_N_iff (g : FamR.E5) {j k : ι} : S.act g k ∈ S.N (S.act g j) ↔ k ∈ S.N j := by
  constructor
  · intro h
    have := S.act_N g h
    rwa [S.act_act, S.act_act] at this
  · exact S.act_N g

/-- a coordinate of the block of `u` is the image of a vertex of `Γ = cyc u` -/
lemma blk_image {u l : ι} (hl : l ∈ S.blk u) : ∃ g : FamR.E5, ∃ x ∈ S.cyc u, l = S.act g x := by
  obtain ⟨g, hg⟩ := S.mem_blk.mp hl
  rw [S.cyc_act] at hg
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
  exact ⟨g, x, hx, rfl⟩

/-- a diagonal matrix commutes with `A_i` when its entries are constant along `π_i` -/
lemma diag_comm_A (i : Fin 5) (d : ι → ℚ) (h : ∀ l, d (S.pi i l) = d l) :
    S.QA i * diagonal d = diagonal d * S.QA i := by
  ext l m
  rw [mul_diagonal, diagonal_mul]
  by_cases hm : m = S.pi i l
  · rw [hm, h]; ring
  · have : S.QA i l m = 0 := by
      show ((S.A i l m : ℤ) : ℚ) = 0
      rw [S.A_eq_zero_of_ne i hm]; simp
    rw [this]; ring

/-- a diagonal matrix anticommutes with `B` when its entries change sign along the edges -/
lemma diag_anti_B (d : ι → ℚ) (h : ∀ l m, S.B l m ≠ 0 → d m = -d l) :
    qz S.B * diagonal d = -(diagonal d * qz S.B) := by
  ext l m
  rw [mul_diagonal, Matrix.neg_apply, diagonal_mul]
  by_cases hm : S.B l m = 0
  · rw [qz_apply, hm]; simp
  · rw [h l m hm]; ring

/-- the case without an element of `E` mapping `u` to a neighbour: `U` is even -/
lemma even_of_no_rho {u : ι} (h16 : (S.blk u).card = 16)
    (hno : ∀ g : FamR.E5, S.act g u ∉ S.N u) : ¬ S.IsOdd (S.blk u) := by
  classical
  have hU := S.isUnion_blk u
  -- the class of a coordinate
  let cls : ι → Prop := fun l => ∃ g : FamR.E5, S.act g l = u ∨ S.act g l = S.star u
  have hno' : ∀ g : FamR.E5, ∀ x ∈ S.N u, S.act g x ≠ u ∧ S.act g x ≠ S.star u := by
    intro g x hx
    constructor
    · intro h
      apply hno g
      have := S.act_N g hx
      rw [h] at this
      rwa [S.mem_N_comm] at this
    · intro h
      apply hno g
      have := S.act_N g hx
      rw [h, S.mem_N_comm, S.N_star] at this
      exact this
  have hpi : ∀ i l, cls (S.pi i l) ↔ cls l := by
    intro i l
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g + Pi.single i 1, ?_⟩
      rwa [S.act_add, S.act_single]
    · rintro ⟨g, hg⟩
      refine ⟨g + Pi.single i 1, ?_⟩
      rwa [S.act_add, S.act_single, S.pi_pi]
  have hedge : ∀ l ∈ S.blk u, ∀ m ∈ S.N l, (cls l ↔ ¬ cls m) := by
    intro l hl m hm
    obtain ⟨g, x, hx, rfl⟩ := S.blk_image hl
    rcases S.mem_cyc.mp hx with rfl | rfl | hxN
    · -- `x = u`
      refine ⟨fun _ => ?_, fun _ => ⟨g, Or.inl (S.act_act g x)⟩⟩
      rintro ⟨h, hh⟩
      have hm' := S.act_N h hm
      rw [← S.act_add] at hm'
      rcases hh with hh | hh
      · rw [hh, S.mem_N_comm] at hm'; exact hno _ hm'
      · rw [hh, S.mem_N_comm, S.N_star] at hm'; exact hno _ hm'
    · -- `x = u*`
      refine ⟨fun _ => ?_, fun _ => ⟨g, Or.inr (S.act_act g _)⟩⟩
      rintro ⟨h, hh⟩
      have hm' := S.act_N h hm
      rw [← S.act_add, S.act_star, S.N_star] at hm'
      rcases hh with hh | hh
      · rw [hh, S.mem_N_comm] at hm'; exact hno _ hm'
      · rw [hh, S.mem_N_comm, S.N_star] at hm'; exact hno _ hm'
    · -- `x ∈ N u`
      constructor
      · rintro ⟨h, hh⟩
        rw [← S.act_add] at hh
        rcases hh with hh | hh
        · exact absurd hh (hno' _ x hxN).1
        · exact absurd hh (hno' _ x hxN).2
      · intro hnm
        have hm' := S.act_N g hm
        rw [S.act_act, S.N_of_mem_N hxN] at hm'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
        exact absurd ⟨g, hm'⟩ hnm
  -- the matrix `Δ`
  let d : ι → ℚ := fun l => if l ∈ S.blk u then (if cls l then 1 else -1) else 0
  have hdpi : ∀ i l, d (S.pi i l) = d l := by
    intro i l
    simp only [d, (S.pi_mem_iff hU i l), hpi i l]
  have hdB : ∀ l m, S.B l m ≠ 0 → d m = -d l := by
    intro l m hlm
    have hmN : m ∈ S.N l := S.mem_N.mpr hlm
    have hiff : l ∈ S.blk u ↔ m ∈ S.blk u := by
      have : S.blk m = S.blk l := S.blk_of_B hlm
      constructor
      · intro hl; rw [← S.blk_eq_of_mem hl, ← this]; exact S.self_mem_blk m
      · intro hm; rw [← S.blk_eq_of_mem hm, this]; exact S.self_mem_blk l
    simp only [d]
    by_cases hl : l ∈ S.blk u
    · rw [if_pos hl, if_pos (hiff.mp hl)]
      have := hedge l hl m hmN
      by_cases hc : cls l
      · rw [if_pos hc, if_neg (this.mp hc)]
      · rw [if_neg hc, if_pos (by by_contra h; exact hc (this.mpr h))]; norm_num
    · rw [if_neg hl, if_neg (fun h => hl (hiff.mpr h))]; norm_num
  have hdd : diagonal d * diagonal d = ind (S.blk u) := by
    rw [diagonal_mul_diagonal]
    unfold ind
    congr 1
    funext l
    simp only [d]
    split_ifs <;> norm_num
  have hΔA : ∀ i, S.QA i * diagonal d = diagonal d * S.QA i := fun i => S.diag_comm_A i d (hdpi i)
  have hΔB := S.diag_anti_B d hdB
  have hΔJ : qz S.J * diagonal d = diagonal d * qz S.J := by
    unfold Set53.J
    simp only [qz_mul]
    simp only [Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc, hΔA]
  have hJs : (qz S.J)ᵀ = -qz S.J := by rw [← qz_transpose, S.J_skew, qz_neg]
  have hJJ : qz S.J * qz S.J = -1 := by rw [← qz_mul, S.J_sq, qz_neg, qz_one]
  have hJA : ∀ i, S.QA i * qz S.J = qz S.J * S.QA i := fun i => by
    rw [← qz_mul, ← qz_mul, S.J_comm_A]
  have hJB : qz S.B * qz S.J = -(qz S.J * qz S.B) := by
    rw [← qz_mul, ← qz_mul, S.J_anti_B, qz_neg]
  refine S.even_a' (diagonal d * qz S.J) ⟨fun i => ?_, ?_⟩ (fun l m h => ?_) ?_ ?_
  · rw [← Matrix.mul_assoc, hΔA i, Matrix.mul_assoc, hJA i, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, hΔB, Matrix.neg_mul, Matrix.mul_assoc, hJB, Matrix.mul_neg, neg_neg,
      Matrix.mul_assoc]
  · rw [diagonal_mul] at h
    have h1 : d l ≠ 0 := left_ne_zero_of_mul h
    have h2 : qz S.J l m ≠ 0 := right_ne_zero_of_mul h
    have hl : l ∈ S.blk u := by
      by_contra hl; apply h1; simp only [d, if_neg hl]
    refine ⟨hl, ?_⟩
    have := S.bd_J l m h2
    rw [← S.blk_eq_of_mem hl, ← this]; exact S.self_mem_blk m
  · rw [transpose_mul, hJs, diagonal_transpose, Matrix.neg_mul, ← hΔJ]
  · calc diagonal d * qz S.J * (diagonal d * qz S.J)
        = diagonal d * (qz S.J * diagonal d) * qz S.J := by simp only [Matrix.mul_assoc]
      _ = (diagonal d * diagonal d) * (qz S.J * qz S.J) := by
        rw [hΔJ]; simp only [Matrix.mul_assoc]
      _ = -ind (S.blk u) := by rw [hdd, hJJ, Matrix.mul_neg, Matrix.mul_one]

/-- an element `ρ` of `E` mapping `u` to a neighbour maps every coordinate of the block to a
neighbour -/
lemma rho_nbr {u : ι} {ρ : FamR.E5} (hρ : S.act ρ u ∈ S.N u) :
    ∀ l ∈ S.blk u, S.act ρ l ∈ S.N l := by
  have hx : ∀ x ∈ S.cyc u, S.act ρ x ∈ S.N x := by
    intro x hx
    rcases S.mem_cyc.mp hx with rfl | rfl | hxN
    · exact hρ
    · rw [S.act_star, S.N_star]; exact S.star_mem_N hρ
    · rw [S.N_eq_pair hρ] at hxN
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxN
      rcases hxN with rfl | rfl
      · rw [S.act_act]; exact S.mem_N_comm.mp hρ
      · rw [S.act_star, S.act_act, S.N_star, S.N_of_mem_N hρ]; simp
  intro l hl
  obtain ⟨g, x, hxc, rfl⟩ := S.blk_image hl
  rw [S.act_comm]
  exact S.act_N g (hx x hxc)

lemma QA_mul_apply' (i : Fin 5) (X : Matrix ι ι ℚ) (l m : ι) :
    (S.QA i * X) l m = (S.sg i l : ℚ) * X (S.pi i l) m := by
  rw [mul_apply, Finset.sum_eq_single (S.pi i l)]
  · rfl
  · intro b _ hb
    show ((S.A i l b : ℤ) : ℚ) * X b m = 0
    rw [S.A_eq_zero_of_ne i hb]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_QA_apply' (i : Fin 5) (X : Matrix ι ι ℚ) (l m : ι) :
    (X * S.QA i) l m = X l (S.pi i m) * (S.sg i (S.pi i m) : ℚ) := by
  rw [mul_apply, Finset.sum_eq_single (S.pi i m)]
  · congr 1
    show ((S.A i (S.pi i m) m : ℤ) : ℚ) = _
    unfold FamR.sg; rw [S.pi_pi]
  · intro b _ hb
    have : m ≠ S.pi i b := by intro h'; apply hb; rw [h', S.pi_pi]
    show X l b * ((S.A i b m : ℤ) : ℚ) = 0
    rw [S.A_eq_zero_of_ne i this]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- the matrix `K = M' - M''` for an element `ρ` -/
def Km (u : ι) (ρ : FamR.E5) : Matrix ι ι ℚ :=
  Matrix.of fun l m => if l ∈ S.blk u then (if m = S.act ρ l then (1 : ℚ) else -1) * (S.B l m : ℚ)
    else 0

lemma Km_apply (u : ι) (ρ : FamR.E5) (l m : ι) :
    S.Km u ρ l m = if l ∈ S.blk u then (if m = S.act ρ l then (1 : ℚ) else -1) * (S.B l m : ℚ)
      else 0 := rfl

/-- the sign `σ` is symmetric -/
lemma sigma_symm (ρ : FamR.E5) (l m : ι) : (m = S.act ρ l) ↔ (l = S.act ρ m) := by
  constructor
  · rintro rfl; rw [S.act_act]
  · rintro rfl; rw [S.act_act]

lemma blk_iff_of_B {u l m : ι} (h : S.B l m ≠ 0) : l ∈ S.blk u ↔ m ∈ S.blk u := by
  have : S.blk m = S.blk l := S.blk_of_B h
  constructor
  · intro hl; rw [← S.blk_eq_of_mem hl, ← this]; exact S.self_mem_blk m
  · intro hm; rw [← S.blk_eq_of_mem hm, this]; exact S.self_mem_blk l

lemma Km_symm (u : ι) (ρ : FamR.E5) : (S.Km u ρ)ᵀ = -S.Km u ρ := by
  ext l m
  rw [transpose_apply, Matrix.neg_apply, Km_apply, Km_apply]
  by_cases hB : S.B m l = 0
  · have hB' : S.B l m = 0 := by
      have := congrFun (congrFun S.skB l) m
      rw [transpose_apply, Matrix.neg_apply] at this
      rw [← neg_eq_zero, ← this, hB]
    simp [hB, hB']
  · have hskew : (S.B m l : ℚ) = -(S.B l m : ℚ) := by
      have := congrFun (congrFun S.skB l) m
      rw [transpose_apply, Matrix.neg_apply] at this
      exact_mod_cast this
    have hiff := S.blk_iff_of_B (u := u) hB
    rw [hskew]
    by_cases hm : m ∈ S.blk u
    · rw [if_pos hm, if_pos (hiff.mp hm)]
      have : (l = S.act ρ m) ↔ (m = S.act ρ l) := (S.sigma_symm ρ l m).symm
      by_cases h1 : m = S.act ρ l
      · rw [if_pos (this.mpr h1), if_pos h1]; ring
      · rw [if_neg (fun h => h1 (this.mp h)), if_neg h1]; ring
    · rw [if_neg hm, if_neg (fun h => hm (hiff.mpr h))]; ring

/-- the signs along a path `l, m, l'` of length two -/
lemma sigma_path {u : ι} {ρ : FamR.E5} (hρ : S.act ρ u ∈ S.N u) {l m l' : ι}
    (hl : l ∈ S.blk u) (hm : m ∈ S.N l) (hl' : l' ∈ S.N m) (hne : l ≠ l') :
    (if m = S.act ρ l then (1 : ℚ) else -1) * (if l' = S.act ρ m then (1 : ℚ) else -1) = -1 := by
  have hmU : m ∈ S.blk u := by
    rw [← S.blk_eq_of_mem hl]; exact S.N_sub_blk l hm
  have hNm : S.N m = {l, S.star l} := S.N_of_mem_N hm
  have hl'' : l' = S.star l := by
    rw [hNm] at hl'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl'
    rcases hl' with h | h
    · exact absurd h.symm hne
    · exact h
  subst hl''
  have hρm := S.rho_nbr hρ m hmU
  rw [hNm] at hρm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hρm
  by_cases h1 : m = S.act ρ l
  · have h2 : S.act ρ m = l := by rw [h1, S.act_act]
    rw [if_pos h1, if_neg (by rw [h2]; exact (S.star_ne l))]; norm_num
  · have h2 : S.act ρ m ≠ l := fun h => h1 (by rw [← h, S.act_act])
    have h3 : S.act ρ m = S.star l := hρm.resolve_left h2
    rw [if_neg h1, if_pos h3.symm]; norm_num

lemma Km_sq {u : ι} {ρ : FamR.E5} (hρ : S.act ρ u ∈ S.N u) :
    S.Km u ρ * S.Km u ρ = (-2 : ℚ) • ind (S.blk u) := by
  have hBB : ∀ l l', ∑ m, (S.B l m : ℚ) * S.B m l' = if l = l' then -2 else 0 := by
    intro l l'
    have := congrFun (congrFun S.sqB l) l'
    rw [mul_apply, Matrix.smul_apply, one_apply] at this
    have h' : ((∑ m, S.B l m * S.B m l' : ℤ) : ℚ) = ((-2 • if l = l' then (1 : ℤ) else 0 : ℤ) : ℚ) := by
      rw [this]
    push_cast at h'
    rw [h']; split_ifs <;> simp
  ext l l'
  rw [mul_apply, Matrix.smul_apply, ind_apply, smul_eq_mul]
  have hterm : ∀ m, S.Km u ρ l m * S.Km u ρ m l' = (if l = l' then (1 : ℚ) else -1) *
      (if l ∈ S.blk u then (S.B l m : ℚ) * S.B m l' else 0) := by
    intro m
    rw [Km_apply, Km_apply]
    by_cases hl : l ∈ S.blk u
    · rw [if_pos hl, if_pos hl]
      by_cases hlm : S.B l m = 0
      · simp [hlm]
      · have hmU := (S.blk_iff_of_B (u := u) hlm).mp hl
        rw [if_pos hmU]
        by_cases hml : S.B m l' = 0
        · simp [hml]
        · by_cases hll : l = l'
          · subst hll
            have hs : (m = S.act ρ l) ↔ (l = S.act ρ m) := S.sigma_symm ρ l m
            rw [if_pos rfl]
            by_cases h1 : m = S.act ρ l
            · rw [if_pos h1, if_pos (hs.mp h1)]; ring
            · rw [if_neg h1, if_neg (fun h => h1 (hs.mpr h))]; ring
          · have hp := S.sigma_path hρ hl (S.mem_N.mpr hlm) (S.mem_N.mpr hml) hll
            rw [if_neg hll]
            linear_combination (S.B l m : ℚ) * S.B m l' * hp
    · rw [if_neg hl, if_neg hl]; ring
  rw [Finset.sum_congr rfl (fun m _ => hterm m), ← Finset.mul_sum]
  by_cases hl : l ∈ S.blk u
  · simp only [if_pos hl]
    rw [hBB]
    by_cases hll : l = l'
    · subst hll; simp only [hl, and_self, if_true]; ring
    · simp only [hll, false_and, if_false]; ring
  · simp only [Finset.sum_const_zero, mul_zero, hl, and_false, if_false]

/-! ### Sign algebra in a ring -/

lemma ring_sq {R : Type*} [Ring R] {j k b : R} (hbj : b * j = -(j * b)) (hkj : k * j = -(j * k))
    (hkb : k * b = -(b * k)) (hjj : j * j = -1) : (j * k * b) * (j * k * b) = k * k * (b * b) := by
  have hbk : b * k = -(k * b) := by rw [hkb, neg_neg]
  calc (j * k * b) * (j * k * b) = j * k * (b * j) * k * b := by noncomm_ring
    _ = -(j * (k * j) * b * k * b) := by rw [hbj]; noncomm_ring
    _ = (j * j) * k * (b * k) * b := by rw [hkj]; noncomm_ring
    _ = k * k * (b * b) := by rw [hjj, hbk]; noncomm_ring

lemma ring_tr {R : Type*} [Ring R] {j k b : R} (hbj : b * j = -(j * b)) (hkj : k * j = -(j * k))
    (hkb : k * b = -(b * k)) : b * k * j = -(j * k * b) := by
  have hbk : b * k = -(k * b) := by rw [hkb, neg_neg]
  calc b * k * j = b * (k * j) := by noncomm_ring
    _ = -((b * j) * k) := by rw [hkj]; noncomm_ring
    _ = j * (b * k) := by rw [hbj]; noncomm_ring
    _ = -(j * k * b) := by rw [hbk]; noncomm_ring

lemma ring_comm_a {R : Type*} [Ring R] {a j k b : R} (haj : a * j = j * a) (hak : a * k = -(k * a))
    (hab : a * b = -(b * a)) : a * (j * k * b) = j * k * b * a := by
  calc a * (j * k * b) = (a * j) * k * b := by noncomm_ring
    _ = j * (a * k) * b := by rw [haj]; noncomm_ring
    _ = -(j * k * (a * b)) := by rw [hak]; noncomm_ring
    _ = j * k * b * a := by rw [hab]; noncomm_ring

lemma ring_comm_b {R : Type*} [Ring R] {j k b : R} (hbj : b * j = -(j * b))
    (hbk : b * k = -(k * b)) : b * (j * k * b) = j * k * b * b := by
  calc b * (j * k * b) = (b * j) * k * b := by noncomm_ring
    _ = -(j * (b * k) * b) := by rw [hbj]; noncomm_ring
    _ = j * k * b * b := by rw [hbk]; noncomm_ring

lemma ring_tr2 {R : Type*} [Ring R] {j k b c : R} (hcj : c * j = -(j * c)) (hbj : b * j = -(j * b))
    (hjj : j * j = -1) : (j * b * c) * (j * k * b) = -(b * (c * k * b)) := by
  calc (j * b * c) * (j * k * b) = j * b * (c * j) * k * b := by noncomm_ring
    _ = -(j * (b * j) * c * k * b) := by rw [hcj]; noncomm_ring
    _ = (j * j) * b * c * k * b := by rw [hbj]; noncomm_ring
    _ = -(b * (c * k * b)) := by rw [hjj]; noncomm_ring

/-! ### The matrices over `ℚ` -/

lemma qJ_A (i : Fin 5) : S.QA i * qz S.J = qz S.J * S.QA i := by
  rw [← qz_mul, ← qz_mul, S.J_comm_A]

lemma qJ_B : qz S.B * qz S.J = -(qz S.J * qz S.B) := by
  rw [← qz_mul, ← qz_mul, S.J_anti_B, qz_neg]

lemma qJ_C : qz S.C * qz S.J = -(qz S.J * qz S.C) := by
  rw [← qz_mul, ← qz_mul, S.J_anti_C, qz_neg]

lemma qA_B (i : Fin 5) : S.QA i * qz S.B = -(qz S.B * S.QA i) := by
  rw [← qz_mul, ← qz_mul, S.acAB' i, qz_neg]

lemma qJ_sq : qz S.J * qz S.J = -1 := by rw [← qz_mul, S.J_sq, qz_neg, qz_one]

lemma qB_sq : qz S.B * qz S.B = (-2 : ℚ) • (1 : Matrix ι ι ℚ) := by
  rw [← qz_mul, S.sqB, qz_smul, qz_one]; norm_num

lemma qJ_eq : qz S.J = S.QA 0 * S.QA 1 * S.QA 2 * S.QA 3 * S.QA 4 := by
  unfold Set53.J; simp only [qz_mul]

lemma B_skew_q (l a : ι) : (S.B a l : ℚ) = -(S.B l a : ℚ) := by
  have := congrFun (congrFun S.skB l) a
  rw [transpose_apply, Matrix.neg_apply] at this
  exact_mod_cast this

lemma B_sq_q {l a : ι} (h : S.B l a ≠ 0) : (S.B l a : ℚ) * (S.B l a : ℚ) = 1 := by
  exact_mod_cast S.B_sq_of_ne h

lemma act_pi (g : FamR.E5) (i : Fin 5) (l : ι) : S.act g (S.pi i l) = S.pi i (S.act g l) := by
  rw [← S.act_single, ← S.act_single, S.act_comm]

/-- the support of `J` -/
lemma J_supp {l m : ι} (h : S.J l m ≠ 0) : m = S.act g0 l := by
  have hsupp : ∀ (X : Matrix ι ι ℤ) (f : ι → ι), (∀ l m, X l m ≠ 0 → m = f l) → ∀ i : Fin 5,
      ∀ l m, (X * S.A i) l m ≠ 0 → m = S.pi i (f l) := by
    intro X f hX i l m h
    rw [S.mul_A_apply] at h
    rw [← hX _ _ (left_ne_zero_of_mul h), S.pi_pi]
  have h0 : ∀ l m, S.A 0 l m ≠ 0 → m = S.pi 0 l := fun l m h => (S.A_ne_zero_iff 0 l m).mp h
  have h4 := hsupp _ _ (hsupp _ _ (hsupp _ _ (hsupp _ _ h0 1) 2) 3) 4 l m h
  rw [h4]
  have : (g0 : FamR.E5) = Pi.single 4 1 + Pi.single 3 1 + Pi.single 2 1 + Pi.single 1 1 +
      Pi.single 0 1 := by
    funext i; fin_cases i <;> simp [g0]
  rw [this]
  simp only [S.act_add, S.act_single]

/-! ### The matrix `K` -/

lemma Km_A {u : ι} (ρ : FamR.E5) (i : Fin 5) : S.QA i * S.Km u ρ = -(S.Km u ρ * S.QA i) := by
  ext l m
  rw [S.QA_mul_apply', Matrix.neg_apply, S.mul_QA_apply', Km_apply, Km_apply]
  have hB := congrFun (congrFun (S.acAB' i) l) m
  rw [S.A_mul_apply, Matrix.neg_apply, S.mul_A_apply] at hB
  have hBq : (S.sg i l : ℚ) * (S.B (S.pi i l) m : ℚ) =
      -((S.B l (S.pi i m) : ℚ) * (S.sg i (S.pi i m) : ℚ)) := by exact_mod_cast hB
  have hmem : S.pi i l ∈ S.blk u ↔ l ∈ S.blk u := by
    rw [S.mem_blk_iff, S.mem_blk_iff, S.blk_pi]
  have hsig : (m = S.act ρ (S.pi i l)) ↔ (S.pi i m = S.act ρ l) := by
    rw [S.act_pi]
    constructor
    · rintro rfl; rw [S.pi_pi]
    · intro h; rw [← h, S.pi_pi]
  by_cases hl : l ∈ S.blk u
  · rw [if_pos (hmem.mpr hl), if_pos hl]
    by_cases hs : S.pi i m = S.act ρ l
    · rw [if_pos (hsig.mpr hs), if_pos hs]; linear_combination hBq
    · rw [if_neg (fun h => hs (hsig.mp h)), if_neg hs]; linear_combination -hBq
  · rw [if_neg (fun h => hl (hmem.mp h)), if_neg hl]; ring

lemma Km_J {u : ι} (ρ : FamR.E5) : S.Km u ρ * qz S.J = -(qz S.J * S.Km u ρ) := by
  have h : ∀ i, SC (-1) (S.Km u ρ) (S.QA i) := fun i => by
    unfold SC
    rw [neg_smul, one_smul, S.Km_A ρ i, neg_neg]
  have := ((((h 0).mul (h 1)).mul (h 2)).mul (h 3)).mul (h 4)
  unfold SC at this
  rw [S.qJ_eq, this, show ((-1) * (-1) * (-1) * (-1) * (-1) : ℤ) = -1 by norm_num, neg_smul,
    one_smul]

lemma Km_B {u : ι} {ρ : FamR.E5} (hρ : S.act ρ u ∈ S.N u) :
    S.Km u ρ * qz S.B = -(qz S.B * S.Km u ρ) := by
  ext l m
  rw [Matrix.neg_apply, mul_apply, mul_apply, ← add_eq_zero_iff_eq_neg, ← Finset.sum_add_distrib]
  have hterm : ∀ a, S.Km u ρ l a * qz S.B a m + qz S.B l a * S.Km u ρ a m =
      if l ∈ S.blk u then ((if a = S.act ρ l then (1 : ℚ) else -1) +
        (if m = S.act ρ a then (1 : ℚ) else -1)) * ((S.B l a : ℚ) * S.B a m) else 0 := by
    intro a
    simp only [Km_apply, qz_apply]
    by_cases hla : S.B l a = 0
    · simp [hla]
    · have hiff := S.blk_iff_of_B (u := u) hla
      by_cases hl : l ∈ S.blk u
      · rw [if_pos hl, if_pos (hiff.mp hl), if_pos hl]; ring
      · rw [if_neg hl, if_neg (fun h => hl (hiff.mpr h)), if_neg hl]; ring
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  by_cases hl : l ∈ S.blk u
  · simp only [if_pos hl]
    by_cases hlm : l = m
    · subst m
      have hρl := S.rho_nbr hρ l hl
      have hsym : ∀ a, (if l = S.act ρ a then (1 : ℚ) else -1) =
          (if a = S.act ρ l then (1 : ℚ) else -1) := by
        intro a
        by_cases h : a = S.act ρ l
        · rw [if_pos h, if_pos ((S.sigma_symm ρ l a).mp h)]
        · rw [if_neg h, if_neg (fun h' => h ((S.sigma_symm ρ l a).mpr h'))]
      simp only [hsym]
      rw [← Finset.sum_subset (Finset.subset_univ (S.N l))]
      · rw [S.N_eq_pair hρl, Finset.sum_pair (S.star_ne _).symm, if_pos rfl,
          if_neg (S.star_ne _)]
        have hB1 := S.B_sq_q (S.mem_N.mp hρl)
        have hB2 := S.B_sq_q (S.mem_N.mp (S.star_mem_N hρl))
        rw [S.B_skew_q l (S.act ρ l), S.B_skew_q l (S.star (S.act ρ l))]
        linear_combination (-2 : ℚ) * hB1 + 2 * hB2
      · intro a _ ha
        rw [S.mem_N] at ha
        push Not at ha
        rw [ha]; simp
    · apply Finset.sum_eq_zero
      intro a _
      by_cases hla : S.B l a = 0
      · simp [hla]
      by_cases ham : S.B a m = 0
      · simp [ham]
      have hp := S.sigma_path hρ hl (S.mem_N.mpr hla) (S.mem_N.mpr ham) hlm
      have : (if a = S.act ρ l then (1 : ℚ) else -1) + (if m = S.act ρ a then (1 : ℚ) else -1) = 0 := by
        rcases em (a = S.act ρ l) with h1 | h1 <;> rcases em (m = S.act ρ a) with h2 | h2
        · rw [if_pos h1, if_pos h2] at hp; norm_num at hp
        · rw [if_pos h1, if_neg h2]; norm_num
        · rw [if_neg h1, if_pos h2]; norm_num
        · rw [if_neg h1, if_neg h2] at hp; norm_num at hp
      rw [this, zero_mul]
  · simp only [if_neg hl, Finset.sum_const_zero]

lemma Km_supp {u : ι} {ρ : FamR.E5} {a b : ι} (h : S.Km u ρ a b ≠ 0) :
    a ∈ S.blk u ∧ S.B a b ≠ 0 := by
  rw [Km_apply] at h
  by_cases ha : a ∈ S.blk u
  · rw [if_pos ha] at h
    exact ⟨ha, fun hB => h (by rw [hB, Int.cast_zero, mul_zero])⟩
  · rw [if_neg ha] at h; exact absurd rfl h

lemma Km_dy (u : ι) (ρ : FamR.E5) : DyMat (S.Km u ρ) := by
  intro a b
  rw [Km_apply]
  by_cases ha : a ∈ S.blk u
  · rw [if_pos ha]
    refine isDy_mul ?_ (isDy_int _)
    split_ifs
    · exact ⟨1, 0, by norm_num⟩
    · exact ⟨-1, 0, by norm_num⟩
  · rw [if_neg ha]; exact isDy_zero

lemma trace_CK (u : ι) (ρ : FamR.E5) : (qz S.C * S.Km u ρ).trace = 0 := by
  unfold Matrix.trace
  apply Finset.sum_eq_zero
  intro l _
  rw [Matrix.diag_apply, mul_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases hK : S.Km u ρ a l = 0
  · rw [hK, mul_zero]
  · have hB := (S.Km_supp hK).2
    have hBl : S.B l a ≠ 0 := by
      intro h0
      have := S.B_skew_q l a
      rw [h0, Int.cast_zero, neg_zero] at this
      exact hB (by exact_mod_cast this)
    rcases S.dBC l a with h | h
    · exact absurd h hBl
    · rw [qz_apply, h, Int.cast_zero, zero_mul]

lemma trace_restr_mul {X Y : Matrix ι ι ℚ} {P : Finset ι} (hY : LiesIn Y P P) :
    (restr X P P * Y).trace = (X * Y).trace := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro l _
  rw [Matrix.diag_apply, Matrix.diag_apply, mul_apply, mul_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [restr_apply]
  by_cases h : Y a l = 0
  · rw [h, mul_zero, mul_zero]
  · rw [if_pos ⟨(hY a l h).2, (hY a l h).1⟩]

/-! ### The matrix `Ξ = ½ J K B` -/

/-- `Ξ = ½ J K B = J M' M''` -/
def XiS (u : ι) (ρ : FamR.E5) : Matrix ι ι ℚ := (1 / 2 : ℚ) • (qz S.J * S.Km u ρ * qz S.B)

lemma XiS_supp {u : ι} {ρ : FamR.E5} {l m : ι} (h : S.XiS u ρ l m ≠ 0) :
    ∃ a b, S.J l a ≠ 0 ∧ S.Km u ρ a b ≠ 0 ∧ S.B b m ≠ 0 := by
  unfold XiS at h
  rw [Matrix.smul_apply, smul_eq_mul, mul_apply] at h
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  have h1 := left_ne_zero_of_mul hb
  have h2 := right_ne_zero_of_mul hb
  rw [mul_apply] at h1
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  refine ⟨a, b, ?_, right_ne_zero_of_mul ha, ?_⟩
  · have := left_ne_zero_of_mul ha
    rw [qz_apply] at this; exact_mod_cast this
  · rw [qz_apply] at h2; exact_mod_cast h2

lemma XiS_lies (u : ι) (ρ : FamR.E5) : LiesIn (S.XiS u ρ) (S.blk u) (S.blk u) := by
  intro l m h
  obtain ⟨a, b, hJ, hK, hB⟩ := S.XiS_supp h
  obtain ⟨ha, hab⟩ := S.Km_supp hK
  have hbU := (S.blk_iff_of_B (u := u) hab).mp ha
  have hmU := (S.blk_iff_of_B (u := u) hB).mp hbU
  have hlU : l ∈ S.blk u := by
    have := S.bd_J l a (by rw [qz_apply]; exact_mod_cast hJ)
    rw [S.mem_blk_iff, ← this, ← S.mem_blk_iff]; exact ha
  exact ⟨hlU, hmU⟩

lemma XiS_dy (u : ι) (ρ : FamR.E5) : DyMat (S.XiS u ρ) :=
  dyMat_smul ⟨1, 1, by norm_num⟩ (dyMat_mul (dyMat_mul (dyMat_qz _) (S.Km_dy u ρ)) (dyMat_qz _))

lemma XiS_symm {u : ι} {ρ : FamR.E5} (hρ : S.act ρ u ∈ S.N u) : (S.XiS u ρ)ᵀ = S.XiS u ρ := by
  unfold XiS
  rw [transpose_smul, transpose_mul, transpose_mul, ← qz_transpose, ← qz_transpose, S.J_skew,
    S.skB, qz_neg, qz_neg, S.Km_symm]
  congr 1
  rw [show -qz S.B * (-S.Km u ρ * -qz S.J) = -(qz S.B * S.Km u ρ * qz S.J) by noncomm_ring,
    ring_tr S.qJ_B (S.Km_J ρ) (S.Km_B hρ), neg_neg]

lemma XiS_equiv {u : ι} {ρ : FamR.E5} (hρ : S.act ρ u ∈ S.N u) : S.IsEquiv (S.XiS u ρ) := by
  have hKB' : qz S.B * S.Km u ρ = -(S.Km u ρ * qz S.B) := by rw [S.Km_B hρ, neg_neg]
  refine ⟨fun i => ?_, ?_⟩
  · unfold XiS
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    exact ring_comm_a (S.qJ_A i) (S.Km_A ρ i) (S.qA_B i)
  · unfold XiS
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    exact ring_comm_b S.qJ_B hKB'

lemma XiS_sq {u : ι} {ρ : FamR.E5} (hρ : S.act ρ u ∈ S.N u) :
    S.XiS u ρ * S.XiS u ρ = ind (S.blk u) := by
  unfold XiS
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ring_sq S.qJ_B (S.Km_J ρ) (S.Km_B hρ) S.qJ_sq,
    S.Km_sq hρ, S.qB_sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul]
  norm_num

lemma XiS_trace (u : ι) (ρ : FamR.E5) :
    (S.Zm (S.blk u) (S.blk u) * S.XiS u ρ).trace = 0 := by
  unfold Set53.Zm
  rw [qz_restr, trace_restr_mul (S.XiS_lies u ρ)]
  have hZ : qz S.Z = qz S.J * qz S.B * qz S.C := by
    unfold Set53.Z Set53.H; simp only [qz_mul]
  have e : qz S.C * S.Km u ρ * qz S.B * qz S.B = (-2 : ℚ) • (qz S.C * S.Km u ρ) := by
    rw [Matrix.mul_assoc (qz S.C * S.Km u ρ), S.qB_sq, Matrix.mul_smul, Matrix.mul_one]
  rw [hZ, show S.XiS u ρ = (1 / 2 : ℚ) • (qz S.J * S.Km u ρ * qz S.B) from rfl, Matrix.mul_smul,
    Matrix.trace_smul, ring_tr2 S.qJ_C S.qJ_B S.qJ_sq, Matrix.trace_neg,
    Matrix.trace_mul_comm (qz S.B), e, Matrix.trace_smul, S.trace_CK]
  simp

lemma XiS_diag {u : ι} (h16 : (S.blk u).card = 16) (hodd : S.IsOdd (S.blk u)) (ρ : FamR.E5)
    (l : ι) : S.XiS u ρ l l = 0 := by
  by_contra h
  obtain ⟨a, b, hJ, hK, hB⟩ := S.XiS_supp h
  obtain ⟨ha, hab⟩ := S.Km_supp hK
  have hbl : b ∈ S.N l := S.mem_N_comm.mp (S.mem_N.mpr hB)
  have hab' : a ∈ S.N b := S.mem_N_comm.mp (S.mem_N.mpr hab)
  rw [S.N_of_mem_N hbl] at hab'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hab'
  have haJ := S.J_supp hJ
  rcases hab' with h1 | h1
  · rw [h1] at hJ
    have := congrFun (congrFun S.J_skew l) l
    rw [transpose_apply, Matrix.neg_apply] at this
    exact hJ (by omega)
  · rw [h1] at ha haJ
    have hlU : l ∈ S.blk u := by
      rw [S.mem_blk_iff] at ha ⊢; rwa [S.blk_star] at ha
    have hc : S.cyc (S.act g0 l) = S.cyc l := by rw [← haJ, S.cyc_star]
    exact S.even_c16 (by rw [S.blk_eq_of_mem hlU]; exact h16) hc
      (by rw [S.blk_eq_of_mem hlU]; exact hodd)

/-- part (a) of the lemma on odd blocks of dimension `16` -/
theorem S_a {u : ι} (h16 : (S.blk u).card = 16) (hodd : S.IsOdd (S.blk u)) :
    ∃ Ξ : Matrix ι ι ℚ, Ξᵀ = Ξ ∧ S.IsEquiv Ξ ∧ LiesIn Ξ (S.blk u) (S.blk u) ∧
      DyMat Ξ ∧ Ξ * Ξ = ind (S.blk u) ∧ (∀ l, Ξ l l = 0) ∧
      (S.Zm (S.blk u) (S.blk u) * Ξ).trace = 0 := by
  by_cases hρ : ∃ ρ : FamR.E5, S.act ρ u ∈ S.N u
  · obtain ⟨ρ, hρ⟩ := hρ
    exact ⟨S.XiS u ρ, S.XiS_symm hρ, S.XiS_equiv hρ, S.XiS_lies u ρ, S.XiS_dy u ρ, S.XiS_sq hρ,
      S.XiS_diag h16 hodd ρ, S.XiS_trace u ρ⟩
  · push Not at hρ
    exact absurd hodd (S.even_of_no_rho h16 hρ)

end

end Set53
end ODs
