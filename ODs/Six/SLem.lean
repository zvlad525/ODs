import ODs.Six.SLemA

/-!
# The lemma on odd blocks of dimension `16`
-/

open Matrix Finset

namespace ODs
namespace Set53

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

lemma isDy_two_zpow (k : ℤ) : IsDy ((2 : ℚ) ^ k) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact ⟨2 ^ n, 0, by simp⟩
  · exact ⟨1, n, by simp [_root_.zpow_neg]⟩

lemma isDy_dot {v w : ι → ℚ} (hv : ∀ j, IsDy (v j)) (hw : ∀ j, IsDy (w j)) : IsDy (v ⬝ᵥ w) :=
  isDy_sum _ _ (fun j _ => isDy_mul (hv j) (hw j))

/-- an integer that is invertible in `ℤ[1/2]` is `± 2^k` -/
lemma int_unit_dy {D : ℤ} {w : ℚ} (hw : IsDy w) (h : (D : ℚ) * w = 1) :
    ∃ k : ℕ, D = 2 ^ k ∨ D = -2 ^ k := by
  obtain ⟨m, n, rfl⟩ := hw
  have h2 : D * m = 2 ^ n := by
    have : (D : ℚ) * m = 2 ^ n := by
      field_simp at h; linarith
    exact_mod_cast this
  have hdvd : D.natAbs ∣ 2 ^ n := by
    have := Int.natAbs_dvd_natAbs.mpr (Dvd.intro m h2)
    simpa using this
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  refine ⟨k, ?_⟩
  rcases Int.natAbs_eq D with hD | hD <;> rw [hD, hk] <;> push_cast <;> simp

/-- a positive number of `ℤ[1/2]` dividing a power of `2` in `ℤ[1/2]` is a power of `2` -/
lemma dy_pow2 {x y : ℚ} (hx : IsDy x) (hy : IsDy y) (hpos : 0 < x) (N : ℤ)
    (h : x * y = 2 ^ N) : ∃ a : ℤ, x = 2 ^ a := by
  obtain ⟨p, m, rfl⟩ := hx
  obtain ⟨q, n, rfl⟩ := hy
  have h2m : (0 : ℚ) < 2 ^ m := by positivity
  have h2n : (0 : ℚ) < 2 ^ n := by positivity
  have hp : 0 < p := by
    have : (0 : ℚ) < p := by
      have := mul_pos hpos h2m
      rwa [div_mul_cancel₀ _ h2m.ne'] at this
    exact_mod_cast this
  have hpq : ((p * q : ℤ) : ℚ) = 2 ^ (N + m + n) := by
    rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), ← h]
    push_cast
    field_simp
    simp [zpow_natCast]
  rcases le_or_gt 0 (N + m + n) with hM | hM
  · obtain ⟨M, hMe⟩ := Int.eq_ofNat_of_zero_le hM
    rw [hMe, zpow_natCast] at hpq
    have hpq' : p * q = 2 ^ M := by exact_mod_cast hpq
    have hdvd : p.natAbs ∣ 2 ^ M := by
      have := Int.natAbs_dvd_natAbs.mpr (Dvd.intro q hpq')
      simpa using this
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    have hpi : p = 2 ^ i := by
      have := Int.natAbs_of_nonneg hp.le
      rw [← this, hi]; push_cast; ring
    refine ⟨(i : ℤ) - m, ?_⟩
    rw [hpi, zpow_sub₀ (by norm_num)]
    push_cast; rfl
  · exfalso
    have h1 : (2 : ℚ) ^ (N + m + n) < 1 := zpow_lt_one_of_neg₀ (by norm_num) hM
    have h0 : (0 : ℚ) < 2 ^ (N + m + n) := by positivity
    rw [← hpq] at h1 h0
    have h1' : p * q < 1 := by exact_mod_cast h1
    have h0' : 0 < p * q := by exact_mod_cast h0
    omega

/-- a generator of the `ℤ`-span of two vectors on a line -/
lemma line_gen (x y : ι → ℚ) (h : x = 0 ∨ ∃ r : ℚ, y = r • x) :
    ∃ (g : ι → ℚ) (m n a c : ℤ), g = (m : ℚ) • x + (n : ℚ) • y ∧ x = (c : ℚ) • g ∧
      y = (a : ℚ) • g := by
  rcases h with rfl | ⟨r, rfl⟩
  · exact ⟨y, 0, 1, 1, 0, by simp, by simp, by simp⟩
  · have hden : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    have hgcd : r.num * r.num.gcdA r.den + (r.den : ℤ) * r.num.gcdB r.den = 1 := by
      have := Int.gcd_eq_gcd_ab r.num r.den
      rw [show Int.gcd r.num r.den = 1 from r.reduced] at this
      exact_mod_cast this.symm
    refine ⟨(1 / (r.den : ℚ)) • x, r.num.gcdB r.den, r.num.gcdA r.den, r.num, r.den, ?_, ?_, ?_⟩
    · have e : ((r.num.gcdB r.den : ℤ) : ℚ) + ((r.num.gcdA r.den : ℤ) : ℚ) * r =
          1 / (r.den : ℚ) := by
        rw [eq_div_iff hden, add_mul, mul_assoc, Rat.mul_den_eq_num]
        have := congrArg (fun z : ℤ => (z : ℚ)) hgcd
        push_cast at this
        linarith
      rw [smul_smul, ← add_smul, e]
    · rw [smul_smul]; push_cast; rw [mul_one_div_cancel hden, one_smul]
    · rw [smul_smul]
      congr 1
      rw [show (r.num : ℚ) * (1 / r.den) = r.num / r.den by ring, Rat.num_div_den]

/-- the last step of part (b) of the lemma on odd blocks of dimension `16`: an eigenbasis of
`s = Ξ̄` with the norms `1, 2` -/
lemma S_b_finish {u : ι} (h16 : (S.blk u).card = 16) {Ξ : Matrix ι ι ℚ} (hE : S.IsEquiv Ξ)
    (hL : LiesIn Ξ (S.blk u) (S.blk u))
    (htrZ : (S.Zm (S.blk u) (S.blk u) * Ξ).trace = 0) {f1 f2 : ι → ℚ} {ε : ℚ}
    (hε : ε = 1 ∨ ε = -1) (hf1 : f1 ∈ S.Lam (S.blk u)) (hf2 : f2 ∈ S.Lam (S.blk u))
    (h11 : f1 ⬝ᵥ f1 = 1) (h22 : f2 ⬝ᵥ f2 = 2) (h12 : f1 ⬝ᵥ f2 = 0)
    (hΞ1 : Ξ *ᵥ f1 = ε • f1) (hΞ2 : Ξ *ᵥ f2 = (-ε) • f2)
    (hspan : ∀ v ∈ S.Lam (S.blk u), ∃ α β : ℚ, IsDy α ∧ IsDy β ∧ v = α • f1 + β • f2) :
    ∃ f1 f2 : ι → ℚ, S.IsDBasis (S.blk u) ![f1, f2] ∧ f1 ⬝ᵥ f2 = 0 ∧ f1 ⬝ᵥ f1 = 1 ∧
      f2 ⬝ᵥ f2 = 2 ∧ ∃ α β : ℚ, IsDy α ∧ IsDy β ∧
        S.Zm (S.blk u) (S.blk u) *ᵥ f1 = α • f1 + β • f2 ∧
        S.Zm (S.blk u) (S.blk u) *ᵥ f2 = (2 * β) • f1 + α • f2 := by
  have hU := S.isUnion_blk u
  have hn1 : f1 ≠ 0 := fun h => by rw [h, zero_dotProduct] at h11; norm_num at h11
  have hn2 : f2 ≠ 0 := fun h => by rw [h, zero_dotProduct] at h22; norm_num at h22
  have hob : S.IsOB (S.blk u) f1 f2 := ⟨hf1.1, hf2.1, hn1, hn2, h12⟩
  have h21 : f2 ⬝ᵥ f1 = 0 := by rw [dotProduct_comm]; exact h12
  -- the D-basis
  have hdb : S.IsDBasis (S.blk u) ![f1, f2] := by
    refine ⟨fun i => by fin_cases i; exacts [hf1, hf2], orth_linInd _
      (fun i => by fin_cases i; exacts [hn1, hn2])
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
        first | exact h12 | exact h21), fun v hv => ?_⟩
    obtain ⟨α, β, hα, hβ, rfl⟩ := hspan v hv
    refine ⟨![α, β], fun i => by fin_cases i; exacts [hα, hβ], ?_⟩
    rw [Fin.sum_univ_two]; rfl
  -- `z f₁`, `z f₂`
  have hZE := S.Zm_equiv hU hU
  have hZL := S.Zm_lies (S.blk u) (S.blk u)
  have hZs : (S.Zm (S.blk u) (S.blk u))ᵀ = S.Zm (S.blk u) (S.blk u) := (S.Zm_symm _ _).symm
  have hdyZ : ∀ v : ι → ℚ, (∀ j, IsDy (v j)) → ∀ j, IsDy ((S.Zm (S.blk u) (S.blk u) *ᵥ v) j) := by
    intro v hv j
    obtain ⟨M, hM⟩ : ∃ M : Matrix ι ι ℤ, S.Zm (S.blk u) (S.blk u) = qz M := ⟨_, rfl⟩
    rw [hM]
    exact isDy_sum _ _ (fun k _ => isDy_mul (isDy_int _) (hv k))
  have hz1 := hob.expand hU h16 (S.mulVec_Fsp hZE hZL hf1.1)
  have hz2 := hob.expand hU h16 (S.mulVec_Fsp hZE hZL hf2.1)
  rw [h11, h22, div_one] at hz1 hz2
  -- the trace of `z s`
  have htr := S.trace_ob hU h16 (S.equiv_mul hZE hE) (by rw [Matrix.mul_assoc,
    mul_ind_of_lies hL]) hob
  rw [htrZ, ← mulVec_mulVec, ← mulVec_mulVec, hΞ1, hΞ2, mulVec_smul, mulVec_smul, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, h11, h22] at htr
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hαα : (S.Zm (S.blk u) (S.blk u) *ᵥ f2) ⬝ᵥ f2 / 2 =
      (S.Zm (S.blk u) (S.blk u) *ᵥ f1) ⬝ᵥ f1 := by
    rw [dotProduct_comm (S.Zm _ _ *ᵥ f2), dotProduct_comm (S.Zm _ _ *ᵥ f1)]
    have : ε * ((f1 ⬝ᵥ S.Zm (S.blk u) (S.blk u) *ᵥ f1) -
        (f2 ⬝ᵥ S.Zm (S.blk u) (S.blk u) *ᵥ f2) / 2) = 0 := by
      linear_combination -htr
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hε0
    · linarith
  have hββ : (S.Zm (S.blk u) (S.blk u) *ᵥ f2) ⬝ᵥ f1 =
      2 * ((S.Zm (S.blk u) (S.blk u) *ᵥ f1) ⬝ᵥ f2 / 2) := by
    rw [mul_div_cancel₀ _ (two_ne_zero), dotProduct_comm, dot_symm hZs, dotProduct_comm]
  refine ⟨f1, f2, hdb, h12, h11, h22, (S.Zm (S.blk u) (S.blk u) *ᵥ f1) ⬝ᵥ f1,
    (S.Zm (S.blk u) (S.blk u) *ᵥ f1) ⬝ᵥ f2 / 2,
    isDy_dot (hdyZ f1 hf1.2) hf1.2, ?_, hz1, ?_⟩
  · obtain ⟨m, k, hmk⟩ := isDy_dot (hdyZ f1 hf1.2) hf2.2
    exact ⟨m, k + 1, by rw [hmk, pow_succ]; field_simp⟩
  · rw [hz2, hββ, hαα]

/-- part (b) of the lemma on odd blocks of dimension `16` -/
theorem S_b {u : ι} (h16 : (S.blk u).card = 16) (hodd : S.IsOdd (S.blk u)) :
    ∃ f1 f2 : ι → ℚ, S.IsDBasis (S.blk u) ![f1, f2] ∧ f1 ⬝ᵥ f2 = 0 ∧ f1 ⬝ᵥ f1 = 1 ∧
      f2 ⬝ᵥ f2 = 2 ∧ ∃ α β : ℚ, IsDy α ∧ IsDy β ∧
        S.Zm (S.blk u) (S.blk u) *ᵥ f1 = α • f1 + β • f2 ∧
        S.Zm (S.blk u) (S.blk u) *ᵥ f2 = (2 * β) • f1 + α • f2 := by
  have hU := S.isUnion_blk u
  obtain ⟨Ξ, hs, hE, hL, hD, hsq, hdiag, htrZ⟩ := S.S_a h16 hodd
  have hΞF : ∀ v ∈ S.Fsp (S.blk u), Ξ *ᵥ v ∈ S.Fsp (S.blk u) := fun v hv => S.mulVec_Fsp hE hL hv
  have hΞΞ : ∀ v ∈ S.Fsp (S.blk u), Ξ *ᵥ (Ξ *ᵥ v) = v := fun v hv => by
    rw [mulVec_mulVec, hsq, ind_mulVec_of_supp hv.2]
  have hΞdy : ∀ v : ι → ℚ, (∀ j, IsDy (v j)) → ∀ j, IsDy ((Ξ *ᵥ v) j) := fun v hv j =>
    isDy_sum _ _ (fun k _ => isDy_mul (hD j k) (hv k))
  -- the eigen-projections
  have hEp : ∀ v ∈ S.Lam (S.blk u), (1 / 2 : ℚ) • (v + Ξ *ᵥ v) ∈ S.Lam (S.blk u) := by
    intro v hv
    refine ⟨(S.Fsp _).smul_mem _ ((S.Fsp _).add_mem hv.1 (hΞF v hv.1)), fun j => ?_⟩
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact isDy_mul ⟨1, 1, by norm_num⟩ (isDy_add (hv.2 j) (hΞdy v hv.2 j))
  have hEm : ∀ v ∈ S.Lam (S.blk u), (1 / 2 : ℚ) • (v - Ξ *ᵥ v) ∈ S.Lam (S.blk u) := by
    intro v hv
    refine ⟨(S.Fsp _).smul_mem _ ((S.Fsp _).sub_mem hv.1 (hΞF v hv.1)), fun j => ?_⟩
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    exact isDy_mul ⟨1, 1, by norm_num⟩ (by
      rw [sub_eq_add_neg]; exact isDy_add (hv.2 j) (isDy_neg (hΞdy v hv.2 j)))
  have hEpΞ : ∀ v ∈ S.Fsp (S.blk u), Ξ *ᵥ ((1 / 2 : ℚ) • (v + Ξ *ᵥ v)) =
      (1 / 2 : ℚ) • (v + Ξ *ᵥ v) := fun v hv => by
    rw [mulVec_smul, mulVec_add, hΞΞ v hv, add_comm]
  have hEmΞ : ∀ v ∈ S.Fsp (S.blk u), Ξ *ᵥ ((1 / 2 : ℚ) • (v - Ξ *ᵥ v)) =
      (-1 : ℚ) • ((1 / 2 : ℚ) • (v - Ξ *ᵥ v)) := fun v hv => by
    rw [mulVec_smul, mulVec_sub, hΞΞ v hv]; module
  have hsplit : ∀ v : ι → ℚ, v = (1 / 2 : ℚ) • (v + Ξ *ᵥ v) + (1 / 2 : ℚ) • (v - Ξ *ᵥ v) :=
    fun v => by module
  -- eigenvectors are orthogonal
  have horth : ∀ x y : ι → ℚ, Ξ *ᵥ x = x → Ξ *ᵥ y = (-1 : ℚ) • y → x ⬝ᵥ y = 0 := by
    intro x y hx hy
    have h1 : x ⬝ᵥ Ξ *ᵥ y = y ⬝ᵥ Ξ *ᵥ x := dot_symm hs x y
    rw [hx, hy, dotProduct_smul, smul_eq_mul, dotProduct_comm y x] at h1
    linarith
  -- a lattice basis
  obtain ⟨d, b, hb, j, hj⟩ := S.lat_basis hU
  have hd : d = 2 := by
    have := qbasis_card' (S.dbasis_qbasis hb)
    rw [Fintype.card_fin, S.finrank16 hU h16] at this; exact this
  subst hd
  have hjodd : Odd j := by
    have := (qodd_iff (S.dbasis_qbasis hb)).mp hodd
    rwa [hj, padicValRat_two_zpow] at this
  have hbmem : ∀ i, b i ∈ S.Lam (S.blk u) := hb.1
  have hqb := S.dbasis_qbasis hb
  have hspanF : ∀ v ∈ S.Fsp (S.blk u), ∃ c : Fin 2 → ℚ, v = c 0 • b 0 + c 1 • b 1 := by
    intro v hv
    rw [← hqb.2] at hv
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hv
    exact ⟨c, by rw [← hc, Fin.sum_univ_two]⟩
  have hne : (S.blk u).Nonempty := by rw [← Finset.card_pos, h16]; norm_num
  obtain ⟨l0, hl0⟩ := hne
  -- both eigenvalues occur
  have hexp : ∃ i, (1 / 2 : ℚ) • (b i + Ξ *ᵥ b i) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hneg : ∀ i, Ξ *ᵥ b i = -b i := fun i => by
      have := hno i
      rw [smul_eq_zero] at this
      rcases this with h | h
      · norm_num at h
      · exact (eq_neg_of_add_eq_zero_right h)
    have hΞm : Ξ = (-1 : ℚ) • ind (S.blk u) := by
      refine S.lift_eq hU hE (S.equiv_smul _ (S.ind_equiv hU)) (mul_ind_of_lies hL)
        (by rw [Matrix.smul_mul, ind_mul_ind]) (fun v hv => ?_)
      obtain ⟨c, rfl⟩ := hspanF v hv
      simp only [mulVec_add, mulVec_smul, hneg, smul_mulVec, ind_mulVec_of_supp (hbmem 0).1.2,
        ind_mulVec_of_supp (hbmem 1).1.2]
      module
    have := hdiag l0
    rw [hΞm, Matrix.smul_apply, ind_apply, if_pos ⟨rfl, hl0⟩] at this
    norm_num at this
  have hexm : ∃ i, (1 / 2 : ℚ) • (b i - Ξ *ᵥ b i) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hpos : ∀ i, Ξ *ᵥ b i = b i := fun i => by
      have := hno i
      rw [smul_eq_zero] at this
      rcases this with h | h
      · norm_num at h
      · exact (sub_eq_zero.mp h).symm
    have hΞp : Ξ = ind (S.blk u) := by
      refine S.lift_eq hU hE (S.ind_equiv hU) (mul_ind_of_lies hL) (ind_mul_ind _)
        (fun v hv => ?_)
      obtain ⟨c, rfl⟩ := hspanF v hv
      simp only [mulVec_add, mulVec_smul, hpos, ind_mulVec_of_supp (hbmem 0).1.2,
        ind_mulVec_of_supp (hbmem 1).1.2]
    have := hdiag l0
    rw [hΞp, ind_apply, if_pos ⟨rfl, hl0⟩] at this
    norm_num at this
  obtain ⟨ip, hip⟩ := hexp
  obtain ⟨im, him⟩ := hexm
  have hxpF := (hEp _ (hbmem ip)).1
  have hxmF := (hEm _ (hbmem im)).1
  have hxpΞ := hEpΞ _ (hbmem ip).1
  have hxmΞ := hEmΞ _ (hbmem im).1
  have hobx : S.IsOB (S.blk u) ((1 / 2 : ℚ) • (b ip + Ξ *ᵥ b ip))
      ((1 / 2 : ℚ) • (b im - Ξ *ᵥ b im)) :=
    ⟨hxpF, hxmF, hip, him, horth _ _ hxpΞ hxmΞ⟩
  -- the eigenvectors lie on lines
  have hlinep : ∀ y ∈ S.Fsp (S.blk u), Ξ *ᵥ y = y →
      ∃ r : ℚ, y = r • ((1 / 2 : ℚ) • (b ip + Ξ *ᵥ b ip)) := by
    intro y hy hΞy
    have h := hobx.expand hU h16 hy
    rw [horth _ _ hΞy hxmΞ, zero_div, zero_smul, add_zero] at h
    exact ⟨_, h⟩
  have hlinem : ∀ y ∈ S.Fsp (S.blk u), Ξ *ᵥ y = (-1 : ℚ) • y →
      ∃ r : ℚ, y = r • ((1 / 2 : ℚ) • (b im - Ξ *ᵥ b im)) := by
    intro y hy hΞy
    have h := hobx.expand hU h16 hy
    rw [dotProduct_comm y ((1 / 2 : ℚ) • (b ip + Ξ *ᵥ b ip)), horth _ _ hxpΞ hΞy, zero_div,
      zero_smul, zero_add] at h
    exact ⟨_, h⟩
  have hcol : ∀ z0 x y : ι → ℚ, (∃ r : ℚ, x = r • z0) → (∃ r : ℚ, y = r • z0) →
      x = 0 ∨ ∃ r : ℚ, y = r • x := by
    rintro z0 x y ⟨r, rfl⟩ ⟨r', rfl⟩
    by_cases hr : r = 0
    · left; rw [hr, zero_smul]
    · right; exact ⟨r' / r, by rw [smul_smul, div_mul_cancel₀ _ hr]⟩
  -- the generators `g₊`, `g₋`
  set P0 := (1 / 2 : ℚ) • (b 0 + Ξ *ᵥ b 0) with hP0
  set P1 := (1 / 2 : ℚ) • (b 1 + Ξ *ᵥ b 1) with hP1
  set M0 := (1 / 2 : ℚ) • (b 0 - Ξ *ᵥ b 0) with hM0
  set M1 := (1 / 2 : ℚ) • (b 1 - Ξ *ᵥ b 1) with hM1
  obtain ⟨gp, mp, np, ap, cp, hgp, hP0g, hP1g⟩ := line_gen P0 P1
    (hcol _ _ _ (hlinep _ (hEp _ (hbmem 0)).1 (hEpΞ _ (hbmem 0).1))
      (hlinep _ (hEp _ (hbmem 1)).1 (hEpΞ _ (hbmem 1).1)))
  obtain ⟨gm, mm, nm, am, cm, hgm, hM0g, hM1g⟩ := line_gen M0 M1
    (hcol _ _ _ (hlinem _ (hEm _ (hbmem 0)).1 (hEmΞ _ (hbmem 0).1))
      (hlinem _ (hEm _ (hbmem 1)).1 (hEmΞ _ (hbmem 1).1)))
  have hLamc : ∀ (x y : ι → ℚ) (m n : ℤ), x ∈ S.Lam (S.blk u) → y ∈ S.Lam (S.blk u) →
      (m : ℚ) • x + (n : ℚ) • y ∈ S.Lam (S.blk u) := by
    intro x y m n hx hy
    refine ⟨(S.Fsp _).add_mem ((S.Fsp _).smul_mem _ hx.1) ((S.Fsp _).smul_mem _ hy.1),
      fun j => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact isDy_add (isDy_mul (isDy_int _) (hx.2 j)) (isDy_mul (isDy_int _) (hy.2 j))
  have hgpL : gp ∈ S.Lam (S.blk u) := by rw [hgp]; exact hLamc _ _ _ _ (hEp _ (hbmem 0)) (hEp _ (hbmem 1))
  have hgmL : gm ∈ S.Lam (S.blk u) := by rw [hgm]; exact hLamc _ _ _ _ (hEm _ (hbmem 0)) (hEm _ (hbmem 1))
  have hP0Ξ : Ξ *ᵥ P0 = P0 := hEpΞ _ (hbmem 0).1
  have hP1Ξ : Ξ *ᵥ P1 = P1 := hEpΞ _ (hbmem 1).1
  have hM0Ξ : Ξ *ᵥ M0 = (-1 : ℚ) • M0 := hEmΞ _ (hbmem 0).1
  have hM1Ξ : Ξ *ᵥ M1 = (-1 : ℚ) • M1 := hEmΞ _ (hbmem 1).1
  have hgpΞ : Ξ *ᵥ gp = gp := by
    rw [hgp, mulVec_add, mulVec_smul, hP0Ξ, mulVec_smul, hP1Ξ]
  have hgmΞ : Ξ *ᵥ gm = (-1 : ℚ) • gm := by
    rw [hgm, mulVec_add, mulVec_smul, hM0Ξ, mulVec_smul, hM1Ξ]
    module
  have hgp0 : gp ≠ 0 := by
    intro h0
    have h0' : P0 = 0 ∧ P1 = 0 := by rw [hP0g, hP1g, h0]; simp
    fin_cases ip
    · exact hip h0'.1
    · exact hip h0'.2
  have hgm0 : gm ≠ 0 := by
    intro h0
    have h0' : M0 = 0 ∧ M1 = 0 := by rw [hM0g, hM1g, h0]; simp
    fin_cases im
    · exact him h0'.1
    · exact him h0'.2
  have hgg : gp ⬝ᵥ gm = 0 := horth _ _ hgpΞ hgmΞ
  -- every vector of `Λ_U` in terms of `g₊, g₋`
  have hb0 : b 0 = (cp : ℚ) • gp + (cm : ℚ) • gm := by
    rw [← hP0g, ← hM0g, hP0, hM0]; module
  have hb1 : b 1 = (ap : ℚ) • gp + (am : ℚ) • gm := by
    rw [← hP1g, ← hM1g, hP1, hM1]; module
  have hspan : ∀ v ∈ S.Lam (S.blk u), ∃ α β : ℚ, IsDy α ∧ IsDy β ∧ v = α • gp + β • gm := by
    intro v hv
    obtain ⟨c, hc, hcv⟩ := hb.2.2 v hv
    rw [Fin.sum_univ_two, hb0, hb1] at hcv
    refine ⟨c 0 * cp + c 1 * ap, c 0 * cm + c 1 * am,
      isDy_add (isDy_mul (hc 0) (isDy_int _)) (isDy_mul (hc 1) (isDy_int _)),
      isDy_add (isDy_mul (hc 0) (isDy_int _)) (isDy_mul (hc 1) (isDy_int _)), ?_⟩
    rw [hcv]; module
  -- the unit `D = cp am - ap cm`
  have hNp := dot_self_pos hgp0
  have hNm := dot_self_pos hgm0
  have hcoef : ∀ α β : ℚ, α • gp + β • gm = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    have h1 := congrArg (fun v => v ⬝ᵥ gp) h
    have h2 := congrArg (fun v => v ⬝ᵥ gm) h
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct,
      dotProduct_comm gm gp, hgg, mul_zero, add_zero, zero_add] at h1 h2
    exact ⟨(mul_eq_zero.mp h1).resolve_right hNp.ne', (mul_eq_zero.mp h2).resolve_right hNm.ne'⟩
  obtain ⟨x, hx, hxv⟩ := hb.2.2 gp hgpL
  obtain ⟨y, hy, hyv⟩ := hb.2.2 gm hgmL
  rw [Fin.sum_univ_two, hb0, hb1] at hxv hyv
  obtain ⟨E1, E2⟩ := hcoef (x 0 * cp + x 1 * ap - 1) (x 0 * cm + x 1 * am) (by
    have h' : gp = (x 0 * cp + x 1 * ap) • gp + (x 0 * cm + x 1 * am) • gm := by
      conv_lhs => rw [hxv]
      module
    rw [eq_comm, ← sub_eq_zero] at h'
    rw [← h']; module)
  obtain ⟨E3, E4⟩ := hcoef (y 0 * cp + y 1 * ap) (y 0 * cm + y 1 * am - 1) (by
    have h' : gm = (y 0 * cp + y 1 * ap) • gp + (y 0 * cm + y 1 * am) • gm := by
      conv_lhs => rw [hyv]
      module
    rw [eq_comm, ← sub_eq_zero] at h'
    rw [← h']; module)
  have hDw : ((cp * am - ap * cm : ℤ) : ℚ) * (x 0 * y 1 - x 1 * y 0) = 1 := by
    push_cast
    linear_combination (y 0 * cm + y 1 * am) * E1 + E4 - (y 0 * cp + y 1 * ap) * E2
  obtain ⟨k, hk⟩ := int_unit_dy (isDy_add (isDy_mul (hx 0) (hy 1))
    (isDy_neg (isDy_mul (hx 1) (hy 0)))) (by rw [← sub_eq_add_neg]; exact hDw)
  have hD2 : ((cp * am - ap * cm : ℤ) : ℚ) ^ 2 = 2 ^ (2 * (k : ℤ)) := by
    have h1 : ((cp * am - ap * cm : ℤ) : ℚ) ^ 2 = ((2 : ℚ) ^ k) ^ 2 := by
      rcases hk with h | h <;> rw [h] <;> push_cast <;> ring
    rw [h1, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast, ← pow_mul,
      mul_comm]
  -- the Gram determinant
  have hbeq : b = ![b 0, b 1] := by ext i; fin_cases i <;> rfl
  rw [hbeq, gram_two, hb0, hb1] at hj
  have hgg' : gm ⬝ᵥ gp = 0 := by rw [dotProduct_comm]; exact hgg
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hgg,
    hgg', mul_zero, add_zero, zero_add] at hj
  have hprod : (gp ⬝ᵥ gp) * (gm ⬝ᵥ gm) = 2 ^ (j - 2 * (k : ℤ)) := by
    rw [zpow_sub₀ (by norm_num), ← hD2, eq_div_iff (by rw [hD2]; positivity), ← hj]
    push_cast; ring
  obtain ⟨a, ha⟩ := dy_pow2 (isDy_dot hgpL.2 hgpL.2) (isDy_dot hgmL.2 hgmL.2) hNp _ hprod
  have hb' : gm ⬝ᵥ gm = 2 ^ (j - 2 * (k : ℤ) - a) := by
    rw [zpow_sub₀ (by norm_num), ← hprod, ha]
    field_simp
  -- scaling to the norms `1` and `2`
  have hscn : ∀ (g : ι → ℚ) (N : ℤ), g ⬝ᵥ g = 2 ^ N →
      ((2 : ℚ) ^ (-(N / 2)) • g) ⬝ᵥ ((2 : ℚ) ^ (-(N / 2)) • g) = 2 ^ (N % 2) := by
    intro g N hN
    rw [smul_dotProduct, dotProduct_smul, hN, smul_eq_mul, smul_eq_mul, ← zpow_add₀ (by norm_num),
      ← zpow_add₀ (by norm_num)]
    congr 1; omega
  have hscL : ∀ (g : ι → ℚ) (N : ℤ), g ∈ S.Lam (S.blk u) →
      (2 : ℚ) ^ (-(N / 2)) • g ∈ S.Lam (S.blk u) := fun g N hg =>
    ⟨(S.Fsp _).smul_mem _ hg.1, fun l => by
      simp only [Pi.smul_apply, smul_eq_mul]; exact isDy_mul (isDy_two_zpow _) (hg.2 l)⟩
  have hscv : ∀ (g : ι → ℚ) (N : ℤ) (α : ℚ), α • g =
      (α * 2 ^ (N / 2)) • ((2 : ℚ) ^ (-(N / 2)) • g) := fun g N α => by
    rw [smul_smul, mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
  have hspan' : ∀ (N N' : ℤ) (v : ι → ℚ), v ∈ S.Lam (S.blk u) → ∃ α β : ℚ, IsDy α ∧ IsDy β ∧
      v = α • ((2 : ℚ) ^ (-(N / 2)) • gp) + β • ((2 : ℚ) ^ (-(N' / 2)) • gm) := by
    intro N N' v hv
    obtain ⟨α, β, hα, hβ, rfl⟩ := hspan v hv
    exact ⟨α * 2 ^ (N / 2), β * 2 ^ (N' / 2), isDy_mul hα (isDy_two_zpow _),
      isDy_mul hβ (isDy_two_zpow _), by rw [← hscv, ← hscv]⟩
  have hodd2 : Odd (a + (j - 2 * (k : ℤ) - a)) := by
    rw [show a + (j - 2 * (k : ℤ) - a) = j + 2 * (-(k : ℤ)) by ring]
    exact hjodd.add_even (even_two_mul _)
  have hr : (a % 2 = 0 ∧ (j - 2 * (k : ℤ) - a) % 2 = 1) ∨
      (a % 2 = 1 ∧ (j - 2 * (k : ℤ) - a) % 2 = 0) := by
    obtain ⟨t, ht⟩ := hodd2; omega
  rcases hr with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine S.S_b_finish h16 hE hL htrZ (ε := 1) (Or.inl rfl) (hscL gp a hgpL)
      (hscL gm _ hgmL) (by rw [hscn gp a ha, h0]; norm_num) (by rw [hscn gm _ hb', h1]; norm_num)
      (by rw [smul_dotProduct, dotProduct_smul, hgg]; simp) (by rw [mulVec_smul, hgpΞ, one_smul])
      (by rw [mulVec_smul, hgmΞ, smul_comm]) (hspan' a _)
  · refine S.S_b_finish h16 hE hL htrZ (ε := -1) (Or.inr rfl) (hscL gm _ hgmL)
      (hscL gp a hgpL) (by rw [hscn gm _ hb', h1]; norm_num) (by rw [hscn gp a ha, h0]; norm_num)
      (by rw [smul_dotProduct, dotProduct_smul, hgg']; simp)
      (by rw [mulVec_smul, hgmΞ, smul_comm]) (by rw [mulVec_smul, hgpΞ, neg_neg, one_smul])
      (fun v hv => ?_)
    obtain ⟨α, β, hα, hβ, hv'⟩ := hspan' a (j - 2 * (k : ℤ) - a) v hv
    exact ⟨β, α, hβ, hα, by rw [hv', add_comm]⟩

end

end Set53
end ODs
