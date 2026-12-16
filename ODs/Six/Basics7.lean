import ODs.Six.EBar

/-!
# (5,3)-families: the matrices `J, H, Z`, the idempotent `e`, the lemma on the maps `X̄`, the parity rule for unions of blocks
-/

open Matrix Finset

namespace ODs
namespace Set53

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

/-! ### The minimality conditions: closed sets -/

/-- a closed union of blocks is empty or everything -/
def Closed (P : Finset ι) : Prop := S.IsUnion P ∧ ∀ j ∈ P, ∀ k ∉ P, S.C j k = 0

/-- a nonempty closed union of blocks with a number of coordinates divisible by `32` is
impossible (`n ≡ 16 mod 32`) -/
theorem closed_32 {P : Finset ι} (hP : S.Closed P) (hne : P.Nonempty) (h32 : 32 ∣ P.card) :
    False := by
  have h := S.hmin P hP.1 hP.2 hne
  have h16 := S.h16
  rw [h, Finset.card_univ] at h32
  omega

/-! ### Block-diagonal matrices and unions of blocks -/

lemma ind_apply (P : Finset ι) (j k : ι) : ind P j k = if j = k ∧ j ∈ P then 1 else 0 := by
  unfold ind
  rw [diagonal_apply]
  by_cases h : j = k
  · subst h; by_cases hj : j ∈ P <;> simp [hj]
  · simp [h]

lemma restr_apply {R : Type*} [Zero R] (X : Matrix ι ι R) (P Q : Finset ι) (j k : ι) :
    restr X P Q j k = if j ∈ P ∧ k ∈ Q then X j k else 0 := rfl

lemma restr_neg {R : Type*} [Ring R] (X : Matrix ι ι R) (P Q : Finset ι) :
    restr (-X) P Q = -restr X P Q := by
  ext j k; rw [neg_apply, restr_apply, restr_apply]; split_ifs <;> simp

/-- a block-diagonal matrix and the part of a matrix in a product of unions of blocks -/
lemma bd_mul_restr {N : Matrix ι ι ℚ} (hN : S.BD N) {P Q : Finset ι} (hP : S.IsUnion P)
    (X : Matrix ι ι ℚ) : N * restr X P Q = restr (N * X) P Q := by
  ext j k
  simp only [mul_apply, restr]
  by_cases hk : k ∈ Q
  · by_cases hj : j ∈ P
    · rw [if_pos ⟨hj, hk⟩]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      by_cases hm : m ∈ P
      · rw [if_pos ⟨hm, hk⟩]
      · rw [if_neg (fun h => hm h.1)]
        have : N j m = 0 := by
          by_contra hne
          exact hm (S.mem_of_blk_eq hP hj (hN j m hne))
        rw [this, zero_mul, zero_mul]
    · rw [if_neg (fun h => hj h.1)]
      refine Finset.sum_eq_zero (fun m _ => ?_)
      by_cases hm : m ∈ P
      · have : N j m = 0 := by
          by_contra hne
          exact hj (S.mem_of_blk_eq hP hm (hN j m hne).symm)
        rw [this, zero_mul]
      · rw [if_neg (fun h => hm h.1), mul_zero]
  · rw [if_neg (fun h => hk h.2)]
    exact Finset.sum_eq_zero (fun m _ => by rw [if_neg (fun h => hk h.2), mul_zero])

lemma restr_mul_bd {N : Matrix ι ι ℚ} (hN : S.BD N) {P Q : Finset ι} (hQ : S.IsUnion Q)
    (X : Matrix ι ι ℚ) : restr X P Q * N = restr (X * N) P Q := by
  ext j k
  simp only [mul_apply, restr]
  by_cases hj : j ∈ P
  · by_cases hk : k ∈ Q
    · rw [if_pos ⟨hj, hk⟩]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      by_cases hm : m ∈ Q
      · rw [if_pos ⟨hj, hm⟩]
      · rw [if_neg (fun h => hm h.2)]
        have : N m k = 0 := by
          by_contra hne
          exact hm (S.mem_of_blk_eq hQ hk (hN m k hne).symm)
        rw [this, mul_zero, mul_zero]
    · rw [if_neg (fun h => hk h.2)]
      refine Finset.sum_eq_zero (fun m _ => ?_)
      by_cases hm : m ∈ Q
      · have : N m k = 0 := by
          by_contra hne
          exact hk (S.mem_of_blk_eq hQ hm (hN m k hne))
        rw [this, mul_zero]
      · rw [if_neg (fun h => hm h.2), zero_mul]
  · rw [if_neg (fun h => hj h.1)]
    exact Finset.sum_eq_zero (fun m _ => by rw [if_neg (fun h => hj h.1), zero_mul])

/-- the parts of an equivariant matrix on unions of blocks are equivariant -/
theorem restr_equiv {X : Matrix ι ι ℚ} (hX : S.IsEquiv X) {P Q : Finset ι} (hP : S.IsUnion P)
    (hQ : S.IsUnion Q) : S.IsEquiv (restr X P Q) := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [S.bd_mul_restr (S.bd_A i) hP, S.restr_mul_bd (S.bd_A i) hQ, hX.1 i]
  · rw [S.bd_mul_restr S.bd_B hP, S.restr_mul_bd S.bd_B hQ, hX.2]

lemma restr_one_eq_ind (P : Finset ι) : restr (1 : Matrix ι ι ℚ) P P = ind P := by
  ext j k
  rw [ind_apply]
  simp only [restr, one_apply]
  by_cases h : j = k
  · subst h; by_cases hj : j ∈ P <;> simp [hj]
  · simp [h]

lemma one_equiv : S.IsEquiv (1 : Matrix ι ι ℚ) :=
  ⟨fun i => by rw [mul_one, one_mul], by rw [mul_one, one_mul]⟩

theorem ind_equiv {P : Finset ι} (hP : S.IsUnion P) : S.IsEquiv (ind P) := by
  rw [← restr_one_eq_ind]; exact S.restr_equiv S.one_equiv hP hP

lemma qz_restr (X : Matrix ι ι ℤ) (P Q : Finset ι) : qz (restr X P Q) = restr (qz X) P Q := by
  ext j k; simp only [qz_apply, restr]; split_ifs <;> simp

lemma qz_equiv_of {X : Matrix ι ι ℤ} (hA : ∀ i, S.A i * X = X * S.A i) (hB : S.B * X = X * S.B) :
    S.IsEquiv (qz X) :=
  ⟨fun i => by rw [← qz_mul, hA i, qz_mul], by rw [← qz_mul, hB, qz_mul]⟩

theorem Zm_equiv {P Q : Finset ι} (hP : S.IsUnion P) (hQ : S.IsUnion Q) :
    S.IsEquiv (S.Zm P Q) := by
  unfold Zm
  rw [qz_restr]
  exact S.restr_equiv (S.qz_equiv_of S.Z_comm_A S.Z_comm_B) hP hQ

/-- `C_PQ C_PQᵀ` is equivariant -/
theorem Xi_equiv {P Q : Finset ι} (hP : S.IsUnion P) (hQ : S.IsUnion Q) :
    S.IsEquiv (S.Xi P Q) := by
  have key : ∀ (N : Matrix ι ι ℚ), S.BD N → Nᵀ = -N → N * qz S.C = -(qz S.C * N) →
      N * S.Xi P Q = S.Xi P Q * N := by
    intro N hN hNs hNC
    unfold Xi
    rw [qz_mul, qz_transpose, qz_restr]
    have h1 : N * restr (qz S.C) P Q = -(restr (qz S.C) P Q * N) := by
      rw [S.bd_mul_restr hN hP, S.restr_mul_bd hN hQ, hNC, restr_neg]
    exact comm_of_anti hNs hNs h1
  refine ⟨fun i => key _ (S.bd_A i) ?_ ?_, key _ S.bd_B ?_ ?_⟩
  · rw [← qz_transpose, S.skA i, qz_neg]
  · rw [← qz_mul, S.acAC i, qz_neg, qz_mul]
  · rw [← qz_transpose, S.skB, qz_neg]
  · rw [← qz_mul, S.acBC, qz_neg, qz_mul]

/-- an equivariant matrix in `P × Q` maps `F_Q` into `F_P` -/
theorem mulVec_Fsp {X : Matrix ι ι ℚ} (hX : S.IsEquiv X) {P Q : Finset ι} (hPQ : LiesIn X P Q)
    {v : ι → ℚ} (hv : v ∈ S.Fsp Q) : X *ᵥ v ∈ S.Fsp P := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [mulVec_mulVec, S.e_comm hX, ← mulVec_mulVec, hv.1]
  · simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    have : X j k = 0 := by
      by_contra hne
      exact hj (hPQ j k hne).1
    rw [this, zero_mul]

/-- `dim F_P = |P|/8` -/
lemma trace_ind (P : Finset ι) : (ind P).trace = P.card := by
  unfold trace
  simp only [diag_apply, ind_apply, and_self_left, true_and]
  rw [Finset.sum_boole]
  simp

lemma e_ind_comm {P : Finset ι} (hP : S.IsUnion P) : S.e * ind P = ind P * S.e :=
  S.e_comm (S.ind_equiv hP)

lemma e_ind_idem {P : Finset ι} (hP : S.IsUnion P) :
    (S.e * ind P) * (S.e * ind P) = S.e * ind P := by
  have hi : ind P * ind P = ind P := by
    unfold ind; rw [diagonal_mul_diagonal]; congr 1; funext j; split_ifs <;> simp
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ind P), ← S.e_ind_comm hP, Matrix.mul_assoc,
    hi, ← Matrix.mul_assoc, S.e_idem]

lemma mulVec_ind_supp {P : Finset ι} (v : ι → ℚ) {j : ι} (hj : j ∉ P) : (ind P *ᵥ v) j = 0 := by
  unfold ind; rw [mulVec_diagonal, if_neg hj, zero_mul]

lemma ind_mulVec_of_supp {P : Finset ι} {v : ι → ℚ} (hv : ∀ j ∉ P, v j = 0) : ind P *ᵥ v = v := by
  funext j
  unfold ind
  rw [mulVec_diagonal]
  by_cases hj : j ∈ P
  · rw [if_pos hj, one_mul]
  · rw [if_neg hj, zero_mul, hv j hj]

lemma e_mulVec_supp {P : Finset ι} (hP : S.IsUnion P) {v : ι → ℚ} (hv : ∀ j ∉ P, v j = 0)
    {j : ι} (hj : j ∉ P) : (S.e *ᵥ v) j = 0 := by
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  by_cases hk : k ∈ P
  · have : S.e j k = 0 := by
      by_contra hne
      exact hj (S.mem_of_blk_eq hP hk (S.e_blk hne).symm)
    rw [this, zero_mul]
  · rw [hv k hk, mul_zero]

/-- `F_P` is the range of `e I_P` -/
lemma Fsp_eq_range {P : Finset ι} (hP : S.IsUnion P) :
    S.Fsp P = LinearMap.range (Matrix.toLin' (S.e * ind P)) := by
  ext v
  rw [LinearMap.mem_range]
  constructor
  · intro hv
    refine ⟨v, ?_⟩
    rw [Matrix.toLin'_apply, ← mulVec_mulVec, ind_mulVec_of_supp hv.2, hv.1]
  · rintro ⟨u, rfl⟩
    rw [Matrix.toLin'_apply]
    refine ⟨by rw [mulVec_mulVec, ← Matrix.mul_assoc, S.e_idem], fun j hj => ?_⟩
    rw [← mulVec_mulVec]
    exact S.e_mulVec_supp hP (fun k hk => mulVec_ind_supp u hk) hj

/-- `dim F_P = |P|/8` -/
theorem finrank_Fsp {P : Finset ι} (hP : S.IsUnion P) :
    (Module.finrank ℚ (S.Fsp P) : ℚ) = P.card / 8 := by
  set f := Matrix.toLin' (S.e * ind P) with hf
  have hidem : IsIdempotentElem f := by
    unfold IsIdempotentElem
    rw [hf]
    show (Matrix.toLin' (S.e * ind P)).comp (Matrix.toLin' (S.e * ind P)) = _
    rw [← Matrix.toLin'_mul, S.e_ind_idem hP]
  have hproj := (LinearMap.isProj_range_iff_isIdempotentElem f).mpr hidem
  have htr := hproj.trace
  rw [hf, Matrix.trace_toLin'_eq, trace_mul_comm, S.trace_mul_e (S.ind_equiv hP), trace_ind,
    ← S.Fsp_eq_range hP] at htr
  rw [← htr]


end

end Set53
end ODs
