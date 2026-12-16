import ODs.Six.ZX

/-!
# The column lemma for `κ_PQ = 16` and the facts on links and the numbers `κ`
-/

open Matrix Finset

namespace ODs
namespace Set53

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Set53 ι)

theorem kap_symm (P Q : Finset ι) : S.kap P Q = S.kap Q P := S.sum_wt_comm P Q

theorem linked_symm {P Q : Finset ι} (h : S.Linked P Q) : S.Linked Q P :=
  ⟨h.1.symm, by rw [S.kap_symm]; exact h.2⟩

lemma wt_sum_blocks (j : ι) : ∑ P ∈ S.blocks, S.wt j P = 3 := by
  simp only [FamR.wt, Finset.card_filter]
  rw [S.sum_over_blocks (fun k => if S.C j k ≠ 0 then 1 else 0), ← Finset.card_filter]
  exact S.wt_univ j

/-- the numbers `κ_PQ` of a block `P` add up to `3|P|` -/
theorem kap_sum {P : Finset ι} (_hP : S.IsUnion P) :
    ∑ Q ∈ S.blocks, S.kap P Q = 3 * P.card := by
  unfold kap
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun j _ => S.wt_sum_blocks j), Finset.sum_const,
    smul_eq_mul, mul_comm]

lemma kap_le (P Q : Finset ι) : S.kap P Q ≤ 3 * P.card := by
  unfold kap
  calc ∑ j ∈ P, S.wt j Q ≤ ∑ j ∈ P, 3 := Finset.sum_le_sum (fun j _ => S.wt_le_three j Q)
    _ = 3 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- the column weight lemma: `κ_PQ = |Q| p/2` with an even `p` (`p = c_q + c_{q*}`) -/
lemma two_kap (p q : ι) :
    2 * S.kap (S.blk p) (S.blk q) =
      (S.blk q).card * (S.wt q (S.blk p) + S.wt (S.star q) (S.blk p)) := by
  have hT : S.IsUnion (S.blk p) := S.isUnion_blk p
  have hQ : S.IsUnion (S.blk q) := S.isUnion_blk q
  have h1 : ∑ l ∈ S.blk q, (S.wt l (S.blk p) + S.wt (S.star l) (S.blk p)) =
      ∑ l ∈ S.blk q, (S.wt q (S.blk p) + S.wt (S.star q) (S.blk p)) :=
    Finset.sum_congr rfl (fun l hl => S.col_const hT hl)
  rw [Finset.sum_add_distrib, S.sum_star hQ (fun l => S.wt l (S.blk p)), Finset.sum_const,
    smul_eq_mul] at h1
  rw [S.kap_symm, kap]
  linarith

/-- `κ_PQ` is a multiple of `|Q|` -/
lemma card_dvd_kap (p q : ι) : (S.blk q).card ∣ S.kap (S.blk p) (S.blk q) := by
  obtain ⟨r, hr⟩ := S.col_even (S.isUnion_blk p) q
  have h := S.two_kap p q
  rw [hr] at h
  exact ⟨r, by linarith⟩

lemma card_dvd_kap' (p q : ι) : (S.blk p).card ∣ S.kap (S.blk p) (S.blk q) := by
  rw [S.kap_symm]; exact S.card_dvd_kap q p

/-- the column lemma for `κ_PQ = 16` -/
theorem a6_col {p q : ι} (hQ : (S.blk q).card = 16) (hk : S.kap (S.blk p) (S.blk q) = 16) :
    ∀ l ∈ S.blk q, S.wt l (S.blk p) = 1 := by
  have h2 := S.two_kap p q
  rw [hk, hQ] at h2
  set T := S.blk p with hTdef
  set Q := S.blk q with hQdef
  have hT : S.IsUnion T := S.isUnion_blk p
  have hQU : S.IsUnion Q := S.isUnion_blk q
  have hsum : ∀ l ∈ Q, S.wt l T + S.wt (S.star l) T = 2 := by
    intro l hl; rw [S.col_const hT hl]; omega
  -- no column has weight `2`
  have hno2 : ∀ l ∈ Q, S.wt l T ≠ 2 := by
    intro l hl hl2
    set H := Q.filter (fun m => S.wt m T = 2) with hH
    have hcycQ : ∀ m ∈ Q, S.cyc m ⊆ Q := fun m hm' => (S.cyc_sub_blk m).trans (hQU m hm')
    have huniq : ∀ m ∈ H, ∀ k ∈ H, k ∈ S.cyc m → k = m := by
      intro m' hm' k hk' hkc
      rw [hH, Finset.mem_filter] at hm' hk'
      exact S.cyc_unique hT (fun l hl => hsum l (hcycQ m' hm'.1 hl)) hm'.2 hkc hk'.2
    have hdisj : ∀ m ∈ H, ∀ m' ∈ H, m ≠ m' → Disjoint (S.cyc m) (S.cyc m') := by
      intro m hmH m' hm'H hne
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have e1 := S.cyc_eq_of_mem hk1
      have e2 := S.cyc_eq_of_mem hk2
      have : m' ∈ S.cyc m := by rw [← e1, e2]; exact S.self_mem_cyc m'
      exact hne (huniq m hmH m' hm'H this).symm
    have hcard : 4 * H.card ≤ 16 := by
      have hsub : H.biUnion S.cyc ⊆ Q := by
        intro k hk'
        obtain ⟨m', hm', hk''⟩ := Finset.mem_biUnion.mp hk'
        exact hcycQ m' (Finset.mem_filter.mp hm').1 hk''
      have := Finset.card_le_card hsub
      rw [Finset.card_biUnion (fun a ha b hb hab => hdisj a ha b hb hab), hQ] at this
      rw [Finset.sum_congr rfl (fun m' _ => S.card_cyc m'), Finset.sum_const, smul_eq_mul] at this
      linarith
    -- `l, pi 0 l, ..., pi 4 l` are six different elements of `H`
    have hlH : ∀ i : Fin 5, S.pi i l ∈ H := by
      intro i
      rw [hH, Finset.mem_filter]
      exact ⟨(S.pi_mem_iff hQU i l).mpr hl, by rw [S.wt_pi hT]; exact hl2⟩
    have hl' : l ∈ H := by rw [hH, Finset.mem_filter]; exact ⟨hl, hl2⟩
    have d : ∀ i : Fin 5, l ≠ S.pi i l := fun i => (S.pi_ne i l).symm
    have dd : ∀ i m : Fin 5, i ≠ m → S.pi i l ≠ S.pi m l := fun i m h => S.pi_ne_pi h l
    have hS6 : ({l, S.pi 0 l, S.pi 1 l, S.pi 2 l, S.pi 3 l, S.pi 4 l} : Finset ι).card = 6 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_pair (dd 3 4 (by decide))]
      all_goals simp [d 0, d 1, d 2, d 3, d 4, dd 0 1 (by decide), dd 0 2 (by decide),
        dd 0 3 (by decide), dd 0 4 (by decide), dd 1 2 (by decide), dd 1 3 (by decide),
        dd 1 4 (by decide), dd 2 3 (by decide), dd 2 4 (by decide)]
    have hsub6 : ({l, S.pi 0 l, S.pi 1 l, S.pi 2 l, S.pi 3 l, S.pi 4 l} : Finset ι) ⊆ H := by
      intro k hk'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk'
      rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hl'
      · exact hlH 0
      · exact hlH 1
      · exact hlH 2
      · exact hlH 3
      · exact hlH 4
    have := Finset.card_le_card hsub6
    omega
  intro l hl
  have h1 := hsum l hl
  have h2 := hno2 l hl
  have h3 := hno2 (S.star l) ((S.star_mem_iff hQU l).mpr hl)
  omega

/-- the facts on links and the numbers `κ`, for a block `T` of dimension `8` -/
theorem om_T {t q : ι} (h8 : (S.blk t).card = 8) (hl : S.Linked (S.blk t) (S.blk q)) :
    (S.blk q).card = 8 ∨ ((S.blk q).card = 16 ∧ S.kap (S.blk t) (S.blk q) = 16) := by
  have hpos := hl.2
  have hle := S.kap_le (S.blk t) (S.blk q)
  rw [h8] at hle
  obtain ⟨r, hr⟩ := S.card_dvd_kap t q
  rcases S.card_blk q with h | h | h | h | h <;> rw [h] at hr
  · left; exact h
  · right; refine ⟨h, ?_⟩; omega
  all_goals omega

/-- the facts on links and the numbers `κ`, for a block `U` of dimension `16` -/
theorem om_U {u q : ι} (h16 : (S.blk u).card = 16) (hl : S.Linked (S.blk u) (S.blk q)) :
    ((S.blk q).card = 8 ∧ S.kap (S.blk u) (S.blk q) = 16) ∨
    ((S.blk q).card = 16 ∧ (S.kap (S.blk u) (S.blk q) = 16 ∨ S.kap (S.blk u) (S.blk q) = 32 ∨
      S.kap (S.blk u) (S.blk q) = 48)) ∨
    ((S.blk q).card = 32 ∧ S.kap (S.blk u) (S.blk q) = 32) := by
  have hpos := hl.2
  have hle := S.kap_le (S.blk u) (S.blk q)
  have hle' := S.kap_le (S.blk q) (S.blk u)
  rw [S.kap_symm] at hle'
  rw [h16] at hle
  obtain ⟨r, hr⟩ := S.card_dvd_kap u q
  obtain ⟨r', hr'⟩ := S.card_dvd_kap' u q
  rw [h16] at hr'
  rcases S.card_blk q with h | h | h | h | h <;> rw [h] at hr hle'
  · left; exact ⟨h, by omega⟩
  · right; left; exact ⟨h, by omega⟩
  · right; right; exact ⟨h, by omega⟩
  all_goals omega

theorem om_UU {u : ι} (h16 : (S.blk u).card = 16) :
    S.kap (S.blk u) (S.blk u) = 0 ∨ S.kap (S.blk u) (S.blk u) = 16 ∨
    S.kap (S.blk u) (S.blk u) = 32 ∨ S.kap (S.blk u) (S.blk u) = 48 := by
  have hle := S.kap_le (S.blk u) (S.blk u)
  obtain ⟨r, hr⟩ := S.card_dvd_kap u u
  rw [h16] at hle hr
  omega

/-- the facts on links and the numbers `κ`, for a block `Y` of dimension `32` -/
theorem om_Y {y q : ι} (h32 : (S.blk y).card = 32) : 32 ∣ S.kap (S.blk y) (S.blk q) := by
  have := S.card_dvd_kap' y q
  rwa [h32] at this

end

end Set53
end ODs
