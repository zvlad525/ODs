import OD4.Two.SmallCases01
import OD4.Two.SmallCases02
import OD4.Two.SmallCases03
import OD4.Two.SmallCases04
import OD4.Two.SmallCases05
import OD4.Two.SmallCases06
import OD4.Two.SmallCases07
import OD4.Two.SmallCases08
import OD4.Two.SmallCases09
import OD4.Two.SmallCases10
import OD4.Two.SmallCases11
import OD4.Two.SmallCases12

/-! Every coprime squarefree pair with sum at most 85 is in one of the lists. -/

set_option Elab.async false

namespace OD4.Two

def smallList : List (ℕ × ℕ) :=
  list1 ++ (list2 ++ (list3 ++ (list4 ++ (list5 ++ (list6 ++ (list7 ++ (list8 ++ (list9 ++ (list10 ++ (list11 ++ (list12)))))))))))

lemma all_small : AllSettled smallList :=
  all_append all1 (all_append all2 (all_append all3 (all_append all4 (all_append all5 (all_append all6 (all_append all7 (all_append all8 (all_append all9 (all_append all10 (all_append all11 (all12)))))))))))

/-- true if the pair is in the list or does not have the properties asked for -/
def checkPair (a b : ℕ) : Bool :=
  if 1 ≤ a ∧ a ≤ b ∧ a + b ≤ 85 ∧ a * b % 8 ≠ 7 ∧
      ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].all fun p => a * b % (p * p) != 0) = true
  then smallList.contains (a, b) else true

lemma cover_0 : ((List.range 4).all fun i => (List.range 86).all fun b => checkPair (4 * 0 + i) b)
    = true := by
  decide +kernel

lemma cover_1 : ((List.range 4).all fun i => (List.range 86).all fun b => checkPair (4 * 1 + i) b)
    = true := by
  decide +kernel

lemma cover_2 : ((List.range 4).all fun i => (List.range 86).all fun b => checkPair (4 * 2 + i) b)
    = true := by
  decide +kernel

lemma cover_3 : ((List.range 4).all fun i => (List.range 86).all fun b => checkPair (4 * 3 + i) b)
    = true := by
  decide +kernel

lemma cover_4 : ((List.range 4).all fun i => (List.range 86).all fun b => checkPair (4 * 4 + i) b)
    = true := by
  decide +kernel

lemma cover_5 : ((List.range 4).all fun i => (List.range 86).all fun b => checkPair (4 * 5 + i) b)
    = true := by
  decide +kernel

lemma cover_6 : ((List.range 4).all fun i => (List.range 86).all fun b => checkPair (4 * 6 + i) b)
    = true := by
  decide +kernel

lemma cover_7 : ((List.range 4).all fun i => (List.range 86).all fun b => checkPair (4 * 7 + i) b)
    = true := by
  decide +kernel

lemma cover_8 : ((List.range 4).all fun i => (List.range 86).all fun b => checkPair (4 * 8 + i) b)
    = true := by
  decide +kernel

lemma cover_9 : ((List.range 4).all fun i => (List.range 86).all fun b => checkPair (4 * 9 + i) b)
    = true := by
  decide +kernel

lemma cover_10 : ((List.range 4).all fun i => (List.range 86).all fun b => checkPair (4 * 10 + i) b)
    = true := by
  decide +kernel

lemma cover (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hL : a + b ≤ 85) (h8 : a * b % 8 ≠ 7)
    (hp : ∀ p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], ¬ p * p ∣ a * b) : (a, b) ∈ smallList := by
  have hb : b < 86 := by omega
  have hlt : a / 4 < 11 := by omega
  have block : ((List.range 4).all fun i => (List.range 86).all fun b => checkPair (4 * (a / 4) + i) b)
      = true := by
    interval_cases h : a / 4
    · exact cover_0
    · exact cover_1
    · exact cover_2
    · exact cover_3
    · exact cover_4
    · exact cover_5
    · exact cover_6
    · exact cover_7
    · exact cover_8
    · exact cover_9
    · exact cover_10
  have h := List.all_eq_true.1 (List.all_eq_true.1 block (a % 4) (List.mem_range.2 (by omega))) b
    (List.mem_range.2 hb)
  rw [show 4 * (a / 4) + a % 4 = a by omega] at h
  have primes : ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].all fun p => a * b % (p * p) != 0) = true := by
    refine List.all_eq_true.2 fun p hpm => ?_
    have := hp p hpm
    rw [Nat.dvd_iff_mod_eq_zero] at this
    simpa using this
  unfold checkPair at h
  rw [if_pos ⟨ha, hab, hL, h8, primes⟩] at h
  simpa using h

end OD4.Two
