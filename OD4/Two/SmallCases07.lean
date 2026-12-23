import OD4.Two.SmallBase
import OD4.Two.SmallTab15
import OD4.Two.SmallTab28

/-! Certificates for the pairs `(a, b)`, part 7. -/

set_option Elab.async false

open OD4.Weak

namespace OD4.Two

lemma pair_11_71 : Settled 11 71 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![some 1, none, some 0, some 1] ![7, 0, 1, 1] 11 71
      (by decide +kernel) (by decide +kernel)

lemma pair_11_73 : Settled 11 73 :=
  settled_sq2 11 73 15 17 (by norm_num) (by norm_num) (by norm_num)

lemma pair_11_74 : Settled 11 74 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (1 ^ 2 + 3 ^ 2) ⟨0, 1, rfl⟩ ⟨1, 3, rfl⟩) ![some 0, some 1, some 0, some 1] ![1, 8, 1, 1] 11 74
      (by decide +kernel) (by decide +kernel)

lemma pair_13_14 : Settled 13 14 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_14_42) ![some 0, some 0, some 1, none] ![1, 2, 1, 0] 13 14
      (by decide +kernel) (by decide +kernel)

lemma pair_13_15 : Settled 13 15 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![none, some 0, some 0, some 1] ![0, 1, 1, 1] 13 15
      (by decide +kernel) (by decide +kernel)

lemma pair_13_17 : Settled 13 17 :=
  settled_sq 13 17 14 5 (by norm_num) (by norm_num) (by norm_num)

lemma pair_13_21 : Settled 13 21 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 2 1)) ![some 0, some 1, none, some 0] ![1, 1, 0, 1] 13 21
      (by decide +kernel) (by decide +kernel)

lemma pair_13_22 : Settled 13 22 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![none, some 0, some 0, some 1] ![0, 1, 1, 1] 13 22
      (by decide +kernel) (by decide +kernel)

lemma pair_13_23 : Settled 13 23 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 1, some 0, some 0, some 1] ![2, 1, 1, 1] 13 23
      (by decide +kernel) (by decide +kernel)

lemma pair_13_29 : Settled 13 29 :=
  settled_sq 13 29 19 4 (by norm_num) (by norm_num) (by norm_num)

lemma pair_13_30 : Settled 13 30 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (2 ^ 2 + 3 ^ 2) ⟨0, 1, rfl⟩ ⟨2, 3, rfl⟩) ![some 1, some 1, some 0, some 1] ![1, 4, 1, 1] 13 30
      (by decide +kernel) (by decide +kernel)

lemma pair_13_31 : Settled 13 31 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![some 1, some 0, some 0, some 1] ![3, 1, 1, 1] 13 31
      (by decide +kernel) (by decide +kernel)

lemma pair_13_33 : Settled 13 33 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 1, some 0, some 0, some 1] ![3, 1, 1, 1] 13 33
      (by decide +kernel) (by decide +kernel)

lemma pair_13_34 : Settled 13 34 :=
  settled_sq 13 34 21 1 (by norm_num) (by norm_num) (by norm_num)

lemma pair_13_37 : Settled 13 37 :=
  settled_sq 13 37 20 9 (by norm_num) (by norm_num) (by norm_num)

lemma pair_13_38 : Settled 13 38 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![some 1, some 0, some 0, some 1] ![4, 1, 1, 1] 13 38
      (by decide +kernel) (by decide +kernel)

lemma pair_13_41 : Settled 13 41 :=
  settled_sq 13 41 23 2 (by norm_num) (by norm_num) (by norm_num)

lemma pair_13_42 : Settled 13 42 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_14_42) ![some 0, some 0, none, some 1] ![1, 2, 0, 1] 13 42
      (by decide +kernel) (by decide +kernel)

lemma pair_13_46 : Settled 13 46 :=
  settled_of_four (four_of_weak table15) ![some 1, some 1, some 0, none] ![3, 2, 1, 0] 13 46
      (by decide +kernel) (by decide +kernel)

lemma pair_13_47 : Settled 13 47 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 1, some 0, some 0, some 1] ![4, 1, 1, 1] 13 47
      (by decide +kernel) (by decide +kernel)

lemma pair_13_53 : Settled 13 53 :=
  settled_sq 13 53 25 8 (by norm_num) (by norm_num) (by norm_num)

lemma pair_13_55 : Settled 13 55 :=
  settled_of_four (four_pairs (1 ^ 2 + 1 ^ 2) (1 ^ 2 + 2 ^ 2) ⟨1, 1, rfl⟩ ⟨1, 2, rfl⟩) ![some 0, some 1, some 0, some 1] ![2, 5, 1, 1] 13 55
      (by decide +kernel) (by decide +kernel)

lemma pair_13_57 : Settled 13 57 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 1 2)) ![some 0, some 1, some 1, none] ![1, 1, 3, 0] 13 57
      (by decide +kernel) (by decide +kernel)

lemma pair_13_58 : Settled 13 58 :=
  settled_sq 13 58 27 5 (by norm_num) (by norm_num) (by norm_num)

lemma pair_13_61 : Settled 13 61 :=
  settled_sq 13 61 28 3 (by norm_num) (by norm_num) (by norm_num)

lemma pair_13_62 : Settled 13 62 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 1, some 0, some 0, some 1] ![1, 1, 1, 2] 13 62
      (by decide +kernel) (by decide +kernel)

lemma pair_13_66 : Settled 13 66 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (2 ^ 2 + 3 ^ 2) ⟨0, 1, rfl⟩ ⟨2, 3, rfl⟩) ![some 1, some 1, some 0, some 1] ![2, 7, 1, 1] 13 66
      (by decide +kernel) (by decide +kernel)

lemma pair_13_69 : Settled 13 69 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (2 ^ 2 + 3 ^ 2) ⟨0, 1, rfl⟩ ⟨2, 3, rfl⟩) ![some 1, some 1, some 0, some 1] ![1, 4, 1, 2] 13 69
      (by decide +kernel) (by decide +kernel)

lemma pair_13_70 : Settled 13 70 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (2 ^ 2 + 3 ^ 2) ⟨0, 1, rfl⟩ ⟨2, 3, rfl⟩) ![some 1, some 1, some 0, some 1] ![3, 3, 1, 2] 13 70
      (by decide +kernel) (by decide +kernel)

lemma pair_13_71 : Settled 13 71 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![some 1, some 0, some 0, some 1] ![7, 1, 1, 1] 13 71
      (by decide +kernel) (by decide +kernel)

lemma pair_14_15 : Settled 14 15 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 0, some 0, none, some 1] ![1, 2, 0, 1] 14 15
      (by decide +kernel) (by decide +kernel)

lemma pair_14_17 : Settled 14 17 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (2 ^ 2 + 3 ^ 2) ⟨0, 1, rfl⟩ ⟨2, 3, rfl⟩) ![some 0, some 1, some 0, some 1] ![1, 2, 1, 1] 14 17
      (by decide +kernel) (by decide +kernel)

lemma pair_14_19 : Settled 14 19 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_14_42) ![some 1, some 1, some 0, none] ![4, 1, 1, 0] 14 19
      (by decide +kernel) (by decide +kernel)

lemma pair_14_23 : Settled 14 23 :=
  settled_of_four (four_of_weak table28) ![some 0, some 1, none, none] ![1, 1, 0, 0] 14 23
      (by decide +kernel) (by decide +kernel)

lemma pair_14_29 : Settled 14 29 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_family_1_5 1 0)) ![some 0, some 0, some 1, some 1] ![3, 1, 3, 2] 14 29
      (by decide +kernel) (by decide +kernel)

lemma pair_14_31 : Settled 14 31 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_14_42) ![some 1, some 1, some 0, none] ![2, 3, 1, 0] 14 31
      (by decide +kernel) (by decide +kernel)

lemma pair_14_33 : Settled 14 33 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 1 0)) ![some 1, some 0, some 0, some 1] ![3, 2, 1, 2] 14 33
      (by decide +kernel) (by decide +kernel)

lemma pair_14_37 : Settled 14 37 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_14_42) ![some 1, some 1, some 0, none] ![5, 2, 1, 0] 14 37
      (by decide +kernel) (by decide +kernel)

lemma pair_14_39 : Settled 14 39 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_14_42) ![some 1, some 1, some 0, none] ![6, 1, 1, 0] 14 39
      (by decide +kernel) (by decide +kernel)

lemma pair_14_41 : Settled 14 41 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_family_1_5 1 0)) ![some 0, some 0, some 1, some 1] ![3, 1, 6, 1] 14 41
      (by decide +kernel) (by decide +kernel)

def list7 : List (ℕ × ℕ) :=
  [(11, 71), (11, 73), (11, 74), (13, 14), (13, 15), (13, 17), (13, 21), (13, 22),
    (13, 23), (13, 29), (13, 30), (13, 31), (13, 33), (13, 34), (13, 37), (13, 38),
    (13, 41), (13, 42), (13, 46), (13, 47), (13, 53), (13, 55), (13, 57), (13, 58),
    (13, 61), (13, 62), (13, 66), (13, 69), (13, 70), (13, 71), (14, 15), (14, 17),
    (14, 19), (14, 23), (14, 29), (14, 31), (14, 33), (14, 37), (14, 39), (14, 41)]

lemma all7 : AllSettled list7 :=
  all_cons pair_11_71 <|
  all_cons pair_11_73 <|
  all_cons pair_11_74 <|
  all_cons pair_13_14 <|
  all_cons pair_13_15 <|
  all_cons pair_13_17 <|
  all_cons pair_13_21 <|
  all_cons pair_13_22 <|
  all_cons pair_13_23 <|
  all_cons pair_13_29 <|
  all_cons pair_13_30 <|
  all_cons pair_13_31 <|
  all_cons pair_13_33 <|
  all_cons pair_13_34 <|
  all_cons pair_13_37 <|
  all_cons pair_13_38 <|
  all_cons pair_13_41 <|
  all_cons pair_13_42 <|
  all_cons pair_13_46 <|
  all_cons pair_13_47 <|
  all_cons pair_13_53 <|
  all_cons pair_13_55 <|
  all_cons pair_13_57 <|
  all_cons pair_13_58 <|
  all_cons pair_13_61 <|
  all_cons pair_13_62 <|
  all_cons pair_13_66 <|
  all_cons pair_13_69 <|
  all_cons pair_13_70 <|
  all_cons pair_13_71 <|
  all_cons pair_14_15 <|
  all_cons pair_14_17 <|
  all_cons pair_14_19 <|
  all_cons pair_14_23 <|
  all_cons pair_14_29 <|
  all_cons pair_14_31 <|
  all_cons pair_14_33 <|
  all_cons pair_14_37 <|
  all_cons pair_14_39 <|
  all_cons pair_14_41 <|
  all_nil

end OD4.Two
