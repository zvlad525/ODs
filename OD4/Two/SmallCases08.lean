import OD4.Two.SmallBase
import OD4.Two.SmallTab01
import OD4.Two.SmallTab02
import OD4.Two.SmallTab03
import OD4.Two.SmallTab16
import OD4.Two.SmallTab17
import OD4.Two.SmallTab25
import OD4.Two.SmallTab29

/-! Certificates for the pairs `(a, b)`, part 8. -/

set_option Elab.async false

open OD4.Weak

namespace OD4.Two

lemma pair_14_43 : Settled 14 43 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_14_42) ![some 1, some 1, some 0, none] ![4, 3, 1, 0] 14 43
      (by decide +kernel) (by decide +kernel)

lemma pair_14_47 : Settled 14 47 :=
  settled_of_four (four_of_weak table03) ![some 1, some 0, some 1, none] ![3, 1, 1, 0] 14 47
      (by decide +kernel) (by decide +kernel)

lemma pair_14_51 : Settled 14 51 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_14_42) ![some 1, none, some 0, some 1] ![3, 0, 1, 1] 14 51
      (by decide +kernel) (by decide +kernel)

lemma pair_14_53 : Settled 14 53 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (2 ^ 2 + 3 ^ 2) ⟨0, 1, rfl⟩ ⟨2, 3, rfl⟩) ![some 0, some 1, some 0, some 1] ![1, 1, 1, 2] 14 53
      (by decide +kernel) (by decide +kernel)

lemma pair_14_55 : Settled 14 55 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 0, some 0, some 1, some 1] ![1, 2, 2, 1] 14 55
      (by decide +kernel) (by decide +kernel)

lemma pair_14_57 : Settled 14 57 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_14_42) ![some 1, some 1, some 0, none] ![3, 4, 1, 0] 14 57
      (by decide +kernel) (by decide +kernel)

lemma pair_14_59 : Settled 14 59 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (1 ^ 2 + 3 ^ 2) ⟨0, 1, rfl⟩ ⟨1, 3, rfl⟩) ![some 0, some 1, some 0, some 1] ![2, 7, 1, 1] 14 59
      (by decide +kernel) (by decide +kernel)

lemma pair_14_61 : Settled 14 61 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_14_42) ![some 1, some 1, some 0, none] ![7, 2, 1, 0] 14 61
      (by decide +kernel) (by decide +kernel)

lemma pair_14_65 : Settled 14 65 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (1 ^ 2 + 3 ^ 2) ⟨0, 1, rfl⟩ ⟨1, 3, rfl⟩) ![some 0, some 1, some 0, some 1] ![2, 5, 1, 2] 14 65
      (by decide +kernel) (by decide +kernel)

lemma pair_14_67 : Settled 14 67 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_14_42) ![some 1, some 1, some 0, none] ![8, 1, 1, 0] 14 67
      (by decide +kernel) (by decide +kernel)

lemma pair_14_69 : Settled 14 69 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_14_42) ![none, some 1, some 0, some 1] ![0, 3, 1, 1] 14 69
      (by decide +kernel) (by decide +kernel)

lemma pair_14_71 : Settled 14 71 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_family_1_5 3 1)) ![some 0, some 1, some 1, none] ![1, 1, 1, 0] 14 71
      (by decide +kernel) (by decide +kernel)

lemma pair_15_19 : Settled 15 19 :=
  settled_of_four (four_of_weak table16) ![some 0, some 0, some 1, none] ![2, 1, 1, 0] 15 19
      (by decide +kernel) (by decide +kernel)

lemma pair_15_22 : Settled 15 22 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![none, some 1, some 1, some 0] ![0, 2, 1, 1] 15 22
      (by decide +kernel) (by decide +kernel)

lemma pair_15_23 : Settled 15 23 :=
  settled_of_four (four_of_weak table29) ![some 0, some 1, none, none] ![1, 1, 0, 0] 15 23
      (by decide +kernel) (by decide +kernel)

lemma pair_15_26 : Settled 15 26 :=
  settled_of_four (four_of_weak table17) ![some 0, some 0, some 1, none] ![2, 1, 1, 0] 15 26
      (by decide +kernel) (by decide +kernel)

lemma pair_15_29 : Settled 15 29 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 1, some 1, none, some 0] ![1, 3, 0, 1] 15 29
      (by decide +kernel) (by decide +kernel)

lemma pair_15_31 : Settled 15 31 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 1, some 1, some 1, some 0] ![3, 1, 1, 1] 15 31
      (by decide +kernel) (by decide +kernel)

lemma pair_15_34 : Settled 15 34 :=
  settled_of_four (four_of_weak table25) ![some 1, some 1, some 0, none] ![3, 1, 1, 0] 15 34
      (by decide +kernel) (by decide +kernel)

lemma pair_15_37 : Settled 15 37 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![none, some 1, some 1, some 0] ![0, 3, 1, 1] 15 37
      (by decide +kernel) (by decide +kernel)

lemma pair_15_38 : Settled 15 38 :=
  settled_of_four (four_of_weak table03) ![some 0, some 0, some 1, none] ![1, 1, 1, 0] 15 38
      (by decide +kernel) (by decide +kernel)

lemma pair_15_43 : Settled 15 43 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![none, some 1, some 1, some 0] ![0, 1, 2, 1] 15 43
      (by decide +kernel) (by decide +kernel)

lemma pair_15_46 : Settled 15 46 :=
  settled_of_four (four_of_weak table02) ![some 0, some 0, some 1, none] ![2, 1, 1, 0] 15 46
      (by decide +kernel) (by decide +kernel)

lemma pair_15_47 : Settled 15 47 :=
  settled_of_four (four_of_weak table01) ![some 0, some 1, none, none] ![1, 1, 0, 0] 15 47
      (by decide +kernel) (by decide +kernel)

lemma pair_15_53 : Settled 15 53 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 1, some 1, none, some 0] ![5, 1, 0, 1] 15 53
      (by decide +kernel) (by decide +kernel)

lemma pair_15_58 : Settled 15 58 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 1, none, some 1, some 0] ![3, 0, 2, 1] 15 58
      (by decide +kernel) (by decide +kernel)

lemma pair_15_59 : Settled 15 59 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 1, some 1, none, some 0] ![4, 3, 0, 1] 15 59
      (by decide +kernel) (by decide +kernel)

lemma pair_15_61 : Settled 15 61 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 1, some 1, some 1, some 0] ![3, 1, 2, 1] 15 61
      (by decide +kernel) (by decide +kernel)

lemma pair_15_62 : Settled 15 62 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 1, some 1, none, some 0] ![5, 2, 0, 1] 15 62
      (by decide +kernel) (by decide +kernel)

lemma pair_15_67 : Settled 15 67 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![none, some 1, some 1, some 0] ![0, 3, 2, 1] 15 67
      (by decide +kernel) (by decide +kernel)

lemma pair_17_19 : Settled 17 19 :=
  settled_sq2 17 19 15 7 (by norm_num) (by norm_num) (by norm_num)

lemma pair_17_21 : Settled 17 21 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (1 ^ 2 + 4 ^ 2) ⟨0, 1, rfl⟩ ⟨1, 4, rfl⟩) ![some 1, none, some 0, some 1] ![2, 0, 1, 1] 17 21
      (by decide +kernel) (by decide +kernel)

lemma pair_17_22 : Settled 17 22 :=
  settled_sq2 17 22 18 5 (by norm_num) (by norm_num) (by norm_num)

lemma pair_17_26 : Settled 17 26 :=
  settled_sq 17 26 21 1 (by norm_num) (by norm_num) (by norm_num)

lemma pair_17_29 : Settled 17 29 :=
  settled_sq 17 29 22 3 (by norm_num) (by norm_num) (by norm_num)

lemma pair_17_30 : Settled 17 30 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (1 ^ 2 + 4 ^ 2) ⟨0, 1, rfl⟩ ⟨1, 4, rfl⟩) ![some 1, some 1, some 0, some 1] ![2, 3, 1, 1] 17 30
      (by decide +kernel) (by decide +kernel)

lemma pair_17_33 : Settled 17 33 :=
  settled_sq2 17 33 23 4 (by norm_num) (by norm_num) (by norm_num)

lemma pair_17_35 : Settled 17 35 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio2 1 0 3 2)) ![some 1, none, some 0, some 1] ![1, 0, 1, 1] 17 35
      (by decide +kernel) (by decide +kernel)

lemma pair_17_37 : Settled 17 37 :=
  settled_sq 17 37 25 2 (by norm_num) (by norm_num) (by norm_num)

lemma pair_17_38 : Settled 17 38 :=
  settled_sq2 17 38 22 9 (by norm_num) (by norm_num) (by norm_num)

def list8 : List (ℕ × ℕ) :=
  [(14, 43), (14, 47), (14, 51), (14, 53), (14, 55), (14, 57), (14, 59), (14, 61),
    (14, 65), (14, 67), (14, 69), (14, 71), (15, 19), (15, 22), (15, 23), (15, 26),
    (15, 29), (15, 31), (15, 34), (15, 37), (15, 38), (15, 43), (15, 46), (15, 47),
    (15, 53), (15, 58), (15, 59), (15, 61), (15, 62), (15, 67), (17, 19), (17, 21),
    (17, 22), (17, 26), (17, 29), (17, 30), (17, 33), (17, 35), (17, 37), (17, 38)]

lemma all8 : AllSettled list8 :=
  all_cons pair_14_43 <|
  all_cons pair_14_47 <|
  all_cons pair_14_51 <|
  all_cons pair_14_53 <|
  all_cons pair_14_55 <|
  all_cons pair_14_57 <|
  all_cons pair_14_59 <|
  all_cons pair_14_61 <|
  all_cons pair_14_65 <|
  all_cons pair_14_67 <|
  all_cons pair_14_69 <|
  all_cons pair_14_71 <|
  all_cons pair_15_19 <|
  all_cons pair_15_22 <|
  all_cons pair_15_23 <|
  all_cons pair_15_26 <|
  all_cons pair_15_29 <|
  all_cons pair_15_31 <|
  all_cons pair_15_34 <|
  all_cons pair_15_37 <|
  all_cons pair_15_38 <|
  all_cons pair_15_43 <|
  all_cons pair_15_46 <|
  all_cons pair_15_47 <|
  all_cons pair_15_53 <|
  all_cons pair_15_58 <|
  all_cons pair_15_59 <|
  all_cons pair_15_61 <|
  all_cons pair_15_62 <|
  all_cons pair_15_67 <|
  all_cons pair_17_19 <|
  all_cons pair_17_21 <|
  all_cons pair_17_22 <|
  all_cons pair_17_26 <|
  all_cons pair_17_29 <|
  all_cons pair_17_30 <|
  all_cons pair_17_33 <|
  all_cons pair_17_35 <|
  all_cons pair_17_37 <|
  all_cons pair_17_38 <|
  all_nil

end OD4.Two
