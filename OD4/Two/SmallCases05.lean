import OD4.Two.SmallBase
import OD4.Two.SmallTab12
import OD4.Two.SmallTab15
import OD4.Two.SmallTab16
import OD4.Two.SmallTab17
import OD4.Two.SmallTab18
import OD4.Two.SmallTab26
import OD4.Two.SmallTab27
import OD4.Two.SmallTab30

/-! Certificates for the pairs `(a, b)`, part 5. -/

set_option Elab.async false

open OD4.Weak

namespace OD4.Two

lemma pair_6_79 : Settled 6 79 :=
  settled_A 6 79 4 13 17 (by omega) (by norm_num)

lemma pair_7_10 : Settled 7 10 :=
  settled_of_four (four_of_weak table30) ![some 0, some 1, none, none] ![1, 1, 0, 0] 7 10
      (by decide +kernel) (by decide +kernel)

lemma pair_7_11 : Settled 7 11 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 1 0)) ![some 0, some 1, some 1, some 0] ![1, 1, 2, 1] 7 11
      (by decide +kernel) (by decide +kernel)

lemma pair_7_13 : Settled 7 13 :=
  settled_of_four (four_pairs (1 ^ 2 + 1 ^ 2) (1 ^ 2 + 2 ^ 2) ⟨1, 1, rfl⟩ ⟨1, 2, rfl⟩) ![some 0, some 1, some 0, some 1] ![1, 2, 1, 1] 7 13
      (by decide +kernel) (by decide +kernel)

lemma pair_7_15 : Settled 7 15 :=
  settled_of_four (four_of_weak table15) ![some 1, some 0, some 1, none] ![1, 1, 1, 0] 7 15
      (by decide +kernel) (by decide +kernel)

lemma pair_7_19 : Settled 7 19 :=
  settled_of_four (four_of_weak table16) ![none, some 0, some 1, none] ![0, 1, 1, 0] 7 19
      (by decide +kernel) (by decide +kernel)

lemma pair_7_22 : Settled 7 22 :=
  settled_of_four (four_pairs (1 ^ 2 + 1 ^ 2) (1 ^ 2 + 2 ^ 2) ⟨1, 1, rfl⟩ ⟨1, 2, rfl⟩) ![some 0, some 1, some 0, some 1] ![1, 1, 1, 2] 7 22
      (by decide +kernel) (by decide +kernel)

lemma pair_7_23 : Settled 7 23 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 2 1)) ![some 0, some 1, some 1, none] ![1, 1, 1, 0] 7 23
      (by decide +kernel) (by decide +kernel)

lemma pair_7_26 : Settled 7 26 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_26_78) ![some 0, some 0, some 1, none] ![2, 1, 1, 0] 7 26
      (by decide +kernel) (by decide +kernel)

lemma pair_7_29 : Settled 7 29 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 1 0)) ![some 0, some 1, some 1, some 0] ![1, 3, 1, 1] 7 29
      (by decide +kernel) (by decide +kernel)

lemma pair_7_30 : Settled 7 30 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_5_6_30) ![some 0, none, some 0, some 1] ![1, 0, 1, 1] 7 30
      (by decide +kernel) (by decide +kernel)

lemma pair_7_31 : Settled 7 31 :=
  settled_of_four (four_of_weak table15) ![some 1, some 0, some 1, none] ![3, 1, 1, 0] 7 31
      (by decide +kernel) (by decide +kernel)

lemma pair_7_34 : Settled 7 34 :=
  settled_of_four (four_of_weak table17) ![some 1, some 0, some 1, none] ![2, 1, 1, 0] 7 34
      (by decide +kernel) (by decide +kernel)

lemma pair_7_37 : Settled 7 37 :=
  settled_of_four (four_pairs (1 ^ 2 + 1 ^ 2) (1 ^ 2 + 2 ^ 2) ⟨1, 1, rfl⟩ ⟨1, 2, rfl⟩) ![some 0, some 1, some 0, some 1] ![1, 4, 1, 1] 7 37
      (by decide +kernel) (by decide +kernel)

lemma pair_7_38 : Settled 7 38 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_38_114) ![some 0, some 0, some 1, none] ![2, 1, 1, 0] 7 38
      (by decide +kernel) (by decide +kernel)

lemma pair_7_39 : Settled 7 39 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 2 1)) ![some 0, some 1, some 1, none] ![1, 1, 3, 0] 7 39
      (by decide +kernel) (by decide +kernel)

lemma pair_7_43 : Settled 7 43 :=
  settled_of_four (four_of_weak table18) ![some 1, some 0, some 1, none] ![2, 1, 1, 0] 7 43
      (by decide +kernel) (by decide +kernel)

lemma pair_7_46 : Settled 7 46 :=
  settled_of_four (four_of_weak table26) ![some 0, some 1, none, none] ![1, 1, 0, 0] 7 46
      (by decide +kernel) (by decide +kernel)

lemma pair_7_47 : Settled 7 47 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 2 1)) ![some 0, some 1, some 1, some 1] ![1, 1, 1, 2] 7 47
      (by decide +kernel) (by decide +kernel)

lemma pair_7_51 : Settled 7 51 :=
  settled_of_four (four_of_weak table16) ![some 1, some 0, some 1, none] ![4, 1, 1, 0] 7 51
      (by decide +kernel) (by decide +kernel)

lemma pair_7_53 : Settled 7 53 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 1 0)) ![some 0, some 1, some 1, some 0] ![1, 1, 5, 1] 7 53
      (by decide +kernel) (by decide +kernel)

lemma pair_7_55 : Settled 7 55 :=
  settled_of_four (four_pairs (1 ^ 2 + 1 ^ 2) (1 ^ 2 + 2 ^ 2) ⟨1, 1, rfl⟩ ⟨1, 2, rfl⟩) ![some 0, some 1, some 0, some 1] ![1, 5, 1, 1] 7 55
      (by decide +kernel) (by decide +kernel)

lemma pair_7_58 : Settled 7 58 :=
  settled_of_four (four_of_weak table17) ![some 1, some 0, some 1, none] ![4, 1, 1, 0] 7 58
      (by decide +kernel) (by decide +kernel)

lemma pair_7_59 : Settled 7 59 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 1 0)) ![some 0, some 1, some 1, some 0] ![1, 3, 4, 1] 7 59
      (by decide +kernel) (by decide +kernel)

lemma pair_7_61 : Settled 7 61 :=
  settled_of_four (four_of_weak table27) ![some 0, some 1, none, none] ![1, 1, 0, 0] 7 61
      (by decide +kernel) (by decide +kernel)

lemma pair_7_62 : Settled 7 62 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_62_186) ![some 0, some 0, some 1, none] ![2, 1, 1, 0] 7 62
      (by decide +kernel) (by decide +kernel)

lemma pair_7_66 : Settled 7 66 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 1 0)) ![some 0, some 1, some 1, some 0] ![1, 4, 3, 1] 7 66
      (by decide +kernel) (by decide +kernel)

lemma pair_7_67 : Settled 7 67 :=
  settled_of_four (four_of_weak table18) ![some 1, some 0, some 1, none] ![4, 1, 1, 0] 7 67
      (by decide +kernel) (by decide +kernel)

lemma pair_7_69 : Settled 7 69 :=
  settled_of_four (four_of_weak table16) ![some 1, some 0, some 1, none] ![5, 1, 1, 0] 7 69
      (by decide +kernel) (by decide +kernel)

lemma pair_7_71 : Settled 7 71 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 2 1)) ![some 0, some 1, some 1, none] ![1, 1, 5, 0] 7 71
      (by decide +kernel) (by decide +kernel)

lemma pair_7_74 : Settled 7 74 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 1 0)) ![some 0, some 0, some 1, some 1] ![2, 1, 5, 2] 7 74
      (by decide +kernel) (by decide +kernel)

lemma pair_7_78 : Settled 7 78 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_26_78) ![some 0, some 0, none, some 1] ![2, 1, 0, 1] 7 78
      (by decide +kernel) (by decide +kernel)

lemma pair_10_11 : Settled 10 11 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 1, some 1, some 0, none] ![2, 1, 1, 0] 10 11
      (by decide +kernel) (by decide +kernel)

lemma pair_10_13 : Settled 10 13 :=
  settled_sq 10 13 11 3 (by norm_num) (by norm_num) (by norm_num)

lemma pair_10_17 : Settled 10 17 :=
  settled_sq 10 17 13 1 (by norm_num) (by norm_num) (by norm_num)

lemma pair_10_19 : Settled 10 19 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (1 ^ 2 + 3 ^ 2) ⟨0, 1, rfl⟩ ⟨1, 3, rfl⟩) ![some 1, none, some 0, some 1] ![3, 0, 1, 1] 10 19
      (by decide +kernel) (by decide +kernel)

lemma pair_10_21 : Settled 10 21 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 1, some 1, some 0, none] ![3, 1, 1, 0] 10 21
      (by decide +kernel) (by decide +kernel)

lemma pair_10_23 : Settled 10 23 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 1, none, some 0, some 1] ![2, 0, 1, 1] 10 23
      (by decide +kernel) (by decide +kernel)

lemma pair_10_29 : Settled 10 29 :=
  settled_sq 10 29 17 1 (by norm_num) (by norm_num) (by norm_num)

lemma pair_10_31 : Settled 10 31 :=
  settled_of_four (four_of_weak table12) ![some 1, some 0, some 1, none] ![2, 1, 1, 0] 10 31
      (by decide +kernel) (by decide +kernel)

def list5 : List (ℕ × ℕ) :=
  [(6, 79), (7, 10), (7, 11), (7, 13), (7, 15), (7, 19), (7, 22), (7, 23),
    (7, 26), (7, 29), (7, 30), (7, 31), (7, 34), (7, 37), (7, 38), (7, 39),
    (7, 43), (7, 46), (7, 47), (7, 51), (7, 53), (7, 55), (7, 58), (7, 59),
    (7, 61), (7, 62), (7, 66), (7, 67), (7, 69), (7, 71), (7, 74), (7, 78),
    (10, 11), (10, 13), (10, 17), (10, 19), (10, 21), (10, 23), (10, 29), (10, 31)]

lemma all5 : AllSettled list5 :=
  all_cons pair_6_79 <|
  all_cons pair_7_10 <|
  all_cons pair_7_11 <|
  all_cons pair_7_13 <|
  all_cons pair_7_15 <|
  all_cons pair_7_19 <|
  all_cons pair_7_22 <|
  all_cons pair_7_23 <|
  all_cons pair_7_26 <|
  all_cons pair_7_29 <|
  all_cons pair_7_30 <|
  all_cons pair_7_31 <|
  all_cons pair_7_34 <|
  all_cons pair_7_37 <|
  all_cons pair_7_38 <|
  all_cons pair_7_39 <|
  all_cons pair_7_43 <|
  all_cons pair_7_46 <|
  all_cons pair_7_47 <|
  all_cons pair_7_51 <|
  all_cons pair_7_53 <|
  all_cons pair_7_55 <|
  all_cons pair_7_58 <|
  all_cons pair_7_59 <|
  all_cons pair_7_61 <|
  all_cons pair_7_62 <|
  all_cons pair_7_66 <|
  all_cons pair_7_67 <|
  all_cons pair_7_69 <|
  all_cons pair_7_71 <|
  all_cons pair_7_74 <|
  all_cons pair_7_78 <|
  all_cons pair_10_11 <|
  all_cons pair_10_13 <|
  all_cons pair_10_17 <|
  all_cons pair_10_19 <|
  all_cons pair_10_21 <|
  all_cons pair_10_23 <|
  all_cons pair_10_29 <|
  all_cons pair_10_31 <|
  all_nil

end OD4.Two
