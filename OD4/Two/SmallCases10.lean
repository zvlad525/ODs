import OD4.Two.SmallBase
import OD4.Two.SmallTab04
import OD4.Two.SmallTab05
import OD4.Two.SmallTab06
import OD4.Two.SmallTab07
import OD4.Two.SmallTab08
import OD4.Two.SmallTab09
import OD4.Two.SmallTab14

/-! Certificates for the pairs `(a, b)`, part 10. -/

set_option Elab.async false

open OD4.Weak

namespace OD4.Two

lemma pair_21_37 : Settled 21 37 :=
  settled_of_four (four_of_weak table04) ![some 1, some 0, some 1, none] ![2, 1, 1, 0] 21 37
      (by decide +kernel) (by decide +kernel)

lemma pair_21_38 : Settled 21 38 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_38_114) ![some 0, some 0, some 1, none] ![3, 2, 1, 0] 21 38
      (by decide +kernel) (by decide +kernel)

lemma pair_21_41 : Settled 21 41 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_family_1_5 1 0)) ![some 0, some 0, some 1, some 1] ![1, 2, 6, 1] 21 41
      (by decide +kernel) (by decide +kernel)

lemma pair_21_46 : Settled 21 46 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 2 1)) ![some 1, some 0, some 1, none] ![2, 1, 3, 0] 21 46
      (by decide +kernel) (by decide +kernel)

lemma pair_21_47 : Settled 21 47 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_family_1_6_2_3 1 1)) ![some 1, some 0, some 1, some 1] ![1, 1, 3, 2] 21 47
      (by decide +kernel) (by decide +kernel)

lemma pair_21_53 : Settled 21 53 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (1 ^ 2 + 4 ^ 2) ⟨0, 1, rfl⟩ ⟨1, 4, rfl⟩) ![some 0, some 1, some 0, some 1] ![2, 6, 1, 1] 21 53
      (by decide +kernel) (by decide +kernel)

lemma pair_21_55 : Settled 21 55 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 0, some 0, some 1, some 1] ![3, 1, 2, 1] 21 55
      (by decide +kernel) (by decide +kernel)

lemma pair_21_58 : Settled 21 58 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 1 0)) ![some 1, some 0, some 0, some 1] ![2, 1, 3, 3] 21 58
      (by decide +kernel) (by decide +kernel)

lemma pair_21_61 : Settled 21 61 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 2 1)) ![some 1, some 0, none, some 1] ![1, 1, 0, 3] 21 61
      (by decide +kernel) (by decide +kernel)

lemma pair_21_62 : Settled 21 62 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_62_186) ![some 0, some 0, some 1, none] ![3, 2, 1, 0] 21 62
      (by decide +kernel) (by decide +kernel)

lemma pair_22_23 : Settled 22 23 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 1, some 0, some 0, some 1] ![2, 2, 1, 1] 22 23
      (by decide +kernel) (by decide +kernel)

lemma pair_22_29 : Settled 22 29 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![none, some 1, some 1, some 0] ![0, 3, 1, 1] 22 29
      (by decide +kernel) (by decide +kernel)

lemma pair_22_31 : Settled 22 31 :=
  settled_of_four (four_of_weak table14) ![some 1, some 0, some 1, none] ![2, 1, 1, 0] 22 31
      (by decide +kernel) (by decide +kernel)

lemma pair_22_35 : Settled 22 35 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_5_6_30) ![some 0, some 1, some 0, some 1] ![4, 1, 1, 1] 22 35
      (by decide +kernel) (by decide +kernel)

lemma pair_22_37 : Settled 22 37 :=
  settled_of_four (four_pairs (1 ^ 2 + 1 ^ 2) (1 ^ 2 + 2 ^ 2) ⟨1, 1, rfl⟩ ⟨1, 2, rfl⟩) ![some 0, some 1, some 0, some 1] ![1, 4, 2, 1] 22 37
      (by decide +kernel) (by decide +kernel)

lemma pair_22_39 : Settled 22 39 :=
  settled_of_four (four_of_weak table05) ![some 0, some 1, none, none] ![1, 1, 0, 0] 22 39
      (by decide +kernel) (by decide +kernel)

lemma pair_22_41 : Settled 22 41 :=
  settled_sq2 22 41 30 1 (by norm_num) (by norm_num) (by norm_num)

lemma pair_22_43 : Settled 22 43 :=
  settled_sq2 22 43 28 9 (by norm_num) (by norm_num) (by norm_num)

lemma pair_22_47 : Settled 22 47 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 1, some 0, some 0, some 1] ![4, 2, 1, 1] 22 47
      (by decide +kernel) (by decide +kernel)

lemma pair_22_51 : Settled 22 51 :=
  settled_sq2 22 51 32 7 (by norm_num) (by norm_num) (by norm_num)

lemma pair_22_53 : Settled 22 53 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![some 1, none, some 1, some 0] ![3, 0, 2, 1] 22 53
      (by decide +kernel) (by decide +kernel)

lemma pair_22_57 : Settled 22 57 :=
  settled_sq2 22 57 34 7 (by norm_num) (by norm_num) (by norm_num)

lemma pair_22_59 : Settled 22 59 :=
  settled_sq2 22 59 36 1 (by norm_num) (by norm_num) (by norm_num)

lemma pair_22_61 : Settled 22 61 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![none, some 1, some 1, some 0] ![0, 5, 1, 1] 22 61
      (by decide +kernel) (by decide +kernel)

lemma pair_23_26 : Settled 23 26 :=
  settled_of_four (four_of_weak table06) ![some 0, some 1, none, none] ![1, 1, 0, 0] 23 26
      (by decide +kernel) (by decide +kernel)

lemma pair_23_29 : Settled 23 29 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![some 0, some 1, some 1, some 0] ![1, 3, 1, 1] 23 29
      (by decide +kernel) (by decide +kernel)

lemma pair_23_30 : Settled 23 30 :=
  settled_of_four (four_of_weak table14) ![some 1, some 1, some 0, none] ![2, 1, 1, 0] 23 30
      (by decide +kernel) (by decide +kernel)

lemma pair_23_31 : Settled 23 31 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 2 1)) ![some 1, some 0, some 0, some 1] ![1, 1, 1, 2] 23 31
      (by decide +kernel) (by decide +kernel)

lemma pair_23_34 : Settled 23 34 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 2 1)) ![some 1, some 0, some 0, some 1] ![2, 1, 1, 1] 23 34
      (by decide +kernel) (by decide +kernel)

lemma pair_23_35 : Settled 23 35 :=
  settled_of_four (four_of_weak table07) ![some 0, some 1, none, none] ![1, 1, 0, 0] 23 35
      (by decide +kernel) (by decide +kernel)

lemma pair_23_37 : Settled 23 37 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 0, some 1, some 1, some 0] ![2, 3, 1, 1] 23 37
      (by decide +kernel) (by decide +kernel)

lemma pair_23_38 : Settled 23 38 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio2 1 0 1 3)) ![some 0, none, some 0, some 1] ![2, 0, 1, 1] 23 38
      (by decide +kernel) (by decide +kernel)

lemma pair_23_39 : Settled 23 39 :=
  settled_of_four (four_of_weak table08) ![some 0, some 1, none, none] ![1, 1, 0, 0] 23 39
      (by decide +kernel) (by decide +kernel)

lemma pair_23_42 : Settled 23 42 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_14_42) ![some 0, none, some 0, some 1] ![3, 0, 1, 1] 23 42
      (by decide +kernel) (by decide +kernel)

lemma pair_23_43 : Settled 23 43 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 0, some 1, some 1, some 0] ![2, 1, 2, 1] 23 43
      (by decide +kernel) (by decide +kernel)

lemma pair_23_47 : Settled 23 47 :=
  settled_of_four (four_pairs (1 ^ 2 + 1 ^ 2) (1 ^ 2 + 2 ^ 2) ⟨1, 1, rfl⟩ ⟨1, 2, rfl⟩) ![some 0, some 1, some 0, some 1] ![3, 1, 1, 3] 23 47
      (by decide +kernel) (by decide +kernel)

lemma pair_23_51 : Settled 23 51 :=
  settled_of_four (four_of_weak table09) ![some 0, some 1, none, none] ![1, 1, 0, 0] 23 51
      (by decide +kernel) (by decide +kernel)

lemma pair_23_53 : Settled 23 53 :=
  settled_of_four (four_pairs (1 ^ 2 + 1 ^ 2) (1 ^ 2 + 2 ^ 2) ⟨1, 1, rfl⟩ ⟨1, 2, rfl⟩) ![some 0, some 1, some 0, some 1] ![3, 2, 1, 3] 23 53
      (by decide +kernel) (by decide +kernel)

lemma pair_23_55 : Settled 23 55 :=
  settled_of_four (four_pairs (1 ^ 2 + 1 ^ 2) (1 ^ 2 + 2 ^ 2) ⟨1, 1, rfl⟩ ⟨1, 2, rfl⟩) ![some 0, some 1, some 0, some 1] ![3, 5, 1, 1] 23 55
      (by decide +kernel) (by decide +kernel)

lemma pair_23_58 : Settled 23 58 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 0, some 1, some 1, some 0] ![2, 4, 1, 1] 23 58
      (by decide +kernel) (by decide +kernel)

def list10 : List (ℕ × ℕ) :=
  [(21, 37), (21, 38), (21, 41), (21, 46), (21, 47), (21, 53), (21, 55), (21, 58),
    (21, 61), (21, 62), (22, 23), (22, 29), (22, 31), (22, 35), (22, 37), (22, 39),
    (22, 41), (22, 43), (22, 47), (22, 51), (22, 53), (22, 57), (22, 59), (22, 61),
    (23, 26), (23, 29), (23, 30), (23, 31), (23, 34), (23, 35), (23, 37), (23, 38),
    (23, 39), (23, 42), (23, 43), (23, 47), (23, 51), (23, 53), (23, 55), (23, 58)]

lemma all10 : AllSettled list10 :=
  all_cons pair_21_37 <|
  all_cons pair_21_38 <|
  all_cons pair_21_41 <|
  all_cons pair_21_46 <|
  all_cons pair_21_47 <|
  all_cons pair_21_53 <|
  all_cons pair_21_55 <|
  all_cons pair_21_58 <|
  all_cons pair_21_61 <|
  all_cons pair_21_62 <|
  all_cons pair_22_23 <|
  all_cons pair_22_29 <|
  all_cons pair_22_31 <|
  all_cons pair_22_35 <|
  all_cons pair_22_37 <|
  all_cons pair_22_39 <|
  all_cons pair_22_41 <|
  all_cons pair_22_43 <|
  all_cons pair_22_47 <|
  all_cons pair_22_51 <|
  all_cons pair_22_53 <|
  all_cons pair_22_57 <|
  all_cons pair_22_59 <|
  all_cons pair_22_61 <|
  all_cons pair_23_26 <|
  all_cons pair_23_29 <|
  all_cons pair_23_30 <|
  all_cons pair_23_31 <|
  all_cons pair_23_34 <|
  all_cons pair_23_35 <|
  all_cons pair_23_37 <|
  all_cons pair_23_38 <|
  all_cons pair_23_39 <|
  all_cons pair_23_42 <|
  all_cons pair_23_43 <|
  all_cons pair_23_47 <|
  all_cons pair_23_51 <|
  all_cons pair_23_53 <|
  all_cons pair_23_55 <|
  all_cons pair_23_58 <|
  all_nil

end OD4.Two
