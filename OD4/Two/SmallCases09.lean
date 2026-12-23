import OD4.Two.SmallBase
import OD4.Two.SmallTab16

/-! Certificates for the pairs `(a, b)`, part 9. -/

set_option Elab.async false

open OD4.Weak

namespace OD4.Two

lemma pair_17_41 : Settled 17 41 :=
  settled_sq 17 41 24 11 (by norm_num) (by norm_num) (by norm_num)

lemma pair_17_42 : Settled 17 42 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_14_42) ![none, some 0, some 0, some 1] ![0, 1, 1, 1] 17 42
      (by decide +kernel) (by decide +kernel)

lemma pair_17_43 : Settled 17 43 :=
  settled_sq2 17 43 27 1 (by norm_num) (by norm_num) (by norm_num)

lemma pair_17_46 : Settled 17 46 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_14_42) ![some 1, some 0, some 0, some 1] ![2, 1, 1, 1] 17 46
      (by decide +kernel) (by decide +kernel)

lemma pair_17_53 : Settled 17 53 :=
  settled_sq 17 53 30 1 (by norm_num) (by norm_num) (by norm_num)

lemma pair_17_57 : Settled 17 57 :=
  settled_sq2 17 57 31 2 (by norm_num) (by norm_num) (by norm_num)

lemma pair_17_58 : Settled 17 58 :=
  settled_sq 17 58 31 5 (by norm_num) (by norm_num) (by norm_num)

lemma pair_17_59 : Settled 17 59 :=
  settled_sq2 17 59 29 9 (by norm_num) (by norm_num) (by norm_num)

lemma pair_17_61 : Settled 17 61 :=
  settled_sq 17 61 29 14 (by norm_num) (by norm_num) (by norm_num)

lemma pair_17_62 : Settled 17 62 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (2 ^ 2 + 3 ^ 2) ⟨0, 1, rfl⟩ ⟨2, 3, rfl⟩) ![some 0, some 1, some 0, some 1] ![2, 7, 1, 1] 17 62
      (by decide +kernel) (by decide +kernel)

lemma pair_17_65 : Settled 17 65 :=
  settled_sq 17 65 33 4 (by norm_num) (by norm_num) (by norm_num)

lemma pair_17_66 : Settled 17 66 :=
  settled_sq2 17 66 32 7 (by norm_num) (by norm_num) (by norm_num)

lemma pair_17_67 : Settled 17 67 :=
  settled_sq2 17 67 33 5 (by norm_num) (by norm_num) (by norm_num)

lemma pair_19_22 : Settled 19 22 :=
  settled_sq2 19 22 20 3 (by norm_num) (by norm_num) (by norm_num)

lemma pair_19_23 : Settled 19 23 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![some 1, some 0, some 0, some 1] ![1, 2, 1, 1] 19 23
      (by decide +kernel) (by decide +kernel)

lemma pair_19_26 : Settled 19 26 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![some 1, some 0, some 0, some 1] ![2, 2, 1, 1] 19 26
      (by decide +kernel) (by decide +kernel)

lemma pair_19_30 : Settled 19 30 :=
  settled_of_four (four_of_weak table16) ![some 1, some 1, some 0, none] ![1, 2, 1, 0] 19 30
      (by decide +kernel) (by decide +kernel)

lemma pair_19_31 : Settled 19 31 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![some 1, some 0, some 0, some 1] ![3, 2, 1, 1] 19 31
      (by decide +kernel) (by decide +kernel)

lemma pair_19_33 : Settled 19 33 :=
  settled_sq2 19 33 25 1 (by norm_num) (by norm_num) (by norm_num)

lemma pair_19_34 : Settled 19 34 :=
  settled_sq2 19 34 22 9 (by norm_num) (by norm_num) (by norm_num)

lemma pair_19_35 : Settled 19 35 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio2 1 0 3 2)) ![some 1, some 0, some 0, some 1] ![1, 1, 1, 1] 19 35
      (by decide +kernel) (by decide +kernel)

lemma pair_19_39 : Settled 19 39 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 1 2)) ![some 0, some 1, none, some 0] ![1, 1, 0, 1] 19 39
      (by decide +kernel) (by decide +kernel)

lemma pair_19_41 : Settled 19 41 :=
  settled_sq2 19 41 27 5 (by norm_num) (by norm_num) (by norm_num)

lemma pair_19_42 : Settled 19 42 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_14_42) ![some 0, some 0, none, some 1] ![4, 1, 0, 1] 19 42
      (by decide +kernel) (by decide +kernel)

lemma pair_19_43 : Settled 19 43 :=
  settled_sq2 19 43 23 12 (by norm_num) (by norm_num) (by norm_num)

lemma pair_19_46 : Settled 19 46 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio2 1 0 1 3)) ![none, some 1, some 0, some 1] ![0, 2, 1, 1] 19 46
      (by decide +kernel) (by decide +kernel)

lemma pair_19_47 : Settled 19 47 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![some 1, some 0, some 0, some 1] ![5, 2, 1, 1] 19 47
      (by decide +kernel) (by decide +kernel)

lemma pair_19_51 : Settled 19 51 :=
  settled_sq2 19 51 31 2 (by norm_num) (by norm_num) (by norm_num)

lemma pair_19_55 : Settled 19 55 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio2 1 0 1 3)) ![some 1, some 1, some 0, some 1] ![3, 2, 1, 1] 19 55
      (by decide +kernel) (by decide +kernel)

lemma pair_19_58 : Settled 19 58 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![some 1, some 0, some 0, some 1] ![6, 2, 1, 1] 19 58
      (by decide +kernel) (by decide +kernel)

lemma pair_19_59 : Settled 19 59 :=
  settled_sq2 19 59 33 4 (by norm_num) (by norm_num) (by norm_num)

lemma pair_19_62 : Settled 19 62 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_62_186) ![some 0, some 0, some 1, none] ![4, 1, 1, 0] 19 62
      (by decide +kernel) (by decide +kernel)

lemma pair_19_65 : Settled 19 65 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 4 1)) ![some 0, some 1, some 1, none] ![1, 1, 2, 0] 19 65
      (by decide +kernel) (by decide +kernel)

lemma pair_19_66 : Settled 19 66 :=
  settled_sq2 19 66 34 7 (by norm_num) (by norm_num) (by norm_num)

lemma pair_21_22 : Settled 21 22 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 1 0)) ![some 1, some 0, some 0, some 1] ![4, 1, 3, 1] 21 22
      (by decide +kernel) (by decide +kernel)

lemma pair_21_23 : Settled 21 23 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_family_1_6_2_3 1 1)) ![some 1, some 0, some 1, none] ![1, 1, 3, 0] 21 23
      (by decide +kernel) (by decide +kernel)

lemma pair_21_26 : Settled 21 26 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_26_78) ![some 0, some 0, some 1, none] ![3, 2, 1, 0] 21 26
      (by decide +kernel) (by decide +kernel)

lemma pair_21_29 : Settled 21 29 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_family_1_5 1 0)) ![some 0, some 0, some 1, some 1] ![1, 2, 3, 2] 21 29
      (by decide +kernel) (by decide +kernel)

lemma pair_21_31 : Settled 21 31 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 1 0)) ![some 1, some 0, some 0, some 1] ![5, 1, 3, 1] 21 31
      (by decide +kernel) (by decide +kernel)

lemma pair_21_34 : Settled 21 34 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 2 1)) ![some 1, some 0, none, some 1] ![2, 1, 0, 1] 21 34
      (by decide +kernel) (by decide +kernel)

def list9 : List (ℕ × ℕ) :=
  [(17, 41), (17, 42), (17, 43), (17, 46), (17, 53), (17, 57), (17, 58), (17, 59),
    (17, 61), (17, 62), (17, 65), (17, 66), (17, 67), (19, 22), (19, 23), (19, 26),
    (19, 30), (19, 31), (19, 33), (19, 34), (19, 35), (19, 39), (19, 41), (19, 42),
    (19, 43), (19, 46), (19, 47), (19, 51), (19, 55), (19, 58), (19, 59), (19, 62),
    (19, 65), (19, 66), (21, 22), (21, 23), (21, 26), (21, 29), (21, 31), (21, 34)]

lemma all9 : AllSettled list9 :=
  all_cons pair_17_41 <|
  all_cons pair_17_42 <|
  all_cons pair_17_43 <|
  all_cons pair_17_46 <|
  all_cons pair_17_53 <|
  all_cons pair_17_57 <|
  all_cons pair_17_58 <|
  all_cons pair_17_59 <|
  all_cons pair_17_61 <|
  all_cons pair_17_62 <|
  all_cons pair_17_65 <|
  all_cons pair_17_66 <|
  all_cons pair_17_67 <|
  all_cons pair_19_22 <|
  all_cons pair_19_23 <|
  all_cons pair_19_26 <|
  all_cons pair_19_30 <|
  all_cons pair_19_31 <|
  all_cons pair_19_33 <|
  all_cons pair_19_34 <|
  all_cons pair_19_35 <|
  all_cons pair_19_39 <|
  all_cons pair_19_41 <|
  all_cons pair_19_42 <|
  all_cons pair_19_43 <|
  all_cons pair_19_46 <|
  all_cons pair_19_47 <|
  all_cons pair_19_51 <|
  all_cons pair_19_55 <|
  all_cons pair_19_58 <|
  all_cons pair_19_59 <|
  all_cons pair_19_62 <|
  all_cons pair_19_65 <|
  all_cons pair_19_66 <|
  all_cons pair_21_22 <|
  all_cons pair_21_23 <|
  all_cons pair_21_26 <|
  all_cons pair_21_29 <|
  all_cons pair_21_31 <|
  all_cons pair_21_34 <|
  all_nil

end OD4.Two
