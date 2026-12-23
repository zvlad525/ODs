import OD4.Two.SmallBase
import OD4.Two.SmallTab02
import OD4.Two.SmallTab13

/-! Certificates for the pairs `(a, b)`, part 6. -/

set_option Elab.async false

open OD4.Weak

namespace OD4.Two

lemma pair_10_33 : Settled 10 33 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 1, none, some 0, some 1] ![3, 0, 1, 1] 10 33
      (by decide +kernel) (by decide +kernel)

lemma pair_10_37 : Settled 10 37 :=
  settled_sq 10 37 19 3 (by norm_num) (by norm_num) (by norm_num)

lemma pair_10_39 : Settled 10 39 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (1 ^ 2 + 3 ^ 2) ⟨0, 1, rfl⟩ ⟨1, 3, rfl⟩) ![some 1, some 1, some 0, some 1] ![2, 5, 1, 1] 10 39
      (by decide +kernel) (by decide +kernel)

lemma pair_10_41 : Settled 10 41 :=
  settled_sq 10 41 19 7 (by norm_num) (by norm_num) (by norm_num)

lemma pair_10_43 : Settled 10 43 :=
  settled_of_four (four_of_weak table13) ![some 1, some 0, some 1, none] ![2, 1, 1, 0] 10 43
      (by decide +kernel) (by decide +kernel)

lemma pair_10_47 : Settled 10 47 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 1, none, some 0, some 1] ![4, 0, 1, 1] 10 47
      (by decide +kernel) (by decide +kernel)

lemma pair_10_51 : Settled 10 51 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (1 ^ 2 + 3 ^ 2) ⟨0, 1, rfl⟩ ⟨1, 3, rfl⟩) ![some 1, some 1, some 0, some 1] ![4, 5, 1, 1] 10 51
      (by decide +kernel) (by decide +kernel)

lemma pair_10_53 : Settled 10 53 :=
  settled_sq 10 53 23 1 (by norm_num) (by norm_num) (by norm_num)

lemma pair_10_57 : Settled 10 57 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (1 ^ 2 + 3 ^ 2) ⟨0, 1, rfl⟩ ⟨1, 3, rfl⟩) ![some 1, some 1, some 0, some 1] ![1, 4, 1, 2] 10 57
      (by decide +kernel) (by decide +kernel)

lemma pair_10_59 : Settled 10 59 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 1, some 1, some 0, none] ![4, 3, 1, 0] 10 59
      (by decide +kernel) (by decide +kernel)

lemma pair_10_61 : Settled 10 61 :=
  settled_sq 10 61 23 9 (by norm_num) (by norm_num) (by norm_num)

lemma pair_10_67 : Settled 10 67 :=
  settled_of_four (four_of_weak table13) ![some 1, some 0, some 1, none] ![4, 1, 1, 0] 10 67
      (by decide +kernel) (by decide +kernel)

lemma pair_10_69 : Settled 10 69 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (1 ^ 2 + 3 ^ 2) ⟨0, 1, rfl⟩ ⟨1, 3, rfl⟩) ![some 1, some 1, some 0, some 1] ![2, 5, 1, 2] 10 69
      (by decide +kernel) (by decide +kernel)

lemma pair_10_71 : Settled 10 71 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 1, some 1, some 0, some 1] ![2, 1, 1, 2] 10 71
      (by decide +kernel) (by decide +kernel)

lemma pair_10_73 : Settled 10 73 :=
  settled_sq 10 73 27 1 (by norm_num) (by norm_num) (by norm_num)

lemma pair_11_14 : Settled 11 14 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (1 ^ 2 + 3 ^ 2) ⟨0, 1, rfl⟩ ⟨1, 3, rfl⟩) ![some 0, some 1, some 0, some 1] ![1, 2, 1, 1] 11 14
      (by decide +kernel) (by decide +kernel)

lemma pair_11_15 : Settled 11 15 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 0, some 0, none, some 1] ![2, 1, 0, 1] 11 15
      (by decide +kernel) (by decide +kernel)

lemma pair_11_17 : Settled 11 17 :=
  settled_sq2 11 17 13 3 (by norm_num) (by norm_num) (by norm_num)

lemma pair_11_19 : Settled 11 19 :=
  settled_sq2 11 19 9 8 (by norm_num) (by norm_num) (by norm_num)

lemma pair_11_23 : Settled 11 23 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![some 1, none, some 0, some 1] ![1, 0, 1, 1] 11 23
      (by decide +kernel) (by decide +kernel)

lemma pair_11_26 : Settled 11 26 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![some 1, none, some 0, some 1] ![2, 0, 1, 1] 11 26
      (by decide +kernel) (by decide +kernel)

lemma pair_11_30 : Settled 11 30 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_5_6_30) ![none, some 0, some 0, some 1] ![0, 1, 1, 1] 11 30
      (by decide +kernel) (by decide +kernel)

lemma pair_11_31 : Settled 11 31 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_5_6_30) ![some 1, some 0, some 0, some 1] ![1, 1, 1, 1] 11 31
      (by decide +kernel) (by decide +kernel)

lemma pair_11_34 : Settled 11 34 :=
  settled_sq2 11 34 18 5 (by norm_num) (by norm_num) (by norm_num)

lemma pair_11_35 : Settled 11 35 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (1 ^ 2 + 3 ^ 2) ⟨0, 1, rfl⟩ ⟨1, 3, rfl⟩) ![some 0, some 1, some 0, some 1] ![1, 5, 1, 1] 11 35
      (by decide +kernel) (by decide +kernel)

lemma pair_11_38 : Settled 11 38 :=
  settled_sq2 11 38 20 3 (by norm_num) (by norm_num) (by norm_num)

lemma pair_11_39 : Settled 11 39 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_5_6_30) ![some 1, some 0, some 0, some 1] ![3, 1, 1, 1] 11 39
      (by decide +kernel) (by decide +kernel)

lemma pair_11_41 : Settled 11 41 :=
  settled_sq2 11 41 17 9 (by norm_num) (by norm_num) (by norm_num)

lemma pair_11_42 : Settled 11 42 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 1 0)) ![some 1, some 0, some 0, some 1] ![6, 1, 2, 1] 11 42
      (by decide +kernel) (by decide +kernel)

lemma pair_11_43 : Settled 11 43 :=
  settled_sq2 11 43 21 4 (by norm_num) (by norm_num) (by norm_num)

lemma pair_11_46 : Settled 11 46 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_5_6_30) ![some 1, some 0, some 0, some 1] ![4, 1, 1, 1] 11 46
      (by decide +kernel) (by decide +kernel)

lemma pair_11_47 : Settled 11 47 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![some 1, none, some 0, some 1] ![5, 0, 1, 1] 11 47
      (by decide +kernel) (by decide +kernel)

lemma pair_11_51 : Settled 11 51 :=
  settled_sq2 11 51 23 4 (by norm_num) (by norm_num) (by norm_num)

lemma pair_11_57 : Settled 11 57 :=
  settled_sq2 11 57 25 1 (by norm_num) (by norm_num) (by norm_num)

lemma pair_11_58 : Settled 11 58 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![some 1, none, some 0, some 1] ![6, 0, 1, 1] 11 58
      (by decide +kernel) (by decide +kernel)

lemma pair_11_59 : Settled 11 59 :=
  settled_sq2 11 59 19 12 (by norm_num) (by norm_num) (by norm_num)

lemma pair_11_62 : Settled 11 62 :=
  settled_of_four (four_of_weak table02) ![some 1, some 0, some 1, none] ![4, 1, 1, 0] 11 62
      (by decide +kernel) (by decide +kernel)

lemma pair_11_65 : Settled 11 65 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![some 1, some 1, some 0, some 1] ![5, 3, 1, 1] 11 65
      (by decide +kernel) (by decide +kernel)

lemma pair_11_67 : Settled 11 67 :=
  settled_sq2 11 67 27 2 (by norm_num) (by norm_num) (by norm_num)

lemma pair_11_70 : Settled 11 70 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 0, some 0, some 1, some 1] ![2, 1, 1, 2] 11 70
      (by decide +kernel) (by decide +kernel)

def list6 : List (ℕ × ℕ) :=
  [(10, 33), (10, 37), (10, 39), (10, 41), (10, 43), (10, 47), (10, 51), (10, 53),
    (10, 57), (10, 59), (10, 61), (10, 67), (10, 69), (10, 71), (10, 73), (11, 14),
    (11, 15), (11, 17), (11, 19), (11, 23), (11, 26), (11, 30), (11, 31), (11, 34),
    (11, 35), (11, 38), (11, 39), (11, 41), (11, 42), (11, 43), (11, 46), (11, 47),
    (11, 51), (11, 57), (11, 58), (11, 59), (11, 62), (11, 65), (11, 67), (11, 70)]

lemma all6 : AllSettled list6 :=
  all_cons pair_10_33 <|
  all_cons pair_10_37 <|
  all_cons pair_10_39 <|
  all_cons pair_10_41 <|
  all_cons pair_10_43 <|
  all_cons pair_10_47 <|
  all_cons pair_10_51 <|
  all_cons pair_10_53 <|
  all_cons pair_10_57 <|
  all_cons pair_10_59 <|
  all_cons pair_10_61 <|
  all_cons pair_10_67 <|
  all_cons pair_10_69 <|
  all_cons pair_10_71 <|
  all_cons pair_10_73 <|
  all_cons pair_11_14 <|
  all_cons pair_11_15 <|
  all_cons pair_11_17 <|
  all_cons pair_11_19 <|
  all_cons pair_11_23 <|
  all_cons pair_11_26 <|
  all_cons pair_11_30 <|
  all_cons pair_11_31 <|
  all_cons pair_11_34 <|
  all_cons pair_11_35 <|
  all_cons pair_11_38 <|
  all_cons pair_11_39 <|
  all_cons pair_11_41 <|
  all_cons pair_11_42 <|
  all_cons pair_11_43 <|
  all_cons pair_11_46 <|
  all_cons pair_11_47 <|
  all_cons pair_11_51 <|
  all_cons pair_11_57 <|
  all_cons pair_11_58 <|
  all_cons pair_11_59 <|
  all_cons pair_11_62 <|
  all_cons pair_11_65 <|
  all_cons pair_11_67 <|
  all_cons pair_11_70 <|
  all_nil

end OD4.Two
