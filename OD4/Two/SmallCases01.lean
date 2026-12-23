import OD4.Two.SmallBase

/-! Certificates for the pairs `(a, b)`, part 1. -/

set_option Elab.async false

open OD4.Weak

namespace OD4.Two

lemma pair_1_1 : Settled 1 1 :=
  settled_A 1 1 0 0 1 (by omega) (by norm_num)

lemma pair_1_2 : Settled 1 2 :=
  settled_A 1 2 0 1 1 (by omega) (by norm_num)

lemma pair_1_3 : Settled 1 3 :=
  settled_A 1 3 1 1 1 (by omega) (by norm_num)

lemma pair_1_5 : Settled 1 5 :=
  settled_A 1 5 0 1 2 (by omega) (by norm_num)

lemma pair_1_6 : Settled 1 6 :=
  settled_A 1 6 1 1 2 (by omega) (by norm_num)

lemma pair_1_10 : Settled 1 10 :=
  settled_A 1 10 0 1 3 (by omega) (by norm_num)

lemma pair_1_11 : Settled 1 11 :=
  settled_A 1 11 1 1 3 (by omega) (by norm_num)

lemma pair_1_13 : Settled 1 13 :=
  settled_A 1 13 0 2 3 (by omega) (by norm_num)

lemma pair_1_14 : Settled 1 14 :=
  settled_A 1 14 1 2 3 (by omega) (by norm_num)

lemma pair_1_17 : Settled 1 17 :=
  settled_A 1 17 0 1 4 (by omega) (by norm_num)

lemma pair_1_19 : Settled 1 19 :=
  settled_A 1 19 1 3 3 (by omega) (by norm_num)

lemma pair_1_21 : Settled 1 21 :=
  settled_A 1 21 1 2 4 (by omega) (by norm_num)

lemma pair_1_22 : Settled 1 22 :=
  settled_A 1 22 2 3 3 (by omega) (by norm_num)

lemma pair_1_26 : Settled 1 26 :=
  settled_A 1 26 0 1 5 (by omega) (by norm_num)

lemma pair_1_29 : Settled 1 29 :=
  settled_A 1 29 0 2 5 (by omega) (by norm_num)

lemma pair_1_30 : Settled 1 30 :=
  settled_A 1 30 1 2 5 (by omega) (by norm_num)

lemma pair_1_33 : Settled 1 33 :=
  settled_A 1 33 1 4 4 (by omega) (by norm_num)

lemma pair_1_34 : Settled 1 34 :=
  settled_A 1 34 0 3 5 (by omega) (by norm_num)

lemma pair_1_35 : Settled 1 35 :=
  settled_A 1 35 1 3 5 (by omega) (by norm_num)

lemma pair_1_37 : Settled 1 37 :=
  settled_A 1 37 0 1 6 (by omega) (by norm_num)

lemma pair_1_38 : Settled 1 38 :=
  settled_A 1 38 1 1 6 (by omega) (by norm_num)

lemma pair_1_41 : Settled 1 41 :=
  settled_A 1 41 0 4 5 (by omega) (by norm_num)

lemma pair_1_42 : Settled 1 42 :=
  settled_A 1 42 1 4 5 (by omega) (by norm_num)

lemma pair_1_43 : Settled 1 43 :=
  settled_A 1 43 3 3 5 (by omega) (by norm_num)

lemma pair_1_46 : Settled 1 46 :=
  settled_A 1 46 1 3 6 (by omega) (by norm_num)

lemma pair_1_51 : Settled 1 51 :=
  settled_A 1 51 1 1 7 (by omega) (by norm_num)

lemma pair_1_53 : Settled 1 53 :=
  settled_A 1 53 0 2 7 (by omega) (by norm_num)

lemma pair_1_57 : Settled 1 57 :=
  settled_A 1 57 2 2 7 (by omega) (by norm_num)

lemma pair_1_58 : Settled 1 58 :=
  settled_A 1 58 0 3 7 (by omega) (by norm_num)

lemma pair_1_59 : Settled 1 59 :=
  settled_A 1 59 1 3 7 (by omega) (by norm_num)

lemma pair_1_61 : Settled 1 61 :=
  settled_A 1 61 0 5 6 (by omega) (by norm_num)

lemma pair_1_62 : Settled 1 62 :=
  settled_A 1 62 1 5 6 (by omega) (by norm_num)

lemma pair_1_65 : Settled 1 65 :=
  settled_A 1 65 0 1 8 (by omega) (by norm_num)

lemma pair_1_66 : Settled 1 66 :=
  settled_A 1 66 1 1 8 (by omega) (by norm_num)

lemma pair_1_67 : Settled 1 67 :=
  settled_A 1 67 3 3 7 (by omega) (by norm_num)

lemma pair_1_69 : Settled 1 69 :=
  settled_A 1 69 1 2 8 (by omega) (by norm_num)

lemma pair_1_70 : Settled 1 70 :=
  settled_A 1 70 3 5 6 (by omega) (by norm_num)

lemma pair_1_73 : Settled 1 73 :=
  settled_A 1 73 0 3 8 (by omega) (by norm_num)

lemma pair_1_74 : Settled 1 74 :=
  settled_A 1 74 0 5 7 (by omega) (by norm_num)

lemma pair_1_77 : Settled 1 77 :=
  settled_A 1 77 2 3 8 (by omega) (by norm_num)

def list1 : List (ℕ × ℕ) :=
  [(1, 1), (1, 2), (1, 3), (1, 5), (1, 6), (1, 10), (1, 11), (1, 13),
    (1, 14), (1, 17), (1, 19), (1, 21), (1, 22), (1, 26), (1, 29), (1, 30),
    (1, 33), (1, 34), (1, 35), (1, 37), (1, 38), (1, 41), (1, 42), (1, 43),
    (1, 46), (1, 51), (1, 53), (1, 57), (1, 58), (1, 59), (1, 61), (1, 62),
    (1, 65), (1, 66), (1, 67), (1, 69), (1, 70), (1, 73), (1, 74), (1, 77)]

lemma all1 : AllSettled list1 :=
  all_cons pair_1_1 <|
  all_cons pair_1_2 <|
  all_cons pair_1_3 <|
  all_cons pair_1_5 <|
  all_cons pair_1_6 <|
  all_cons pair_1_10 <|
  all_cons pair_1_11 <|
  all_cons pair_1_13 <|
  all_cons pair_1_14 <|
  all_cons pair_1_17 <|
  all_cons pair_1_19 <|
  all_cons pair_1_21 <|
  all_cons pair_1_22 <|
  all_cons pair_1_26 <|
  all_cons pair_1_29 <|
  all_cons pair_1_30 <|
  all_cons pair_1_33 <|
  all_cons pair_1_34 <|
  all_cons pair_1_35 <|
  all_cons pair_1_37 <|
  all_cons pair_1_38 <|
  all_cons pair_1_41 <|
  all_cons pair_1_42 <|
  all_cons pair_1_43 <|
  all_cons pair_1_46 <|
  all_cons pair_1_51 <|
  all_cons pair_1_53 <|
  all_cons pair_1_57 <|
  all_cons pair_1_58 <|
  all_cons pair_1_59 <|
  all_cons pair_1_61 <|
  all_cons pair_1_62 <|
  all_cons pair_1_65 <|
  all_cons pair_1_66 <|
  all_cons pair_1_67 <|
  all_cons pair_1_69 <|
  all_cons pair_1_70 <|
  all_cons pair_1_73 <|
  all_cons pair_1_74 <|
  all_cons pair_1_77 <|
  all_nil

end OD4.Two
