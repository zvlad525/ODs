import OD4.Two.SmallBase

/-! Certificates for the pairs `(a, b)`, part 3. -/

set_option Elab.async false

open OD4.Weak

namespace OD4.Two

lemma pair_3_17 : Settled 3 17 :=
  settled_A 3 17 1 1 7 (by omega) (by norm_num)

lemma pair_3_19 : Settled 3 19 :=
  settled_A 3 19 2 2 7 (by omega) (by norm_num)

lemma pair_3_22 : Settled 3 22 :=
  settled_A 3 22 1 1 8 (by omega) (by norm_num)

lemma pair_3_23 : Settled 3 23 :=
  settled_A 3 23 1 2 8 (by omega) (by norm_num)

lemma pair_3_26 : Settled 3 26 :=
  settled_A 3 26 2 5 7 (by omega) (by norm_num)

lemma pair_3_31 : Settled 3 31 :=
  settled_A 3 31 2 5 8 (by omega) (by norm_num)

lemma pair_3_34 : Settled 3 34 :=
  settled_A 3 34 1 1 10 (by omega) (by norm_num)

lemma pair_3_35 : Settled 3 35 :=
  settled_A 3 35 1 2 10 (by omega) (by norm_num)

lemma pair_3_38 : Settled 3 38 :=
  settled_A 3 38 1 7 8 (by omega) (by norm_num)

lemma pair_3_41 : Settled 3 41 :=
  settled_A 3 41 1 1 11 (by omega) (by norm_num)

lemma pair_3_43 : Settled 3 43 :=
  settled_A 3 43 1 8 8 (by omega) (by norm_num)

lemma pair_3_46 : Settled 3 46 :=
  settled_A 3 46 1 4 11 (by omega) (by norm_num)

lemma pair_3_47 : Settled 3 47 :=
  settled_A 3 47 2 4 11 (by omega) (by norm_num)

lemma pair_3_55 : Settled 3 55 :=
  settled_A 3 55 1 8 10 (by omega) (by norm_num)

lemma pair_3_58 : Settled 3 58 :=
  settled_A 3 58 1 2 13 (by omega) (by norm_num)

lemma pair_3_59 : Settled 3 59 :=
  settled_A 3 59 2 2 13 (by omega) (by norm_num)

lemma pair_3_62 : Settled 3 62 :=
  settled_A 3 62 1 4 13 (by omega) (by norm_num)

lemma pair_3_65 : Settled 3 65 :=
  settled_A 3 65 1 5 13 (by omega) (by norm_num)

lemma pair_3_67 : Settled 3 67 :=
  settled_A 3 67 1 2 14 (by omega) (by norm_num)

lemma pair_3_70 : Settled 3 70 :=
  settled_A 3 70 4 5 13 (by omega) (by norm_num)

lemma pair_3_71 : Settled 3 71 :=
  settled_A 3 71 1 4 14 (by omega) (by norm_num)

lemma pair_3_73 : Settled 3 73 :=
  settled_A 3 73 1 7 13 (by omega) (by norm_num)

lemma pair_3_74 : Settled 3 74 :=
  settled_A 3 74 1 5 14 (by omega) (by norm_num)

lemma pair_3_79 : Settled 3 79 :=
  settled_A 3 79 2 8 13 (by omega) (by norm_num)

lemma pair_3_82 : Settled 3 82 :=
  settled_A 3 82 1 7 14 (by omega) (by norm_num)

lemma pair_5_6 : Settled 5 6 :=
  settled_A 5 6 1 2 5 (by omega) (by norm_num)

lemma pair_5_7 : Settled 5 7 :=
  settled_A 5 7 1 3 5 (by omega) (by norm_num)

lemma pair_5_13 : Settled 5 13 :=
  settled_A 5 13 0 1 8 (by omega) (by norm_num)

lemma pair_5_14 : Settled 5 14 :=
  settled_A 5 14 3 5 6 (by omega) (by norm_num)

lemma pair_5_17 : Settled 5 17 :=
  settled_A 5 17 0 2 9 (by omega) (by norm_num)

lemma pair_5_21 : Settled 5 21 :=
  settled_A 5 21 1 2 10 (by omega) (by norm_num)

lemma pair_5_22 : Settled 5 22 :=
  settled_A 5 22 1 3 10 (by omega) (by norm_num)

lemma pair_5_23 : Settled 5 23 :=
  settled_A 5 23 3 5 9 (by omega) (by norm_num)

lemma pair_5_26 : Settled 5 26 :=
  settled_A 5 26 0 3 11 (by omega) (by norm_num)

lemma pair_5_29 : Settled 5 29 :=
  settled_A 5 29 0 1 12 (by omega) (by norm_num)

lemma pair_5_31 : Settled 5 31 :=
  settled_A 5 31 3 5 11 (by omega) (by norm_num)

lemma pair_5_33 : Settled 5 33 :=
  settled_A 5 33 1 8 10 (by omega) (by norm_num)

lemma pair_5_34 : Settled 5 34 :=
  settled_A 5 34 0 1 13 (by omega) (by norm_num)

lemma pair_5_37 : Settled 5 37 :=
  settled_A 5 37 0 4 13 (by omega) (by norm_num)

lemma pair_5_38 : Settled 5 38 :=
  settled_A 5 38 3 9 10 (by omega) (by norm_num)

def list3 : List (ℕ × ℕ) :=
  [(3, 17), (3, 19), (3, 22), (3, 23), (3, 26), (3, 31), (3, 34), (3, 35),
    (3, 38), (3, 41), (3, 43), (3, 46), (3, 47), (3, 55), (3, 58), (3, 59),
    (3, 62), (3, 65), (3, 67), (3, 70), (3, 71), (3, 73), (3, 74), (3, 79),
    (3, 82), (5, 6), (5, 7), (5, 13), (5, 14), (5, 17), (5, 21), (5, 22),
    (5, 23), (5, 26), (5, 29), (5, 31), (5, 33), (5, 34), (5, 37), (5, 38)]

lemma all3 : AllSettled list3 :=
  all_cons pair_3_17 <|
  all_cons pair_3_19 <|
  all_cons pair_3_22 <|
  all_cons pair_3_23 <|
  all_cons pair_3_26 <|
  all_cons pair_3_31 <|
  all_cons pair_3_34 <|
  all_cons pair_3_35 <|
  all_cons pair_3_38 <|
  all_cons pair_3_41 <|
  all_cons pair_3_43 <|
  all_cons pair_3_46 <|
  all_cons pair_3_47 <|
  all_cons pair_3_55 <|
  all_cons pair_3_58 <|
  all_cons pair_3_59 <|
  all_cons pair_3_62 <|
  all_cons pair_3_65 <|
  all_cons pair_3_67 <|
  all_cons pair_3_70 <|
  all_cons pair_3_71 <|
  all_cons pair_3_73 <|
  all_cons pair_3_74 <|
  all_cons pair_3_79 <|
  all_cons pair_3_82 <|
  all_cons pair_5_6 <|
  all_cons pair_5_7 <|
  all_cons pair_5_13 <|
  all_cons pair_5_14 <|
  all_cons pair_5_17 <|
  all_cons pair_5_21 <|
  all_cons pair_5_22 <|
  all_cons pair_5_23 <|
  all_cons pair_5_26 <|
  all_cons pair_5_29 <|
  all_cons pair_5_31 <|
  all_cons pair_5_33 <|
  all_cons pair_5_34 <|
  all_cons pair_5_37 <|
  all_cons pair_5_38 <|
  all_nil

end OD4.Two
