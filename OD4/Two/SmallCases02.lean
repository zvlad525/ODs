import OD4.Two.SmallBase

/-! Certificates for the pairs `(a, b)`, part 2. -/

set_option Elab.async false

open OD4.Weak

namespace OD4.Two

lemma pair_1_78 : Settled 1 78 :=
  settled_A 1 78 2 5 7 (by omega) (by norm_num)

lemma pair_1_82 : Settled 1 82 :=
  settled_A 1 82 0 1 9 (by omega) (by norm_num)

lemma pair_1_83 : Settled 1 83 :=
  settled_A 1 83 1 1 9 (by omega) (by norm_num)

lemma pair_2_3 : Settled 2 3 :=
  settled_A 2 3 1 1 2 (by omega) (by norm_num)

lemma pair_2_5 : Settled 2 5 :=
  settled_A 2 5 0 1 3 (by omega) (by norm_num)

lemma pair_2_7 : Settled 2 7 :=
  settled_A 2 7 1 2 3 (by omega) (by norm_num)

lemma pair_2_11 : Settled 2 11 :=
  settled_A 2 11 2 3 3 (by omega) (by norm_num)

lemma pair_2_13 : Settled 2 13 :=
  settled_A 2 13 0 1 5 (by omega) (by norm_num)

lemma pair_2_15 : Settled 2 15 :=
  settled_A 2 15 1 2 5 (by omega) (by norm_num)

lemma pair_2_17 : Settled 2 17 :=
  settled_A 2 17 0 3 5 (by omega) (by norm_num)

lemma pair_2_19 : Settled 2 19 :=
  settled_A 2 19 1 1 6 (by omega) (by norm_num)

lemma pair_2_21 : Settled 2 21 :=
  settled_A 2 21 1 4 5 (by omega) (by norm_num)

lemma pair_2_23 : Settled 2 23 :=
  settled_A 2 23 1 3 6 (by omega) (by norm_num)

lemma pair_2_29 : Settled 2 29 :=
  settled_A 2 29 0 3 7 (by omega) (by norm_num)

lemma pair_2_31 : Settled 2 31 :=
  settled_A 2 31 1 5 6 (by omega) (by norm_num)

lemma pair_2_33 : Settled 2 33 :=
  settled_A 2 33 1 1 8 (by omega) (by norm_num)

lemma pair_2_35 : Settled 2 35 :=
  settled_A 2 35 3 5 6 (by omega) (by norm_num)

lemma pair_2_37 : Settled 2 37 :=
  settled_A 2 37 0 5 7 (by omega) (by norm_num)

lemma pair_2_39 : Settled 2 39 :=
  settled_A 2 39 2 5 7 (by omega) (by norm_num)

lemma pair_2_41 : Settled 2 41 :=
  settled_A 2 41 0 1 9 (by omega) (by norm_num)

lemma pair_2_43 : Settled 2 43 :=
  settled_A 2 43 1 2 9 (by omega) (by norm_num)

lemma pair_2_47 : Settled 2 47 :=
  settled_A 2 47 2 3 9 (by omega) (by norm_num)

lemma pair_2_51 : Settled 2 51 :=
  settled_A 2 51 1 1 10 (by omega) (by norm_num)

lemma pair_2_53 : Settled 2 53 :=
  settled_A 2 53 0 5 9 (by omega) (by norm_num)

lemma pair_2_55 : Settled 2 55 :=
  settled_A 2 55 1 3 10 (by omega) (by norm_num)

lemma pair_2_57 : Settled 2 57 :=
  settled_A 2 57 1 7 8 (by omega) (by norm_num)

lemma pair_2_59 : Settled 2 59 :=
  settled_A 2 59 1 6 9 (by omega) (by norm_num)

lemma pair_2_61 : Settled 2 61 :=
  settled_A 2 61 0 1 11 (by omega) (by norm_num)

lemma pair_2_65 : Settled 2 65 :=
  settled_A 2 65 0 3 11 (by omega) (by norm_num)

lemma pair_2_67 : Settled 2 67 :=
  settled_A 2 67 2 3 11 (by omega) (by norm_num)

lemma pair_2_69 : Settled 2 69 :=
  settled_A 2 69 1 4 11 (by omega) (by norm_num)

lemma pair_2_71 : Settled 2 71 :=
  settled_A 2 71 5 6 9 (by omega) (by norm_num)

lemma pair_2_73 : Settled 2 73 :=
  settled_A 2 73 0 5 11 (by omega) (by norm_num)

lemma pair_2_77 : Settled 2 77 :=
  settled_A 2 77 1 3 12 (by omega) (by norm_num)

lemma pair_2_79 : Settled 2 79 :=
  settled_A 2 79 1 6 11 (by omega) (by norm_num)

lemma pair_2_83 : Settled 2 83 :=
  settled_A 2 83 2 9 9 (by omega) (by norm_num)

lemma pair_3_7 : Settled 3 7 :=
  settled_A 3 7 1 2 4 (by omega) (by norm_num)

lemma pair_3_10 : Settled 3 10 :=
  settled_A 3 10 1 2 5 (by omega) (by norm_num)

lemma pair_3_11 : Settled 3 11 :=
  settled_A 3 11 1 4 4 (by omega) (by norm_num)

lemma pair_3_14 : Settled 3 14 :=
  settled_A 3 14 1 4 5 (by omega) (by norm_num)

def list2 : List (ℕ × ℕ) :=
  [(1, 78), (1, 82), (1, 83), (2, 3), (2, 5), (2, 7), (2, 11), (2, 13),
    (2, 15), (2, 17), (2, 19), (2, 21), (2, 23), (2, 29), (2, 31), (2, 33),
    (2, 35), (2, 37), (2, 39), (2, 41), (2, 43), (2, 47), (2, 51), (2, 53),
    (2, 55), (2, 57), (2, 59), (2, 61), (2, 65), (2, 67), (2, 69), (2, 71),
    (2, 73), (2, 77), (2, 79), (2, 83), (3, 7), (3, 10), (3, 11), (3, 14)]

lemma all2 : AllSettled list2 :=
  all_cons pair_1_78 <|
  all_cons pair_1_82 <|
  all_cons pair_1_83 <|
  all_cons pair_2_3 <|
  all_cons pair_2_5 <|
  all_cons pair_2_7 <|
  all_cons pair_2_11 <|
  all_cons pair_2_13 <|
  all_cons pair_2_15 <|
  all_cons pair_2_17 <|
  all_cons pair_2_19 <|
  all_cons pair_2_21 <|
  all_cons pair_2_23 <|
  all_cons pair_2_29 <|
  all_cons pair_2_31 <|
  all_cons pair_2_33 <|
  all_cons pair_2_35 <|
  all_cons pair_2_37 <|
  all_cons pair_2_39 <|
  all_cons pair_2_41 <|
  all_cons pair_2_43 <|
  all_cons pair_2_47 <|
  all_cons pair_2_51 <|
  all_cons pair_2_53 <|
  all_cons pair_2_55 <|
  all_cons pair_2_57 <|
  all_cons pair_2_59 <|
  all_cons pair_2_61 <|
  all_cons pair_2_65 <|
  all_cons pair_2_67 <|
  all_cons pair_2_69 <|
  all_cons pair_2_71 <|
  all_cons pair_2_73 <|
  all_cons pair_2_77 <|
  all_cons pair_2_79 <|
  all_cons pair_2_83 <|
  all_cons pair_3_7 <|
  all_cons pair_3_10 <|
  all_cons pair_3_11 <|
  all_cons pair_3_14 <|
  all_nil

end OD4.Two
