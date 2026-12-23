import OD4.Two.SmallBase

/-! Certificates for the pairs `(a, b)`, part 4. -/

set_option Elab.async false

open OD4.Weak

namespace OD4.Two

lemma pair_5_39 : Settled 5 39 :=
  settled_A 5 39 1 5 13 (by omega) (by norm_num)

lemma pair_5_41 : Settled 5 41 :=
  settled_A 5 41 0 3 14 (by omega) (by norm_num)

lemma pair_5_42 : Settled 5 42 :=
  settled_A 5 42 4 5 13 (by omega) (by norm_num)

lemma pair_5_46 : Settled 5 46 :=
  settled_A 5 46 1 2 15 (by omega) (by norm_num)

lemma pair_5_47 : Settled 5 47 :=
  settled_A 5 47 1 3 15 (by omega) (by norm_num)

lemma pair_5_53 : Settled 5 53 :=
  settled_A 5 53 0 3 16 (by omega) (by norm_num)

lemma pair_5_57 : Settled 5 57 :=
  settled_A 5 57 2 5 16 (by omega) (by norm_num)

lemma pair_5_58 : Settled 5 58 :=
  settled_A 5 58 0 1 17 (by omega) (by norm_num)

lemma pair_5_61 : Settled 5 61 :=
  settled_A 5 61 0 4 17 (by omega) (by norm_num)

lemma pair_5_62 : Settled 5 62 :=
  settled_A 5 62 2 9 15 (by omega) (by norm_num)

lemma pair_5_66 : Settled 5 66 :=
  settled_A 5 66 4 5 17 (by omega) (by norm_num)

lemma pair_5_69 : Settled 5 69 :=
  settled_A 5 69 5 8 16 (by omega) (by norm_num)

lemma pair_5_71 : Settled 5 71 :=
  settled_A 5 71 3 11 15 (by omega) (by norm_num)

lemma pair_5_73 : Settled 5 73 :=
  settled_A 5 73 0 2 19 (by omega) (by norm_num)

lemma pair_5_74 : Settled 5 74 :=
  settled_A 5 74 0 3 19 (by omega) (by norm_num)

lemma pair_5_77 : Settled 5 77 :=
  settled_A 5 77 4 12 15 (by omega) (by norm_num)

lemma pair_5_78 : Settled 5 78 :=
  settled_A 5 78 1 10 17 (by omega) (by norm_num)

lemma pair_5_79 : Settled 5 79 :=
  settled_A 5 79 1 13 15 (by omega) (by norm_num)

lemma pair_6_7 : Settled 6 7 :=
  settled_A 6 7 1 4 5 (by omega) (by norm_num)

lemma pair_6_11 : Settled 6 11 :=
  settled_A 6 11 1 1 8 (by omega) (by norm_num)

lemma pair_6_13 : Settled 6 13 :=
  settled_A 6 13 2 5 7 (by omega) (by norm_num)

lemma pair_6_17 : Settled 6 17 :=
  settled_A 6 17 1 1 10 (by omega) (by norm_num)

lemma pair_6_19 : Settled 6 19 :=
  settled_A 6 19 1 7 8 (by omega) (by norm_num)

lemma pair_6_23 : Settled 6 23 :=
  settled_A 6 23 1 4 11 (by omega) (by norm_num)

lemma pair_6_29 : Settled 6 29 :=
  settled_A 6 29 1 2 13 (by omega) (by norm_num)

lemma pair_6_31 : Settled 6 31 :=
  settled_A 6 31 1 4 13 (by omega) (by norm_num)

lemma pair_6_35 : Settled 6 35 :=
  settled_A 6 35 4 5 13 (by omega) (by norm_num)

lemma pair_6_37 : Settled 6 37 :=
  settled_A 6 37 1 5 14 (by omega) (by norm_num)

lemma pair_6_41 : Settled 6 41 :=
  settled_A 6 41 1 7 14 (by omega) (by norm_num)

lemma pair_6_43 : Settled 6 43 :=
  settled_A 6 43 1 1 16 (by omega) (by norm_num)

lemma pair_6_47 : Settled 6 47 :=
  settled_A 6 47 1 5 16 (by omega) (by norm_num)

lemma pair_6_53 : Settled 6 53 :=
  settled_A 6 53 1 11 14 (by omega) (by norm_num)

lemma pair_6_55 : Settled 6 55 :=
  settled_A 6 55 4 5 17 (by omega) (by norm_num)

lemma pair_6_59 : Settled 6 59 :=
  settled_A 6 59 1 8 17 (by omega) (by norm_num)

lemma pair_6_61 : Settled 6 61 :=
  settled_A 6 61 1 2 19 (by omega) (by norm_num)

lemma pair_6_65 : Settled 6 65 :=
  settled_A 6 65 1 10 17 (by omega) (by norm_num)

lemma pair_6_67 : Settled 6 67 :=
  settled_A 6 67 1 1 20 (by omega) (by norm_num)

lemma pair_6_71 : Settled 6 71 :=
  settled_A 6 71 1 5 20 (by omega) (by norm_num)

lemma pair_6_73 : Settled 6 73 :=
  settled_A 6 73 7 10 17 (by omega) (by norm_num)

lemma pair_6_77 : Settled 6 77 :=
  settled_A 6 77 1 10 19 (by omega) (by norm_num)

def list4 : List (ℕ × ℕ) :=
  [(5, 39), (5, 41), (5, 42), (5, 46), (5, 47), (5, 53), (5, 57), (5, 58),
    (5, 61), (5, 62), (5, 66), (5, 69), (5, 71), (5, 73), (5, 74), (5, 77),
    (5, 78), (5, 79), (6, 7), (6, 11), (6, 13), (6, 17), (6, 19), (6, 23),
    (6, 29), (6, 31), (6, 35), (6, 37), (6, 41), (6, 43), (6, 47), (6, 53),
    (6, 55), (6, 59), (6, 61), (6, 65), (6, 67), (6, 71), (6, 73), (6, 77)]

lemma all4 : AllSettled list4 :=
  all_cons pair_5_39 <|
  all_cons pair_5_41 <|
  all_cons pair_5_42 <|
  all_cons pair_5_46 <|
  all_cons pair_5_47 <|
  all_cons pair_5_53 <|
  all_cons pair_5_57 <|
  all_cons pair_5_58 <|
  all_cons pair_5_61 <|
  all_cons pair_5_62 <|
  all_cons pair_5_66 <|
  all_cons pair_5_69 <|
  all_cons pair_5_71 <|
  all_cons pair_5_73 <|
  all_cons pair_5_74 <|
  all_cons pair_5_77 <|
  all_cons pair_5_78 <|
  all_cons pair_5_79 <|
  all_cons pair_6_7 <|
  all_cons pair_6_11 <|
  all_cons pair_6_13 <|
  all_cons pair_6_17 <|
  all_cons pair_6_19 <|
  all_cons pair_6_23 <|
  all_cons pair_6_29 <|
  all_cons pair_6_31 <|
  all_cons pair_6_35 <|
  all_cons pair_6_37 <|
  all_cons pair_6_41 <|
  all_cons pair_6_43 <|
  all_cons pair_6_47 <|
  all_cons pair_6_53 <|
  all_cons pair_6_55 <|
  all_cons pair_6_59 <|
  all_cons pair_6_61 <|
  all_cons pair_6_65 <|
  all_cons pair_6_67 <|
  all_cons pair_6_71 <|
  all_cons pair_6_73 <|
  all_cons pair_6_77 <|
  all_nil

end OD4.Two
