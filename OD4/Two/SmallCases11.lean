import OD4.Two.SmallBase
import OD4.Two.SmallTab10
import OD4.Two.SmallTab11
import OD4.Two.SmallTab19
import OD4.Two.SmallTab20
import OD4.Two.SmallTab21

/-! Certificates for the pairs `(a, b)`, part 11. -/

set_option Elab.async false

open OD4.Weak

namespace OD4.Two

lemma pair_23_59 : Settled 23 59 :=
  settled_of_four (four_of_weak table10) ![some 0, some 1, none, none] ![1, 1, 0, 0] 23 59
      (by decide +kernel) (by decide +kernel)

lemma pair_23_61 : Settled 23 61 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![some 0, some 1, some 1, some 0] ![1, 5, 1, 1] 23 61
      (by decide +kernel) (by decide +kernel)

lemma pair_23_62 : Settled 23 62 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![some 0, some 1, some 1, some 0] ![1, 3, 2, 1] 23 62
      (by decide +kernel) (by decide +kernel)

lemma pair_26_29 : Settled 26 29 :=
  settled_sq 26 29 27 5 (by norm_num) (by norm_num) (by norm_num)

lemma pair_26_31 : Settled 26 31 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_5_6_30) ![some 1, some 0, some 0, some 1] ![1, 2, 1, 1] 26 31
      (by decide +kernel) (by decide +kernel)

lemma pair_26_33 : Settled 26 33 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (1 ^ 2 + 4 ^ 2) ⟨0, 1, rfl⟩ ⟨1, 4, rfl⟩) ![some 0, some 1, some 0, some 1] ![3, 4, 1, 1] 26 33
      (by decide +kernel) (by decide +kernel)

lemma pair_26_35 : Settled 26 35 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (1 ^ 2 + 3 ^ 2) ⟨0, 1, rfl⟩ ⟨1, 3, rfl⟩) ![some 0, some 1, some 0, some 1] ![4, 5, 1, 1] 26 35
      (by decide +kernel) (by decide +kernel)

lemma pair_26_37 : Settled 26 37 :=
  settled_sq 26 37 31 1 (by norm_num) (by norm_num) (by norm_num)

lemma pair_26_41 : Settled 26 41 :=
  settled_sq 26 41 29 15 (by norm_num) (by norm_num) (by norm_num)

lemma pair_26_43 : Settled 26 43 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![some 0, some 1, some 1, some 0] ![2, 4, 1, 1] 26 43
      (by decide +kernel) (by decide +kernel)

lemma pair_26_47 : Settled 26 47 :=
  settled_of_four (four_of_weak table11) ![some 0, some 1, none, none] ![1, 1, 0, 0] 26 47
      (by decide +kernel) (by decide +kernel)

lemma pair_26_51 : Settled 26 51 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_14_42) ![some 1, some 0, some 0, some 1] ![3, 2, 1, 1] 26 51
      (by decide +kernel) (by decide +kernel)

lemma pair_26_53 : Settled 26 53 :=
  settled_sq 26 53 37 3 (by norm_num) (by norm_num) (by norm_num)

lemma pair_26_55 : Settled 26 55 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_5_6_30) ![some 1, some 0, some 0, some 1] ![5, 2, 1, 1] 26 55
      (by decide +kernel) (by decide +kernel)

lemma pair_26_57 : Settled 26 57 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_26_78) ![some 1, some 1, some 0, none] ![3, 4, 1, 0] 26 57
      (by decide +kernel) (by decide +kernel)

lemma pair_26_59 : Settled 26 59 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (1 ^ 2 + 3 ^ 2) ⟨0, 1, rfl⟩ ⟨1, 3, rfl⟩) ![some 0, some 1, some 0, some 1] ![4, 7, 1, 1] 26 59
      (by decide +kernel) (by decide +kernel)

lemma pair_29_30 : Settled 29 30 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_5_6_30) ![some 0, some 0, none, some 1] ![3, 2, 0, 1] 29 30
      (by decide +kernel) (by decide +kernel)

lemma pair_29_31 : Settled 29 31 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_5_6_30) ![some 1, some 0, some 0, some 1] ![1, 1, 2, 1] 29 31
      (by decide +kernel) (by decide +kernel)

lemma pair_29_33 : Settled 29 33 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 1 0)) ![some 1, some 0, some 0, some 1] ![3, 3, 1, 2] 29 33
      (by decide +kernel) (by decide +kernel)

lemma pair_29_34 : Settled 29 34 :=
  settled_sq 29 34 31 5 (by norm_num) (by norm_num) (by norm_num)

lemma pair_29_37 : Settled 29 37 :=
  settled_sq 29 37 32 7 (by norm_num) (by norm_num) (by norm_num)

lemma pair_29_38 : Settled 29 38 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![some 1, some 0, some 0, some 1] ![4, 3, 1, 1] 29 38
      (by decide +kernel) (by decide +kernel)

lemma pair_29_39 : Settled 29 39 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_5_6_30) ![some 1, some 0, some 0, some 1] ![3, 1, 2, 1] 29 39
      (by decide +kernel) (by decide +kernel)

lemma pair_29_41 : Settled 29 41 :=
  settled_sq 29 41 33 10 (by norm_num) (by norm_num) (by norm_num)

lemma pair_29_42 : Settled 29 42 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 1 0)) ![some 1, some 0, some 0, some 1] ![6, 3, 1, 1] 29 42
      (by decide +kernel) (by decide +kernel)

lemma pair_29_46 : Settled 29 46 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_5_6_30) ![some 1, some 0, some 0, some 1] ![4, 1, 2, 1] 29 46
      (by decide +kernel) (by decide +kernel)

lemma pair_29_47 : Settled 29 47 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![some 1, some 0, some 0, some 1] ![5, 3, 1, 1] 29 47
      (by decide +kernel) (by decide +kernel)

lemma pair_29_53 : Settled 29 53 :=
  settled_sq 29 53 39 4 (by norm_num) (by norm_num) (by norm_num)

lemma pair_29_55 : Settled 29 55 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_5_6_30) ![some 1, some 0, some 0, some 1] ![5, 1, 2, 1] 29 55
      (by decide +kernel) (by decide +kernel)

lemma pair_30_31 : Settled 30 31 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_5_6_30) ![some 1, none, some 1, some 0] ![5, 0, 1, 1] 30 31
      (by decide +kernel) (by decide +kernel)

lemma pair_30_37 : Settled 30 37 :=
  settled_of_four (four_of_weak table19) ![some 0, some 1, none, none] ![1, 1, 0, 0] 30 37
      (by decide +kernel) (by decide +kernel)

lemma pair_30_41 : Settled 30 41 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_5_6_30) ![some 1, some 1, none, some 0] ![6, 1, 0, 1] 30 41
      (by decide +kernel) (by decide +kernel)

lemma pair_30_43 : Settled 30 43 :=
  settled_of_four (four_of_weak table20) ![some 0, some 1, none, none] ![1, 1, 0, 0] 30 43
      (by decide +kernel) (by decide +kernel)

lemma pair_30_47 : Settled 30 47 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_5_6_30) ![some 1, some 1, some 1, some 0] ![6, 1, 1, 1] 30 47
      (by decide +kernel) (by decide +kernel)

lemma pair_30_53 : Settled 30 53 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_5_6_30) ![some 1, some 1, some 1, some 0] ![3, 2, 2, 1] 30 53
      (by decide +kernel) (by decide +kernel)

lemma pair_31_34 : Settled 31 34 :=
  settled_of_four (four_of_weak table21) ![some 0, some 1, none, none] ![1, 1, 0, 0] 31 34
      (by decide +kernel) (by decide +kernel)

lemma pair_31_35 : Settled 31 35 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_5_6_30) ![some 0, some 1, some 0, some 1] ![5, 1, 1, 1] 31 35
      (by decide +kernel) (by decide +kernel)

lemma pair_31_37 : Settled 31 37 :=
  settled_of_four (four_pairs (1 ^ 2 + 1 ^ 2) (2 ^ 2 + 5 ^ 2) ⟨1, 1, rfl⟩ ⟨2, 5, rfl⟩) ![some 0, some 1, some 0, some 1] ![1, 2, 1, 1] 31 37
      (by decide +kernel) (by decide +kernel)

lemma pair_31_38 : Settled 31 38 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_38_114) ![some 0, some 0, some 1, none] ![2, 3, 1, 0] 31 38
      (by decide +kernel) (by decide +kernel)

lemma pair_31_39 : Settled 31 39 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 2 1)) ![some 0, some 1, some 1, some 0] ![1, 1, 3, 2] 31 39
      (by decide +kernel) (by decide +kernel)

def list11 : List (ℕ × ℕ) :=
  [(23, 59), (23, 61), (23, 62), (26, 29), (26, 31), (26, 33), (26, 35), (26, 37),
    (26, 41), (26, 43), (26, 47), (26, 51), (26, 53), (26, 55), (26, 57), (26, 59),
    (29, 30), (29, 31), (29, 33), (29, 34), (29, 37), (29, 38), (29, 39), (29, 41),
    (29, 42), (29, 46), (29, 47), (29, 53), (29, 55), (30, 31), (30, 37), (30, 41),
    (30, 43), (30, 47), (30, 53), (31, 34), (31, 35), (31, 37), (31, 38), (31, 39)]

lemma all11 : AllSettled list11 :=
  all_cons pair_23_59 <|
  all_cons pair_23_61 <|
  all_cons pair_23_62 <|
  all_cons pair_26_29 <|
  all_cons pair_26_31 <|
  all_cons pair_26_33 <|
  all_cons pair_26_35 <|
  all_cons pair_26_37 <|
  all_cons pair_26_41 <|
  all_cons pair_26_43 <|
  all_cons pair_26_47 <|
  all_cons pair_26_51 <|
  all_cons pair_26_53 <|
  all_cons pair_26_55 <|
  all_cons pair_26_57 <|
  all_cons pair_26_59 <|
  all_cons pair_29_30 <|
  all_cons pair_29_31 <|
  all_cons pair_29_33 <|
  all_cons pair_29_34 <|
  all_cons pair_29_37 <|
  all_cons pair_29_38 <|
  all_cons pair_29_39 <|
  all_cons pair_29_41 <|
  all_cons pair_29_42 <|
  all_cons pair_29_46 <|
  all_cons pair_29_47 <|
  all_cons pair_29_53 <|
  all_cons pair_29_55 <|
  all_cons pair_30_31 <|
  all_cons pair_30_37 <|
  all_cons pair_30_41 <|
  all_cons pair_30_43 <|
  all_cons pair_30_47 <|
  all_cons pair_30_53 <|
  all_cons pair_31_34 <|
  all_cons pair_31_35 <|
  all_cons pair_31_37 <|
  all_cons pair_31_38 <|
  all_cons pair_31_39 <|
  all_nil

end OD4.Two
