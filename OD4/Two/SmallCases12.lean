import OD4.Two.SmallBase
import OD4.Two.SmallTab04
import OD4.Two.SmallTab18
import OD4.Two.SmallTab22
import OD4.Two.SmallTab23
import OD4.Two.SmallTab24

/-! Certificates for the pairs `(a, b)`, part 12. -/

set_option Elab.async false

open OD4.Weak

namespace OD4.Two

lemma pair_31_42 : Settled 31 42 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_14_42) ![some 0, some 0, none, some 1] ![2, 3, 0, 1] 31 42
      (by decide +kernel) (by decide +kernel)

lemma pair_31_43 : Settled 31 43 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![some 0, some 1, some 1, some 0] ![3, 4, 1, 1] 31 43
      (by decide +kernel) (by decide +kernel)

lemma pair_31_46 : Settled 31 46 :=
  settled_of_four (four_of_weak OD4.Weak.weak_1_2_11_22) ![some 0, some 1, some 1, some 0] ![3, 1, 2, 1] 31 46
      (by decide +kernel) (by decide +kernel)

lemma pair_31_47 : Settled 31 47 :=
  settled_of_four (four_pairs (1 ^ 2 + 1 ^ 2) (2 ^ 2 + 5 ^ 2) ⟨1, 1, rfl⟩ ⟨2, 5, rfl⟩) ![some 0, some 1, some 0, some 1] ![1, 3, 1, 1] 31 47
      (by decide +kernel) (by decide +kernel)

lemma pair_31_51 : Settled 31 51 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_5_6_30) ![some 0, some 1, some 1, some 0] ![1, 3, 1, 1] 31 51
      (by decide +kernel) (by decide +kernel)

lemma pair_31_53 : Settled 31 53 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 1 0)) ![some 0, some 1, some 1, some 0] ![5, 1, 5, 1] 31 53
      (by decide +kernel) (by decide +kernel)

lemma pair_33_34 : Settled 33 34 :=
  settled_sq2 33 34 32 7 (by norm_num) (by norm_num) (by norm_num)

lemma pair_33_35 : Settled 33 35 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_5_6_30) ![some 0, some 1, some 0, some 1] ![3, 1, 2, 1] 33 35
      (by decide +kernel) (by decide +kernel)

lemma pair_33_37 : Settled 33 37 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 0, some 1, some 1, some 0] ![3, 3, 1, 1] 33 37
      (by decide +kernel) (by decide +kernel)

lemma pair_33_38 : Settled 33 38 :=
  settled_sq2 33 38 34 7 (by norm_num) (by norm_num) (by norm_num)

lemma pair_33_41 : Settled 33 41 :=
  settled_sq2 33 41 35 8 (by norm_num) (by norm_num) (by norm_num)

lemma pair_33_43 : Settled 33 43 :=
  settled_sq2 33 43 37 5 (by norm_num) (by norm_num) (by norm_num)

lemma pair_33_46 : Settled 33 46 :=
  settled_of_four (four_of_weak table04) ![some 1, some 1, some 0, none] ![5, 1, 1, 0] 33 46
      (by decide +kernel) (by decide +kernel)

lemma pair_34_35 : Settled 34 35 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_family_2_3 2 1)) ![some 0, some 1, some 1, some 0] ![1, 1, 1, 2] 34 35
      (by decide +kernel) (by decide +kernel)

lemma pair_34_37 : Settled 34 37 :=
  settled_sq 34 37 33 13 (by norm_num) (by norm_num) (by norm_num)

lemma pair_34_39 : Settled 34 39 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 2 1)) ![some 0, some 1, some 1, some 0] ![2, 1, 3, 1] 34 39
      (by decide +kernel) (by decide +kernel)

lemma pair_34_41 : Settled 34 41 :=
  settled_sq 34 41 37 5 (by norm_num) (by norm_num) (by norm_num)

lemma pair_34_43 : Settled 34 43 :=
  settled_sq2 34 43 38 3 (by norm_num) (by norm_num) (by norm_num)

lemma pair_34_47 : Settled 34 47 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (3 ^ 2 + 5 ^ 2) ⟨0, 1, rfl⟩ ⟨3, 5, rfl⟩) ![some 1, some 1, some 0, some 1] ![2, 3, 1, 1] 34 47
      (by decide +kernel) (by decide +kernel)

lemma pair_35_38 : Settled 35 38 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio2 1 0 3 2)) ![some 1, some 0, some 0, some 1] ![2, 3, 1, 1] 35 38
      (by decide +kernel) (by decide +kernel)

lemma pair_35_39 : Settled 35 39 :=
  settled_of_four (four_of_weak table18) ![some 1, some 1, some 0, none] ![4, 1, 1, 0] 35 39
      (by decide +kernel) (by decide +kernel)

lemma pair_35_41 : Settled 35 41 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (1 ^ 2 + 3 ^ 2) ⟨0, 1, rfl⟩ ⟨1, 3, rfl⟩) ![some 0, some 1, some 0, some 1] ![5, 1, 1, 2] 35 41
      (by decide +kernel) (by decide +kernel)

lemma pair_35_43 : Settled 35 43 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio2 1 0 3 2)) ![some 1, some 0, some 0, some 1] ![3, 3, 1, 1] 35 43
      (by decide +kernel) (by decide +kernel)

lemma pair_35_46 : Settled 35 46 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio2 1 0 1 3)) ![some 0, some 1, some 0, some 1] ![4, 2, 1, 1] 35 46
      (by decide +kernel) (by decide +kernel)

lemma pair_35_47 : Settled 35 47 :=
  settled_of_four (four_of_weak table22) ![some 0, some 1, none, none] ![1, 1, 0, 0] 35 47
      (by decide +kernel) (by decide +kernel)

lemma pair_37_38 : Settled 37 38 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_38_114) ![some 0, some 0, some 1, none] ![5, 2, 1, 0] 37 38
      (by decide +kernel) (by decide +kernel)

lemma pair_37_39 : Settled 37 39 :=
  settled_of_four (four_of_weak (OD4.Ratio.weak_ratio3 1 2)) ![some 0, some 1, none, some 0] ![1, 1, 0, 2] 37 39
      (by decide +kernel) (by decide +kernel)

lemma pair_37_41 : Settled 37 41 :=
  settled_sq 37 41 34 19 (by norm_num) (by norm_num) (by norm_num)

lemma pair_37_42 : Settled 37 42 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_14_42) ![some 0, some 0, none, some 1] ![5, 2, 0, 1] 37 42
      (by decide +kernel) (by decide +kernel)

lemma pair_37_46 : Settled 37 46 :=
  settled_of_four (four_pairs (0 ^ 2 + 1 ^ 2) (1 ^ 2 + 6 ^ 2) ⟨0, 1, rfl⟩ ⟨1, 6, rfl⟩) ![some 1, none, some 0, some 1] ![3, 0, 1, 1] 37 46
      (by decide +kernel) (by decide +kernel)

lemma pair_37_47 : Settled 37 47 :=
  settled_of_four (four_of_weak OD4.Weak.weak_2_3_10_15) ![some 1, some 0, some 0, some 1] ![4, 3, 1, 1] 37 47
      (by decide +kernel) (by decide +kernel)

lemma pair_38_39 : Settled 38 39 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_38_114) ![some 1, some 1, some 0, none] ![6, 1, 1, 0] 38 39
      (by decide +kernel) (by decide +kernel)

lemma pair_38_41 : Settled 38 41 :=
  settled_sq2 38 41 26 21 (by norm_num) (by norm_num) (by norm_num)

lemma pair_38_43 : Settled 38 43 :=
  settled_sq2 38 43 36 13 (by norm_num) (by norm_num) (by norm_num)

lemma pair_38_47 : Settled 38 47 :=
  settled_of_four (four_pairs (1 ^ 2 + 1 ^ 2) (1 ^ 2 + 2 ^ 2) ⟨1, 1, rfl⟩ ⟨1, 2, rfl⟩) ![some 0, some 1, some 0, some 1] ![3, 1, 2, 3] 38 47
      (by decide +kernel) (by decide +kernel)

lemma pair_39_43 : Settled 39 43 :=
  settled_of_four (four_of_weak table23) ![some 0, some 1, none, none] ![1, 1, 0, 0] 39 43
      (by decide +kernel) (by decide +kernel)

lemma pair_39_46 : Settled 39 46 :=
  settled_of_four (four_of_weak table24) ![some 0, some 1, none, none] ![1, 1, 0, 0] 39 46
      (by decide +kernel) (by decide +kernel)

lemma pair_41_42 : Settled 41 42 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_14_42) ![none, some 0, some 0, some 1] ![0, 3, 1, 1] 41 42
      (by decide +kernel) (by decide +kernel)

lemma pair_41_43 : Settled 41 43 :=
  settled_sq2 41 43 39 11 (by norm_num) (by norm_num) (by norm_num)

lemma pair_42_43 : Settled 42 43 :=
  settled_of_four (four_of_weak OD4.Ratio.weak_1_3_14_42) ![some 1, some 1, none, some 0] ![4, 3, 0, 1] 42 43
      (by decide +kernel) (by decide +kernel)

def list12 : List (ℕ × ℕ) :=
  [(31, 42), (31, 43), (31, 46), (31, 47), (31, 51), (31, 53), (33, 34), (33, 35),
    (33, 37), (33, 38), (33, 41), (33, 43), (33, 46), (34, 35), (34, 37), (34, 39),
    (34, 41), (34, 43), (34, 47), (35, 38), (35, 39), (35, 41), (35, 43), (35, 46),
    (35, 47), (37, 38), (37, 39), (37, 41), (37, 42), (37, 46), (37, 47), (38, 39),
    (38, 41), (38, 43), (38, 47), (39, 43), (39, 46), (41, 42), (41, 43), (42, 43)]

lemma all12 : AllSettled list12 :=
  all_cons pair_31_42 <|
  all_cons pair_31_43 <|
  all_cons pair_31_46 <|
  all_cons pair_31_47 <|
  all_cons pair_31_51 <|
  all_cons pair_31_53 <|
  all_cons pair_33_34 <|
  all_cons pair_33_35 <|
  all_cons pair_33_37 <|
  all_cons pair_33_38 <|
  all_cons pair_33_41 <|
  all_cons pair_33_43 <|
  all_cons pair_33_46 <|
  all_cons pair_34_35 <|
  all_cons pair_34_37 <|
  all_cons pair_34_39 <|
  all_cons pair_34_41 <|
  all_cons pair_34_43 <|
  all_cons pair_34_47 <|
  all_cons pair_35_38 <|
  all_cons pair_35_39 <|
  all_cons pair_35_41 <|
  all_cons pair_35_43 <|
  all_cons pair_35_46 <|
  all_cons pair_35_47 <|
  all_cons pair_37_38 <|
  all_cons pair_37_39 <|
  all_cons pair_37_41 <|
  all_cons pair_37_42 <|
  all_cons pair_37_46 <|
  all_cons pair_37_47 <|
  all_cons pair_38_39 <|
  all_cons pair_38_41 <|
  all_cons pair_38_43 <|
  all_cons pair_38_47 <|
  all_cons pair_39_43 <|
  all_cons pair_39_46 <|
  all_cons pair_41_42 <|
  all_cons pair_41_43 <|
  all_cons pair_42_43 <|
  all_nil

end OD4.Two
