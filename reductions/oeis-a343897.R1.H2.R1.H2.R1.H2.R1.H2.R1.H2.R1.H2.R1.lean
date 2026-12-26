import OMAReductions.R_oeis_a343897_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a343897.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1150 (cases in [1001, 1150]). -/

namespace OMA.R_oeis_a343897_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1001 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1001 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 91, 900, by decide, by decide, by decide, by decide, ⟨357820, by decide⟩⟩
private theorem exists_1002 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1002 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 654, 336, by decide, by decide, by decide, by decide, ⟨958032, by decide⟩⟩
private theorem exists_1003 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1003 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 182, 803, by decide, by decide, by decide, by decide, ⟨638257, by decide⟩⟩
private theorem exists_1004 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1004 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨12, 40, 940, by decide, by decide, by decide, by decide, ⟨174800, by decide⟩⟩
private theorem exists_1005 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1005 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨35, 130, 805, by decide, by decide, by decide, by decide, ⟨481075, by decide⟩⟩
private theorem exists_1006 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1006 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨10, 58, 928, by decide, by decide, by decide, by decide, ⟨239888, by decide⟩⟩
private theorem exists_1007 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1007 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨1, 455, 550, by decide, by decide, by decide, by decide, ⟨1090820, by decide⟩⟩
private theorem exists_1008 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1008 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨18, 702, 270, by decide, by decide, by decide, by decide, ⟨828144, by decide⟩⟩
private theorem exists_1009 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1009 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨85, 686, 153, by decide, by decide, by decide, by decide, ⟨518279, by decide⟩⟩
private theorem exists_1010 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1010 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 668, 334, by decide, by decide, by decide, by decide, ⟨972608, by decide⟩⟩
private theorem exists_1011 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1011 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨21, 357, 612, by decide, by decide, by decide, by decide, ⟨955332, by decide⟩⟩
private theorem exists_1012 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1012 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨18, 28, 948, by decide, by decide, by decide, by decide, ⟨147768, by decide⟩⟩
private theorem exists_1013 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1013 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨10, 780, 213, by decide, by decide, by decide, by decide, ⟨724950, by decide⟩⟩
private theorem exists_1014 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1014 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨2, 500, 510, by decide, by decide, by decide, by decide, ⟨1111540, by decide⟩⟩
private theorem exists_1015 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1015 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 805, 196, by decide, by decide, by decide, by decide, ⟨688156, by decide⟩⟩
private theorem exists_1016 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1016 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 80, 928, by decide, by decide, by decide, by decide, ⟨324224, by decide⟩⟩
private theorem exists_1017 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1017 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨17, 98, 885, by decide, by decide, by decide, by decide, ⟨386689, by decide⟩⟩
private theorem exists_1018 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1018 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 550, 446, by decide, by decide, by decide, by decide, ⟨1069838, by decide⟩⟩
private theorem exists_1019 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1019 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 490, 515, by decide, by decide, by decide, by decide, ⟨1100225, by decide⟩⟩
private theorem exists_1020 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1020 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 88, 924, by decide, by decide, by decide, by decide, ⟨354992, by decide⟩⟩
private theorem exists_1021 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1021 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 834, 165, by decide, by decide, by decide, by decide, ⟨601029, by decide⟩⟩
private theorem exists_1022 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1022 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 260, 744, by decide, by decide, by decide, by decide, ⟨844008, by decide⟩⟩
private theorem exists_1023 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1023 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 182, 811, by decide, by decide, by decide, by decide, ⟨646801, by decide⟩⟩
private theorem exists_1024 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1024 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 175, 819, by decide, by decide, by decide, by decide, ⟨628320, by decide⟩⟩
private theorem exists_1025 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1025 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 710, 297, by decide, by decide, by decide, by decide, ⟨919629, by decide⟩⟩
private theorem exists_1026 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1026 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 1014, 6, by decide, by decide, by decide, by decide, ⟨29178, by decide⟩⟩
private theorem exists_1027 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1027 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨20, 940, 47, by decide, by decide, by decide, by decide, ⟨206800, by decide⟩⟩
private theorem exists_1028 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1028 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 996, 24, by decide, by decide, by decide, by decide, ⟨105408, by decide⟩⟩
private theorem exists_1029 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1029 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨25, 385, 594, by decide, by decide, by decide, by decide, ⟨1000780, by decide⟩⟩
private theorem exists_1030 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1030 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨18, 42, 952, by decide, by decide, by decide, by decide, ⟨197232, by decide⟩⟩
private theorem exists_1031 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1031 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨63, 105, 800, by decide, by decide, by decide, by decide, ⟨456540, by decide⟩⟩
private theorem exists_1032 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1032 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨20, 872, 120, by decide, by decide, by decide, by decide, ⟨461600, by decide⟩⟩
private theorem exists_1033 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1033 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨13, 994, 13, by decide, by decide, by decide, by decide, ⟨76453, by decide⟩⟩
private theorem exists_1034 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1034 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨2, 206, 824, by decide, by decide, by decide, by decide, ⟨739952, by decide⟩⟩
private theorem exists_1035 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1035 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨22, 694, 297, by decide, by decide, by decide, by decide, ⟨901208, by decide⟩⟩
private theorem exists_1036 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1036 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨28, 196, 784, by decide, by decide, by decide, by decide, ⟨680512, by decide⟩⟩
private theorem exists_1037 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1037 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨19, 182, 817, by decide, by decide, by decide, by decide, ⟨653657, by decide⟩⟩
private theorem exists_1038 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1038 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 4, 1024, by decide, by decide, by decide, by decide, ⟨32848, by decide⟩⟩
private theorem exists_1039 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1039 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨27, 469, 516, by decide, by decide, by decide, by decide, ⟨1058748, by decide⟩⟩
private theorem exists_1040 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1040 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨24, 160, 832, by decide, by decide, by decide, by decide, ⟨590336, by decide⟩⟩
private theorem exists_1041 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1041 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨73, 694, 201, by decide, by decide, by decide, by decide, ⟨645773, by decide⟩⟩
private theorem exists_1042 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1042 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨35, 189, 783, by decide, by decide, by decide, by decide, ⟨662256, by decide⟩⟩
private theorem exists_1043 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1043 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨10, 134, 889, by decide, by decide, by decide, by decide, ⟨521488, by decide⟩⟩
private theorem exists_1044 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1044 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 12, 1020, by decide, by decide, by decide, by decide, ⟨62712, by decide⟩⟩
private theorem exists_1045 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1045 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨19, 190, 817, by decide, by decide, by decide, by decide, ⟨681929, by decide⟩⟩
private theorem exists_1046 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1046 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 564, 470, by decide, by decide, by decide, by decide, ⟨1155636, by decide⟩⟩
private theorem exists_1047 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1047 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨12, 980, 43, by decide, by decide, by decide, by decide, ⟨189632, by decide⟩⟩
private theorem exists_1048 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1048 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨56, 392, 544, by decide, by decide, by decide, by decide, ⟨947968, by decide⟩⟩
private theorem exists_1049 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1049 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨27, 351, 644, by decide, by decide, by decide, by decide, ⟨990468, by decide⟩⟩
private theorem exists_1050 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1050 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 26, 1014, by decide, by decide, by decide, by decide, ⟨118118, by decide⟩⟩
private theorem exists_1051 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1051 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨68, 420, 495, by decide, by decide, by decide, by decide, ⟨931200, by decide⟩⟩
private theorem exists_1052 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1052 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 980, 44, by decide, by decide, by decide, by decide, ⟨195832, by decide⟩⟩
private theorem exists_1053 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1053 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 225, 810, by decide, by decide, by decide, by decide, ⟨795420, by decide⟩⟩
private theorem exists_1054 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1054 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 25, 1015, by decide, by decide, by decide, by decide, ⟨117040, by decide⟩⟩
private theorem exists_1055 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1055 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 1001, 44, by decide, by decide, by decide, by decide, ⟨193028, by decide⟩⟩
private theorem exists_1056 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1056 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨40, 488, 488, by decide, by decide, by decide, by decide, ⟨1046272, by decide⟩⟩
private theorem exists_1057 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1057 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨25, 295, 712, by decide, by decide, by decide, by decide, ⟨921020, by decide⟩⟩
private theorem exists_1058 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1058 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨35, 28, 960, by decide, by decide, by decide, by decide, ⟨215600, by decide⟩⟩
private theorem exists_1059 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1059 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨45, 57, 912, by decide, by decide, by decide, by decide, ⟨316692, by decide⟩⟩
private theorem exists_1060 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1060 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 5, 1045, by decide, by decide, by decide, by decide, ⟨36200, by decide⟩⟩
private theorem exists_1061 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1061 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨23, 46, 969, by decide, by decide, by decide, by decide, ⟨228413, by decide⟩⟩
private theorem exists_1062 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1062 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 468, 576, by decide, by decide, by decide, by decide, ⟨1175472, by decide⟩⟩
private theorem exists_1063 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1063 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 25, 1008, by decide, by decide, by decide, by decide, ⟨136740, by decide⟩⟩
private theorem exists_1064 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1064 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨19, 741, 285, by decide, by decide, by decide, by decide, ⟨922716, by decide⟩⟩
private theorem exists_1065 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1065 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 77, 966, by decide, by decide, by decide, by decide, ⟨329252, by decide⟩⟩
private theorem exists_1066 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1066 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨34, 694, 304, by decide, by decide, by decide, by decide, ⟨926128, by decide⟩⟩
private theorem exists_1067 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1067 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 22, 1023, by decide, by decide, by decide, by decide, ⟨115313, by decide⟩⟩
private theorem exists_1068 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1068 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨12, 36, 1008, by decide, by decide, by decide, by decide, ⟨171072, by decide⟩⟩
private theorem exists_1069 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1069 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨17, 391, 644, by decide, by decide, by decide, by decide, ⟨1099492, by decide⟩⟩
private theorem exists_1070 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1070 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 587, 477, by decide, by decide, by decide, by decide, ⟨1220532, by decide⟩⟩
private theorem exists_1071 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1071 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨21, 105, 924, by decide, by decide, by decide, by decide, ⟨435708, by decide⟩⟩
private theorem exists_1072 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1072 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨27, 91, 927, by decide, by decide, by decide, by decide, ⟨391752, by decide⟩⟩
private theorem exists_1073 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1073 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 65, 994, by decide, by decide, by decide, by decide, ⟨284116, by decide⟩⟩
private theorem exists_1074 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1074 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨20, 154, 880, by decide, by decide, by decide, by decide, ⟨598400, by decide⟩⟩
private theorem exists_1075 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1075 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨19, 923, 114, by decide, by decide, by decide, by decide, ⟨464132, by decide⟩⟩
private theorem exists_1076 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1076 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 988, 76, by decide, by decide, by decide, by decide, ⟨328168, by decide⟩⟩
private theorem exists_1077 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1077 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 177, 888, by decide, by decide, by decide, by decide, ⟨685728, by decide⟩⟩
private theorem exists_1078 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1078 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 246, 820, by decide, by decide, by decide, by decide, ⟨879696, by decide⟩⟩
private theorem exists_1079 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1079 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨2, 172, 903, by decide, by decide, by decide, by decide, ⟨677078, by decide⟩⟩
private theorem exists_1080 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1080 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 534, 534, by decide, by decide, by decide, by decide, ⟨1243152, by decide⟩⟩
private theorem exists_1081 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1081 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 109, 962, by decide, by decide, by decide, by decide, ⟨457804, by decide⟩⟩
private theorem exists_1082 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1082 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨13, 224, 832, by decide, by decide, by decide, by decide, ⟨814528, by decide⟩⟩
private theorem exists_1083 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1083 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 690, 375, by decide, by decide, by decide, by decide, ⟨1128285, by decide⟩⟩
private theorem exists_1084 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1084 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨26, 980, 52, by decide, by decide, by decide, by decide, ⟨244504, by decide⟩⟩
private theorem exists_1085 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1085 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨16, 624, 429, by decide, by decide, by decide, by decide, ⟨1168128, by decide⟩⟩
private theorem exists_1086 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1086 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨17, 1030, 22, by decide, by decide, by decide, by decide, ⟨121102, by decide⟩⟩
private theorem exists_1087 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1087 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨59, 910, 59, by decide, by decide, by decide, by decide, ⟨318187, by decide⟩⟩
private theorem exists_1088 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1088 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨16, 528, 528, by decide, by decide, by decide, by decide, ⟨1216512, by decide⟩⟩
private theorem exists_1089 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1089 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨22, 77, 968, by decide, by decide, by decide, by decide, ⟨344608, by decide⟩⟩
private theorem exists_1090 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1090 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 1070, 8, by decide, by decide, by decide, by decide, ⟨45296, by decide⟩⟩
private theorem exists_1091 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1091 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 520, 563, by decide, by decide, by decide, by decide, ⟨1276196, by decide⟩⟩
private theorem exists_1092 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1092 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 910, 154, by decide, by decide, by decide, by decide, ⟨613088, by decide⟩⟩
private theorem exists_1093 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1093 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 547, 532, by decide, by decide, by decide, by decide, ⟨1268708, by decide⟩⟩
private theorem exists_1094 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1094 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 991, 85, by decide, by decide, by decide, by decide, ⟨368924, by decide⟩⟩
private theorem exists_1095 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1095 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 22, 1067, by decide, by decide, by decide, by decide, ⟨103763, by decide⟩⟩
private theorem exists_1096 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1096 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 600, 480, by decide, by decide, by decide, by decide, ⟨1255680, by decide⟩⟩
private theorem exists_1097 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1097 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 8, 1081, by decide, by decide, by decide, by decide, ⟨44308, by decide⟩⟩
private theorem exists_1098 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1098 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 72, 1008, by decide, by decide, by decide, by decide, ⟨320112, by decide⟩⟩
private theorem exists_1099 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1099 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨12, 1032, 43, by decide, by decide, by decide, by decide, ⟨199692, by decide⟩⟩
private theorem exists_1100 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1100 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨18, 276, 788, by decide, by decide, by decide, by decide, ⟨951288, by decide⟩⟩
private theorem exists_1101 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1101 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 457, 632, by decide, by decide, by decide, by decide, ⟨1259168, by decide⟩⟩
private theorem exists_1102 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1102 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨34, 154, 880, by decide, by decide, by decide, by decide, ⟨612656, by decide⟩⟩
private theorem exists_1103 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1103 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨34, 644, 391, by decide, by decide, by decide, by decide, ⟨1103402, by decide⟩⟩
private theorem exists_1104 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1104 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨70, 196, 768, by decide, by decide, by decide, by decide, ⟨719264, by decide⟩⟩
private theorem exists_1105 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1105 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 13, 1064, by decide, by decide, by decide, by decide, ⟨100352, by decide⟩⟩
private theorem exists_1106 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1106 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 966, 126, by decide, by decide, by decide, by decide, ⟨531258, by decide⟩⟩
private theorem exists_1107 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1107 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 345, 744, by decide, by decide, by decide, by decide, ⟨1119492, by decide⟩⟩
private theorem exists_1108 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1108 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨88, 880, 52, by decide, by decide, by decide, by decide, ⟨369248, by decide⟩⟩
private theorem exists_1109 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1109 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨13, 741, 342, by decide, by decide, by decide, by decide, ⟨1105572, by decide⟩⟩
private theorem exists_1110 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1110 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 1070, 30, by decide, by decide, by decide, by decide, ⟨141550, by decide⟩⟩
private theorem exists_1111 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1111 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 13, 1080, by decide, by decide, by decide, by decide, ⟨80532, by decide⟩⟩
private theorem exists_1112 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1112 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 56, 1040, by decide, by decide, by decide, by decide, ⟨257792, by decide⟩⟩
private theorem exists_1113 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1113 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨16, 752, 329, by decide, by decide, by decide, by decide, ⟨1079872, by decide⟩⟩
private theorem exists_1114 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1114 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨13, 13, 1075, by decide, by decide, by decide, by decide, ⟨96824, by decide⟩⟩
private theorem exists_1115 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1115 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨18, 14, 1065, by decide, by decide, by decide, by decide, ⟨121992, by decide⟩⟩
private theorem exists_1116 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1116 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨18, 450, 630, by decide, by decide, by decide, by decide, ⟨1237680, by decide⟩⟩
private theorem exists_1117 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1117 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨59, 15, 984, by decide, by decide, by decide, by decide, ⟨319212, by decide⟩⟩
private theorem exists_1118 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1118 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨39, 546, 494, by decide, by decide, by decide, by decide, ⟨1183338, by decide⟩⟩
private theorem exists_1119 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1119 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 1057, 48, by decide, by decide, by decide, by decide, ⟨223132, by decide⟩⟩
private theorem exists_1120 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1120 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨16, 64, 1024, by decide, by decide, by decide, by decide, ⟨299008, by decide⟩⟩
private theorem exists_1121 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1121 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 272, 833, by decide, by decide, by decide, by decide, ⟨988312, by decide⟩⟩
private theorem exists_1122 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1122 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 206, 904, by decide, by decide, by decide, by decide, ⟨812272, by decide⟩⟩
private theorem exists_1123 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1123 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 1100, 11, by decide, by decide, by decide, by decide, ⟨58982, by decide⟩⟩
private theorem exists_1124 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1124 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 868, 248, by decide, by decide, by decide, by decide, ⟨938432, by decide⟩⟩
private theorem exists_1125 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1125 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨18, 36, 1053, by decide, by decide, by decide, by decide, ⟨194238, by decide⟩⟩
private theorem exists_1126 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1126 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨12, 980, 122, by decide, by decide, by decide, by decide, ⟨523328, by decide⟩⟩
private theorem exists_1127 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1127 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 644, 455, by decide, by decide, by decide, by decide, ⟨1278214, by decide⟩⟩
private theorem exists_1128 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1128 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 416, 704, by decide, by decide, by decide, by decide, ⟨1276672, by decide⟩⟩
private theorem exists_1129 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1129 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨1, 953, 174, by decide, by decide, by decide, by decide, ⟨722812, by decide⟩⟩
private theorem exists_1130 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1130 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 38, 1064, by decide, by decide, by decide, by decide, ⟨193648, by decide⟩⟩
private theorem exists_1131 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1131 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨39, 897, 156, by decide, by decide, by decide, by decide, ⟨626652, by decide⟩⟩
private theorem exists_1132 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1132 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨2, 28, 1100, by decide, by decide, by decide, by decide, ⟨134776, by decide⟩⟩
private theorem exists_1133 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1133 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 318, 785, by decide, by decide, by decide, by decide, ⟨1090125, by decide⟩⟩
private theorem exists_1134 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1134 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 66, 1056, by decide, by decide, by decide, by decide, ⟨305712, by decide⟩⟩
private theorem exists_1135 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1135 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨45, 33, 1012, by decide, by decide, by decide, by decide, ⟨285252, by decide⟩⟩
private theorem exists_1136 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1136 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨16, 208, 896, by decide, by decide, by decide, by decide, ⟨816128, by decide⟩⟩
private theorem exists_1137 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1137 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨10, 125, 992, by decide, by decide, by decide, by decide, ⟨543160, by decide⟩⟩
private theorem exists_1138 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1138 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨17, 336, 768, by decide, by decide, by decide, by decide, ⟨1127232, by decide⟩⟩
private theorem exists_1139 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1139 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 413, 708, by decide, by decide, by decide, by decide, ⟨1275108, by decide⟩⟩
private theorem exists_1140 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1140 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 66, 1056, by decide, by decide, by decide, by decide, ⟨308088, by decide⟩⟩
private theorem exists_1141 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1141 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 46, 1089, by decide, by decide, by decide, by decide, ⟨219063, by decide⟩⟩
private theorem exists_1142 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1142 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨1, 42, 1098, by decide, by decide, by decide, by decide, ⟨201102, by decide⟩⟩
private theorem exists_1143 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1143 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 1041, 72, by decide, by decide, by decide, by decide, ⟨332676, by decide⟩⟩
private theorem exists_1144 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1144 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 568, 568, by decide, by decide, by decide, by decide, ⟨1406368, by decide⟩⟩
private theorem exists_1145 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1145 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨35, 875, 200, by decide, by decide, by decide, by decide, ⟨773500, by decide⟩⟩
private theorem exists_1146 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1146 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 1090, 28, by decide, by decide, by decide, by decide, ⟨146384, by decide⟩⟩
private theorem exists_1147 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1147 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 161, 980, by decide, by decide, by decide, by decide, ⟨687932, by decide⟩⟩
private theorem exists_1148 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1148 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 212, 928, by decide, by decide, by decide, by decide, ⟨857792, by decide⟩⟩
private theorem exists_1149 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1149 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 21, 1122, by decide, by decide, by decide, by decide, ⟨104292, by decide⟩⟩
private theorem exists_1150 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1150 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨62, 570, 456, by decide, by decide, by decide, by decide, ⟨1151856, by decide⟩⟩

private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  interval_cases n
  · exact exists_1001
  · exact exists_1002
  · exact exists_1003
  · exact exists_1004
  · exact exists_1005
  · exact exists_1006
  · exact exists_1007
  · exact exists_1008
  · exact exists_1009
  · exact exists_1010
  · exact exists_1011
  · exact exists_1012
  · exact exists_1013
  · exact exists_1014
  · exact exists_1015
  · exact exists_1016
  · exact exists_1017
  · exact exists_1018
  · exact exists_1019
  · exact exists_1020
  · exact exists_1021
  · exact exists_1022
  · exact exists_1023
  · exact exists_1024
  · exact exists_1025
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  interval_cases n
  · exact exists_1026
  · exact exists_1027
  · exact exists_1028
  · exact exists_1029
  · exact exists_1030
  · exact exists_1031
  · exact exists_1032
  · exact exists_1033
  · exact exists_1034
  · exact exists_1035
  · exact exists_1036
  · exact exists_1037
  · exact exists_1038
  · exact exists_1039
  · exact exists_1040
  · exact exists_1041
  · exact exists_1042
  · exact exists_1043
  · exact exists_1044
  · exact exists_1045
  · exact exists_1046
  · exact exists_1047
  · exact exists_1048
  · exact exists_1049
  · exact exists_1050
private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  interval_cases n
  · exact exists_1051
  · exact exists_1052
  · exact exists_1053
  · exact exists_1054
  · exact exists_1055
  · exact exists_1056
  · exact exists_1057
  · exact exists_1058
  · exact exists_1059
  · exact exists_1060
  · exact exists_1061
  · exact exists_1062
  · exact exists_1063
  · exact exists_1064
  · exact exists_1065
  · exact exists_1066
  · exact exists_1067
  · exact exists_1068
  · exact exists_1069
  · exact exists_1070
  · exact exists_1071
  · exact exists_1072
  · exact exists_1073
  · exact exists_1074
  · exact exists_1075
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  interval_cases n
  · exact exists_1076
  · exact exists_1077
  · exact exists_1078
  · exact exists_1079
  · exact exists_1080
  · exact exists_1081
  · exact exists_1082
  · exact exists_1083
  · exact exists_1084
  · exact exists_1085
  · exact exists_1086
  · exact exists_1087
  · exact exists_1088
  · exact exists_1089
  · exact exists_1090
  · exact exists_1091
  · exact exists_1092
  · exact exists_1093
  · exact exists_1094
  · exact exists_1095
  · exact exists_1096
  · exact exists_1097
  · exact exists_1098
  · exact exists_1099
  · exact exists_1100
private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  interval_cases n
  · exact exists_1101
  · exact exists_1102
  · exact exists_1103
  · exact exists_1104
  · exact exists_1105
  · exact exists_1106
  · exact exists_1107
  · exact exists_1108
  · exact exists_1109
  · exact exists_1110
  · exact exists_1111
  · exact exists_1112
  · exact exists_1113
  · exact exists_1114
  · exact exists_1115
  · exact exists_1116
  · exact exists_1117
  · exact exists_1118
  · exact exists_1119
  · exact exists_1120
  · exact exists_1121
  · exact exists_1122
  · exact exists_1123
  · exact exists_1124
  · exact exists_1125
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  interval_cases n
  · exact exists_1126
  · exact exists_1127
  · exact exists_1128
  · exact exists_1129
  · exact exists_1130
  · exact exists_1131
  · exact exists_1132
  · exact exists_1133
  · exact exists_1134
  · exact exists_1135
  · exact exists_1136
  · exact exists_1137
  · exact exists_1138
  · exact exists_1139
  · exact exists_1140
  · exact exists_1141
  · exact exists_1142
  · exact exists_1143
  · exact exists_1144
  · exact exists_1145
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150

private theorem of_range (n : ℕ) (hlo : 1001 ≤ n) (hN : n ≤ 1150) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n hlo (Nat.lt_succ_iff.mp h1026)
  rcases Nat.lt_or_ge n 1051 with h1051 | h1051
  · exact block_1026_1050 n h1026 (Nat.lt_succ_iff.mp h1051)
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n h1051 (Nat.lt_succ_iff.mp h1076)
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact block_1076_1100 n h1076 (Nat.lt_succ_iff.mp h1101)
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n h1101 (Nat.lt_succ_iff.mp h1126)
  exact block_1126_1150 n h1126 hN

def H1 : Prop := ∀ n : ℕ, 1000 < n → n ≤ 1150 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2)

def H2 : Prop := ∀ n : ℕ, 1150 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1001 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a343897_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1150
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a343897_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
