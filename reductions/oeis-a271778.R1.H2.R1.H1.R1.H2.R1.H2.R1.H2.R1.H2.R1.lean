import OMAReductions.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a271778.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 at n = 1200 (cases in [1051, 1200]). -/

namespace OMA.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1051 (ho : 1051 % 2 = 1) :
    ∃ x y z w : ℕ, 1051 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 5, 25, 20, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_1052 (ho : 1052 % 2 = 1) :
    ∃ x y z w : ℕ, 1052 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1053 (ho : 1053 % 2 = 1) :
    ∃ x y z w : ℕ, 1053 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 8, 29, 12, by norm_num, ⟨57, by norm_num⟩⟩
private theorem exists_1054 (ho : 1054 % 2 = 1) :
    ∃ x y z w : ℕ, 1054 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1055 (ho : 1055 % 2 = 1) :
    ∃ x y z w : ℕ, 1055 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 17, 27, 6, by norm_num, ⟨65, by norm_num⟩⟩
private theorem exists_1056 (ho : 1056 % 2 = 1) :
    ∃ x y z w : ℕ, 1056 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1057 (ho : 1057 % 2 = 1) :
    ∃ x y z w : ℕ, 1057 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 4, 32, 4, by norm_num, ⟨71, by norm_num⟩⟩
private theorem exists_1058 (ho : 1058 % 2 = 1) :
    ∃ x y z w : ℕ, 1058 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1059 (ho : 1059 % 2 = 1) :
    ∃ x y z w : ℕ, 1059 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 5, 25, 20, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_1060 (ho : 1060 % 2 = 1) :
    ∃ x y z w : ℕ, 1060 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1061 (ho : 1061 % 2 = 1) :
    ∃ x y z w : ℕ, 1061 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 14, 24, 17, by norm_num, ⟨34, by norm_num⟩⟩
private theorem exists_1062 (ho : 1062 % 2 = 1) :
    ∃ x y z w : ℕ, 1062 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1063 (ho : 1063 % 2 = 1) :
    ∃ x y z w : ℕ, 1063 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 9, 30, 9, by norm_num, ⟨64, by norm_num⟩⟩
private theorem exists_1064 (ho : 1064 % 2 = 1) :
    ∃ x y z w : ℕ, 1064 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1065 (ho : 1065 % 2 = 1) :
    ∃ x y z w : ℕ, 1065 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 24, 14, 17, by norm_num, ⟨20, by norm_num⟩⟩
private theorem exists_1066 (ho : 1066 % 2 = 1) :
    ∃ x y z w : ℕ, 1066 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1067 (ho : 1067 % 2 = 1) :
    ∃ x y z w : ℕ, 1067 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 21, 19, 16, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_1068 (ho : 1068 % 2 = 1) :
    ∃ x y z w : ℕ, 1068 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1069 (ho : 1069 % 2 = 1) :
    ∃ x y z w : ℕ, 1069 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 18, 24, 13, by norm_num, ⟨50, by norm_num⟩⟩
private theorem exists_1070 (ho : 1070 % 2 = 1) :
    ∃ x y z w : ℕ, 1070 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1071 (ho : 1071 % 2 = 1) :
    ∃ x y z w : ℕ, 1071 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 15, 26, 13, by norm_num, ⟨52, by norm_num⟩⟩
private theorem exists_1072 (ho : 1072 % 2 = 1) :
    ∃ x y z w : ℕ, 1072 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1073 (ho : 1073 % 2 = 1) :
    ∃ x y z w : ℕ, 1073 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨17, 8, 24, 12, by norm_num, ⟨47, by norm_num⟩⟩
private theorem exists_1074 (ho : 1074 % 2 = 1) :
    ∃ x y z w : ℕ, 1074 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1075 (ho : 1075 % 2 = 1) :
    ∃ x y z w : ℕ, 1075 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 9, 27, 16, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_1076 (ho : 1076 % 2 = 1) :
    ∃ x y z w : ℕ, 1076 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1077 (ho : 1077 % 2 = 1) :
    ∃ x y z w : ℕ, 1077 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 6, 25, 20, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_1078 (ho : 1078 % 2 = 1) :
    ∃ x y z w : ℕ, 1078 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1079 (ho : 1079 % 2 = 1) :
    ∃ x y z w : ℕ, 1079 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 9, 31, 6, by norm_num, ⟨69, by norm_num⟩⟩
private theorem exists_1080 (ho : 1080 % 2 = 1) :
    ∃ x y z w : ℕ, 1080 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1081 (ho : 1081 % 2 = 1) :
    ∃ x y z w : ℕ, 1081 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 28, 2, 17, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_1082 (ho : 1082 % 2 = 1) :
    ∃ x y z w : ℕ, 1082 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1083 (ho : 1083 % 2 = 1) :
    ∃ x y z w : ℕ, 1083 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 11, 29, 11, by norm_num, ⟨60, by norm_num⟩⟩
private theorem exists_1084 (ho : 1084 % 2 = 1) :
    ∃ x y z w : ℕ, 1084 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1085 (ho : 1085 % 2 = 1) :
    ∃ x y z w : ℕ, 1085 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 32, 0, 6, by norm_num, ⟨53, by norm_num⟩⟩
private theorem exists_1086 (ho : 1086 % 2 = 1) :
    ∃ x y z w : ℕ, 1086 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1087 (ho : 1087 % 2 = 1) :
    ∃ x y z w : ℕ, 1087 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 31, 2, 11, by norm_num, ⟨44, by norm_num⟩⟩
private theorem exists_1088 (ho : 1088 % 2 = 1) :
    ∃ x y z w : ℕ, 1088 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1089 (ho : 1089 % 2 = 1) :
    ∃ x y z w : ℕ, 1089 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 24, 16, 16, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_1090 (ho : 1090 % 2 = 1) :
    ∃ x y z w : ℕ, 1090 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1091 (ho : 1091 % 2 = 1) :
    ∃ x y z w : ℕ, 1091 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 15, 29, 4, by norm_num, ⟨69, by norm_num⟩⟩
private theorem exists_1092 (ho : 1092 % 2 = 1) :
    ∃ x y z w : ℕ, 1092 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1093 (ho : 1093 % 2 = 1) :
    ∃ x y z w : ℕ, 1093 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 8, 25, 20, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_1094 (ho : 1094 % 2 = 1) :
    ∃ x y z w : ℕ, 1094 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1095 (ho : 1095 % 2 = 1) :
    ∃ x y z w : ℕ, 1095 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 13, 29, 7, by norm_num, ⟨66, by norm_num⟩⟩
private theorem exists_1096 (ho : 1096 % 2 = 1) :
    ∃ x y z w : ℕ, 1096 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1097 (ho : 1097 % 2 = 1) :
    ∃ x y z w : ℕ, 1097 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 28, 9, 14, by norm_num, ⟨35, by norm_num⟩⟩
private theorem exists_1098 (ho : 1098 % 2 = 1) :
    ∃ x y z w : ℕ, 1098 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1099 (ho : 1099 % 2 = 1) :
    ∃ x y z w : ℕ, 1099 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 3, 27, 19, by norm_num, ⟨28, by norm_num⟩⟩
private theorem exists_1100 (ho : 1100 % 2 = 1) :
    ∃ x y z w : ℕ, 1100 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1101 (ho : 1101 % 2 = 1) :
    ∃ x y z w : ℕ, 1101 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 10, 26, 18, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_1102 (ho : 1102 % 2 = 1) :
    ∃ x y z w : ℕ, 1102 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1103 (ho : 1103 % 2 = 1) :
    ∃ x y z w : ℕ, 1103 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 27, 19, 2, by norm_num, ⟨63, by norm_num⟩⟩
private theorem exists_1104 (ho : 1104 % 2 = 1) :
    ∃ x y z w : ℕ, 1104 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1105 (ho : 1105 % 2 = 1) :
    ∃ x y z w : ℕ, 1105 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 28, 8, 16, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_1106 (ho : 1106 % 2 = 1) :
    ∃ x y z w : ℕ, 1106 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1107 (ho : 1107 % 2 = 1) :
    ∃ x y z w : ℕ, 1107 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 9, 25, 20, by norm_num, ⟨13, by norm_num⟩⟩
private theorem exists_1108 (ho : 1108 % 2 = 1) :
    ∃ x y z w : ℕ, 1108 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1109 (ho : 1109 % 2 = 1) :
    ∃ x y z w : ℕ, 1109 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 2, 33, 4, by norm_num, ⟨73, by norm_num⟩⟩
private theorem exists_1110 (ho : 1110 % 2 = 1) :
    ∃ x y z w : ℕ, 1110 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1111 (ho : 1111 % 2 = 1) :
    ∃ x y z w : ℕ, 1111 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 23, 23, 7, by norm_num, ⟨62, by norm_num⟩⟩
private theorem exists_1112 (ho : 1112 % 2 = 1) :
    ∃ x y z w : ℕ, 1112 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1113 (ho : 1113 % 2 = 1) :
    ∃ x y z w : ℕ, 1113 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 6, 26, 20, by norm_num, ⟨17, by norm_num⟩⟩
private theorem exists_1114 (ho : 1114 % 2 = 1) :
    ∃ x y z w : ℕ, 1114 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1115 (ho : 1115 % 2 = 1) :
    ∃ x y z w : ℕ, 1115 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 1, 33, 4, by norm_num, ⟨73, by norm_num⟩⟩
private theorem exists_1116 (ho : 1116 % 2 = 1) :
    ∃ x y z w : ℕ, 1116 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1117 (ho : 1117 % 2 = 1) :
    ∃ x y z w : ℕ, 1117 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 4, 29, 16, by norm_num, ⟨47, by norm_num⟩⟩
private theorem exists_1118 (ho : 1118 % 2 = 1) :
    ∃ x y z w : ℕ, 1118 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1119 (ho : 1119 % 2 = 1) :
    ∃ x y z w : ℕ, 1119 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 23, 23, 6, by norm_num, ⟨63, by norm_num⟩⟩
private theorem exists_1120 (ho : 1120 % 2 = 1) :
    ∃ x y z w : ℕ, 1120 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1121 (ho : 1121 % 2 = 1) :
    ∃ x y z w : ℕ, 1121 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨7, 12, 28, 12, by norm_num, ⟨57, by norm_num⟩⟩
private theorem exists_1122 (ho : 1122 % 2 = 1) :
    ∃ x y z w : ℕ, 1122 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1123 (ho : 1123 % 2 = 1) :
    ∃ x y z w : ℕ, 1123 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 19, 20, 19, by norm_num, ⟨14, by norm_num⟩⟩
private theorem exists_1124 (ho : 1124 % 2 = 1) :
    ∃ x y z w : ℕ, 1124 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1125 (ho : 1125 % 2 = 1) :
    ∃ x y z w : ℕ, 1125 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 10, 25, 20, by norm_num, ⟨15, by norm_num⟩⟩
private theorem exists_1126 (ho : 1126 % 2 = 1) :
    ∃ x y z w : ℕ, 1126 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1127 (ho : 1127 % 2 = 1) :
    ∃ x y z w : ℕ, 1127 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 1, 30, 15, by norm_num, ⟨52, by norm_num⟩⟩
private theorem exists_1128 (ho : 1128 % 2 = 1) :
    ∃ x y z w : ℕ, 1128 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1129 (ho : 1129 % 2 = 1) :
    ∃ x y z w : ℕ, 1129 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 26, 14, 16, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_1130 (ho : 1130 % 2 = 1) :
    ∃ x y z w : ℕ, 1130 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1131 (ho : 1131 % 2 = 1) :
    ∃ x y z w : ℕ, 1131 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 29, 17, 0, by norm_num, ⟨63, by norm_num⟩⟩
private theorem exists_1132 (ho : 1132 % 2 = 1) :
    ∃ x y z w : ℕ, 1132 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1133 (ho : 1133 % 2 = 1) :
    ∃ x y z w : ℕ, 1133 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨17, 6, 22, 18, by norm_num, ⟨15, by norm_num⟩⟩
private theorem exists_1134 (ho : 1134 % 2 = 1) :
    ∃ x y z w : ℕ, 1134 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1135 (ho : 1135 % 2 = 1) :
    ∃ x y z w : ℕ, 1135 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 17, 22, 19, by norm_num, ⟨20, by norm_num⟩⟩
private theorem exists_1136 (ho : 1136 % 2 = 1) :
    ∃ x y z w : ℕ, 1136 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1137 (ho : 1137 % 2 = 1) :
    ∃ x y z w : ℕ, 1137 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨8, 6, 29, 14, by norm_num, ⟨53, by norm_num⟩⟩
private theorem exists_1138 (ho : 1138 % 2 = 1) :
    ∃ x y z w : ℕ, 1138 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1139 (ho : 1139 % 2 = 1) :
    ∃ x y z w : ℕ, 1139 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 27, 19, 7, by norm_num, ⟨60, by norm_num⟩⟩
private theorem exists_1140 (ho : 1140 % 2 = 1) :
    ∃ x y z w : ℕ, 1140 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1141 (ho : 1141 % 2 = 1) :
    ∃ x y z w : ℕ, 1141 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 16, 25, 16, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_1142 (ho : 1142 % 2 = 1) :
    ∃ x y z w : ℕ, 1142 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1143 (ho : 1143 % 2 = 1) :
    ∃ x y z w : ℕ, 1143 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 23, 17, 18, by norm_num, ⟨21, by norm_num⟩⟩
private theorem exists_1144 (ho : 1144 % 2 = 1) :
    ∃ x y z w : ℕ, 1144 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1145 (ho : 1145 % 2 = 1) :
    ∃ x y z w : ℕ, 1145 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 24, 20, 12, by norm_num, ⟨51, by norm_num⟩⟩
private theorem exists_1146 (ho : 1146 % 2 = 1) :
    ∃ x y z w : ℕ, 1146 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1147 (ho : 1147 % 2 = 1) :
    ∃ x y z w : ℕ, 1147 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 11, 25, 20, by norm_num, ⟨17, by norm_num⟩⟩
private theorem exists_1148 (ho : 1148 % 2 = 1) :
    ∃ x y z w : ℕ, 1148 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1149 (ho : 1149 % 2 = 1) :
    ∃ x y z w : ℕ, 1149 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 12, 28, 14, by norm_num, ⟨53, by norm_num⟩⟩
private theorem exists_1150 (ho : 1150 % 2 = 1) :
    ∃ x y z w : ℕ, 1150 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1151 (ho : 1151 % 2 = 1) :
    ∃ x y z w : ℕ, 1151 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨9, 21, 23, 10, by norm_num, ⟨57, by norm_num⟩⟩
private theorem exists_1152 (ho : 1152 % 2 = 1) :
    ∃ x y z w : ℕ, 1152 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1153 (ho : 1153 % 2 = 1) :
    ∃ x y z w : ℕ, 1153 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 32, 5, 10, by norm_num, ⟨49, by norm_num⟩⟩
private theorem exists_1154 (ho : 1154 % 2 = 1) :
    ∃ x y z w : ℕ, 1154 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1155 (ho : 1155 % 2 = 1) :
    ∃ x y z w : ℕ, 1155 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 15, 23, 20, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_1156 (ho : 1156 % 2 = 1) :
    ∃ x y z w : ℕ, 1156 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1157 (ho : 1157 % 2 = 1) :
    ∃ x y z w : ℕ, 1157 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨11, 26, 18, 6, by norm_num, ⟨59, by norm_num⟩⟩
private theorem exists_1158 (ho : 1158 % 2 = 1) :
    ∃ x y z w : ℕ, 1158 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1159 (ho : 1159 % 2 = 1) :
    ∃ x y z w : ℕ, 1159 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 1, 34, 1, by norm_num, ⟨76, by norm_num⟩⟩
private theorem exists_1160 (ho : 1160 % 2 = 1) :
    ∃ x y z w : ℕ, 1160 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1161 (ho : 1161 % 2 = 1) :
    ∃ x y z w : ℕ, 1161 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 2, 31, 14, by norm_num, ⟨57, by norm_num⟩⟩
private theorem exists_1162 (ho : 1162 % 2 = 1) :
    ∃ x y z w : ℕ, 1162 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1163 (ho : 1163 % 2 = 1) :
    ∃ x y z w : ℕ, 1163 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 19, 21, 19, by norm_num, ⟨20, by norm_num⟩⟩
private theorem exists_1164 (ho : 1164 % 2 = 1) :
    ∃ x y z w : ℕ, 1164 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1165 (ho : 1165 % 2 = 1) :
    ∃ x y z w : ℕ, 1165 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨10, 28, 5, 16, by norm_num, ⟨23, by norm_num⟩⟩
private theorem exists_1166 (ho : 1166 % 2 = 1) :
    ∃ x y z w : ℕ, 1166 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1167 (ho : 1167 % 2 = 1) :
    ∃ x y z w : ℕ, 1167 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 7, 26, 21, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_1168 (ho : 1168 % 2 = 1) :
    ∃ x y z w : ℕ, 1168 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1169 (ho : 1169 % 2 = 1) :
    ∃ x y z w : ℕ, 1169 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 34, 3, 2, by norm_num, ⟨59, by norm_num⟩⟩
private theorem exists_1170 (ho : 1170 % 2 = 1) :
    ∃ x y z w : ℕ, 1170 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1171 (ho : 1171 % 2 = 1) :
    ∃ x y z w : ℕ, 1171 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 15, 24, 19, by norm_num, ⟨26, by norm_num⟩⟩
private theorem exists_1172 (ho : 1172 % 2 = 1) :
    ∃ x y z w : ℕ, 1172 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1173 (ho : 1173 % 2 = 1) :
    ∃ x y z w : ℕ, 1173 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 8, 28, 18, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_1174 (ho : 1174 % 2 = 1) :
    ∃ x y z w : ℕ, 1174 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1175 (ho : 1175 % 2 = 1) :
    ∃ x y z w : ℕ, 1175 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 29, 6, 17, by norm_num, ⟨20, by norm_num⟩⟩
private theorem exists_1176 (ho : 1176 % 2 = 1) :
    ∃ x y z w : ℕ, 1176 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1177 (ho : 1177 % 2 = 1) :
    ∃ x y z w : ℕ, 1177 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 24, 24, 4, by norm_num, ⟨67, by norm_num⟩⟩
private theorem exists_1178 (ho : 1178 % 2 = 1) :
    ∃ x y z w : ℕ, 1178 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1179 (ho : 1179 % 2 = 1) :
    ∃ x y z w : ℕ, 1179 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 3, 27, 21, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_1180 (ho : 1180 % 2 = 1) :
    ∃ x y z w : ℕ, 1180 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1181 (ho : 1181 % 2 = 1) :
    ∃ x y z w : ℕ, 1181 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 22, 24, 11, by norm_num, ⟨58, by norm_num⟩⟩
private theorem exists_1182 (ho : 1182 % 2 = 1) :
    ∃ x y z w : ℕ, 1182 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1183 (ho : 1183 % 2 = 1) :
    ∃ x y z w : ℕ, 1183 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 13, 29, 13, by norm_num, ⟨58, by norm_num⟩⟩
private theorem exists_1184 (ho : 1184 % 2 = 1) :
    ∃ x y z w : ℕ, 1184 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1185 (ho : 1185 % 2 = 1) :
    ∃ x y z w : ℕ, 1185 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨11, 30, 10, 8, by norm_num, ⟨53, by norm_num⟩⟩
private theorem exists_1186 (ho : 1186 % 2 = 1) :
    ∃ x y z w : ℕ, 1186 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1187 (ho : 1187 % 2 = 1) :
    ∃ x y z w : ℕ, 1187 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 19, 27, 9, by norm_num, ⟨64, by norm_num⟩⟩
private theorem exists_1188 (ho : 1188 % 2 = 1) :
    ∃ x y z w : ℕ, 1188 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1189 (ho : 1189 % 2 = 1) :
    ∃ x y z w : ℕ, 1189 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 6, 33, 8, by norm_num, ⟨71, by norm_num⟩⟩
private theorem exists_1190 (ho : 1190 % 2 = 1) :
    ∃ x y z w : ℕ, 1190 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1191 (ho : 1191 % 2 = 1) :
    ∃ x y z w : ℕ, 1191 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 15, 31, 1, by norm_num, ⟨74, by norm_num⟩⟩
private theorem exists_1192 (ho : 1192 % 2 = 1) :
    ∃ x y z w : ℕ, 1192 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1193 (ho : 1193 % 2 = 1) :
    ∃ x y z w : ℕ, 1193 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 28, 9, 18, by norm_num, ⟨13, by norm_num⟩⟩
private theorem exists_1194 (ho : 1194 % 2 = 1) :
    ∃ x y z w : ℕ, 1194 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1195 (ho : 1195 % 2 = 1) :
    ∃ x y z w : ℕ, 1195 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨7, 31, 11, 8, by norm_num, ⟨55, by norm_num⟩⟩
private theorem exists_1196 (ho : 1196 % 2 = 1) :
    ∃ x y z w : ℕ, 1196 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1197 (ho : 1197 % 2 = 1) :
    ∃ x y z w : ℕ, 1197 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 32, 8, 10, by norm_num, ⟨51, by norm_num⟩⟩
private theorem exists_1198 (ho : 1198 % 2 = 1) :
    ∃ x y z w : ℕ, 1198 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1199 (ho : 1199 % 2 = 1) :
    ∃ x y z w : ℕ, 1199 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 5, 27, 21, by norm_num, ⟨14, by norm_num⟩⟩
private theorem exists_1200 (ho : 1200 % 2 = 1) :
    ∃ x y z w : ℕ, 1200 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)

private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_1051 h0
  · exact exists_1052 h0
  · exact exists_1053 h0
  · exact exists_1054 h0
  · exact exists_1055 h0
  · exact exists_1056 h0
  · exact exists_1057 h0
  · exact exists_1058 h0
  · exact exists_1059 h0
  · exact exists_1060 h0
  · exact exists_1061 h0
  · exact exists_1062 h0
  · exact exists_1063 h0
  · exact exists_1064 h0
  · exact exists_1065 h0
  · exact exists_1066 h0
  · exact exists_1067 h0
  · exact exists_1068 h0
  · exact exists_1069 h0
  · exact exists_1070 h0
  · exact exists_1071 h0
  · exact exists_1072 h0
  · exact exists_1073 h0
  · exact exists_1074 h0
  · exact exists_1075 h0
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_1076 h0
  · exact exists_1077 h0
  · exact exists_1078 h0
  · exact exists_1079 h0
  · exact exists_1080 h0
  · exact exists_1081 h0
  · exact exists_1082 h0
  · exact exists_1083 h0
  · exact exists_1084 h0
  · exact exists_1085 h0
  · exact exists_1086 h0
  · exact exists_1087 h0
  · exact exists_1088 h0
  · exact exists_1089 h0
  · exact exists_1090 h0
  · exact exists_1091 h0
  · exact exists_1092 h0
  · exact exists_1093 h0
  · exact exists_1094 h0
  · exact exists_1095 h0
  · exact exists_1096 h0
  · exact exists_1097 h0
  · exact exists_1098 h0
  · exact exists_1099 h0
  · exact exists_1100 h0
private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_1101 h0
  · exact exists_1102 h0
  · exact exists_1103 h0
  · exact exists_1104 h0
  · exact exists_1105 h0
  · exact exists_1106 h0
  · exact exists_1107 h0
  · exact exists_1108 h0
  · exact exists_1109 h0
  · exact exists_1110 h0
  · exact exists_1111 h0
  · exact exists_1112 h0
  · exact exists_1113 h0
  · exact exists_1114 h0
  · exact exists_1115 h0
  · exact exists_1116 h0
  · exact exists_1117 h0
  · exact exists_1118 h0
  · exact exists_1119 h0
  · exact exists_1120 h0
  · exact exists_1121 h0
  · exact exists_1122 h0
  · exact exists_1123 h0
  · exact exists_1124 h0
  · exact exists_1125 h0
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_1126 h0
  · exact exists_1127 h0
  · exact exists_1128 h0
  · exact exists_1129 h0
  · exact exists_1130 h0
  · exact exists_1131 h0
  · exact exists_1132 h0
  · exact exists_1133 h0
  · exact exists_1134 h0
  · exact exists_1135 h0
  · exact exists_1136 h0
  · exact exists_1137 h0
  · exact exists_1138 h0
  · exact exists_1139 h0
  · exact exists_1140 h0
  · exact exists_1141 h0
  · exact exists_1142 h0
  · exact exists_1143 h0
  · exact exists_1144 h0
  · exact exists_1145 h0
  · exact exists_1146 h0
  · exact exists_1147 h0
  · exact exists_1148 h0
  · exact exists_1149 h0
  · exact exists_1150 h0
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_1151 h0
  · exact exists_1152 h0
  · exact exists_1153 h0
  · exact exists_1154 h0
  · exact exists_1155 h0
  · exact exists_1156 h0
  · exact exists_1157 h0
  · exact exists_1158 h0
  · exact exists_1159 h0
  · exact exists_1160 h0
  · exact exists_1161 h0
  · exact exists_1162 h0
  · exact exists_1163 h0
  · exact exists_1164 h0
  · exact exists_1165 h0
  · exact exists_1166 h0
  · exact exists_1167 h0
  · exact exists_1168 h0
  · exact exists_1169 h0
  · exact exists_1170 h0
  · exact exists_1171 h0
  · exact exists_1172 h0
  · exact exists_1173 h0
  · exact exists_1174 h0
  · exact exists_1175 h0
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
  · exact exists_1176 h0
  · exact exists_1177 h0
  · exact exists_1178 h0
  · exact exists_1179 h0
  · exact exists_1180 h0
  · exact exists_1181 h0
  · exact exists_1182 h0
  · exact exists_1183 h0
  · exact exists_1184 h0
  · exact exists_1185 h0
  · exact exists_1186 h0
  · exact exists_1187 h0
  · exact exists_1188 h0
  · exact exists_1189 h0
  · exact exists_1190 h0
  · exact exists_1191 h0
  · exact exists_1192 h0
  · exact exists_1193 h0
  · exact exists_1194 h0
  · exact exists_1195 h0
  · exact exists_1196 h0
  · exact exists_1197 h0
  · exact exists_1198 h0
  · exact exists_1199 h0
  · exact exists_1200 h0

private theorem of_range (n : ℕ) (hlo : 1051 ≤ n) (hN : n ≤ 1200) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n hlo (Nat.lt_succ_iff.mp h1076) h0
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact block_1076_1100 n h1076 (Nat.lt_succ_iff.mp h1101) h0
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n h1101 (Nat.lt_succ_iff.mp h1126) h0
  rcases Nat.lt_or_ge n 1151 with h1151 | h1151
  · exact block_1126_1150 n h1126 (Nat.lt_succ_iff.mp h1151) h0
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n h1151 (Nat.lt_succ_iff.mp h1176) h0
  exact block_1176_1200 n h1176 hN h0

def H1 : Prop := ∀ n : ℕ, 1050 < n → n ≤ 1200 → n % 2 = 1 → ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ)

def H2 : Prop := ∀ n : ℕ, 1200 < n → n % 2 = 1 → ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1051 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1200
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
