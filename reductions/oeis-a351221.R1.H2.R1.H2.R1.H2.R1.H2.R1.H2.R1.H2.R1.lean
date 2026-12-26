import OMAReductions.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a351221.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1200 (cases in [1051, 1200]). -/

namespace OMA.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1051 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1051 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 3, 32, by norm_num, by norm_num⟩
private theorem exists_1052 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1052 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 3, 32, by norm_num, by norm_num⟩
private theorem exists_1053 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1053 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 9, 18, by norm_num, by norm_num⟩
private theorem exists_1054 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1054 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 9, 18, by norm_num, by norm_num⟩
private theorem exists_1055 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1055 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨11, 31, 637, 26889, by norm_num, by norm_num⟩
private theorem exists_1056 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1056 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 8, 71, 387, by norm_num, by norm_num⟩
private theorem exists_1057 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1057 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 6, 29, by norm_num, by norm_num⟩
private theorem exists_1058 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1058 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 6, 29, by norm_num, by norm_num⟩
private theorem exists_1059 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1059 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 22, 139, 21136, by norm_num, by norm_num⟩
private theorem exists_1060 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1060 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 8, 22, by norm_num, by norm_num⟩
private theorem exists_1061 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1061 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 2, 18, by norm_num, by norm_num⟩
private theorem exists_1062 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1062 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 39, 93, by norm_num, by norm_num⟩
private theorem exists_1063 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1063 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 39, 93, by norm_num, by norm_num⟩
private theorem exists_1064 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1064 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 10, 8, by norm_num, by norm_num⟩
private theorem exists_1065 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1065 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 10, 8, by norm_num, by norm_num⟩
private theorem exists_1066 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1066 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 6, 11, by norm_num, by norm_num⟩
private theorem exists_1067 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1067 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨11, 35, 321, 4349, by norm_num, by norm_num⟩
private theorem exists_1068 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1068 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 10, 2, by norm_num, by norm_num⟩
private theorem exists_1069 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1069 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 5, 35, 849, by norm_num, by norm_num⟩
private theorem exists_1070 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1070 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 4, 15, 247, by norm_num, by norm_num⟩
private theorem exists_1071 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1071 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 21, 173, 5921, by norm_num, by norm_num⟩
private theorem exists_1072 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1072 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 27, by norm_num, by norm_num⟩
private theorem exists_1073 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1073 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 7, 27, by norm_num, by norm_num⟩
private theorem exists_1074 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1074 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 0, 41, 845, by norm_num, by norm_num⟩
private theorem exists_1075 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1075 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 6, 15, 137, by norm_num, by norm_num⟩
private theorem exists_1076 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1076 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 7, 2, by norm_num, by norm_num⟩
private theorem exists_1077 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1077 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 3, 128, 3838, by norm_num, by norm_num⟩
private theorem exists_1078 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1078 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 49, 742, by norm_num, by norm_num⟩
private theorem exists_1079 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1079 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 5, 15, by norm_num, by norm_num⟩
private theorem exists_1080 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1080 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 10, 4, by norm_num, by norm_num⟩
private theorem exists_1081 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1081 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 10, 9, by norm_num, by norm_num⟩
private theorem exists_1082 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1082 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 10, 9, by norm_num, by norm_num⟩
private theorem exists_1083 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1083 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 7, 26, by norm_num, by norm_num⟩
private theorem exists_1084 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1084 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 12, 39, 1181, by norm_num, by norm_num⟩
private theorem exists_1085 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1085 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 9, 115, 11207, by norm_num, by norm_num⟩
private theorem exists_1086 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1086 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 5, 31, by norm_num, by norm_num⟩
private theorem exists_1087 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1087 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 5, 31, by norm_num, by norm_num⟩
private theorem exists_1088 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1088 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 4, 32, by norm_num, by norm_num⟩
private theorem exists_1089 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1089 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 0, 33, by norm_num, by norm_num⟩
private theorem exists_1090 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1090 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 1, 33, by norm_num, by norm_num⟩
private theorem exists_1091 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1091 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 1, 33, by norm_num, by norm_num⟩
private theorem exists_1092 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1092 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 0, 68, 694, by norm_num, by norm_num⟩
private theorem exists_1093 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1093 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 3, 68, 694, by norm_num, by norm_num⟩
private theorem exists_1094 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1094 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 12, 79, 1001, by norm_num, by norm_num⟩
private theorem exists_1095 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1095 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 7, 253, 893, by norm_num, by norm_num⟩
private theorem exists_1096 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1096 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 2, 32, by norm_num, by norm_num⟩
private theorem exists_1097 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1097 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 2, 33, by norm_num, by norm_num⟩
private theorem exists_1098 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1098 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 2, 33, by norm_num, by norm_num⟩
private theorem exists_1099 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1099 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 10, 159, 3486, by norm_num, by norm_num⟩
private theorem exists_1100 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1100 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 10, 10, by norm_num, by norm_num⟩
private theorem exists_1101 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1101 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 10, 10, by norm_num, by norm_num⟩
private theorem exists_1102 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1102 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 0, 53, 809, by norm_num, by norm_num⟩
private theorem exists_1103 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1103 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 3, 53, 809, by norm_num, by norm_num⟩
private theorem exists_1104 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1104 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨15, 42, 536, 83260, by norm_num, by norm_num⟩
private theorem exists_1105 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1105 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 8, 23, by norm_num, by norm_num⟩
private theorem exists_1106 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1106 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 3, 266, by norm_num, by norm_num⟩
private theorem exists_1107 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1107 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 8, 143, 1161, by norm_num, by norm_num⟩
private theorem exists_1108 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1108 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 7, 6, by norm_num, by norm_num⟩
private theorem exists_1109 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1109 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 15, 260, by norm_num, by norm_num⟩
private theorem exists_1110 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1110 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 5, 16, by norm_num, by norm_num⟩
private theorem exists_1111 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1111 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 18, 411, 5222, by norm_num, by norm_num⟩
private theorem exists_1112 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1112 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 50, 828, by norm_num, by norm_num⟩
private theorem exists_1113 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1113 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 10, 7, by norm_num, by norm_num⟩
private theorem exists_1114 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1114 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 6, 13, by norm_num, by norm_num⟩
private theorem exists_1115 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1115 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 3, 32, by norm_num, by norm_num⟩
private theorem exists_1116 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1116 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 3, 33, by norm_num, by norm_num⟩
private theorem exists_1117 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1117 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 3, 33, by norm_num, by norm_num⟩
private theorem exists_1118 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1118 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨10, 26, 399, 27305, by norm_num, by norm_num⟩
private theorem exists_1119 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1119 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 5, 53, 807, by norm_num, by norm_num⟩
private theorem exists_1120 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1120 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨38, 69, 11499, 1320550, by norm_num, by norm_num⟩
private theorem exists_1121 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1121 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 10, 11, by norm_num, by norm_num⟩
private theorem exists_1122 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1122 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 10, 11, by norm_num, by norm_num⟩
private theorem exists_1123 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1123 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 5, 359, 2472, by norm_num, by norm_num⟩
private theorem exists_1124 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1124 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 7, 371, 1122, by norm_num, by norm_num⟩
private theorem exists_1125 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1125 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 11, 595, 19633, by norm_num, by norm_num⟩
private theorem exists_1126 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1126 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 4, 39, 93, by norm_num, by norm_num⟩
private theorem exists_1127 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1127 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 28, by norm_num, by norm_num⟩
private theorem exists_1128 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1128 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 7, 28, by norm_num, by norm_num⟩
private theorem exists_1129 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1129 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 9, 20, by norm_num, by norm_num⟩
private theorem exists_1130 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1130 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 9, 20, by norm_num, by norm_num⟩
private theorem exists_1131 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1131 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 2, 47, 7257, by norm_num, by norm_num⟩
private theorem exists_1132 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1132 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 17, 259, 3362, by norm_num, by norm_num⟩
private theorem exists_1133 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1133 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 6, 23, 117, by norm_num, by norm_num⟩
private theorem exists_1134 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1134 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 8, 61, 581, by norm_num, by norm_num⟩
private theorem exists_1135 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1135 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 31, 207, by norm_num, by norm_num⟩
private theorem exists_1136 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1136 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 7, 27, by norm_num, by norm_num⟩
private theorem exists_1137 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1137 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 8, 25, by norm_num, by norm_num⟩
private theorem exists_1138 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1138 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 8, 25, by norm_num, by norm_num⟩
private theorem exists_1139 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1139 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 3, 7, 268, by norm_num, by norm_num⟩
private theorem exists_1140 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1140 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 0, 59, 791, by norm_num, by norm_num⟩
private theorem exists_1141 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1141 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 6, 14, by norm_num, by norm_num⟩
private theorem exists_1142 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1142 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨16, 42, 2159, 60057, by norm_num, by norm_num⟩
private theorem exists_1143 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1143 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 5, 17, by norm_num, by norm_num⟩
private theorem exists_1144 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1144 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 10, 12, by norm_num, by norm_num⟩
private theorem exists_1145 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1145 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 10, 12, by norm_num, by norm_num⟩
private theorem exists_1146 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1146 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 28, 337, 9427, by norm_num, by norm_num⟩
private theorem exists_1147 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1147 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨11, 12, 1227, 13480, by norm_num, by norm_num⟩
private theorem exists_1148 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1148 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 31, 209, by norm_num, by norm_num⟩
private theorem exists_1149 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1149 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 5, 32, by norm_num, by norm_num⟩
private theorem exists_1150 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1150 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 5, 32, by norm_num, by norm_num⟩
private theorem exists_1151 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1151 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 15, 265, by norm_num, by norm_num⟩
private theorem exists_1152 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1152 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 4, 32, by norm_num, by norm_num⟩
private theorem exists_1153 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1153 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 4, 33, by norm_num, by norm_num⟩
private theorem exists_1154 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1154 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 4, 33, by norm_num, by norm_num⟩
private theorem exists_1155 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1155 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨17, 15, 2561, 105217, by norm_num, by norm_num⟩
private theorem exists_1156 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1156 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 0, 34, by norm_num, by norm_num⟩
private theorem exists_1157 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1157 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 1, 34, by norm_num, by norm_num⟩
private theorem exists_1158 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1158 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 1, 34, by norm_num, by norm_num⟩
private theorem exists_1159 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1159 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 16, 263, 4371, by norm_num, by norm_num⟩
private theorem exists_1160 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1160 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 12, 98, 3768, by norm_num, by norm_num⟩
private theorem exists_1161 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1161 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 2, 33, by norm_num, by norm_num⟩
private theorem exists_1162 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1162 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 0, 89, 377, by norm_num, by norm_num⟩
private theorem exists_1163 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1163 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 3, 89, 377, by norm_num, by norm_num⟩
private theorem exists_1164 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1164 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 2, 34, by norm_num, by norm_num⟩
private theorem exists_1165 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1165 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 2, 34, by norm_num, by norm_num⟩
private theorem exists_1166 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1166 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 5, 29, 900, by norm_num, by norm_num⟩
private theorem exists_1167 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1167 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨10, 14, 247, 33829, by norm_num, by norm_num⟩
private theorem exists_1168 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1168 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 8, 64, 572, by norm_num, by norm_num⟩
private theorem exists_1169 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1169 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 10, 13, by norm_num, by norm_num⟩
private theorem exists_1170 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1170 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 9, 21, by norm_num, by norm_num⟩
private theorem exists_1171 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1171 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 9, 21, by norm_num, by norm_num⟩
private theorem exists_1172 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1172 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 3, 7, 10, by norm_num, by norm_num⟩
private theorem exists_1173 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1173 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 4, 25, 914, by norm_num, by norm_num⟩
private theorem exists_1174 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1174 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 25, 77, 19476, by norm_num, by norm_num⟩
private theorem exists_1175 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1175 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 15, 268, by norm_num, by norm_num⟩
private theorem exists_1176 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1176 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 13, 223, 1568, by norm_num, by norm_num⟩
private theorem exists_1177 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1177 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 6, 31, by norm_num, by norm_num⟩
private theorem exists_1178 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1178 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 6, 31, by norm_num, by norm_num⟩
private theorem exists_1179 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1179 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 0, 95, 46, by norm_num, by norm_num⟩
private theorem exists_1180 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1180 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 3, 33, by norm_num, by norm_num⟩
private theorem exists_1181 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1181 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 3, 14, 926, by norm_num, by norm_num⟩
private theorem exists_1182 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1182 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 29, 915, by norm_num, by norm_num⟩
private theorem exists_1183 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1183 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 3, 34, by norm_num, by norm_num⟩
private theorem exists_1184 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1184 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 29, by norm_num, by norm_num⟩
private theorem exists_1185 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1185 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 7, 29, by norm_num, by norm_num⟩
private theorem exists_1186 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1186 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 53, 846, by norm_num, by norm_num⟩
private theorem exists_1187 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1187 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 7, 275, by norm_num, by norm_num⟩
private theorem exists_1188 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1188 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 8, 26, by norm_num, by norm_num⟩
private theorem exists_1189 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1189 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 8, 26, by norm_num, by norm_num⟩
private theorem exists_1190 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1190 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 13, 215, 6384, by norm_num, by norm_num⟩
private theorem exists_1191 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1191 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 7, 28, by norm_num, by norm_num⟩
private theorem exists_1192 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1192 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 4, 23, 245, by norm_num, by norm_num⟩
private theorem exists_1193 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1193 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 9, 20, by norm_num, by norm_num⟩
private theorem exists_1194 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1194 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 5, 26, 915, by norm_num, by norm_num⟩
private theorem exists_1195 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1195 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 39, 131, by norm_num, by norm_num⟩
private theorem exists_1196 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1196 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 10, 14, by norm_num, by norm_num⟩
private theorem exists_1197 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1197 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 10, 14, by norm_num, by norm_num⟩
private theorem exists_1198 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1198 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 6, 31, 15, by norm_num, by norm_num⟩
private theorem exists_1199 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1199 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 4, 31, 207, by norm_num, by norm_num⟩
private theorem exists_1200 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 1200 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 4, 7, 269, by norm_num, by norm_num⟩

private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  interval_cases n
  · exact exists_1151
  · exact exists_1152
  · exact exists_1153
  · exact exists_1154
  · exact exists_1155
  · exact exists_1156
  · exact exists_1157
  · exact exists_1158
  · exact exists_1159
  · exact exists_1160
  · exact exists_1161
  · exact exists_1162
  · exact exists_1163
  · exact exists_1164
  · exact exists_1165
  · exact exists_1166
  · exact exists_1167
  · exact exists_1168
  · exact exists_1169
  · exact exists_1170
  · exact exists_1171
  · exact exists_1172
  · exact exists_1173
  · exact exists_1174
  · exact exists_1175
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  interval_cases n
  · exact exists_1176
  · exact exists_1177
  · exact exists_1178
  · exact exists_1179
  · exact exists_1180
  · exact exists_1181
  · exact exists_1182
  · exact exists_1183
  · exact exists_1184
  · exact exists_1185
  · exact exists_1186
  · exact exists_1187
  · exact exists_1188
  · exact exists_1189
  · exact exists_1190
  · exact exists_1191
  · exact exists_1192
  · exact exists_1193
  · exact exists_1194
  · exact exists_1195
  · exact exists_1196
  · exact exists_1197
  · exact exists_1198
  · exact exists_1199
  · exact exists_1200

private theorem of_range (n : ℕ) (hlo : 1051 ≤ n) (hN : n ≤ 1200) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n hlo (Nat.lt_succ_iff.mp h1076)
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact block_1076_1100 n h1076 (Nat.lt_succ_iff.mp h1101)
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n h1101 (Nat.lt_succ_iff.mp h1126)
  rcases Nat.lt_or_ge n 1151 with h1151 | h1151
  · exact block_1126_1150 n h1126 (Nat.lt_succ_iff.mp h1151)
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n h1151 (Nat.lt_succ_iff.mp h1176)
  exact block_1176_1200 n h1176 hN

def H1 : Prop := ∀ n : ℕ, 1050 < n → n ≤ 1200 → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2

def H2 : Prop := ∀ n : ℕ, 1200 < n → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1051 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1200
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
