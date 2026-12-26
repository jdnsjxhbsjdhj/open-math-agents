import OMAReductions.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a262956.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1220 (cases in [1071, 1220]). -/

namespace OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1071 : ∃ x w y : ℕ, 0 < y ∧ (1071 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1071 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1072 : ∃ x w y : ℕ, 0 < y ∧ (1072 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1072 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1073 : ∃ x w y : ℕ, 0 < y ∧ (1073 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1073 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 29, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1074 : ∃ x w y : ℕ, 0 < y ∧ (1074 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1074 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 14, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1075 : ∃ x w y : ℕ, 0 < y ∧ (1075 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1075 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 29, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1076 : ∃ x w y : ℕ, 0 < y ∧ (1076 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1076 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 16, 40, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1077 : ∃ x w y : ℕ, 0 < y ∧ (1077 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1077 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 16, 40, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1078 : ∃ x w y : ℕ, 0 < y ∧ (1078 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1078 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 31, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1079 : ∃ x w y : ℕ, 0 < y ∧ (1079 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1079 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1080 : ∃ x w y : ℕ, 0 < y ∧ (1080 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1080 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1081 : ∃ x w y : ℕ, 0 < y ∧ (1081 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1081 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1082 : ∃ x w y : ℕ, 0 < y ∧ (1082 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1082 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1083 : ∃ x w y : ℕ, 0 < y ∧ (1083 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1083 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 26, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1084 : ∃ x w y : ℕ, 0 < y ∧ (1084 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1084 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 24, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1085 : ∃ x w y : ℕ, 0 < y ∧ (1085 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1085 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 2, 46, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1086 : ∃ x w y : ℕ, 0 < y ∧ (1086 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1086 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 15, 41, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1087 : ∃ x w y : ℕ, 0 < y ∧ (1087 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1087 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 15, 41, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1088 : ∃ x w y : ℕ, 0 < y ∧ (1088 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1088 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 29, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1089 : ∃ x w y : ℕ, 0 < y ∧ (1089 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1089 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 1, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1090 : ∃ x w y : ℕ, 0 < y ∧ (1090 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1090 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1091 : ∃ x w y : ℕ, 0 < y ∧ (1091 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1091 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 33, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1092 : ∃ x w y : ℕ, 0 < y ∧ (1092 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1092 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1093 : ∃ x w y : ℕ, 0 < y ∧ (1093 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1093 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 33, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1094 : ∃ x w y : ℕ, 0 < y ∧ (1094 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1094 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1095 : ∃ x w y : ℕ, 0 < y ∧ (1095 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1095 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1096 : ∃ x w y : ℕ, 0 < y ∧ (1096 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1096 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 33, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1097 : ∃ x w y : ℕ, 0 < y ∧ (1097 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1097 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1098 : ∃ x w y : ℕ, 0 < y ∧ (1098 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1098 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 31, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1099 : ∃ x w y : ℕ, 0 < y ∧ (1099 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1099 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1100 : ∃ x w y : ℕ, 0 < y ∧ (1100 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1100 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 33, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1101 : ∃ x w y : ℕ, 0 < y ∧ (1101 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1101 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 2, 46, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1102 : ∃ x w y : ℕ, 0 < y ∧ (1102 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1102 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1103 : ∃ x w y : ℕ, 0 < y ∧ (1103 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1103 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 20, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1104 : ∃ x w y : ℕ, 0 < y ∧ (1104 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1104 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1105 : ∃ x w y : ℕ, 0 < y ∧ (1105 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1105 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 33, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1106 : ∃ x w y : ℕ, 0 < y ∧ (1106 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1106 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 5, 46, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1107 : ∃ x w y : ℕ, 0 < y ∧ (1107 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1107 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1108 : ∃ x w y : ℕ, 0 < y ∧ (1108 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1108 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 27, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1109 : ∃ x w y : ℕ, 0 < y ∧ (1109 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1109 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1110 : ∃ x w y : ℕ, 0 < y ∧ (1110 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1110 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1111 : ∃ x w y : ℕ, 0 < y ∧ (1111 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1111 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 29, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1112 : ∃ x w y : ℕ, 0 < y ∧ (1112 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1112 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 26, 29, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1113 : ∃ x w y : ℕ, 0 < y ∧ (1113 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1113 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 31, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1114 : ∃ x w y : ℕ, 0 < y ∧ (1114 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1114 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1115 : ∃ x w y : ℕ, 0 < y ∧ (1115 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1115 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1116 : ∃ x w y : ℕ, 0 < y ∧ (1116 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1116 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 9, 45, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1117 : ∃ x w y : ℕ, 0 < y ∧ (1117 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1117 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1118 : ∃ x w y : ℕ, 0 < y ∧ (1118 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1118 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 33, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1119 : ∃ x w y : ℕ, 0 < y ∧ (1119 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1119 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 20, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1120 : ∃ x w y : ℕ, 0 < y ∧ (1120 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1120 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 33, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1121 : ∃ x w y : ℕ, 0 < y ∧ (1121 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1121 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1122 : ∃ x w y : ℕ, 0 < y ∧ (1122 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1122 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 25, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1123 : ∃ x w y : ℕ, 0 < y ∧ (1123 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1123 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 27, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1124 : ∃ x w y : ℕ, 0 < y ∧ (1124 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1124 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 34, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1125 : ∃ x w y : ℕ, 0 < y ∧ (1125 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1125 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1126 : ∃ x w y : ℕ, 0 < y ∧ (1126 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1126 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 33, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1127 : ∃ x w y : ℕ, 0 < y ∧ (1127 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1127 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 26, 29, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1128 : ∃ x w y : ℕ, 0 < y ∧ (1128 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1128 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 15, 42, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1129 : ∃ x w y : ℕ, 0 < y ∧ (1129 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1129 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 14, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1130 : ∃ x w y : ℕ, 0 < y ∧ (1130 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1130 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 7, 46, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1131 : ∃ x w y : ℕ, 0 < y ∧ (1131 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1131 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1132 : ∃ x w y : ℕ, 0 < y ∧ (1132 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1132 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1133 : ∃ x w y : ℕ, 0 < y ∧ (1133 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1133 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 31, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1134 : ∃ x w y : ℕ, 0 < y ∧ (1134 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1134 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1135 : ∃ x w y : ℕ, 0 < y ∧ (1135 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1135 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1136 : ∃ x w y : ℕ, 0 < y ∧ (1136 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1136 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 28, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1137 : ∃ x w y : ℕ, 0 < y ∧ (1137 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1137 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 33, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1138 : ∃ x w y : ℕ, 0 < y ∧ (1138 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1138 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 24, 33, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1139 : ∃ x w y : ℕ, 0 < y ∧ (1139 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1139 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 19, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1140 : ∃ x w y : ℕ, 0 < y ∧ (1140 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1140 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 23, 34, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1141 : ∃ x w y : ℕ, 0 < y ∧ (1141 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1141 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 24, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1142 : ∃ x w y : ℕ, 0 < y ∧ (1142 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1142 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 14, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1143 : ∃ x w y : ℕ, 0 < y ∧ (1143 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1143 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 14, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1144 : ∃ x w y : ℕ, 0 < y ∧ (1144 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1144 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1145 : ∃ x w y : ℕ, 0 < y ∧ (1145 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1145 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 8, 46, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1146 : ∃ x w y : ℕ, 0 < y ∧ (1146 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1146 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 8, 46, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1147 : ∃ x w y : ℕ, 0 < y ∧ (1147 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1147 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 30, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1148 : ∃ x w y : ℕ, 0 < y ∧ (1148 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1148 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 31, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1149 : ∃ x w y : ℕ, 0 < y ∧ (1149 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1149 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 36, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1150 : ∃ x w y : ℕ, 0 < y ∧ (1150 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1150 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 36, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1151 : ∃ x w y : ℕ, 0 < y ∧ (1151 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1151 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1152 : ∃ x w y : ℕ, 0 < y ∧ (1152 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1152 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 31, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1153 : ∃ x w y : ℕ, 0 < y ∧ (1153 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1153 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1154 : ∃ x w y : ℕ, 0 < y ∧ (1154 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1154 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 30, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1155 : ∃ x w y : ℕ, 0 < y ∧ (1155 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1155 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1156 : ∃ x w y : ℕ, 0 < y ∧ (1156 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1156 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 11, 45, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1157 : ∃ x w y : ℕ, 0 < y ∧ (1157 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1157 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1158 : ∃ x w y : ℕ, 0 < y ∧ (1158 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1158 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 34, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1159 : ∃ x w y : ℕ, 0 < y ∧ (1159 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1159 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1160 : ∃ x w y : ℕ, 0 < y ∧ (1160 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1160 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1161 : ∃ x w y : ℕ, 0 < y ∧ (1161 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1161 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 32, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1162 : ∃ x w y : ℕ, 0 < y ∧ (1162 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1162 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1163 : ∃ x w y : ℕ, 0 < y ∧ (1163 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1163 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 34, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1164 : ∃ x w y : ℕ, 0 < y ∧ (1164 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1164 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 29, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1165 : ∃ x w y : ℕ, 0 < y ∧ (1165 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1165 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 27, 29, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1166 : ∃ x w y : ℕ, 0 < y ∧ (1166 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1166 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1167 : ∃ x w y : ℕ, 0 < y ∧ (1167 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1167 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1168 : ∃ x w y : ℕ, 0 < y ∧ (1168 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1168 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 33, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1169 : ∃ x w y : ℕ, 0 < y ∧ (1169 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1169 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 30, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1170 : ∃ x w y : ℕ, 0 < y ∧ (1170 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1170 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 7, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1171 : ∃ x w y : ℕ, 0 < y ∧ (1171 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1171 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1172 : ∃ x w y : ℕ, 0 < y ∧ (1172 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1172 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1173 : ∃ x w y : ℕ, 0 < y ∧ (1173 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1173 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 26, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1174 : ∃ x w y : ℕ, 0 < y ∧ (1174 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1174 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 34, 2, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1175 : ∃ x w y : ℕ, 0 < y ∧ (1175 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1175 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 34, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1176 : ∃ x w y : ℕ, 0 < y ∧ (1176 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1176 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1177 : ∃ x w y : ℕ, 0 < y ∧ (1177 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1177 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1178 : ∃ x w y : ℕ, 0 < y ∧ (1178 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1178 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 34, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1179 : ∃ x w y : ℕ, 0 < y ∧ (1179 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1179 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 12, 45, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1180 : ∃ x w y : ℕ, 0 < y ∧ (1180 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1180 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1181 : ∃ x w y : ℕ, 0 < y ∧ (1181 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1181 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 19, 40, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1182 : ∃ x w y : ℕ, 0 < y ∧ (1182 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1182 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 21, 38, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1183 : ∃ x w y : ℕ, 0 < y ∧ (1183 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1183 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 21, 38, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1184 : ∃ x w y : ℕ, 0 < y ∧ (1184 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1184 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1185 : ∃ x w y : ℕ, 0 < y ∧ (1185 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1185 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 18, 41, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1186 : ∃ x w y : ℕ, 0 < y ∧ (1186 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1186 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 33, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1187 : ∃ x w y : ℕ, 0 < y ∧ (1187 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1187 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1188 : ∃ x w y : ℕ, 0 < y ∧ (1188 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1188 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 22, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1189 : ∃ x w y : ℕ, 0 < y ∧ (1189 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1189 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 6, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1190 : ∃ x w y : ℕ, 0 < y ∧ (1190 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1190 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1191 : ∃ x w y : ℕ, 0 < y ∧ (1191 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1191 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 28, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1192 : ∃ x w y : ℕ, 0 < y ∧ (1192 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1192 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1193 : ∃ x w y : ℕ, 0 < y ∧ (1193 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1193 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 34, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1194 : ∃ x w y : ℕ, 0 < y ∧ (1194 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1194 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 14, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1195 : ∃ x w y : ℕ, 0 < y ∧ (1195 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1195 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1196 : ∃ x w y : ℕ, 0 < y ∧ (1196 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1196 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 32, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1197 : ∃ x w y : ℕ, 0 < y ∧ (1197 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1197 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 19, 40, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1198 : ∃ x w y : ℕ, 0 < y ∧ (1198 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1198 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 21, 38, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1199 : ∃ x w y : ℕ, 0 < y ∧ (1199 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1199 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 23, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1200 : ∃ x w y : ℕ, 0 < y ∧ (1200 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1200 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 24, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1201 : ∃ x w y : ℕ, 0 < y ∧ (1201 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1201 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1202 : ∃ x w y : ℕ, 0 < y ∧ (1202 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1202 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 16, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1203 : ∃ x w y : ℕ, 0 < y ∧ (1203 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1203 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 16, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1204 : ∃ x w y : ℕ, 0 < y ∧ (1204 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1204 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1205 : ∃ x w y : ℕ, 0 < y ∧ (1205 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1205 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 26, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1206 : ∃ x w y : ℕ, 0 < y ∧ (1206 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1206 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 35, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1207 : ∃ x w y : ℕ, 0 < y ∧ (1207 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1207 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 24, 35, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1208 : ∃ x w y : ℕ, 0 < y ∧ (1208 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1208 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 34, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1209 : ∃ x w y : ℕ, 0 < y ∧ (1209 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1209 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1210 : ∃ x w y : ℕ, 0 < y ∧ (1210 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1210 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 33, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1211 : ∃ x w y : ℕ, 0 < y ∧ (1211 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1211 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1212 : ∃ x w y : ℕ, 0 < y ∧ (1212 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1212 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 6, 48, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1213 : ∃ x w y : ℕ, 0 < y ∧ (1213 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1213 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 6, 48, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1214 : ∃ x w y : ℕ, 0 < y ∧ (1214 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1214 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1215 : ∃ x w y : ℕ, 0 < y ∧ (1215 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1215 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 15, 44, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1216 : ∃ x w y : ℕ, 0 < y ∧ (1216 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1216 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 15, 44, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1217 : ∃ x w y : ℕ, 0 < y ∧ (1217 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1217 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 34, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1218 : ∃ x w y : ℕ, 0 < y ∧ (1218 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1218 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 16, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1219 : ∃ x w y : ℕ, 0 < y ∧ (1219 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1219 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1220 : ∃ x w y : ℕ, 0 < y ∧ (1220 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1220 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 34, by norm_num, Or.inl (by norm_num)⟩

private theorem block_1071_1095 (n : ℕ) (hlo : 1071 ≤ n) (hhi : n ≤ 1095) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_1071
  · exact exists_1072
  · exact exists_1073
  · exact exists_1074
  · exact exists_1075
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
private theorem block_1096_1120 (n : ℕ) (hlo : 1096 ≤ n) (hhi : n ≤ 1120) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_1096
  · exact exists_1097
  · exact exists_1098
  · exact exists_1099
  · exact exists_1100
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
private theorem block_1121_1145 (n : ℕ) (hlo : 1121 ≤ n) (hhi : n ≤ 1145) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_1121
  · exact exists_1122
  · exact exists_1123
  · exact exists_1124
  · exact exists_1125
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
private theorem block_1146_1170 (n : ℕ) (hlo : 1146 ≤ n) (hhi : n ≤ 1170) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150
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
private theorem block_1171_1195 (n : ℕ) (hlo : 1171 ≤ n) (hhi : n ≤ 1195) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_1171
  · exact exists_1172
  · exact exists_1173
  · exact exists_1174
  · exact exists_1175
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
private theorem block_1196_1220 (n : ℕ) (hlo : 1196 ≤ n) (hhi : n ≤ 1220) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_1196
  · exact exists_1197
  · exact exists_1198
  · exact exists_1199
  · exact exists_1200
  · exact exists_1201
  · exact exists_1202
  · exact exists_1203
  · exact exists_1204
  · exact exists_1205
  · exact exists_1206
  · exact exists_1207
  · exact exists_1208
  · exact exists_1209
  · exact exists_1210
  · exact exists_1211
  · exact exists_1212
  · exact exists_1213
  · exact exists_1214
  · exact exists_1215
  · exact exists_1216
  · exact exists_1217
  · exact exists_1218
  · exact exists_1219
  · exact exists_1220

private theorem of_range (n : ℕ) (hlo : 1071 ≤ n) (hN : n ≤ 1220) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  rcases Nat.lt_or_ge n 1096 with h1096 | h1096
  · exact block_1071_1095 n hlo (Nat.lt_succ_iff.mp h1096) h0
  rcases Nat.lt_or_ge n 1121 with h1121 | h1121
  · exact block_1096_1120 n h1096 (Nat.lt_succ_iff.mp h1121) h0
  rcases Nat.lt_or_ge n 1146 with h1146 | h1146
  · exact block_1121_1145 n h1121 (Nat.lt_succ_iff.mp h1146) h0
  rcases Nat.lt_or_ge n 1171 with h1171 | h1171
  · exact block_1146_1170 n h1146 (Nat.lt_succ_iff.mp h1171) h0
  rcases Nat.lt_or_ge n 1196 with h1196 | h1196
  · exact block_1171_1195 n h1171 (Nat.lt_succ_iff.mp h1196) h0
  exact block_1196_1220 n h1196 hN h0

def H1 : Prop := ∀ n : ℕ, 1070 < n → n ≤ 1220 → 0 < n → ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2)

def H2 : Prop := ∀ n : ℕ, 1220 < n → 0 < n → ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1071 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1220
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
