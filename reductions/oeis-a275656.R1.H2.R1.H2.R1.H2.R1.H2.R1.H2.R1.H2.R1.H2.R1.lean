import OMAReductions.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275656.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1250 (cases in [1101, 1250]). -/

namespace OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1101 (h0 : 0 < 1101) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1101 :=
  ⟨0, 2, 14, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 (h0 : 0 < 1102) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1102 :=
  ⟨0, 2, 16, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 (h0 : 0 < 1103) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1103 :=
  ⟨0, 2, 3, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 (h0 : 0 < 1104) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1104 :=
  ⟨1, 1, 7, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 (h0 : 0 < 1105) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1105 :=
  ⟨0, 4, 8, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 (h0 : 0 < 1106) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1106 :=
  ⟨0, 0, 4, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 (h0 : 0 < 1107) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1107 :=
  ⟨0, 1, 4, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 (h0 : 0 < 1108) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1108 :=
  ⟨0, 3, 3, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 (h0 : 0 < 1109) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1109 :=
  ⟨0, 0, 18, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 (h0 : 0 < 1110) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1110 :=
  ⟨0, 0, 22, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 (h0 : 0 < 1111) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1111 :=
  ⟨0, 1, 22, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 (h0 : 0 < 1112) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1112 :=
  ⟨1, 0, 9, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 (h0 : 0 < 1113) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1113 :=
  ⟨0, 2, 18, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 (h0 : 0 < 1114) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1114 :=
  ⟨0, 2, 22, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 (h0 : 0 < 1115) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1115 :=
  ⟨0, 0, 5, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 (h0 : 0 < 1116) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1116 :=
  ⟨0, 1, 5, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 (h0 : 0 < 1117) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1117 :=
  ⟨1, 1, 11, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 (h0 : 0 < 1118) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1118 :=
  ⟨0, 0, 21, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 (h0 : 0 < 1119) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1119 :=
  ⟨0, 1, 21, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 (h0 : 0 < 1120) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1120 :=
  ⟨2, 1, 2, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 (h0 : 0 < 1121) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1121 :=
  ⟨0, 12, 20, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 (h0 : 0 < 1122) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1122 :=
  ⟨0, 2, 21, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 (h0 : 0 < 1123) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1123 :=
  ⟨0, 5, 16, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 (h0 : 0 < 1124) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1124 :=
  ⟨0, 3, 5, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 (h0 : 0 < 1125) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1125 :=
  ⟨0, 0, 10, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 (h0 : 0 < 1126) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1126 :=
  ⟨0, 0, 6, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 (h0 : 0 < 1127) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1127 :=
  ⟨0, 1, 6, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 (h0 : 0 < 1128) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1128 :=
  ⟨1, 0, 5, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 (h0 : 0 < 1129) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1129 :=
  ⟨0, 2, 10, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 (h0 : 0 < 1130) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1130 :=
  ⟨0, 0, 20, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 (h0 : 0 < 1131) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1131 :=
  ⟨0, 0, 13, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 (h0 : 0 < 1132) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1132 :=
  ⟨0, 1, 13, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 (h0 : 0 < 1133) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1133 :=
  ⟨0, 6, 14, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 (h0 : 0 < 1134) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1134 :=
  ⟨0, 2, 20, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 (h0 : 0 < 1135) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1135 :=
  ⟨0, 2, 13, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 (h0 : 0 < 1136) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1136 :=
  ⟨1, 3, 7, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 (h0 : 0 < 1137) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1137 :=
  ⟨1, 1, 10, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 (h0 : 0 < 1138) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1138 :=
  ⟨0, 7, 8, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 (h0 : 0 < 1139) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1139 :=
  ⟨0, 0, 7, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 (h0 : 0 < 1140) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1140 :=
  ⟨0, 1, 7, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 (h0 : 0 < 1141) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1141 :=
  ⟨0, 4, 10, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 (h0 : 0 < 1142) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1142 :=
  ⟨0, 4, 6, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 (h0 : 0 < 1143) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1143 :=
  ⟨0, 2, 7, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 (h0 : 0 < 1144) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1144 :=
  ⟨1, 2, 5, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 (h0 : 0 < 1145) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1145 :=
  ⟨0, 6, 18, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 (h0 : 0 < 1146) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1146 :=
  ⟨0, 0, 11, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 (h0 : 0 < 1147) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1147 :=
  ⟨0, 1, 11, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 (h0 : 0 < 1148) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1148 :=
  ⟨0, 3, 7, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 (h0 : 0 < 1149) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1149 :=
  ⟨1, 0, 14, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 (h0 : 0 < 1150) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1150 :=
  ⟨0, 2, 11, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 (h0 : 0 < 1151) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1151 :=
  ⟨0, 5, 6, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 (h0 : 0 < 1152) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1152 :=
  ⟨3, 0, 1, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 (h0 : 0 < 1153) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1153 :=
  ⟨0, 0, 24, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 (h0 : 0 < 1154) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1154 :=
  ⟨0, 0, 8, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 (h0 : 0 < 1155) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1155 :=
  ⟨0, 0, 23, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 (h0 : 0 < 1156) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1156 :=
  ⟨0, 1, 23, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 (h0 : 0 < 1157) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1157 :=
  ⟨0, 0, 0, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 (h0 : 0 < 1158) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1158 :=
  ⟨0, 0, 1, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 (h0 : 0 < 1159) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1159 :=
  ⟨0, 1, 1, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 (h0 : 0 < 1160) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1160 :=
  ⟨1, 0, 0, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 (h0 : 0 < 1161) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1161 :=
  ⟨0, 0, 2, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 (h0 : 0 < 1162) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1162 :=
  ⟨0, 1, 2, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 (h0 : 0 < 1163) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1163 :=
  ⟨0, 3, 8, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 (h0 : 0 < 1164) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1164 :=
  ⟨0, 3, 23, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 (h0 : 0 < 1165) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1165 :=
  ⟨0, 2, 2, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 (h0 : 0 < 1166) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1166 :=
  ⟨0, 0, 3, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 (h0 : 0 < 1167) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1167 :=
  ⟨0, 1, 3, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 (h0 : 0 < 1168) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1168 :=
  ⟨1, 1, 1, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 (h0 : 0 < 1169) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1169 :=
  ⟨0, 0, 12, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 (h0 : 0 < 1170) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1170 :=
  ⟨0, 1, 12, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 (h0 : 0 < 1171) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1171 :=
  ⟨0, 0, 9, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 (h0 : 0 < 1172) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1172 :=
  ⟨0, 1, 9, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 (h0 : 0 < 1173) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1173 :=
  ⟨0, 0, 4, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 (h0 : 0 < 1174) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1174 :=
  ⟨0, 1, 4, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 (h0 : 0 < 1175) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1175 :=
  ⟨0, 2, 9, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 (h0 : 0 < 1176) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1176 :=
  ⟨1, 0, 2, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 (h0 : 0 < 1177) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1177 :=
  ⟨0, 2, 4, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 (h0 : 0 < 1178) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1178 :=
  ⟨0, 3, 12, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 (h0 : 0 < 1179) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1179 :=
  ⟨0, 5, 8, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 (h0 : 0 < 1180) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1180 :=
  ⟨0, 3, 9, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 (h0 : 0 < 1181) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1181 :=
  ⟨1, 9, 9, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 (h0 : 0 < 1182) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1182 :=
  ⟨0, 0, 5, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 (h0 : 0 < 1183) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1183 :=
  ⟨0, 1, 5, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 (h0 : 0 < 1184) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1184 :=
  ⟨2, 0, 3, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 (h0 : 0 < 1185) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1185 :=
  ⟨0, 0, 20, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 (h0 : 0 < 1186) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1186 :=
  ⟨0, 1, 20, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 (h0 : 0 < 1187) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1187 :=
  ⟨0, 0, 15, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 (h0 : 0 < 1188) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1188 :=
  ⟨0, 1, 15, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 (h0 : 0 < 1189) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1189 :=
  ⟨0, 2, 20, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 (h0 : 0 < 1190) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1190 :=
  ⟨0, 0, 10, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 (h0 : 0 < 1191) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1191 :=
  ⟨0, 1, 10, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 (h0 : 0 < 1192) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1192 :=
  ⟨1, 1, 10, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 (h0 : 0 < 1193) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1193 :=
  ⟨0, 0, 6, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 (h0 : 0 < 1194) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1194 :=
  ⟨0, 0, 13, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 (h0 : 0 < 1195) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1195 :=
  ⟨0, 1, 13, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 (h0 : 0 < 1196) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1196 :=
  ⟨0, 3, 15, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 (h0 : 0 < 1197) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1197 :=
  ⟨0, 2, 6, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 (h0 : 0 < 1198) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1198 :=
  ⟨0, 2, 13, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 (h0 : 0 < 1199) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1199 :=
  ⟨0, 3, 10, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 (h0 : 0 < 1200) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1200 :=
  ⟨1, 1, 3, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 (h0 : 0 < 1201) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1201 :=
  ⟨0, 4, 20, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 (h0 : 0 < 1202) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1202 :=
  ⟨0, 0, 24, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 (h0 : 0 < 1203) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1203 :=
  ⟨0, 0, 19, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 (h0 : 0 < 1204) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1204 :=
  ⟨0, 1, 19, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 (h0 : 0 < 1205) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1205 :=
  ⟨0, 6, 12, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 (h0 : 0 < 1206) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1206 :=
  ⟨0, 0, 7, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 (h0 : 0 < 1207) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1207 :=
  ⟨0, 1, 7, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 (h0 : 0 < 1208) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1208 :=
  ⟨1, 3, 6, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 (h0 : 0 < 1209) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1209 :=
  ⟨0, 4, 6, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 (h0 : 0 < 1210) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1210 :=
  ⟨0, 2, 7, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 (h0 : 0 < 1211) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1211 :=
  ⟨0, 0, 11, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 (h0 : 0 < 1212) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1212 :=
  ⟨0, 1, 11, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 (h0 : 0 < 1213) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1213 :=
  ⟨1, 1, 13, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 (h0 : 0 < 1214) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1214 :=
  ⟨0, 0, 22, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 (h0 : 0 < 1215) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1215 :=
  ⟨0, 1, 22, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 (h0 : 0 < 1216) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1216 :=
  ⟨2, 1, 5, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 (h0 : 0 < 1217) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1217 :=
  ⟨0, 8, 24, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 (h0 : 0 < 1218) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1218 :=
  ⟨0, 0, 16, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 (h0 : 0 < 1219) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1219 :=
  ⟨0, 1, 16, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 (h0 : 0 < 1220) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1220 :=
  ⟨0, 3, 11, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 (h0 : 0 < 1221) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1221 :=
  ⟨0, 0, 8, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 (h0 : 0 < 1222) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1222 :=
  ⟨0, 1, 8, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 (h0 : 0 < 1223) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1223 :=
  ⟨0, 3, 22, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 (h0 : 0 < 1224) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1224 :=
  ⟨1, 0, 4, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 (h0 : 0 < 1225) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1225 :=
  ⟨0, 0, 18, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1226 (h0 : 0 < 1226) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1226 :=
  ⟨0, 0, 0, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 (h0 : 0 < 1227) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1227 :=
  ⟨0, 0, 1, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 (h0 : 0 < 1228) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1228 :=
  ⟨0, 1, 1, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 (h0 : 0 < 1229) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1229 :=
  ⟨0, 2, 18, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 (h0 : 0 < 1230) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1230 :=
  ⟨0, 0, 2, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 (h0 : 0 < 1231) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1231 :=
  ⟨0, 1, 2, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 (h0 : 0 < 1232) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1232 :=
  ⟨1, 1, 9, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 (h0 : 0 < 1233) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1233 :=
  ⟨0, 8, 12, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 (h0 : 0 < 1234) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1234 :=
  ⟨0, 0, 12, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 (h0 : 0 < 1235) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1235 :=
  ⟨0, 0, 3, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 (h0 : 0 < 1236) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1236 :=
  ⟨0, 1, 3, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 (h0 : 0 < 1237) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1237 :=
  ⟨0, 4, 8, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 (h0 : 0 < 1238) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1238 :=
  ⟨0, 0, 9, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 (h0 : 0 < 1239) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1239 :=
  ⟨0, 1, 9, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 (h0 : 0 < 1240) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1240 :=
  ⟨1, 2, 4, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 (h0 : 0 < 1241) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1241 :=
  ⟨0, 4, 18, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 (h0 : 0 < 1242) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1242 :=
  ⟨0, 0, 4, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 (h0 : 0 < 1243) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1243 :=
  ⟨0, 1, 4, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 (h0 : 0 < 1244) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1244 :=
  ⟨0, 3, 3, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 (h0 : 0 < 1245) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1245 :=
  ⟨1, 0, 2, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 (h0 : 0 < 1246) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1246 :=
  ⟨0, 2, 4, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 (h0 : 0 < 1247) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1247 :=
  ⟨0, 3, 9, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 (h0 : 0 < 1248) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1248 :=
  ⟨2, 2, 3, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 (h0 : 0 < 1249) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1249 :=
  ⟨0, 8, 20, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 (h0 : 0 < 1250) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1250 :=
  ⟨0, 0, 15, 32, by norm_num, by norm_num, by norm_num⟩

private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
  · exact exists_1201 h0
  · exact exists_1202 h0
  · exact exists_1203 h0
  · exact exists_1204 h0
  · exact exists_1205 h0
  · exact exists_1206 h0
  · exact exists_1207 h0
  · exact exists_1208 h0
  · exact exists_1209 h0
  · exact exists_1210 h0
  · exact exists_1211 h0
  · exact exists_1212 h0
  · exact exists_1213 h0
  · exact exists_1214 h0
  · exact exists_1215 h0
  · exact exists_1216 h0
  · exact exists_1217 h0
  · exact exists_1218 h0
  · exact exists_1219 h0
  · exact exists_1220 h0
  · exact exists_1221 h0
  · exact exists_1222 h0
  · exact exists_1223 h0
  · exact exists_1224 h0
  · exact exists_1225 h0
private theorem block_1226_1250 (n : ℕ) (hlo : 1226 ≤ n) (hhi : n ≤ 1250) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
  · exact exists_1226 h0
  · exact exists_1227 h0
  · exact exists_1228 h0
  · exact exists_1229 h0
  · exact exists_1230 h0
  · exact exists_1231 h0
  · exact exists_1232 h0
  · exact exists_1233 h0
  · exact exists_1234 h0
  · exact exists_1235 h0
  · exact exists_1236 h0
  · exact exists_1237 h0
  · exact exists_1238 h0
  · exact exists_1239 h0
  · exact exists_1240 h0
  · exact exists_1241 h0
  · exact exists_1242 h0
  · exact exists_1243 h0
  · exact exists_1244 h0
  · exact exists_1245 h0
  · exact exists_1246 h0
  · exact exists_1247 h0
  · exact exists_1248 h0
  · exact exists_1249 h0
  · exact exists_1250 h0

private theorem of_range (n : ℕ) (hlo : 1101 ≤ n) (hN : n ≤ 1250) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n hlo (Nat.lt_succ_iff.mp h1126) h0
  rcases Nat.lt_or_ge n 1151 with h1151 | h1151
  · exact block_1126_1150 n h1126 (Nat.lt_succ_iff.mp h1151) h0
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n h1151 (Nat.lt_succ_iff.mp h1176) h0
  rcases Nat.lt_or_ge n 1201 with h1201 | h1201
  · exact block_1176_1200 n h1176 (Nat.lt_succ_iff.mp h1201) h0
  rcases Nat.lt_or_ge n 1226 with h1226 | h1226
  · exact block_1201_1225 n h1201 (Nat.lt_succ_iff.mp h1226) h0
  exact block_1226_1250 n h1226 hN h0

def H1 : Prop := ∀ n : ℕ, 1100 < n → n ≤ 1250 → 0 < n → ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 1250 < n → 0 < n → ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1101 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1250
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
