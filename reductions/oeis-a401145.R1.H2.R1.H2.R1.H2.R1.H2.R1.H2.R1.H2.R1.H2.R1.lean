import OMAReductions.R_oeis_a401145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401145.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1250 (cases in [1101, 1250]). -/

namespace OMA.R_oeis_a401145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1101 (he : Even 1101) (h1 : ¬ Nat.Prime (2 * 1101 - 1)) (h2 : ¬ Nat.Prime (3 * 1101 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1101 ∧ Nat.Prime (1101 + a * (1101 - a)) :=
  absurd he (by decide)
private theorem exists_1102 (he : Even 1102) (h1 : ¬ Nat.Prime (2 * 1102 - 1)) (h2 : ¬ Nat.Prime (3 * 1102 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1102 ∧ Nat.Prime (1102 + a * (1102 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1103 (he : Even 1103) (h1 : ¬ Nat.Prime (2 * 1103 - 1)) (h2 : ¬ Nat.Prime (3 * 1103 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1103 ∧ Nat.Prime (1103 + a * (1103 - a)) :=
  absurd he (by decide)
private theorem exists_1104 (he : Even 1104) (h1 : ¬ Nat.Prime (2 * 1104 - 1)) (h2 : ¬ Nat.Prime (3 * 1104 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1104 ∧ Nat.Prime (1104 + a * (1104 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1105 (he : Even 1105) (h1 : ¬ Nat.Prime (2 * 1105 - 1)) (h2 : ¬ Nat.Prime (3 * 1105 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1105 ∧ Nat.Prime (1105 + a * (1105 - a)) :=
  absurd he (by decide)
private theorem exists_1106 (he : Even 1106) (h1 : ¬ Nat.Prime (2 * 1106 - 1)) (h2 : ¬ Nat.Prime (3 * 1106 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1106 ∧ Nat.Prime (1106 + a * (1106 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 (he : Even 1107) (h1 : ¬ Nat.Prime (2 * 1107 - 1)) (h2 : ¬ Nat.Prime (3 * 1107 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1107 ∧ Nat.Prime (1107 + a * (1107 - a)) :=
  absurd he (by decide)
private theorem exists_1108 (he : Even 1108) (h1 : ¬ Nat.Prime (2 * 1108 - 1)) (h2 : ¬ Nat.Prime (3 * 1108 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1108 ∧ Nat.Prime (1108 + a * (1108 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 (he : Even 1109) (h1 : ¬ Nat.Prime (2 * 1109 - 1)) (h2 : ¬ Nat.Prime (3 * 1109 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1109 ∧ Nat.Prime (1109 + a * (1109 - a)) :=
  absurd he (by decide)
private theorem exists_1110 (he : Even 1110) (h1 : ¬ Nat.Prime (2 * 1110 - 1)) (h2 : ¬ Nat.Prime (3 * 1110 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1110 ∧ Nat.Prime (1110 + a * (1110 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 (he : Even 1111) (h1 : ¬ Nat.Prime (2 * 1111 - 1)) (h2 : ¬ Nat.Prime (3 * 1111 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1111 ∧ Nat.Prime (1111 + a * (1111 - a)) :=
  absurd he (by decide)
private theorem exists_1112 (he : Even 1112) (h1 : ¬ Nat.Prime (2 * 1112 - 1)) (h2 : ¬ Nat.Prime (3 * 1112 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1112 ∧ Nat.Prime (1112 + a * (1112 - a)) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 (he : Even 1113) (h1 : ¬ Nat.Prime (2 * 1113 - 1)) (h2 : ¬ Nat.Prime (3 * 1113 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1113 ∧ Nat.Prime (1113 + a * (1113 - a)) :=
  absurd he (by decide)
private theorem exists_1114 (he : Even 1114) (h1 : ¬ Nat.Prime (2 * 1114 - 1)) (h2 : ¬ Nat.Prime (3 * 1114 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1114 ∧ Nat.Prime (1114 + a * (1114 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 (he : Even 1115) (h1 : ¬ Nat.Prime (2 * 1115 - 1)) (h2 : ¬ Nat.Prime (3 * 1115 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1115 ∧ Nat.Prime (1115 + a * (1115 - a)) :=
  absurd he (by decide)
private theorem exists_1116 (he : Even 1116) (h1 : ¬ Nat.Prime (2 * 1116 - 1)) (h2 : ¬ Nat.Prime (3 * 1116 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1116 ∧ Nat.Prime (1116 + a * (1116 - a)) :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 (he : Even 1117) (h1 : ¬ Nat.Prime (2 * 1117 - 1)) (h2 : ¬ Nat.Prime (3 * 1117 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1117 ∧ Nat.Prime (1117 + a * (1117 - a)) :=
  absurd he (by decide)
private theorem exists_1118 (he : Even 1118) (h1 : ¬ Nat.Prime (2 * 1118 - 1)) (h2 : ¬ Nat.Prime (3 * 1118 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1118 ∧ Nat.Prime (1118 + a * (1118 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 (he : Even 1119) (h1 : ¬ Nat.Prime (2 * 1119 - 1)) (h2 : ¬ Nat.Prime (3 * 1119 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1119 ∧ Nat.Prime (1119 + a * (1119 - a)) :=
  absurd he (by decide)
private theorem exists_1120 (he : Even 1120) (h1 : ¬ Nat.Prime (2 * 1120 - 1)) (h2 : ¬ Nat.Prime (3 * 1120 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1120 ∧ Nat.Prime (1120 + a * (1120 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1121 (he : Even 1121) (h1 : ¬ Nat.Prime (2 * 1121 - 1)) (h2 : ¬ Nat.Prime (3 * 1121 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1121 ∧ Nat.Prime (1121 + a * (1121 - a)) :=
  absurd he (by decide)
private theorem exists_1122 (he : Even 1122) (h1 : ¬ Nat.Prime (2 * 1122 - 1)) (h2 : ¬ Nat.Prime (3 * 1122 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1122 ∧ Nat.Prime (1122 + a * (1122 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1123 (he : Even 1123) (h1 : ¬ Nat.Prime (2 * 1123 - 1)) (h2 : ¬ Nat.Prime (3 * 1123 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1123 ∧ Nat.Prime (1123 + a * (1123 - a)) :=
  absurd he (by decide)
private theorem exists_1124 (he : Even 1124) (h1 : ¬ Nat.Prime (2 * 1124 - 1)) (h2 : ¬ Nat.Prime (3 * 1124 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1124 ∧ Nat.Prime (1124 + a * (1124 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 (he : Even 1125) (h1 : ¬ Nat.Prime (2 * 1125 - 1)) (h2 : ¬ Nat.Prime (3 * 1125 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1125 ∧ Nat.Prime (1125 + a * (1125 - a)) :=
  absurd he (by decide)
private theorem exists_1126 (he : Even 1126) (h1 : ¬ Nat.Prime (2 * 1126 - 1)) (h2 : ¬ Nat.Prime (3 * 1126 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1126 ∧ Nat.Prime (1126 + a * (1126 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1127 (he : Even 1127) (h1 : ¬ Nat.Prime (2 * 1127 - 1)) (h2 : ¬ Nat.Prime (3 * 1127 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1127 ∧ Nat.Prime (1127 + a * (1127 - a)) :=
  absurd he (by decide)
private theorem exists_1128 (he : Even 1128) (h1 : ¬ Nat.Prime (2 * 1128 - 1)) (h2 : ¬ Nat.Prime (3 * 1128 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1128 ∧ Nat.Prime (1128 + a * (1128 - a)) :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 (he : Even 1129) (h1 : ¬ Nat.Prime (2 * 1129 - 1)) (h2 : ¬ Nat.Prime (3 * 1129 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1129 ∧ Nat.Prime (1129 + a * (1129 - a)) :=
  absurd he (by decide)
private theorem exists_1130 (he : Even 1130) (h1 : ¬ Nat.Prime (2 * 1130 - 1)) (h2 : ¬ Nat.Prime (3 * 1130 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1130 ∧ Nat.Prime (1130 + a * (1130 - a)) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 (he : Even 1131) (h1 : ¬ Nat.Prime (2 * 1131 - 1)) (h2 : ¬ Nat.Prime (3 * 1131 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1131 ∧ Nat.Prime (1131 + a * (1131 - a)) :=
  absurd he (by decide)
private theorem exists_1132 (he : Even 1132) (h1 : ¬ Nat.Prime (2 * 1132 - 1)) (h2 : ¬ Nat.Prime (3 * 1132 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1132 ∧ Nat.Prime (1132 + a * (1132 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 (he : Even 1133) (h1 : ¬ Nat.Prime (2 * 1133 - 1)) (h2 : ¬ Nat.Prime (3 * 1133 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1133 ∧ Nat.Prime (1133 + a * (1133 - a)) :=
  absurd he (by decide)
private theorem exists_1134 (he : Even 1134) (h1 : ¬ Nat.Prime (2 * 1134 - 1)) (h2 : ¬ Nat.Prime (3 * 1134 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1134 ∧ Nat.Prime (1134 + a * (1134 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1135 (he : Even 1135) (h1 : ¬ Nat.Prime (2 * 1135 - 1)) (h2 : ¬ Nat.Prime (3 * 1135 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1135 ∧ Nat.Prime (1135 + a * (1135 - a)) :=
  absurd he (by decide)
private theorem exists_1136 (he : Even 1136) (h1 : ¬ Nat.Prime (2 * 1136 - 1)) (h2 : ¬ Nat.Prime (3 * 1136 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1136 ∧ Nat.Prime (1136 + a * (1136 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 (he : Even 1137) (h1 : ¬ Nat.Prime (2 * 1137 - 1)) (h2 : ¬ Nat.Prime (3 * 1137 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1137 ∧ Nat.Prime (1137 + a * (1137 - a)) :=
  absurd he (by decide)
private theorem exists_1138 (he : Even 1138) (h1 : ¬ Nat.Prime (2 * 1138 - 1)) (h2 : ¬ Nat.Prime (3 * 1138 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1138 ∧ Nat.Prime (1138 + a * (1138 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 (he : Even 1139) (h1 : ¬ Nat.Prime (2 * 1139 - 1)) (h2 : ¬ Nat.Prime (3 * 1139 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1139 ∧ Nat.Prime (1139 + a * (1139 - a)) :=
  absurd he (by decide)
private theorem exists_1140 (he : Even 1140) (h1 : ¬ Nat.Prime (2 * 1140 - 1)) (h2 : ¬ Nat.Prime (3 * 1140 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1140 ∧ Nat.Prime (1140 + a * (1140 - a)) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 (he : Even 1141) (h1 : ¬ Nat.Prime (2 * 1141 - 1)) (h2 : ¬ Nat.Prime (3 * 1141 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1141 ∧ Nat.Prime (1141 + a * (1141 - a)) :=
  absurd he (by decide)
private theorem exists_1142 (he : Even 1142) (h1 : ¬ Nat.Prime (2 * 1142 - 1)) (h2 : ¬ Nat.Prime (3 * 1142 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1142 ∧ Nat.Prime (1142 + a * (1142 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 (he : Even 1143) (h1 : ¬ Nat.Prime (2 * 1143 - 1)) (h2 : ¬ Nat.Prime (3 * 1143 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1143 ∧ Nat.Prime (1143 + a * (1143 - a)) :=
  absurd he (by decide)
private theorem exists_1144 (he : Even 1144) (h1 : ¬ Nat.Prime (2 * 1144 - 1)) (h2 : ¬ Nat.Prime (3 * 1144 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1144 ∧ Nat.Prime (1144 + a * (1144 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1145 (he : Even 1145) (h1 : ¬ Nat.Prime (2 * 1145 - 1)) (h2 : ¬ Nat.Prime (3 * 1145 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1145 ∧ Nat.Prime (1145 + a * (1145 - a)) :=
  absurd he (by decide)
private theorem exists_1146 (he : Even 1146) (h1 : ¬ Nat.Prime (2 * 1146 - 1)) (h2 : ¬ Nat.Prime (3 * 1146 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1146 ∧ Nat.Prime (1146 + a * (1146 - a)) :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 (he : Even 1147) (h1 : ¬ Nat.Prime (2 * 1147 - 1)) (h2 : ¬ Nat.Prime (3 * 1147 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1147 ∧ Nat.Prime (1147 + a * (1147 - a)) :=
  absurd he (by decide)
private theorem exists_1148 (he : Even 1148) (h1 : ¬ Nat.Prime (2 * 1148 - 1)) (h2 : ¬ Nat.Prime (3 * 1148 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1148 ∧ Nat.Prime (1148 + a * (1148 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 (he : Even 1149) (h1 : ¬ Nat.Prime (2 * 1149 - 1)) (h2 : ¬ Nat.Prime (3 * 1149 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1149 ∧ Nat.Prime (1149 + a * (1149 - a)) :=
  absurd he (by decide)
private theorem exists_1150 (he : Even 1150) (h1 : ¬ Nat.Prime (2 * 1150 - 1)) (h2 : ¬ Nat.Prime (3 * 1150 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1150 ∧ Nat.Prime (1150 + a * (1150 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 (he : Even 1151) (h1 : ¬ Nat.Prime (2 * 1151 - 1)) (h2 : ¬ Nat.Prime (3 * 1151 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1151 ∧ Nat.Prime (1151 + a * (1151 - a)) :=
  absurd he (by decide)
private theorem exists_1152 (he : Even 1152) (h1 : ¬ Nat.Prime (2 * 1152 - 1)) (h2 : ¬ Nat.Prime (3 * 1152 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1152 ∧ Nat.Prime (1152 + a * (1152 - a)) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 (he : Even 1153) (h1 : ¬ Nat.Prime (2 * 1153 - 1)) (h2 : ¬ Nat.Prime (3 * 1153 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1153 ∧ Nat.Prime (1153 + a * (1153 - a)) :=
  absurd he (by decide)
private theorem exists_1154 (he : Even 1154) (h1 : ¬ Nat.Prime (2 * 1154 - 1)) (h2 : ¬ Nat.Prime (3 * 1154 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1154 ∧ Nat.Prime (1154 + a * (1154 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 (he : Even 1155) (h1 : ¬ Nat.Prime (2 * 1155 - 1)) (h2 : ¬ Nat.Prime (3 * 1155 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1155 ∧ Nat.Prime (1155 + a * (1155 - a)) :=
  absurd he (by decide)
private theorem exists_1156 (he : Even 1156) (h1 : ¬ Nat.Prime (2 * 1156 - 1)) (h2 : ¬ Nat.Prime (3 * 1156 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1156 ∧ Nat.Prime (1156 + a * (1156 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1157 (he : Even 1157) (h1 : ¬ Nat.Prime (2 * 1157 - 1)) (h2 : ¬ Nat.Prime (3 * 1157 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1157 ∧ Nat.Prime (1157 + a * (1157 - a)) :=
  absurd he (by decide)
private theorem exists_1158 (he : Even 1158) (h1 : ¬ Nat.Prime (2 * 1158 - 1)) (h2 : ¬ Nat.Prime (3 * 1158 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1158 ∧ Nat.Prime (1158 + a * (1158 - a)) :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 (he : Even 1159) (h1 : ¬ Nat.Prime (2 * 1159 - 1)) (h2 : ¬ Nat.Prime (3 * 1159 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1159 ∧ Nat.Prime (1159 + a * (1159 - a)) :=
  absurd he (by decide)
private theorem exists_1160 (he : Even 1160) (h1 : ¬ Nat.Prime (2 * 1160 - 1)) (h2 : ¬ Nat.Prime (3 * 1160 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1160 ∧ Nat.Prime (1160 + a * (1160 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 (he : Even 1161) (h1 : ¬ Nat.Prime (2 * 1161 - 1)) (h2 : ¬ Nat.Prime (3 * 1161 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1161 ∧ Nat.Prime (1161 + a * (1161 - a)) :=
  absurd he (by decide)
private theorem exists_1162 (he : Even 1162) (h1 : ¬ Nat.Prime (2 * 1162 - 1)) (h2 : ¬ Nat.Prime (3 * 1162 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1162 ∧ Nat.Prime (1162 + a * (1162 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 (he : Even 1163) (h1 : ¬ Nat.Prime (2 * 1163 - 1)) (h2 : ¬ Nat.Prime (3 * 1163 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1163 ∧ Nat.Prime (1163 + a * (1163 - a)) :=
  absurd he (by decide)
private theorem exists_1164 (he : Even 1164) (h1 : ¬ Nat.Prime (2 * 1164 - 1)) (h2 : ¬ Nat.Prime (3 * 1164 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1164 ∧ Nat.Prime (1164 + a * (1164 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 (he : Even 1165) (h1 : ¬ Nat.Prime (2 * 1165 - 1)) (h2 : ¬ Nat.Prime (3 * 1165 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1165 ∧ Nat.Prime (1165 + a * (1165 - a)) :=
  absurd he (by decide)
private theorem exists_1166 (he : Even 1166) (h1 : ¬ Nat.Prime (2 * 1166 - 1)) (h2 : ¬ Nat.Prime (3 * 1166 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1166 ∧ Nat.Prime (1166 + a * (1166 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 (he : Even 1167) (h1 : ¬ Nat.Prime (2 * 1167 - 1)) (h2 : ¬ Nat.Prime (3 * 1167 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1167 ∧ Nat.Prime (1167 + a * (1167 - a)) :=
  absurd he (by decide)
private theorem exists_1168 (he : Even 1168) (h1 : ¬ Nat.Prime (2 * 1168 - 1)) (h2 : ¬ Nat.Prime (3 * 1168 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1168 ∧ Nat.Prime (1168 + a * (1168 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 (he : Even 1169) (h1 : ¬ Nat.Prime (2 * 1169 - 1)) (h2 : ¬ Nat.Prime (3 * 1169 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1169 ∧ Nat.Prime (1169 + a * (1169 - a)) :=
  absurd he (by decide)
private theorem exists_1170 (he : Even 1170) (h1 : ¬ Nat.Prime (2 * 1170 - 1)) (h2 : ¬ Nat.Prime (3 * 1170 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1170 ∧ Nat.Prime (1170 + a * (1170 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1171 (he : Even 1171) (h1 : ¬ Nat.Prime (2 * 1171 - 1)) (h2 : ¬ Nat.Prime (3 * 1171 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1171 ∧ Nat.Prime (1171 + a * (1171 - a)) :=
  absurd he (by decide)
private theorem exists_1172 (he : Even 1172) (h1 : ¬ Nat.Prime (2 * 1172 - 1)) (h2 : ¬ Nat.Prime (3 * 1172 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1172 ∧ Nat.Prime (1172 + a * (1172 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 (he : Even 1173) (h1 : ¬ Nat.Prime (2 * 1173 - 1)) (h2 : ¬ Nat.Prime (3 * 1173 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1173 ∧ Nat.Prime (1173 + a * (1173 - a)) :=
  absurd he (by decide)
private theorem exists_1174 (he : Even 1174) (h1 : ¬ Nat.Prime (2 * 1174 - 1)) (h2 : ¬ Nat.Prime (3 * 1174 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1174 ∧ Nat.Prime (1174 + a * (1174 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1175 (he : Even 1175) (h1 : ¬ Nat.Prime (2 * 1175 - 1)) (h2 : ¬ Nat.Prime (3 * 1175 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1175 ∧ Nat.Prime (1175 + a * (1175 - a)) :=
  absurd he (by decide)
private theorem exists_1176 (he : Even 1176) (h1 : ¬ Nat.Prime (2 * 1176 - 1)) (h2 : ¬ Nat.Prime (3 * 1176 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1176 ∧ Nat.Prime (1176 + a * (1176 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1177 (he : Even 1177) (h1 : ¬ Nat.Prime (2 * 1177 - 1)) (h2 : ¬ Nat.Prime (3 * 1177 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1177 ∧ Nat.Prime (1177 + a * (1177 - a)) :=
  absurd he (by decide)
private theorem exists_1178 (he : Even 1178) (h1 : ¬ Nat.Prime (2 * 1178 - 1)) (h2 : ¬ Nat.Prime (3 * 1178 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1178 ∧ Nat.Prime (1178 + a * (1178 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 (he : Even 1179) (h1 : ¬ Nat.Prime (2 * 1179 - 1)) (h2 : ¬ Nat.Prime (3 * 1179 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1179 ∧ Nat.Prime (1179 + a * (1179 - a)) :=
  absurd he (by decide)
private theorem exists_1180 (he : Even 1180) (h1 : ¬ Nat.Prime (2 * 1180 - 1)) (h2 : ¬ Nat.Prime (3 * 1180 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1180 ∧ Nat.Prime (1180 + a * (1180 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 (he : Even 1181) (h1 : ¬ Nat.Prime (2 * 1181 - 1)) (h2 : ¬ Nat.Prime (3 * 1181 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1181 ∧ Nat.Prime (1181 + a * (1181 - a)) :=
  absurd he (by decide)
private theorem exists_1182 (he : Even 1182) (h1 : ¬ Nat.Prime (2 * 1182 - 1)) (h2 : ¬ Nat.Prime (3 * 1182 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1182 ∧ Nat.Prime (1182 + a * (1182 - a)) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 (he : Even 1183) (h1 : ¬ Nat.Prime (2 * 1183 - 1)) (h2 : ¬ Nat.Prime (3 * 1183 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1183 ∧ Nat.Prime (1183 + a * (1183 - a)) :=
  absurd he (by decide)
private theorem exists_1184 (he : Even 1184) (h1 : ¬ Nat.Prime (2 * 1184 - 1)) (h2 : ¬ Nat.Prime (3 * 1184 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1184 ∧ Nat.Prime (1184 + a * (1184 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 (he : Even 1185) (h1 : ¬ Nat.Prime (2 * 1185 - 1)) (h2 : ¬ Nat.Prime (3 * 1185 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1185 ∧ Nat.Prime (1185 + a * (1185 - a)) :=
  absurd he (by decide)
private theorem exists_1186 (he : Even 1186) (h1 : ¬ Nat.Prime (2 * 1186 - 1)) (h2 : ¬ Nat.Prime (3 * 1186 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1186 ∧ Nat.Prime (1186 + a * (1186 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1187 (he : Even 1187) (h1 : ¬ Nat.Prime (2 * 1187 - 1)) (h2 : ¬ Nat.Prime (3 * 1187 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1187 ∧ Nat.Prime (1187 + a * (1187 - a)) :=
  absurd he (by decide)
private theorem exists_1188 (he : Even 1188) (h1 : ¬ Nat.Prime (2 * 1188 - 1)) (h2 : ¬ Nat.Prime (3 * 1188 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1188 ∧ Nat.Prime (1188 + a * (1188 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 (he : Even 1189) (h1 : ¬ Nat.Prime (2 * 1189 - 1)) (h2 : ¬ Nat.Prime (3 * 1189 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1189 ∧ Nat.Prime (1189 + a * (1189 - a)) :=
  absurd he (by decide)
private theorem exists_1190 (he : Even 1190) (h1 : ¬ Nat.Prime (2 * 1190 - 1)) (h2 : ¬ Nat.Prime (3 * 1190 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1190 ∧ Nat.Prime (1190 + a * (1190 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 (he : Even 1191) (h1 : ¬ Nat.Prime (2 * 1191 - 1)) (h2 : ¬ Nat.Prime (3 * 1191 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1191 ∧ Nat.Prime (1191 + a * (1191 - a)) :=
  absurd he (by decide)
private theorem exists_1192 (he : Even 1192) (h1 : ¬ Nat.Prime (2 * 1192 - 1)) (h2 : ¬ Nat.Prime (3 * 1192 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1192 ∧ Nat.Prime (1192 + a * (1192 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1193 (he : Even 1193) (h1 : ¬ Nat.Prime (2 * 1193 - 1)) (h2 : ¬ Nat.Prime (3 * 1193 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1193 ∧ Nat.Prime (1193 + a * (1193 - a)) :=
  absurd he (by decide)
private theorem exists_1194 (he : Even 1194) (h1 : ¬ Nat.Prime (2 * 1194 - 1)) (h2 : ¬ Nat.Prime (3 * 1194 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1194 ∧ Nat.Prime (1194 + a * (1194 - a)) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 (he : Even 1195) (h1 : ¬ Nat.Prime (2 * 1195 - 1)) (h2 : ¬ Nat.Prime (3 * 1195 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1195 ∧ Nat.Prime (1195 + a * (1195 - a)) :=
  absurd he (by decide)
private theorem exists_1196 (he : Even 1196) (h1 : ¬ Nat.Prime (2 * 1196 - 1)) (h2 : ¬ Nat.Prime (3 * 1196 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1196 ∧ Nat.Prime (1196 + a * (1196 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 (he : Even 1197) (h1 : ¬ Nat.Prime (2 * 1197 - 1)) (h2 : ¬ Nat.Prime (3 * 1197 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1197 ∧ Nat.Prime (1197 + a * (1197 - a)) :=
  absurd he (by decide)
private theorem exists_1198 (he : Even 1198) (h1 : ¬ Nat.Prime (2 * 1198 - 1)) (h2 : ¬ Nat.Prime (3 * 1198 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1198 ∧ Nat.Prime (1198 + a * (1198 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 (he : Even 1199) (h1 : ¬ Nat.Prime (2 * 1199 - 1)) (h2 : ¬ Nat.Prime (3 * 1199 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1199 ∧ Nat.Prime (1199 + a * (1199 - a)) :=
  absurd he (by decide)
private theorem exists_1200 (he : Even 1200) (h1 : ¬ Nat.Prime (2 * 1200 - 1)) (h2 : ¬ Nat.Prime (3 * 1200 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1200 ∧ Nat.Prime (1200 + a * (1200 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1201 (he : Even 1201) (h1 : ¬ Nat.Prime (2 * 1201 - 1)) (h2 : ¬ Nat.Prime (3 * 1201 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1201 ∧ Nat.Prime (1201 + a * (1201 - a)) :=
  absurd he (by decide)
private theorem exists_1202 (he : Even 1202) (h1 : ¬ Nat.Prime (2 * 1202 - 1)) (h2 : ¬ Nat.Prime (3 * 1202 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1202 ∧ Nat.Prime (1202 + a * (1202 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 (he : Even 1203) (h1 : ¬ Nat.Prime (2 * 1203 - 1)) (h2 : ¬ Nat.Prime (3 * 1203 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1203 ∧ Nat.Prime (1203 + a * (1203 - a)) :=
  absurd he (by decide)
private theorem exists_1204 (he : Even 1204) (h1 : ¬ Nat.Prime (2 * 1204 - 1)) (h2 : ¬ Nat.Prime (3 * 1204 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1204 ∧ Nat.Prime (1204 + a * (1204 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 (he : Even 1205) (h1 : ¬ Nat.Prime (2 * 1205 - 1)) (h2 : ¬ Nat.Prime (3 * 1205 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1205 ∧ Nat.Prime (1205 + a * (1205 - a)) :=
  absurd he (by decide)
private theorem exists_1206 (he : Even 1206) (h1 : ¬ Nat.Prime (2 * 1206 - 1)) (h2 : ¬ Nat.Prime (3 * 1206 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1206 ∧ Nat.Prime (1206 + a * (1206 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1207 (he : Even 1207) (h1 : ¬ Nat.Prime (2 * 1207 - 1)) (h2 : ¬ Nat.Prime (3 * 1207 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1207 ∧ Nat.Prime (1207 + a * (1207 - a)) :=
  absurd he (by decide)
private theorem exists_1208 (he : Even 1208) (h1 : ¬ Nat.Prime (2 * 1208 - 1)) (h2 : ¬ Nat.Prime (3 * 1208 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1208 ∧ Nat.Prime (1208 + a * (1208 - a)) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 (he : Even 1209) (h1 : ¬ Nat.Prime (2 * 1209 - 1)) (h2 : ¬ Nat.Prime (3 * 1209 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1209 ∧ Nat.Prime (1209 + a * (1209 - a)) :=
  absurd he (by decide)
private theorem exists_1210 (he : Even 1210) (h1 : ¬ Nat.Prime (2 * 1210 - 1)) (h2 : ¬ Nat.Prime (3 * 1210 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1210 ∧ Nat.Prime (1210 + a * (1210 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 (he : Even 1211) (h1 : ¬ Nat.Prime (2 * 1211 - 1)) (h2 : ¬ Nat.Prime (3 * 1211 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1211 ∧ Nat.Prime (1211 + a * (1211 - a)) :=
  absurd he (by decide)
private theorem exists_1212 (he : Even 1212) (h1 : ¬ Nat.Prime (2 * 1212 - 1)) (h2 : ¬ Nat.Prime (3 * 1212 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1212 ∧ Nat.Prime (1212 + a * (1212 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1213 (he : Even 1213) (h1 : ¬ Nat.Prime (2 * 1213 - 1)) (h2 : ¬ Nat.Prime (3 * 1213 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1213 ∧ Nat.Prime (1213 + a * (1213 - a)) :=
  absurd he (by decide)
private theorem exists_1214 (he : Even 1214) (h1 : ¬ Nat.Prime (2 * 1214 - 1)) (h2 : ¬ Nat.Prime (3 * 1214 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1214 ∧ Nat.Prime (1214 + a * (1214 - a)) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 (he : Even 1215) (h1 : ¬ Nat.Prime (2 * 1215 - 1)) (h2 : ¬ Nat.Prime (3 * 1215 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1215 ∧ Nat.Prime (1215 + a * (1215 - a)) :=
  absurd he (by decide)
private theorem exists_1216 (he : Even 1216) (h1 : ¬ Nat.Prime (2 * 1216 - 1)) (h2 : ¬ Nat.Prime (3 * 1216 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1216 ∧ Nat.Prime (1216 + a * (1216 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 (he : Even 1217) (h1 : ¬ Nat.Prime (2 * 1217 - 1)) (h2 : ¬ Nat.Prime (3 * 1217 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1217 ∧ Nat.Prime (1217 + a * (1217 - a)) :=
  absurd he (by decide)
private theorem exists_1218 (he : Even 1218) (h1 : ¬ Nat.Prime (2 * 1218 - 1)) (h2 : ¬ Nat.Prime (3 * 1218 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1218 ∧ Nat.Prime (1218 + a * (1218 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 (he : Even 1219) (h1 : ¬ Nat.Prime (2 * 1219 - 1)) (h2 : ¬ Nat.Prime (3 * 1219 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1219 ∧ Nat.Prime (1219 + a * (1219 - a)) :=
  absurd he (by decide)
private theorem exists_1220 (he : Even 1220) (h1 : ¬ Nat.Prime (2 * 1220 - 1)) (h2 : ¬ Nat.Prime (3 * 1220 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1220 ∧ Nat.Prime (1220 + a * (1220 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 (he : Even 1221) (h1 : ¬ Nat.Prime (2 * 1221 - 1)) (h2 : ¬ Nat.Prime (3 * 1221 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1221 ∧ Nat.Prime (1221 + a * (1221 - a)) :=
  absurd he (by decide)
private theorem exists_1222 (he : Even 1222) (h1 : ¬ Nat.Prime (2 * 1222 - 1)) (h2 : ¬ Nat.Prime (3 * 1222 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1222 ∧ Nat.Prime (1222 + a * (1222 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 (he : Even 1223) (h1 : ¬ Nat.Prime (2 * 1223 - 1)) (h2 : ¬ Nat.Prime (3 * 1223 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1223 ∧ Nat.Prime (1223 + a * (1223 - a)) :=
  absurd he (by decide)
private theorem exists_1224 (he : Even 1224) (h1 : ¬ Nat.Prime (2 * 1224 - 1)) (h2 : ¬ Nat.Prime (3 * 1224 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1224 ∧ Nat.Prime (1224 + a * (1224 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1225 (he : Even 1225) (h1 : ¬ Nat.Prime (2 * 1225 - 1)) (h2 : ¬ Nat.Prime (3 * 1225 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1225 ∧ Nat.Prime (1225 + a * (1225 - a)) :=
  absurd he (by decide)
private theorem exists_1226 (he : Even 1226) (h1 : ¬ Nat.Prime (2 * 1226 - 1)) (h2 : ¬ Nat.Prime (3 * 1226 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1226 ∧ Nat.Prime (1226 + a * (1226 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 (he : Even 1227) (h1 : ¬ Nat.Prime (2 * 1227 - 1)) (h2 : ¬ Nat.Prime (3 * 1227 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1227 ∧ Nat.Prime (1227 + a * (1227 - a)) :=
  absurd he (by decide)
private theorem exists_1228 (he : Even 1228) (h1 : ¬ Nat.Prime (2 * 1228 - 1)) (h2 : ¬ Nat.Prime (3 * 1228 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1228 ∧ Nat.Prime (1228 + a * (1228 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 (he : Even 1229) (h1 : ¬ Nat.Prime (2 * 1229 - 1)) (h2 : ¬ Nat.Prime (3 * 1229 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1229 ∧ Nat.Prime (1229 + a * (1229 - a)) :=
  absurd he (by decide)
private theorem exists_1230 (he : Even 1230) (h1 : ¬ Nat.Prime (2 * 1230 - 1)) (h2 : ¬ Nat.Prime (3 * 1230 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1230 ∧ Nat.Prime (1230 + a * (1230 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1231 (he : Even 1231) (h1 : ¬ Nat.Prime (2 * 1231 - 1)) (h2 : ¬ Nat.Prime (3 * 1231 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1231 ∧ Nat.Prime (1231 + a * (1231 - a)) :=
  absurd he (by decide)
private theorem exists_1232 (he : Even 1232) (h1 : ¬ Nat.Prime (2 * 1232 - 1)) (h2 : ¬ Nat.Prime (3 * 1232 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1232 ∧ Nat.Prime (1232 + a * (1232 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 (he : Even 1233) (h1 : ¬ Nat.Prime (2 * 1233 - 1)) (h2 : ¬ Nat.Prime (3 * 1233 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1233 ∧ Nat.Prime (1233 + a * (1233 - a)) :=
  absurd he (by decide)
private theorem exists_1234 (he : Even 1234) (h1 : ¬ Nat.Prime (2 * 1234 - 1)) (h2 : ¬ Nat.Prime (3 * 1234 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1234 ∧ Nat.Prime (1234 + a * (1234 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1235 (he : Even 1235) (h1 : ¬ Nat.Prime (2 * 1235 - 1)) (h2 : ¬ Nat.Prime (3 * 1235 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1235 ∧ Nat.Prime (1235 + a * (1235 - a)) :=
  absurd he (by decide)
private theorem exists_1236 (he : Even 1236) (h1 : ¬ Nat.Prime (2 * 1236 - 1)) (h2 : ¬ Nat.Prime (3 * 1236 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1236 ∧ Nat.Prime (1236 + a * (1236 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 (he : Even 1237) (h1 : ¬ Nat.Prime (2 * 1237 - 1)) (h2 : ¬ Nat.Prime (3 * 1237 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1237 ∧ Nat.Prime (1237 + a * (1237 - a)) :=
  absurd he (by decide)
private theorem exists_1238 (he : Even 1238) (h1 : ¬ Nat.Prime (2 * 1238 - 1)) (h2 : ¬ Nat.Prime (3 * 1238 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1238 ∧ Nat.Prime (1238 + a * (1238 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 (he : Even 1239) (h1 : ¬ Nat.Prime (2 * 1239 - 1)) (h2 : ¬ Nat.Prime (3 * 1239 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1239 ∧ Nat.Prime (1239 + a * (1239 - a)) :=
  absurd he (by decide)
private theorem exists_1240 (he : Even 1240) (h1 : ¬ Nat.Prime (2 * 1240 - 1)) (h2 : ¬ Nat.Prime (3 * 1240 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1240 ∧ Nat.Prime (1240 + a * (1240 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 (he : Even 1241) (h1 : ¬ Nat.Prime (2 * 1241 - 1)) (h2 : ¬ Nat.Prime (3 * 1241 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1241 ∧ Nat.Prime (1241 + a * (1241 - a)) :=
  absurd he (by decide)
private theorem exists_1242 (he : Even 1242) (h1 : ¬ Nat.Prime (2 * 1242 - 1)) (h2 : ¬ Nat.Prime (3 * 1242 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1242 ∧ Nat.Prime (1242 + a * (1242 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 (he : Even 1243) (h1 : ¬ Nat.Prime (2 * 1243 - 1)) (h2 : ¬ Nat.Prime (3 * 1243 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1243 ∧ Nat.Prime (1243 + a * (1243 - a)) :=
  absurd he (by decide)
private theorem exists_1244 (he : Even 1244) (h1 : ¬ Nat.Prime (2 * 1244 - 1)) (h2 : ¬ Nat.Prime (3 * 1244 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1244 ∧ Nat.Prime (1244 + a * (1244 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 (he : Even 1245) (h1 : ¬ Nat.Prime (2 * 1245 - 1)) (h2 : ¬ Nat.Prime (3 * 1245 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1245 ∧ Nat.Prime (1245 + a * (1245 - a)) :=
  absurd he (by decide)
private theorem exists_1246 (he : Even 1246) (h1 : ¬ Nat.Prime (2 * 1246 - 1)) (h2 : ¬ Nat.Prime (3 * 1246 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1246 ∧ Nat.Prime (1246 + a * (1246 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 (he : Even 1247) (h1 : ¬ Nat.Prime (2 * 1247 - 1)) (h2 : ¬ Nat.Prime (3 * 1247 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1247 ∧ Nat.Prime (1247 + a * (1247 - a)) :=
  absurd he (by decide)
private theorem exists_1248 (he : Even 1248) (h1 : ¬ Nat.Prime (2 * 1248 - 1)) (h2 : ¬ Nat.Prime (3 * 1248 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1248 ∧ Nat.Prime (1248 + a * (1248 - a)) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 (he : Even 1249) (h1 : ¬ Nat.Prime (2 * 1249 - 1)) (h2 : ¬ Nat.Prime (3 * 1249 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1249 ∧ Nat.Prime (1249 + a * (1249 - a)) :=
  absurd he (by decide)
private theorem exists_1250 (he : Even 1250) (h1 : ¬ Nat.Prime (2 * 1250 - 1)) (h2 : ¬ Nat.Prime (3 * 1250 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1250 ∧ Nat.Prime (1250 + a * (1250 - a)) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩

private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_1101 h0 h1 h2
  · exact exists_1102 h0 h1 h2
  · exact exists_1103 h0 h1 h2
  · exact exists_1104 h0 h1 h2
  · exact exists_1105 h0 h1 h2
  · exact exists_1106 h0 h1 h2
  · exact exists_1107 h0 h1 h2
  · exact exists_1108 h0 h1 h2
  · exact exists_1109 h0 h1 h2
  · exact exists_1110 h0 h1 h2
  · exact exists_1111 h0 h1 h2
  · exact exists_1112 h0 h1 h2
  · exact exists_1113 h0 h1 h2
  · exact exists_1114 h0 h1 h2
  · exact exists_1115 h0 h1 h2
  · exact exists_1116 h0 h1 h2
  · exact exists_1117 h0 h1 h2
  · exact exists_1118 h0 h1 h2
  · exact exists_1119 h0 h1 h2
  · exact exists_1120 h0 h1 h2
  · exact exists_1121 h0 h1 h2
  · exact exists_1122 h0 h1 h2
  · exact exists_1123 h0 h1 h2
  · exact exists_1124 h0 h1 h2
  · exact exists_1125 h0 h1 h2
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_1126 h0 h1 h2
  · exact exists_1127 h0 h1 h2
  · exact exists_1128 h0 h1 h2
  · exact exists_1129 h0 h1 h2
  · exact exists_1130 h0 h1 h2
  · exact exists_1131 h0 h1 h2
  · exact exists_1132 h0 h1 h2
  · exact exists_1133 h0 h1 h2
  · exact exists_1134 h0 h1 h2
  · exact exists_1135 h0 h1 h2
  · exact exists_1136 h0 h1 h2
  · exact exists_1137 h0 h1 h2
  · exact exists_1138 h0 h1 h2
  · exact exists_1139 h0 h1 h2
  · exact exists_1140 h0 h1 h2
  · exact exists_1141 h0 h1 h2
  · exact exists_1142 h0 h1 h2
  · exact exists_1143 h0 h1 h2
  · exact exists_1144 h0 h1 h2
  · exact exists_1145 h0 h1 h2
  · exact exists_1146 h0 h1 h2
  · exact exists_1147 h0 h1 h2
  · exact exists_1148 h0 h1 h2
  · exact exists_1149 h0 h1 h2
  · exact exists_1150 h0 h1 h2
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_1151 h0 h1 h2
  · exact exists_1152 h0 h1 h2
  · exact exists_1153 h0 h1 h2
  · exact exists_1154 h0 h1 h2
  · exact exists_1155 h0 h1 h2
  · exact exists_1156 h0 h1 h2
  · exact exists_1157 h0 h1 h2
  · exact exists_1158 h0 h1 h2
  · exact exists_1159 h0 h1 h2
  · exact exists_1160 h0 h1 h2
  · exact exists_1161 h0 h1 h2
  · exact exists_1162 h0 h1 h2
  · exact exists_1163 h0 h1 h2
  · exact exists_1164 h0 h1 h2
  · exact exists_1165 h0 h1 h2
  · exact exists_1166 h0 h1 h2
  · exact exists_1167 h0 h1 h2
  · exact exists_1168 h0 h1 h2
  · exact exists_1169 h0 h1 h2
  · exact exists_1170 h0 h1 h2
  · exact exists_1171 h0 h1 h2
  · exact exists_1172 h0 h1 h2
  · exact exists_1173 h0 h1 h2
  · exact exists_1174 h0 h1 h2
  · exact exists_1175 h0 h1 h2
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_1176 h0 h1 h2
  · exact exists_1177 h0 h1 h2
  · exact exists_1178 h0 h1 h2
  · exact exists_1179 h0 h1 h2
  · exact exists_1180 h0 h1 h2
  · exact exists_1181 h0 h1 h2
  · exact exists_1182 h0 h1 h2
  · exact exists_1183 h0 h1 h2
  · exact exists_1184 h0 h1 h2
  · exact exists_1185 h0 h1 h2
  · exact exists_1186 h0 h1 h2
  · exact exists_1187 h0 h1 h2
  · exact exists_1188 h0 h1 h2
  · exact exists_1189 h0 h1 h2
  · exact exists_1190 h0 h1 h2
  · exact exists_1191 h0 h1 h2
  · exact exists_1192 h0 h1 h2
  · exact exists_1193 h0 h1 h2
  · exact exists_1194 h0 h1 h2
  · exact exists_1195 h0 h1 h2
  · exact exists_1196 h0 h1 h2
  · exact exists_1197 h0 h1 h2
  · exact exists_1198 h0 h1 h2
  · exact exists_1199 h0 h1 h2
  · exact exists_1200 h0 h1 h2
private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_1201 h0 h1 h2
  · exact exists_1202 h0 h1 h2
  · exact exists_1203 h0 h1 h2
  · exact exists_1204 h0 h1 h2
  · exact exists_1205 h0 h1 h2
  · exact exists_1206 h0 h1 h2
  · exact exists_1207 h0 h1 h2
  · exact exists_1208 h0 h1 h2
  · exact exists_1209 h0 h1 h2
  · exact exists_1210 h0 h1 h2
  · exact exists_1211 h0 h1 h2
  · exact exists_1212 h0 h1 h2
  · exact exists_1213 h0 h1 h2
  · exact exists_1214 h0 h1 h2
  · exact exists_1215 h0 h1 h2
  · exact exists_1216 h0 h1 h2
  · exact exists_1217 h0 h1 h2
  · exact exists_1218 h0 h1 h2
  · exact exists_1219 h0 h1 h2
  · exact exists_1220 h0 h1 h2
  · exact exists_1221 h0 h1 h2
  · exact exists_1222 h0 h1 h2
  · exact exists_1223 h0 h1 h2
  · exact exists_1224 h0 h1 h2
  · exact exists_1225 h0 h1 h2
private theorem block_1226_1250 (n : ℕ) (hlo : 1226 ≤ n) (hhi : n ≤ 1250) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_1226 h0 h1 h2
  · exact exists_1227 h0 h1 h2
  · exact exists_1228 h0 h1 h2
  · exact exists_1229 h0 h1 h2
  · exact exists_1230 h0 h1 h2
  · exact exists_1231 h0 h1 h2
  · exact exists_1232 h0 h1 h2
  · exact exists_1233 h0 h1 h2
  · exact exists_1234 h0 h1 h2
  · exact exists_1235 h0 h1 h2
  · exact exists_1236 h0 h1 h2
  · exact exists_1237 h0 h1 h2
  · exact exists_1238 h0 h1 h2
  · exact exists_1239 h0 h1 h2
  · exact exists_1240 h0 h1 h2
  · exact exists_1241 h0 h1 h2
  · exact exists_1242 h0 h1 h2
  · exact exists_1243 h0 h1 h2
  · exact exists_1244 h0 h1 h2
  · exact exists_1245 h0 h1 h2
  · exact exists_1246 h0 h1 h2
  · exact exists_1247 h0 h1 h2
  · exact exists_1248 h0 h1 h2
  · exact exists_1249 h0 h1 h2
  · exact exists_1250 h0 h1 h2

private theorem of_range (n : ℕ) (hlo : 1101 ≤ n) (hN : n ≤ 1250) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n hlo (Nat.lt_succ_iff.mp h1126) h0 h1 h2
  rcases Nat.lt_or_ge n 1151 with h1151 | h1151
  · exact block_1126_1150 n h1126 (Nat.lt_succ_iff.mp h1151) h0 h1 h2
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n h1151 (Nat.lt_succ_iff.mp h1176) h0 h1 h2
  rcases Nat.lt_or_ge n 1201 with h1201 | h1201
  · exact block_1176_1200 n h1176 (Nat.lt_succ_iff.mp h1201) h0 h1 h2
  rcases Nat.lt_or_ge n 1226 with h1226 | h1226
  · exact block_1201_1225 n h1201 (Nat.lt_succ_iff.mp h1226) h0 h1 h2
  exact block_1226_1250 n h1226 hN h0 h1 h2

def H1 : Prop := ∀ n : ℕ, 1100 < n → n ≤ 1250 → Even n → ¬ Nat.Prime (2 * n - 1) → ¬ Nat.Prime (3 * n - 4) → ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a))

def H2 : Prop := ∀ n : ℕ, 1250 < n → Even n → ¬ Nat.Prime (2 * n - 1) → ¬ Nat.Prime (3 * n - 4) → ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a))

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  have hl : 1101 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a401145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2
  by_cases hle : n ≤ 1250
  · exact h1 n hlo hle a0 a1 a2
  · exact h2 n (by omega) a0 a1 a2

end OMA.R_oeis_a401145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
