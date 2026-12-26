import OMAReductions.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a072296.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 1260 (cases in [1111, 1260]). -/

namespace OMA.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1111 (hm : (1111 % 6 = 2 ∨ 1111 % 6 = 4)) (_h1 : ¬ (1111 / 2).Prime) (_h2 : ¬ (1111 - 3).Prime) (_h3 : ¬ (1111 - 5).Prime) (_h4 : ¬ (1111 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1111 :=
  absurd hm (by decide)
private theorem exists_1112 (hm : (1112 % 6 = 2 ∨ 1112 % 6 = 4)) (_h1 : ¬ (1112 / 2).Prime) (_h2 : ¬ (1112 - 3).Prime) (_h3 : ¬ (1112 - 5).Prime) (_h4 : ¬ (1112 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1112 :=
  ⟨3, 1109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 (hm : (1113 % 6 = 2 ∨ 1113 % 6 = 4)) (_h1 : ¬ (1113 / 2).Prime) (_h2 : ¬ (1113 - 3).Prime) (_h3 : ¬ (1113 - 5).Prime) (_h4 : ¬ (1113 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1113 :=
  absurd hm (by decide)
private theorem exists_1114 (hm : (1114 % 6 = 2 ∨ 1114 % 6 = 4)) (_h1 : ¬ (1114 / 2).Prime) (_h2 : ¬ (1114 - 3).Prime) (_h3 : ¬ (1114 - 5).Prime) (_h4 : ¬ (1114 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1114 :=
  ⟨5, 1109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 (hm : (1115 % 6 = 2 ∨ 1115 % 6 = 4)) (_h1 : ¬ (1115 / 2).Prime) (_h2 : ¬ (1115 - 3).Prime) (_h3 : ¬ (1115 - 5).Prime) (_h4 : ¬ (1115 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1115 :=
  absurd hm (by decide)
private theorem exists_1116 (hm : (1116 % 6 = 2 ∨ 1116 % 6 = 4)) (_h1 : ¬ (1116 / 2).Prime) (_h2 : ¬ (1116 - 3).Prime) (_h3 : ¬ (1116 - 5).Prime) (_h4 : ¬ (1116 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1116 :=
  absurd hm (by decide)
private theorem exists_1117 (hm : (1117 % 6 = 2 ∨ 1117 % 6 = 4)) (_h1 : ¬ (1117 / 2).Prime) (_h2 : ¬ (1117 - 3).Prime) (_h3 : ¬ (1117 - 5).Prime) (_h4 : ¬ (1117 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1117 :=
  absurd hm (by decide)
private theorem exists_1118 (hm : (1118 % 6 = 2 ∨ 1118 % 6 = 4)) (_h1 : ¬ (1118 / 2).Prime) (_h2 : ¬ (1118 - 3).Prime) (_h3 : ¬ (1118 - 5).Prime) (_h4 : ¬ (1118 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1118 :=
  ⟨31, 1087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 (hm : (1119 % 6 = 2 ∨ 1119 % 6 = 4)) (_h1 : ¬ (1119 / 2).Prime) (_h2 : ¬ (1119 - 3).Prime) (_h3 : ¬ (1119 - 5).Prime) (_h4 : ¬ (1119 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1119 :=
  absurd hm (by decide)
private theorem exists_1120 (hm : (1120 % 6 = 2 ∨ 1120 % 6 = 4)) (_h1 : ¬ (1120 / 2).Prime) (_h2 : ¬ (1120 - 3).Prime) (_h3 : ¬ (1120 - 5).Prime) (_h4 : ¬ (1120 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1120 :=
  ⟨3, 1117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 (hm : (1121 % 6 = 2 ∨ 1121 % 6 = 4)) (_h1 : ¬ (1121 / 2).Prime) (_h2 : ¬ (1121 - 3).Prime) (_h3 : ¬ (1121 - 5).Prime) (_h4 : ¬ (1121 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1121 :=
  absurd hm (by decide)
private theorem exists_1122 (hm : (1122 % 6 = 2 ∨ 1122 % 6 = 4)) (_h1 : ¬ (1122 / 2).Prime) (_h2 : ¬ (1122 - 3).Prime) (_h3 : ¬ (1122 - 5).Prime) (_h4 : ¬ (1122 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1122 :=
  absurd hm (by decide)
private theorem exists_1123 (hm : (1123 % 6 = 2 ∨ 1123 % 6 = 4)) (_h1 : ¬ (1123 / 2).Prime) (_h2 : ¬ (1123 - 3).Prime) (_h3 : ¬ (1123 - 5).Prime) (_h4 : ¬ (1123 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1123 :=
  absurd hm (by decide)
private theorem exists_1124 (hm : (1124 % 6 = 2 ∨ 1124 % 6 = 4)) (_h1 : ¬ (1124 / 2).Prime) (_h2 : ¬ (1124 - 3).Prime) (_h3 : ¬ (1124 - 5).Prime) (_h4 : ¬ (1124 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1124 :=
  ⟨7, 1117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 (hm : (1125 % 6 = 2 ∨ 1125 % 6 = 4)) (_h1 : ¬ (1125 / 2).Prime) (_h2 : ¬ (1125 - 3).Prime) (_h3 : ¬ (1125 - 5).Prime) (_h4 : ¬ (1125 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1125 :=
  absurd hm (by decide)
private theorem exists_1126 (hm : (1126 % 6 = 2 ∨ 1126 % 6 = 4)) (_h1 : ¬ (1126 / 2).Prime) (_h2 : ¬ (1126 - 3).Prime) (_h3 : ¬ (1126 - 5).Prime) (_h4 : ¬ (1126 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1126 :=
  ⟨3, 1123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 (hm : (1127 % 6 = 2 ∨ 1127 % 6 = 4)) (_h1 : ¬ (1127 / 2).Prime) (_h2 : ¬ (1127 - 3).Prime) (_h3 : ¬ (1127 - 5).Prime) (_h4 : ¬ (1127 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1127 :=
  absurd hm (by decide)
private theorem exists_1128 (hm : (1128 % 6 = 2 ∨ 1128 % 6 = 4)) (_h1 : ¬ (1128 / 2).Prime) (_h2 : ¬ (1128 - 3).Prime) (_h3 : ¬ (1128 - 5).Prime) (_h4 : ¬ (1128 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1128 :=
  absurd hm (by decide)
private theorem exists_1129 (hm : (1129 % 6 = 2 ∨ 1129 % 6 = 4)) (_h1 : ¬ (1129 / 2).Prime) (_h2 : ¬ (1129 - 3).Prime) (_h3 : ¬ (1129 - 5).Prime) (_h4 : ¬ (1129 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1129 :=
  absurd hm (by decide)
private theorem exists_1130 (hm : (1130 % 6 = 2 ∨ 1130 % 6 = 4)) (_h1 : ¬ (1130 / 2).Prime) (_h2 : ¬ (1130 - 3).Prime) (_h3 : ¬ (1130 - 5).Prime) (_h4 : ¬ (1130 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1130 :=
  ⟨7, 1123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 (hm : (1131 % 6 = 2 ∨ 1131 % 6 = 4)) (_h1 : ¬ (1131 / 2).Prime) (_h2 : ¬ (1131 - 3).Prime) (_h3 : ¬ (1131 - 5).Prime) (_h4 : ¬ (1131 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1131 :=
  absurd hm (by decide)
private theorem exists_1132 (hm : (1132 % 6 = 2 ∨ 1132 % 6 = 4)) (_h1 : ¬ (1132 / 2).Prime) (_h2 : ¬ (1132 - 3).Prime) (_h3 : ¬ (1132 - 5).Prime) (_h4 : ¬ (1132 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1132 :=
  ⟨3, 1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 (hm : (1133 % 6 = 2 ∨ 1133 % 6 = 4)) (_h1 : ¬ (1133 / 2).Prime) (_h2 : ¬ (1133 - 3).Prime) (_h3 : ¬ (1133 - 5).Prime) (_h4 : ¬ (1133 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1133 :=
  absurd hm (by decide)
private theorem exists_1134 (hm : (1134 % 6 = 2 ∨ 1134 % 6 = 4)) (_h1 : ¬ (1134 / 2).Prime) (_h2 : ¬ (1134 - 3).Prime) (_h3 : ¬ (1134 - 5).Prime) (_h4 : ¬ (1134 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1134 :=
  absurd hm (by decide)
private theorem exists_1135 (hm : (1135 % 6 = 2 ∨ 1135 % 6 = 4)) (_h1 : ¬ (1135 / 2).Prime) (_h2 : ¬ (1135 - 3).Prime) (_h3 : ¬ (1135 - 5).Prime) (_h4 : ¬ (1135 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1135 :=
  absurd hm (by decide)
private theorem exists_1136 (hm : (1136 % 6 = 2 ∨ 1136 % 6 = 4)) (_h1 : ¬ (1136 / 2).Prime) (_h2 : ¬ (1136 - 3).Prime) (_h3 : ¬ (1136 - 5).Prime) (_h4 : ¬ (1136 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1136 :=
  ⟨7, 1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 (hm : (1137 % 6 = 2 ∨ 1137 % 6 = 4)) (_h1 : ¬ (1137 / 2).Prime) (_h2 : ¬ (1137 - 3).Prime) (_h3 : ¬ (1137 - 5).Prime) (_h4 : ¬ (1137 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1137 :=
  absurd hm (by decide)
private theorem exists_1138 (hm : (1138 % 6 = 2 ∨ 1138 % 6 = 4)) (_h1 : ¬ (1138 / 2).Prime) (_h2 : ¬ (1138 - 3).Prime) (_h3 : ¬ (1138 - 5).Prime) (_h4 : ¬ (1138 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1138 :=
  ⟨29, 1109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 (hm : (1139 % 6 = 2 ∨ 1139 % 6 = 4)) (_h1 : ¬ (1139 / 2).Prime) (_h2 : ¬ (1139 - 3).Prime) (_h3 : ¬ (1139 - 5).Prime) (_h4 : ¬ (1139 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1139 :=
  absurd hm (by decide)
private theorem exists_1140 (hm : (1140 % 6 = 2 ∨ 1140 % 6 = 4)) (_h1 : ¬ (1140 / 2).Prime) (_h2 : ¬ (1140 - 3).Prime) (_h3 : ¬ (1140 - 5).Prime) (_h4 : ¬ (1140 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1140 :=
  absurd hm (by decide)
private theorem exists_1141 (hm : (1141 % 6 = 2 ∨ 1141 % 6 = 4)) (_h1 : ¬ (1141 / 2).Prime) (_h2 : ¬ (1141 - 3).Prime) (_h3 : ¬ (1141 - 5).Prime) (_h4 : ¬ (1141 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1141 :=
  absurd hm (by decide)
private theorem exists_1142 (hm : (1142 % 6 = 2 ∨ 1142 % 6 = 4)) (_h1 : ¬ (1142 / 2).Prime) (_h2 : ¬ (1142 - 3).Prime) (_h3 : ¬ (1142 - 5).Prime) (_h4 : ¬ (1142 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1142 :=
  ⟨13, 1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 (hm : (1143 % 6 = 2 ∨ 1143 % 6 = 4)) (_h1 : ¬ (1143 / 2).Prime) (_h2 : ¬ (1143 - 3).Prime) (_h3 : ¬ (1143 - 5).Prime) (_h4 : ¬ (1143 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1143 :=
  absurd hm (by decide)
private theorem exists_1144 (hm : (1144 % 6 = 2 ∨ 1144 % 6 = 4)) (_h1 : ¬ (1144 / 2).Prime) (_h2 : ¬ (1144 - 3).Prime) (_h3 : ¬ (1144 - 5).Prime) (_h4 : ¬ (1144 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1144 :=
  ⟨41, 1103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 (hm : (1145 % 6 = 2 ∨ 1145 % 6 = 4)) (_h1 : ¬ (1145 / 2).Prime) (_h2 : ¬ (1145 - 3).Prime) (_h3 : ¬ (1145 - 5).Prime) (_h4 : ¬ (1145 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1145 :=
  absurd hm (by decide)
private theorem exists_1146 (hm : (1146 % 6 = 2 ∨ 1146 % 6 = 4)) (_h1 : ¬ (1146 / 2).Prime) (_h2 : ¬ (1146 - 3).Prime) (_h3 : ¬ (1146 - 5).Prime) (_h4 : ¬ (1146 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1146 :=
  absurd hm (by decide)
private theorem exists_1147 (hm : (1147 % 6 = 2 ∨ 1147 % 6 = 4)) (_h1 : ¬ (1147 / 2).Prime) (_h2 : ¬ (1147 - 3).Prime) (_h3 : ¬ (1147 - 5).Prime) (_h4 : ¬ (1147 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1147 :=
  absurd hm (by decide)
private theorem exists_1148 (hm : (1148 % 6 = 2 ∨ 1148 % 6 = 4)) (_h1 : ¬ (1148 / 2).Prime) (_h2 : ¬ (1148 - 3).Prime) (_h3 : ¬ (1148 - 5).Prime) (_h4 : ¬ (1148 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1148 :=
  ⟨19, 1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 (hm : (1149 % 6 = 2 ∨ 1149 % 6 = 4)) (_h1 : ¬ (1149 / 2).Prime) (_h2 : ¬ (1149 - 3).Prime) (_h3 : ¬ (1149 - 5).Prime) (_h4 : ¬ (1149 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1149 :=
  absurd hm (by decide)
private theorem exists_1150 (hm : (1150 % 6 = 2 ∨ 1150 % 6 = 4)) (_h1 : ¬ (1150 / 2).Prime) (_h2 : ¬ (1150 - 3).Prime) (_h3 : ¬ (1150 - 5).Prime) (_h4 : ¬ (1150 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1150 :=
  ⟨41, 1109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 (hm : (1151 % 6 = 2 ∨ 1151 % 6 = 4)) (_h1 : ¬ (1151 / 2).Prime) (_h2 : ¬ (1151 - 3).Prime) (_h3 : ¬ (1151 - 5).Prime) (_h4 : ¬ (1151 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1151 :=
  absurd hm (by decide)
private theorem exists_1152 (hm : (1152 % 6 = 2 ∨ 1152 % 6 = 4)) (_h1 : ¬ (1152 / 2).Prime) (_h2 : ¬ (1152 - 3).Prime) (_h3 : ¬ (1152 - 5).Prime) (_h4 : ¬ (1152 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1152 :=
  absurd hm (by decide)
private theorem exists_1153 (hm : (1153 % 6 = 2 ∨ 1153 % 6 = 4)) (_h1 : ¬ (1153 / 2).Prime) (_h2 : ¬ (1153 - 3).Prime) (_h3 : ¬ (1153 - 5).Prime) (_h4 : ¬ (1153 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1153 :=
  absurd hm (by decide)
private theorem exists_1154 (hm : (1154 % 6 = 2 ∨ 1154 % 6 = 4)) (_h1 : ¬ (1154 / 2).Prime) (_h2 : ¬ (1154 - 3).Prime) (_h3 : ¬ (1154 - 5).Prime) (_h4 : ¬ (1154 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1154 :=
  ⟨3, 1151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 (hm : (1155 % 6 = 2 ∨ 1155 % 6 = 4)) (_h1 : ¬ (1155 / 2).Prime) (_h2 : ¬ (1155 - 3).Prime) (_h3 : ¬ (1155 - 5).Prime) (_h4 : ¬ (1155 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1155 :=
  absurd hm (by decide)
private theorem exists_1156 (hm : (1156 % 6 = 2 ∨ 1156 % 6 = 4)) (_h1 : ¬ (1156 / 2).Prime) (_h2 : ¬ (1156 - 3).Prime) (_h3 : ¬ (1156 - 5).Prime) (_h4 : ¬ (1156 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1156 :=
  ⟨3, 1153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 (hm : (1157 % 6 = 2 ∨ 1157 % 6 = 4)) (_h1 : ¬ (1157 / 2).Prime) (_h2 : ¬ (1157 - 3).Prime) (_h3 : ¬ (1157 - 5).Prime) (_h4 : ¬ (1157 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1157 :=
  absurd hm (by decide)
private theorem exists_1158 (hm : (1158 % 6 = 2 ∨ 1158 % 6 = 4)) (_h1 : ¬ (1158 / 2).Prime) (_h2 : ¬ (1158 - 3).Prime) (_h3 : ¬ (1158 - 5).Prime) (_h4 : ¬ (1158 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1158 :=
  absurd hm (by decide)
private theorem exists_1159 (hm : (1159 % 6 = 2 ∨ 1159 % 6 = 4)) (_h1 : ¬ (1159 / 2).Prime) (_h2 : ¬ (1159 - 3).Prime) (_h3 : ¬ (1159 - 5).Prime) (_h4 : ¬ (1159 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1159 :=
  absurd hm (by decide)
private theorem exists_1160 (hm : (1160 % 6 = 2 ∨ 1160 % 6 = 4)) (_h1 : ¬ (1160 / 2).Prime) (_h2 : ¬ (1160 - 3).Prime) (_h3 : ¬ (1160 - 5).Prime) (_h4 : ¬ (1160 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1160 :=
  ⟨7, 1153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 (hm : (1161 % 6 = 2 ∨ 1161 % 6 = 4)) (_h1 : ¬ (1161 / 2).Prime) (_h2 : ¬ (1161 - 3).Prime) (_h3 : ¬ (1161 - 5).Prime) (_h4 : ¬ (1161 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1161 :=
  absurd hm (by decide)
private theorem exists_1162 (hm : (1162 % 6 = 2 ∨ 1162 % 6 = 4)) (_h1 : ¬ (1162 / 2).Prime) (_h2 : ¬ (1162 - 3).Prime) (_h3 : ¬ (1162 - 5).Prime) (_h4 : ¬ (1162 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1162 :=
  ⟨11, 1151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 (hm : (1163 % 6 = 2 ∨ 1163 % 6 = 4)) (_h1 : ¬ (1163 / 2).Prime) (_h2 : ¬ (1163 - 3).Prime) (_h3 : ¬ (1163 - 5).Prime) (_h4 : ¬ (1163 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1163 :=
  absurd hm (by decide)
private theorem exists_1164 (hm : (1164 % 6 = 2 ∨ 1164 % 6 = 4)) (_h1 : ¬ (1164 / 2).Prime) (_h2 : ¬ (1164 - 3).Prime) (_h3 : ¬ (1164 - 5).Prime) (_h4 : ¬ (1164 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1164 :=
  absurd hm (by decide)
private theorem exists_1165 (hm : (1165 % 6 = 2 ∨ 1165 % 6 = 4)) (_h1 : ¬ (1165 / 2).Prime) (_h2 : ¬ (1165 - 3).Prime) (_h3 : ¬ (1165 - 5).Prime) (_h4 : ¬ (1165 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1165 :=
  absurd hm (by decide)
private theorem exists_1166 (hm : (1166 % 6 = 2 ∨ 1166 % 6 = 4)) (_h1 : ¬ (1166 / 2).Prime) (_h2 : ¬ (1166 - 3).Prime) (_h3 : ¬ (1166 - 5).Prime) (_h4 : ¬ (1166 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1166 :=
  ⟨3, 1163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 (hm : (1167 % 6 = 2 ∨ 1167 % 6 = 4)) (_h1 : ¬ (1167 / 2).Prime) (_h2 : ¬ (1167 - 3).Prime) (_h3 : ¬ (1167 - 5).Prime) (_h4 : ¬ (1167 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1167 :=
  absurd hm (by decide)
private theorem exists_1168 (hm : (1168 % 6 = 2 ∨ 1168 % 6 = 4)) (_h1 : ¬ (1168 / 2).Prime) (_h2 : ¬ (1168 - 3).Prime) (_h3 : ¬ (1168 - 5).Prime) (_h4 : ¬ (1168 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1168 :=
  ⟨5, 1163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 (hm : (1169 % 6 = 2 ∨ 1169 % 6 = 4)) (_h1 : ¬ (1169 / 2).Prime) (_h2 : ¬ (1169 - 3).Prime) (_h3 : ¬ (1169 - 5).Prime) (_h4 : ¬ (1169 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1169 :=
  absurd hm (by decide)
private theorem exists_1170 (hm : (1170 % 6 = 2 ∨ 1170 % 6 = 4)) (_h1 : ¬ (1170 / 2).Prime) (_h2 : ¬ (1170 - 3).Prime) (_h3 : ¬ (1170 - 5).Prime) (_h4 : ¬ (1170 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1170 :=
  absurd hm (by decide)
private theorem exists_1171 (hm : (1171 % 6 = 2 ∨ 1171 % 6 = 4)) (_h1 : ¬ (1171 / 2).Prime) (_h2 : ¬ (1171 - 3).Prime) (_h3 : ¬ (1171 - 5).Prime) (_h4 : ¬ (1171 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1171 :=
  absurd hm (by decide)
private theorem exists_1172 (hm : (1172 % 6 = 2 ∨ 1172 % 6 = 4)) (_h1 : ¬ (1172 / 2).Prime) (_h2 : ¬ (1172 - 3).Prime) (_h3 : ¬ (1172 - 5).Prime) (_h4 : ¬ (1172 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1172 :=
  ⟨19, 1153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 (hm : (1173 % 6 = 2 ∨ 1173 % 6 = 4)) (_h1 : ¬ (1173 / 2).Prime) (_h2 : ¬ (1173 - 3).Prime) (_h3 : ¬ (1173 - 5).Prime) (_h4 : ¬ (1173 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1173 :=
  absurd hm (by decide)
private theorem exists_1174 (hm : (1174 % 6 = 2 ∨ 1174 % 6 = 4)) (_h1 : ¬ (1174 / 2).Prime) (_h2 : ¬ (1174 - 3).Prime) (_h3 : ¬ (1174 - 5).Prime) (_h4 : ¬ (1174 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1174 :=
  ⟨3, 1171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 (hm : (1175 % 6 = 2 ∨ 1175 % 6 = 4)) (_h1 : ¬ (1175 / 2).Prime) (_h2 : ¬ (1175 - 3).Prime) (_h3 : ¬ (1175 - 5).Prime) (_h4 : ¬ (1175 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1175 :=
  absurd hm (by decide)
private theorem exists_1176 (hm : (1176 % 6 = 2 ∨ 1176 % 6 = 4)) (_h1 : ¬ (1176 / 2).Prime) (_h2 : ¬ (1176 - 3).Prime) (_h3 : ¬ (1176 - 5).Prime) (_h4 : ¬ (1176 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1176 :=
  absurd hm (by decide)
private theorem exists_1177 (hm : (1177 % 6 = 2 ∨ 1177 % 6 = 4)) (_h1 : ¬ (1177 / 2).Prime) (_h2 : ¬ (1177 - 3).Prime) (_h3 : ¬ (1177 - 5).Prime) (_h4 : ¬ (1177 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1177 :=
  absurd hm (by decide)
private theorem exists_1178 (hm : (1178 % 6 = 2 ∨ 1178 % 6 = 4)) (_h1 : ¬ (1178 / 2).Prime) (_h2 : ¬ (1178 - 3).Prime) (_h3 : ¬ (1178 - 5).Prime) (_h4 : ¬ (1178 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1178 :=
  ⟨7, 1171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 (hm : (1179 % 6 = 2 ∨ 1179 % 6 = 4)) (_h1 : ¬ (1179 / 2).Prime) (_h2 : ¬ (1179 - 3).Prime) (_h3 : ¬ (1179 - 5).Prime) (_h4 : ¬ (1179 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1179 :=
  absurd hm (by decide)
private theorem exists_1180 (hm : (1180 % 6 = 2 ∨ 1180 % 6 = 4)) (_h1 : ¬ (1180 / 2).Prime) (_h2 : ¬ (1180 - 3).Prime) (_h3 : ¬ (1180 - 5).Prime) (_h4 : ¬ (1180 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1180 :=
  ⟨17, 1163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 (hm : (1181 % 6 = 2 ∨ 1181 % 6 = 4)) (_h1 : ¬ (1181 / 2).Prime) (_h2 : ¬ (1181 - 3).Prime) (_h3 : ¬ (1181 - 5).Prime) (_h4 : ¬ (1181 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1181 :=
  absurd hm (by decide)
private theorem exists_1182 (hm : (1182 % 6 = 2 ∨ 1182 % 6 = 4)) (_h1 : ¬ (1182 / 2).Prime) (_h2 : ¬ (1182 - 3).Prime) (_h3 : ¬ (1182 - 5).Prime) (_h4 : ¬ (1182 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1182 :=
  absurd hm (by decide)
private theorem exists_1183 (hm : (1183 % 6 = 2 ∨ 1183 % 6 = 4)) (_h1 : ¬ (1183 / 2).Prime) (_h2 : ¬ (1183 - 3).Prime) (_h3 : ¬ (1183 - 5).Prime) (_h4 : ¬ (1183 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1183 :=
  absurd hm (by decide)
private theorem exists_1184 (hm : (1184 % 6 = 2 ∨ 1184 % 6 = 4)) (_h1 : ¬ (1184 / 2).Prime) (_h2 : ¬ (1184 - 3).Prime) (_h3 : ¬ (1184 - 5).Prime) (_h4 : ¬ (1184 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1184 :=
  ⟨3, 1181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 (hm : (1185 % 6 = 2 ∨ 1185 % 6 = 4)) (_h1 : ¬ (1185 / 2).Prime) (_h2 : ¬ (1185 - 3).Prime) (_h3 : ¬ (1185 - 5).Prime) (_h4 : ¬ (1185 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1185 :=
  absurd hm (by decide)
private theorem exists_1186 (hm : (1186 % 6 = 2 ∨ 1186 % 6 = 4)) (_h1 : ¬ (1186 / 2).Prime) (_h2 : ¬ (1186 - 3).Prime) (_h3 : ¬ (1186 - 5).Prime) (_h4 : ¬ (1186 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1186 :=
  ⟨5, 1181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 (hm : (1187 % 6 = 2 ∨ 1187 % 6 = 4)) (_h1 : ¬ (1187 / 2).Prime) (_h2 : ¬ (1187 - 3).Prime) (_h3 : ¬ (1187 - 5).Prime) (_h4 : ¬ (1187 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1187 :=
  absurd hm (by decide)
private theorem exists_1188 (hm : (1188 % 6 = 2 ∨ 1188 % 6 = 4)) (_h1 : ¬ (1188 / 2).Prime) (_h2 : ¬ (1188 - 3).Prime) (_h3 : ¬ (1188 - 5).Prime) (_h4 : ¬ (1188 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1188 :=
  absurd hm (by decide)
private theorem exists_1189 (hm : (1189 % 6 = 2 ∨ 1189 % 6 = 4)) (_h1 : ¬ (1189 / 2).Prime) (_h2 : ¬ (1189 - 3).Prime) (_h3 : ¬ (1189 - 5).Prime) (_h4 : ¬ (1189 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1189 :=
  absurd hm (by decide)
private theorem exists_1190 (hm : (1190 % 6 = 2 ∨ 1190 % 6 = 4)) (_h1 : ¬ (1190 / 2).Prime) (_h2 : ¬ (1190 - 3).Prime) (_h3 : ¬ (1190 - 5).Prime) (_h4 : ¬ (1190 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1190 :=
  ⟨3, 1187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 (hm : (1191 % 6 = 2 ∨ 1191 % 6 = 4)) (_h1 : ¬ (1191 / 2).Prime) (_h2 : ¬ (1191 - 3).Prime) (_h3 : ¬ (1191 - 5).Prime) (_h4 : ¬ (1191 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1191 :=
  absurd hm (by decide)
private theorem exists_1192 (hm : (1192 % 6 = 2 ∨ 1192 % 6 = 4)) (_h1 : ¬ (1192 / 2).Prime) (_h2 : ¬ (1192 - 3).Prime) (_h3 : ¬ (1192 - 5).Prime) (_h4 : ¬ (1192 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1192 :=
  ⟨5, 1187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 (hm : (1193 % 6 = 2 ∨ 1193 % 6 = 4)) (_h1 : ¬ (1193 / 2).Prime) (_h2 : ¬ (1193 - 3).Prime) (_h3 : ¬ (1193 - 5).Prime) (_h4 : ¬ (1193 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1193 :=
  absurd hm (by decide)
private theorem exists_1194 (hm : (1194 % 6 = 2 ∨ 1194 % 6 = 4)) (_h1 : ¬ (1194 / 2).Prime) (_h2 : ¬ (1194 - 3).Prime) (_h3 : ¬ (1194 - 5).Prime) (_h4 : ¬ (1194 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1194 :=
  absurd hm (by decide)
private theorem exists_1195 (hm : (1195 % 6 = 2 ∨ 1195 % 6 = 4)) (_h1 : ¬ (1195 / 2).Prime) (_h2 : ¬ (1195 - 3).Prime) (_h3 : ¬ (1195 - 5).Prime) (_h4 : ¬ (1195 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1195 :=
  absurd hm (by decide)
private theorem exists_1196 (hm : (1196 % 6 = 2 ∨ 1196 % 6 = 4)) (_h1 : ¬ (1196 / 2).Prime) (_h2 : ¬ (1196 - 3).Prime) (_h3 : ¬ (1196 - 5).Prime) (_h4 : ¬ (1196 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1196 :=
  ⟨3, 1193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 (hm : (1197 % 6 = 2 ∨ 1197 % 6 = 4)) (_h1 : ¬ (1197 / 2).Prime) (_h2 : ¬ (1197 - 3).Prime) (_h3 : ¬ (1197 - 5).Prime) (_h4 : ¬ (1197 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1197 :=
  absurd hm (by decide)
private theorem exists_1198 (hm : (1198 % 6 = 2 ∨ 1198 % 6 = 4)) (_h1 : ¬ (1198 / 2).Prime) (_h2 : ¬ (1198 - 3).Prime) (_h3 : ¬ (1198 - 5).Prime) (_h4 : ¬ (1198 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1198 :=
  ⟨5, 1193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 (hm : (1199 % 6 = 2 ∨ 1199 % 6 = 4)) (_h1 : ¬ (1199 / 2).Prime) (_h2 : ¬ (1199 - 3).Prime) (_h3 : ¬ (1199 - 5).Prime) (_h4 : ¬ (1199 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1199 :=
  absurd hm (by decide)
private theorem exists_1200 (hm : (1200 % 6 = 2 ∨ 1200 % 6 = 4)) (_h1 : ¬ (1200 / 2).Prime) (_h2 : ¬ (1200 - 3).Prime) (_h3 : ¬ (1200 - 5).Prime) (_h4 : ¬ (1200 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1200 :=
  absurd hm (by decide)
private theorem exists_1201 (hm : (1201 % 6 = 2 ∨ 1201 % 6 = 4)) (_h1 : ¬ (1201 / 2).Prime) (_h2 : ¬ (1201 - 3).Prime) (_h3 : ¬ (1201 - 5).Prime) (_h4 : ¬ (1201 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1201 :=
  absurd hm (by decide)
private theorem exists_1202 (hm : (1202 % 6 = 2 ∨ 1202 % 6 = 4)) (_h1 : ¬ (1202 / 2).Prime) (_h2 : ¬ (1202 - 3).Prime) (_h3 : ¬ (1202 - 5).Prime) (_h4 : ¬ (1202 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1202 :=
  ⟨31, 1171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 (hm : (1203 % 6 = 2 ∨ 1203 % 6 = 4)) (_h1 : ¬ (1203 / 2).Prime) (_h2 : ¬ (1203 - 3).Prime) (_h3 : ¬ (1203 - 5).Prime) (_h4 : ¬ (1203 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1203 :=
  absurd hm (by decide)
private theorem exists_1204 (hm : (1204 % 6 = 2 ∨ 1204 % 6 = 4)) (_h1 : ¬ (1204 / 2).Prime) (_h2 : ¬ (1204 - 3).Prime) (_h3 : ¬ (1204 - 5).Prime) (_h4 : ¬ (1204 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1204 :=
  ⟨3, 1201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 (hm : (1205 % 6 = 2 ∨ 1205 % 6 = 4)) (_h1 : ¬ (1205 / 2).Prime) (_h2 : ¬ (1205 - 3).Prime) (_h3 : ¬ (1205 - 5).Prime) (_h4 : ¬ (1205 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1205 :=
  absurd hm (by decide)
private theorem exists_1206 (hm : (1206 % 6 = 2 ∨ 1206 % 6 = 4)) (_h1 : ¬ (1206 / 2).Prime) (_h2 : ¬ (1206 - 3).Prime) (_h3 : ¬ (1206 - 5).Prime) (_h4 : ¬ (1206 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1206 :=
  absurd hm (by decide)
private theorem exists_1207 (hm : (1207 % 6 = 2 ∨ 1207 % 6 = 4)) (_h1 : ¬ (1207 / 2).Prime) (_h2 : ¬ (1207 - 3).Prime) (_h3 : ¬ (1207 - 5).Prime) (_h4 : ¬ (1207 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1207 :=
  absurd hm (by decide)
private theorem exists_1208 (hm : (1208 % 6 = 2 ∨ 1208 % 6 = 4)) (_h1 : ¬ (1208 / 2).Prime) (_h2 : ¬ (1208 - 3).Prime) (_h3 : ¬ (1208 - 5).Prime) (_h4 : ¬ (1208 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1208 :=
  ⟨7, 1201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 (hm : (1209 % 6 = 2 ∨ 1209 % 6 = 4)) (_h1 : ¬ (1209 / 2).Prime) (_h2 : ¬ (1209 - 3).Prime) (_h3 : ¬ (1209 - 5).Prime) (_h4 : ¬ (1209 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1209 :=
  absurd hm (by decide)
private theorem exists_1210 (hm : (1210 % 6 = 2 ∨ 1210 % 6 = 4)) (_h1 : ¬ (1210 / 2).Prime) (_h2 : ¬ (1210 - 3).Prime) (_h3 : ¬ (1210 - 5).Prime) (_h4 : ¬ (1210 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1210 :=
  ⟨17, 1193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 (hm : (1211 % 6 = 2 ∨ 1211 % 6 = 4)) (_h1 : ¬ (1211 / 2).Prime) (_h2 : ¬ (1211 - 3).Prime) (_h3 : ¬ (1211 - 5).Prime) (_h4 : ¬ (1211 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1211 :=
  absurd hm (by decide)
private theorem exists_1212 (hm : (1212 % 6 = 2 ∨ 1212 % 6 = 4)) (_h1 : ¬ (1212 / 2).Prime) (_h2 : ¬ (1212 - 3).Prime) (_h3 : ¬ (1212 - 5).Prime) (_h4 : ¬ (1212 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1212 :=
  absurd hm (by decide)
private theorem exists_1213 (hm : (1213 % 6 = 2 ∨ 1213 % 6 = 4)) (_h1 : ¬ (1213 / 2).Prime) (_h2 : ¬ (1213 - 3).Prime) (_h3 : ¬ (1213 - 5).Prime) (_h4 : ¬ (1213 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1213 :=
  absurd hm (by decide)
private theorem exists_1214 (hm : (1214 % 6 = 2 ∨ 1214 % 6 = 4)) (_h1 : ¬ (1214 / 2).Prime) (_h2 : ¬ (1214 - 3).Prime) (_h3 : ¬ (1214 - 5).Prime) (_h4 : ¬ (1214 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1214 :=
  ⟨13, 1201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 (hm : (1215 % 6 = 2 ∨ 1215 % 6 = 4)) (_h1 : ¬ (1215 / 2).Prime) (_h2 : ¬ (1215 - 3).Prime) (_h3 : ¬ (1215 - 5).Prime) (_h4 : ¬ (1215 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1215 :=
  absurd hm (by decide)
private theorem exists_1216 (hm : (1216 % 6 = 2 ∨ 1216 % 6 = 4)) (_h1 : ¬ (1216 / 2).Prime) (_h2 : ¬ (1216 - 3).Prime) (_h3 : ¬ (1216 - 5).Prime) (_h4 : ¬ (1216 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1216 :=
  ⟨3, 1213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 (hm : (1217 % 6 = 2 ∨ 1217 % 6 = 4)) (_h1 : ¬ (1217 / 2).Prime) (_h2 : ¬ (1217 - 3).Prime) (_h3 : ¬ (1217 - 5).Prime) (_h4 : ¬ (1217 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1217 :=
  absurd hm (by decide)
private theorem exists_1218 (hm : (1218 % 6 = 2 ∨ 1218 % 6 = 4)) (_h1 : ¬ (1218 / 2).Prime) (_h2 : ¬ (1218 - 3).Prime) (_h3 : ¬ (1218 - 5).Prime) (_h4 : ¬ (1218 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1218 :=
  absurd hm (by decide)
private theorem exists_1219 (hm : (1219 % 6 = 2 ∨ 1219 % 6 = 4)) (_h1 : ¬ (1219 / 2).Prime) (_h2 : ¬ (1219 - 3).Prime) (_h3 : ¬ (1219 - 5).Prime) (_h4 : ¬ (1219 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1219 :=
  absurd hm (by decide)
private theorem exists_1220 (hm : (1220 % 6 = 2 ∨ 1220 % 6 = 4)) (_h1 : ¬ (1220 / 2).Prime) (_h2 : ¬ (1220 - 3).Prime) (_h3 : ¬ (1220 - 5).Prime) (_h4 : ¬ (1220 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1220 :=
  ⟨3, 1217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 (hm : (1221 % 6 = 2 ∨ 1221 % 6 = 4)) (_h1 : ¬ (1221 / 2).Prime) (_h2 : ¬ (1221 - 3).Prime) (_h3 : ¬ (1221 - 5).Prime) (_h4 : ¬ (1221 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1221 :=
  absurd hm (by decide)
private theorem exists_1222 (hm : (1222 % 6 = 2 ∨ 1222 % 6 = 4)) (_h1 : ¬ (1222 / 2).Prime) (_h2 : ¬ (1222 - 3).Prime) (_h3 : ¬ (1222 - 5).Prime) (_h4 : ¬ (1222 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1222 :=
  ⟨5, 1217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 (hm : (1223 % 6 = 2 ∨ 1223 % 6 = 4)) (_h1 : ¬ (1223 / 2).Prime) (_h2 : ¬ (1223 - 3).Prime) (_h3 : ¬ (1223 - 5).Prime) (_h4 : ¬ (1223 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1223 :=
  absurd hm (by decide)
private theorem exists_1224 (hm : (1224 % 6 = 2 ∨ 1224 % 6 = 4)) (_h1 : ¬ (1224 / 2).Prime) (_h2 : ¬ (1224 - 3).Prime) (_h3 : ¬ (1224 - 5).Prime) (_h4 : ¬ (1224 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1224 :=
  absurd hm (by decide)
private theorem exists_1225 (hm : (1225 % 6 = 2 ∨ 1225 % 6 = 4)) (_h1 : ¬ (1225 / 2).Prime) (_h2 : ¬ (1225 - 3).Prime) (_h3 : ¬ (1225 - 5).Prime) (_h4 : ¬ (1225 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1225 :=
  absurd hm (by decide)
private theorem exists_1226 (hm : (1226 % 6 = 2 ∨ 1226 % 6 = 4)) (_h1 : ¬ (1226 / 2).Prime) (_h2 : ¬ (1226 - 3).Prime) (_h3 : ¬ (1226 - 5).Prime) (_h4 : ¬ (1226 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1226 :=
  ⟨3, 1223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 (hm : (1227 % 6 = 2 ∨ 1227 % 6 = 4)) (_h1 : ¬ (1227 / 2).Prime) (_h2 : ¬ (1227 - 3).Prime) (_h3 : ¬ (1227 - 5).Prime) (_h4 : ¬ (1227 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1227 :=
  absurd hm (by decide)
private theorem exists_1228 (hm : (1228 % 6 = 2 ∨ 1228 % 6 = 4)) (_h1 : ¬ (1228 / 2).Prime) (_h2 : ¬ (1228 - 3).Prime) (_h3 : ¬ (1228 - 5).Prime) (_h4 : ¬ (1228 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1228 :=
  ⟨5, 1223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 (hm : (1229 % 6 = 2 ∨ 1229 % 6 = 4)) (_h1 : ¬ (1229 / 2).Prime) (_h2 : ¬ (1229 - 3).Prime) (_h3 : ¬ (1229 - 5).Prime) (_h4 : ¬ (1229 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1229 :=
  absurd hm (by decide)
private theorem exists_1230 (hm : (1230 % 6 = 2 ∨ 1230 % 6 = 4)) (_h1 : ¬ (1230 / 2).Prime) (_h2 : ¬ (1230 - 3).Prime) (_h3 : ¬ (1230 - 5).Prime) (_h4 : ¬ (1230 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1230 :=
  absurd hm (by decide)
private theorem exists_1231 (hm : (1231 % 6 = 2 ∨ 1231 % 6 = 4)) (_h1 : ¬ (1231 / 2).Prime) (_h2 : ¬ (1231 - 3).Prime) (_h3 : ¬ (1231 - 5).Prime) (_h4 : ¬ (1231 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1231 :=
  absurd hm (by decide)
private theorem exists_1232 (hm : (1232 % 6 = 2 ∨ 1232 % 6 = 4)) (_h1 : ¬ (1232 / 2).Prime) (_h2 : ¬ (1232 - 3).Prime) (_h3 : ¬ (1232 - 5).Prime) (_h4 : ¬ (1232 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1232 :=
  ⟨3, 1229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 (hm : (1233 % 6 = 2 ∨ 1233 % 6 = 4)) (_h1 : ¬ (1233 / 2).Prime) (_h2 : ¬ (1233 - 3).Prime) (_h3 : ¬ (1233 - 5).Prime) (_h4 : ¬ (1233 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1233 :=
  absurd hm (by decide)
private theorem exists_1234 (hm : (1234 % 6 = 2 ∨ 1234 % 6 = 4)) (_h1 : ¬ (1234 / 2).Prime) (_h2 : ¬ (1234 - 3).Prime) (_h3 : ¬ (1234 - 5).Prime) (_h4 : ¬ (1234 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1234 :=
  ⟨3, 1231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 (hm : (1235 % 6 = 2 ∨ 1235 % 6 = 4)) (_h1 : ¬ (1235 / 2).Prime) (_h2 : ¬ (1235 - 3).Prime) (_h3 : ¬ (1235 - 5).Prime) (_h4 : ¬ (1235 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1235 :=
  absurd hm (by decide)
private theorem exists_1236 (hm : (1236 % 6 = 2 ∨ 1236 % 6 = 4)) (_h1 : ¬ (1236 / 2).Prime) (_h2 : ¬ (1236 - 3).Prime) (_h3 : ¬ (1236 - 5).Prime) (_h4 : ¬ (1236 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1236 :=
  absurd hm (by decide)
private theorem exists_1237 (hm : (1237 % 6 = 2 ∨ 1237 % 6 = 4)) (_h1 : ¬ (1237 / 2).Prime) (_h2 : ¬ (1237 - 3).Prime) (_h3 : ¬ (1237 - 5).Prime) (_h4 : ¬ (1237 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1237 :=
  absurd hm (by decide)
private theorem exists_1238 (hm : (1238 % 6 = 2 ∨ 1238 % 6 = 4)) (_h1 : ¬ (1238 / 2).Prime) (_h2 : ¬ (1238 - 3).Prime) (_h3 : ¬ (1238 - 5).Prime) (_h4 : ¬ (1238 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1238 :=
  ⟨7, 1231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 (hm : (1239 % 6 = 2 ∨ 1239 % 6 = 4)) (_h1 : ¬ (1239 / 2).Prime) (_h2 : ¬ (1239 - 3).Prime) (_h3 : ¬ (1239 - 5).Prime) (_h4 : ¬ (1239 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1239 :=
  absurd hm (by decide)
private theorem exists_1240 (hm : (1240 % 6 = 2 ∨ 1240 % 6 = 4)) (_h1 : ¬ (1240 / 2).Prime) (_h2 : ¬ (1240 - 3).Prime) (_h3 : ¬ (1240 - 5).Prime) (_h4 : ¬ (1240 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1240 :=
  ⟨3, 1237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 (hm : (1241 % 6 = 2 ∨ 1241 % 6 = 4)) (_h1 : ¬ (1241 / 2).Prime) (_h2 : ¬ (1241 - 3).Prime) (_h3 : ¬ (1241 - 5).Prime) (_h4 : ¬ (1241 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1241 :=
  absurd hm (by decide)
private theorem exists_1242 (hm : (1242 % 6 = 2 ∨ 1242 % 6 = 4)) (_h1 : ¬ (1242 / 2).Prime) (_h2 : ¬ (1242 - 3).Prime) (_h3 : ¬ (1242 - 5).Prime) (_h4 : ¬ (1242 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1242 :=
  absurd hm (by decide)
private theorem exists_1243 (hm : (1243 % 6 = 2 ∨ 1243 % 6 = 4)) (_h1 : ¬ (1243 / 2).Prime) (_h2 : ¬ (1243 - 3).Prime) (_h3 : ¬ (1243 - 5).Prime) (_h4 : ¬ (1243 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1243 :=
  absurd hm (by decide)
private theorem exists_1244 (hm : (1244 % 6 = 2 ∨ 1244 % 6 = 4)) (_h1 : ¬ (1244 / 2).Prime) (_h2 : ¬ (1244 - 3).Prime) (_h3 : ¬ (1244 - 5).Prime) (_h4 : ¬ (1244 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1244 :=
  ⟨7, 1237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 (hm : (1245 % 6 = 2 ∨ 1245 % 6 = 4)) (_h1 : ¬ (1245 / 2).Prime) (_h2 : ¬ (1245 - 3).Prime) (_h3 : ¬ (1245 - 5).Prime) (_h4 : ¬ (1245 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1245 :=
  absurd hm (by decide)
private theorem exists_1246 (hm : (1246 % 6 = 2 ∨ 1246 % 6 = 4)) (_h1 : ¬ (1246 / 2).Prime) (_h2 : ¬ (1246 - 3).Prime) (_h3 : ¬ (1246 - 5).Prime) (_h4 : ¬ (1246 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1246 :=
  ⟨17, 1229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 (hm : (1247 % 6 = 2 ∨ 1247 % 6 = 4)) (_h1 : ¬ (1247 / 2).Prime) (_h2 : ¬ (1247 - 3).Prime) (_h3 : ¬ (1247 - 5).Prime) (_h4 : ¬ (1247 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1247 :=
  absurd hm (by decide)
private theorem exists_1248 (hm : (1248 % 6 = 2 ∨ 1248 % 6 = 4)) (_h1 : ¬ (1248 / 2).Prime) (_h2 : ¬ (1248 - 3).Prime) (_h3 : ¬ (1248 - 5).Prime) (_h4 : ¬ (1248 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1248 :=
  absurd hm (by decide)
private theorem exists_1249 (hm : (1249 % 6 = 2 ∨ 1249 % 6 = 4)) (_h1 : ¬ (1249 / 2).Prime) (_h2 : ¬ (1249 - 3).Prime) (_h3 : ¬ (1249 - 5).Prime) (_h4 : ¬ (1249 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1249 :=
  absurd hm (by decide)
private theorem exists_1250 (hm : (1250 % 6 = 2 ∨ 1250 % 6 = 4)) (_h1 : ¬ (1250 / 2).Prime) (_h2 : ¬ (1250 - 3).Prime) (_h3 : ¬ (1250 - 5).Prime) (_h4 : ¬ (1250 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1250 :=
  ⟨13, 1237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 (hm : (1251 % 6 = 2 ∨ 1251 % 6 = 4)) (_h1 : ¬ (1251 / 2).Prime) (_h2 : ¬ (1251 - 3).Prime) (_h3 : ¬ (1251 - 5).Prime) (_h4 : ¬ (1251 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1251 :=
  absurd hm (by decide)
private theorem exists_1252 (hm : (1252 % 6 = 2 ∨ 1252 % 6 = 4)) (_h1 : ¬ (1252 / 2).Prime) (_h2 : ¬ (1252 - 3).Prime) (_h3 : ¬ (1252 - 5).Prime) (_h4 : ¬ (1252 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1252 :=
  ⟨3, 1249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 (hm : (1253 % 6 = 2 ∨ 1253 % 6 = 4)) (_h1 : ¬ (1253 / 2).Prime) (_h2 : ¬ (1253 - 3).Prime) (_h3 : ¬ (1253 - 5).Prime) (_h4 : ¬ (1253 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1253 :=
  absurd hm (by decide)
private theorem exists_1254 (hm : (1254 % 6 = 2 ∨ 1254 % 6 = 4)) (_h1 : ¬ (1254 / 2).Prime) (_h2 : ¬ (1254 - 3).Prime) (_h3 : ¬ (1254 - 5).Prime) (_h4 : ¬ (1254 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1254 :=
  absurd hm (by decide)
private theorem exists_1255 (hm : (1255 % 6 = 2 ∨ 1255 % 6 = 4)) (_h1 : ¬ (1255 / 2).Prime) (_h2 : ¬ (1255 - 3).Prime) (_h3 : ¬ (1255 - 5).Prime) (_h4 : ¬ (1255 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1255 :=
  absurd hm (by decide)
private theorem exists_1256 (hm : (1256 % 6 = 2 ∨ 1256 % 6 = 4)) (_h1 : ¬ (1256 / 2).Prime) (_h2 : ¬ (1256 - 3).Prime) (_h3 : ¬ (1256 - 5).Prime) (_h4 : ¬ (1256 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1256 :=
  ⟨7, 1249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 (hm : (1257 % 6 = 2 ∨ 1257 % 6 = 4)) (_h1 : ¬ (1257 / 2).Prime) (_h2 : ¬ (1257 - 3).Prime) (_h3 : ¬ (1257 - 5).Prime) (_h4 : ¬ (1257 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1257 :=
  absurd hm (by decide)
private theorem exists_1258 (hm : (1258 % 6 = 2 ∨ 1258 % 6 = 4)) (_h1 : ¬ (1258 / 2).Prime) (_h2 : ¬ (1258 - 3).Prime) (_h3 : ¬ (1258 - 5).Prime) (_h4 : ¬ (1258 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1258 :=
  ⟨29, 1229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 (hm : (1259 % 6 = 2 ∨ 1259 % 6 = 4)) (_h1 : ¬ (1259 / 2).Prime) (_h2 : ¬ (1259 - 3).Prime) (_h3 : ¬ (1259 - 5).Prime) (_h4 : ¬ (1259 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1259 :=
  absurd hm (by decide)
private theorem exists_1260 (hm : (1260 % 6 = 2 ∨ 1260 % 6 = 4)) (_h1 : ¬ (1260 / 2).Prime) (_h2 : ¬ (1260 - 3).Prime) (_h3 : ¬ (1260 - 5).Prime) (_h4 : ¬ (1260 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1260 :=
  absurd hm (by decide)

private theorem block_1111_1135 (m : ℕ) (hlo : 1111 ≤ m) (hhi : m ≤ 1135) (h0 : (m % 6 = 2 ∨ m % 6 = 4)) (h1 : ¬ (m / 2).Prime) (h2 : ¬ (m - 3).Prime) (h3 : ¬ (m - 5).Prime) (h4 : ¬ (m - 7).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_1111 h0 h1 h2 h3 h4
  · exact exists_1112 h0 h1 h2 h3 h4
  · exact exists_1113 h0 h1 h2 h3 h4
  · exact exists_1114 h0 h1 h2 h3 h4
  · exact exists_1115 h0 h1 h2 h3 h4
  · exact exists_1116 h0 h1 h2 h3 h4
  · exact exists_1117 h0 h1 h2 h3 h4
  · exact exists_1118 h0 h1 h2 h3 h4
  · exact exists_1119 h0 h1 h2 h3 h4
  · exact exists_1120 h0 h1 h2 h3 h4
  · exact exists_1121 h0 h1 h2 h3 h4
  · exact exists_1122 h0 h1 h2 h3 h4
  · exact exists_1123 h0 h1 h2 h3 h4
  · exact exists_1124 h0 h1 h2 h3 h4
  · exact exists_1125 h0 h1 h2 h3 h4
  · exact exists_1126 h0 h1 h2 h3 h4
  · exact exists_1127 h0 h1 h2 h3 h4
  · exact exists_1128 h0 h1 h2 h3 h4
  · exact exists_1129 h0 h1 h2 h3 h4
  · exact exists_1130 h0 h1 h2 h3 h4
  · exact exists_1131 h0 h1 h2 h3 h4
  · exact exists_1132 h0 h1 h2 h3 h4
  · exact exists_1133 h0 h1 h2 h3 h4
  · exact exists_1134 h0 h1 h2 h3 h4
  · exact exists_1135 h0 h1 h2 h3 h4
private theorem block_1136_1160 (m : ℕ) (hlo : 1136 ≤ m) (hhi : m ≤ 1160) (h0 : (m % 6 = 2 ∨ m % 6 = 4)) (h1 : ¬ (m / 2).Prime) (h2 : ¬ (m - 3).Prime) (h3 : ¬ (m - 5).Prime) (h4 : ¬ (m - 7).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_1136 h0 h1 h2 h3 h4
  · exact exists_1137 h0 h1 h2 h3 h4
  · exact exists_1138 h0 h1 h2 h3 h4
  · exact exists_1139 h0 h1 h2 h3 h4
  · exact exists_1140 h0 h1 h2 h3 h4
  · exact exists_1141 h0 h1 h2 h3 h4
  · exact exists_1142 h0 h1 h2 h3 h4
  · exact exists_1143 h0 h1 h2 h3 h4
  · exact exists_1144 h0 h1 h2 h3 h4
  · exact exists_1145 h0 h1 h2 h3 h4
  · exact exists_1146 h0 h1 h2 h3 h4
  · exact exists_1147 h0 h1 h2 h3 h4
  · exact exists_1148 h0 h1 h2 h3 h4
  · exact exists_1149 h0 h1 h2 h3 h4
  · exact exists_1150 h0 h1 h2 h3 h4
  · exact exists_1151 h0 h1 h2 h3 h4
  · exact exists_1152 h0 h1 h2 h3 h4
  · exact exists_1153 h0 h1 h2 h3 h4
  · exact exists_1154 h0 h1 h2 h3 h4
  · exact exists_1155 h0 h1 h2 h3 h4
  · exact exists_1156 h0 h1 h2 h3 h4
  · exact exists_1157 h0 h1 h2 h3 h4
  · exact exists_1158 h0 h1 h2 h3 h4
  · exact exists_1159 h0 h1 h2 h3 h4
  · exact exists_1160 h0 h1 h2 h3 h4
private theorem block_1161_1185 (m : ℕ) (hlo : 1161 ≤ m) (hhi : m ≤ 1185) (h0 : (m % 6 = 2 ∨ m % 6 = 4)) (h1 : ¬ (m / 2).Prime) (h2 : ¬ (m - 3).Prime) (h3 : ¬ (m - 5).Prime) (h4 : ¬ (m - 7).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_1161 h0 h1 h2 h3 h4
  · exact exists_1162 h0 h1 h2 h3 h4
  · exact exists_1163 h0 h1 h2 h3 h4
  · exact exists_1164 h0 h1 h2 h3 h4
  · exact exists_1165 h0 h1 h2 h3 h4
  · exact exists_1166 h0 h1 h2 h3 h4
  · exact exists_1167 h0 h1 h2 h3 h4
  · exact exists_1168 h0 h1 h2 h3 h4
  · exact exists_1169 h0 h1 h2 h3 h4
  · exact exists_1170 h0 h1 h2 h3 h4
  · exact exists_1171 h0 h1 h2 h3 h4
  · exact exists_1172 h0 h1 h2 h3 h4
  · exact exists_1173 h0 h1 h2 h3 h4
  · exact exists_1174 h0 h1 h2 h3 h4
  · exact exists_1175 h0 h1 h2 h3 h4
  · exact exists_1176 h0 h1 h2 h3 h4
  · exact exists_1177 h0 h1 h2 h3 h4
  · exact exists_1178 h0 h1 h2 h3 h4
  · exact exists_1179 h0 h1 h2 h3 h4
  · exact exists_1180 h0 h1 h2 h3 h4
  · exact exists_1181 h0 h1 h2 h3 h4
  · exact exists_1182 h0 h1 h2 h3 h4
  · exact exists_1183 h0 h1 h2 h3 h4
  · exact exists_1184 h0 h1 h2 h3 h4
  · exact exists_1185 h0 h1 h2 h3 h4
private theorem block_1186_1210 (m : ℕ) (hlo : 1186 ≤ m) (hhi : m ≤ 1210) (h0 : (m % 6 = 2 ∨ m % 6 = 4)) (h1 : ¬ (m / 2).Prime) (h2 : ¬ (m - 3).Prime) (h3 : ¬ (m - 5).Prime) (h4 : ¬ (m - 7).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_1186 h0 h1 h2 h3 h4
  · exact exists_1187 h0 h1 h2 h3 h4
  · exact exists_1188 h0 h1 h2 h3 h4
  · exact exists_1189 h0 h1 h2 h3 h4
  · exact exists_1190 h0 h1 h2 h3 h4
  · exact exists_1191 h0 h1 h2 h3 h4
  · exact exists_1192 h0 h1 h2 h3 h4
  · exact exists_1193 h0 h1 h2 h3 h4
  · exact exists_1194 h0 h1 h2 h3 h4
  · exact exists_1195 h0 h1 h2 h3 h4
  · exact exists_1196 h0 h1 h2 h3 h4
  · exact exists_1197 h0 h1 h2 h3 h4
  · exact exists_1198 h0 h1 h2 h3 h4
  · exact exists_1199 h0 h1 h2 h3 h4
  · exact exists_1200 h0 h1 h2 h3 h4
  · exact exists_1201 h0 h1 h2 h3 h4
  · exact exists_1202 h0 h1 h2 h3 h4
  · exact exists_1203 h0 h1 h2 h3 h4
  · exact exists_1204 h0 h1 h2 h3 h4
  · exact exists_1205 h0 h1 h2 h3 h4
  · exact exists_1206 h0 h1 h2 h3 h4
  · exact exists_1207 h0 h1 h2 h3 h4
  · exact exists_1208 h0 h1 h2 h3 h4
  · exact exists_1209 h0 h1 h2 h3 h4
  · exact exists_1210 h0 h1 h2 h3 h4
private theorem block_1211_1235 (m : ℕ) (hlo : 1211 ≤ m) (hhi : m ≤ 1235) (h0 : (m % 6 = 2 ∨ m % 6 = 4)) (h1 : ¬ (m / 2).Prime) (h2 : ¬ (m - 3).Prime) (h3 : ¬ (m - 5).Prime) (h4 : ¬ (m - 7).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_1211 h0 h1 h2 h3 h4
  · exact exists_1212 h0 h1 h2 h3 h4
  · exact exists_1213 h0 h1 h2 h3 h4
  · exact exists_1214 h0 h1 h2 h3 h4
  · exact exists_1215 h0 h1 h2 h3 h4
  · exact exists_1216 h0 h1 h2 h3 h4
  · exact exists_1217 h0 h1 h2 h3 h4
  · exact exists_1218 h0 h1 h2 h3 h4
  · exact exists_1219 h0 h1 h2 h3 h4
  · exact exists_1220 h0 h1 h2 h3 h4
  · exact exists_1221 h0 h1 h2 h3 h4
  · exact exists_1222 h0 h1 h2 h3 h4
  · exact exists_1223 h0 h1 h2 h3 h4
  · exact exists_1224 h0 h1 h2 h3 h4
  · exact exists_1225 h0 h1 h2 h3 h4
  · exact exists_1226 h0 h1 h2 h3 h4
  · exact exists_1227 h0 h1 h2 h3 h4
  · exact exists_1228 h0 h1 h2 h3 h4
  · exact exists_1229 h0 h1 h2 h3 h4
  · exact exists_1230 h0 h1 h2 h3 h4
  · exact exists_1231 h0 h1 h2 h3 h4
  · exact exists_1232 h0 h1 h2 h3 h4
  · exact exists_1233 h0 h1 h2 h3 h4
  · exact exists_1234 h0 h1 h2 h3 h4
  · exact exists_1235 h0 h1 h2 h3 h4
private theorem block_1236_1260 (m : ℕ) (hlo : 1236 ≤ m) (hhi : m ≤ 1260) (h0 : (m % 6 = 2 ∨ m % 6 = 4)) (h1 : ¬ (m / 2).Prime) (h2 : ¬ (m - 3).Prime) (h3 : ¬ (m - 5).Prime) (h4 : ¬ (m - 7).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_1236 h0 h1 h2 h3 h4
  · exact exists_1237 h0 h1 h2 h3 h4
  · exact exists_1238 h0 h1 h2 h3 h4
  · exact exists_1239 h0 h1 h2 h3 h4
  · exact exists_1240 h0 h1 h2 h3 h4
  · exact exists_1241 h0 h1 h2 h3 h4
  · exact exists_1242 h0 h1 h2 h3 h4
  · exact exists_1243 h0 h1 h2 h3 h4
  · exact exists_1244 h0 h1 h2 h3 h4
  · exact exists_1245 h0 h1 h2 h3 h4
  · exact exists_1246 h0 h1 h2 h3 h4
  · exact exists_1247 h0 h1 h2 h3 h4
  · exact exists_1248 h0 h1 h2 h3 h4
  · exact exists_1249 h0 h1 h2 h3 h4
  · exact exists_1250 h0 h1 h2 h3 h4
  · exact exists_1251 h0 h1 h2 h3 h4
  · exact exists_1252 h0 h1 h2 h3 h4
  · exact exists_1253 h0 h1 h2 h3 h4
  · exact exists_1254 h0 h1 h2 h3 h4
  · exact exists_1255 h0 h1 h2 h3 h4
  · exact exists_1256 h0 h1 h2 h3 h4
  · exact exists_1257 h0 h1 h2 h3 h4
  · exact exists_1258 h0 h1 h2 h3 h4
  · exact exists_1259 h0 h1 h2 h3 h4
  · exact exists_1260 h0 h1 h2 h3 h4

private theorem of_range (m : ℕ) (hlo : 1111 ≤ m) (hN : m ≤ 1260) (h0 : (m % 6 = 2 ∨ m % 6 = 4)) (h1 : ¬ (m / 2).Prime) (h2 : ¬ (m - 3).Prime) (h3 : ¬ (m - 5).Prime) (h4 : ¬ (m - 7).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  rcases Nat.lt_or_ge m 1136 with h1136 | h1136
  · exact block_1111_1135 m hlo (Nat.lt_succ_iff.mp h1136) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge m 1161 with h1161 | h1161
  · exact block_1136_1160 m h1136 (Nat.lt_succ_iff.mp h1161) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge m 1186 with h1186 | h1186
  · exact block_1161_1185 m h1161 (Nat.lt_succ_iff.mp h1186) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge m 1211 with h1211 | h1211
  · exact block_1186_1210 m h1186 (Nat.lt_succ_iff.mp h1211) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge m 1236 with h1236 | h1236
  · exact block_1211_1235 m h1211 (Nat.lt_succ_iff.mp h1236) h0 h1 h2 h3 h4
  exact block_1236_1260 m h1236 hN h0 h1 h2 h3 h4

def H1 : Prop := ∀ m : ℕ, 1110 < m → m ≤ 1260 → (m % 6 = 2 ∨ m % 6 = 4) → ¬ (m / 2).Prime → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 7).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

def H2 : Prop := ∀ m : ℕ, 1260 < m → (m % 6 = 2 ∨ m % 6 = 4) → ¬ (m / 2).Prime → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 7).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1 h2 h3 h4
  have hl : 1111 ≤ m := by omega
  exact of_range m hl hhi h0 h1 h2 h3 h4

theorem main : H1 → H2 → OMA.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0 a1 a2 a3 a4
  by_cases hle : m ≤ 1260
  · exact h1 m hlo hle a0 a1 a2 a3 a4
  · exact h2 m (by omega) a0 a1 a2 a3 a4

end OMA.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
