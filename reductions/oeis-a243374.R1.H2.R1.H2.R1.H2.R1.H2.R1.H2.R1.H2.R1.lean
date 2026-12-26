import OMAReductions.R_oeis_a243374_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a243374.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1250 (cases in [1101, 1250]). -/

open OMA.S_oeis_a243374

namespace OMA.R_oeis_a243374_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1101 (hd : 1101 % 10 = 1 ∨ 1101 % 10 = 3 ∨ 1101 % 10 = 7 ∨ 1101 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1101 k).Prime ∧ (cat k 1101).Prime :=
  ⟨29, by norm_num, by rw [show cat 1101 29 = 110129 by decide]; norm_num, by rw [show cat 29 1101 = 291101 by decide]; norm_num⟩
private theorem exists_1102 (hd : 1102 % 10 = 1 ∨ 1102 % 10 = 3 ∨ 1102 % 10 = 7 ∨ 1102 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1102 k).Prime ∧ (cat k 1102).Prime :=
  by omega
private theorem exists_1103 (hd : 1103 % 10 = 1 ∨ 1103 % 10 = 3 ∨ 1103 % 10 = 7 ∨ 1103 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1103 k).Prime ∧ (cat k 1103).Prime :=
  ⟨11, by norm_num, by rw [show cat 1103 11 = 110311 by decide]; norm_num, by rw [show cat 11 1103 = 111103 by decide]; norm_num⟩
private theorem exists_1104 (hd : 1104 % 10 = 1 ∨ 1104 % 10 = 3 ∨ 1104 % 10 = 7 ∨ 1104 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1104 k).Prime ∧ (cat k 1104).Prime :=
  by omega
private theorem exists_1105 (hd : 1105 % 10 = 1 ∨ 1105 % 10 = 3 ∨ 1105 % 10 = 7 ∨ 1105 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1105 k).Prime ∧ (cat k 1105).Prime :=
  by omega
private theorem exists_1106 (hd : 1106 % 10 = 1 ∨ 1106 % 10 = 3 ∨ 1106 % 10 = 7 ∨ 1106 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1106 k).Prime ∧ (cat k 1106).Prime :=
  by omega
private theorem exists_1107 (hd : 1107 % 10 = 1 ∨ 1107 % 10 = 3 ∨ 1107 % 10 = 7 ∨ 1107 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1107 k).Prime ∧ (cat k 1107).Prime :=
  ⟨29, by norm_num, by rw [show cat 1107 29 = 110729 by decide]; norm_num, by rw [show cat 29 1107 = 291107 by decide]; norm_num⟩
private theorem exists_1108 (hd : 1108 % 10 = 1 ∨ 1108 % 10 = 3 ∨ 1108 % 10 = 7 ∨ 1108 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1108 k).Prime ∧ (cat k 1108).Prime :=
  by omega
private theorem exists_1109 (hd : 1109 % 10 = 1 ∨ 1109 % 10 = 3 ∨ 1109 % 10 = 7 ∨ 1109 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1109 k).Prime ∧ (cat k 1109).Prime :=
  ⟨23, by norm_num, by rw [show cat 1109 23 = 110923 by decide]; norm_num, by rw [show cat 23 1109 = 231109 by decide]; norm_num⟩
private theorem exists_1110 (hd : 1110 % 10 = 1 ∨ 1110 % 10 = 3 ∨ 1110 % 10 = 7 ∨ 1110 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1110 k).Prime ∧ (cat k 1110).Prime :=
  by omega
private theorem exists_1111 (hd : 1111 % 10 = 1 ∨ 1111 % 10 = 3 ∨ 1111 % 10 = 7 ∨ 1111 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1111 k).Prime ∧ (cat k 1111).Prime :=
  ⟨91, by norm_num, by rw [show cat 1111 91 = 111191 by decide]; norm_num, by rw [show cat 91 1111 = 911111 by decide]; norm_num⟩
private theorem exists_1112 (hd : 1112 % 10 = 1 ∨ 1112 % 10 = 3 ∨ 1112 % 10 = 7 ∨ 1112 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1112 k).Prime ∧ (cat k 1112).Prime :=
  by omega
private theorem exists_1113 (hd : 1113 % 10 = 1 ∨ 1113 % 10 = 3 ∨ 1113 % 10 = 7 ∨ 1113 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1113 k).Prime ∧ (cat k 1113).Prime :=
  ⟨1, by norm_num, by rw [show cat 1113 1 = 11131 by decide]; norm_num, by rw [show cat 1 1113 = 11113 by decide]; norm_num⟩
private theorem exists_1114 (hd : 1114 % 10 = 1 ∨ 1114 % 10 = 3 ∨ 1114 % 10 = 7 ∨ 1114 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1114 k).Prime ∧ (cat k 1114).Prime :=
  by omega
private theorem exists_1115 (hd : 1115 % 10 = 1 ∨ 1115 % 10 = 3 ∨ 1115 % 10 = 7 ∨ 1115 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1115 k).Prime ∧ (cat k 1115).Prime :=
  by omega
private theorem exists_1116 (hd : 1116 % 10 = 1 ∨ 1116 % 10 = 3 ∨ 1116 % 10 = 7 ∨ 1116 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1116 k).Prime ∧ (cat k 1116).Prime :=
  by omega
private theorem exists_1117 (hd : 1117 % 10 = 1 ∨ 1117 % 10 = 3 ∨ 1117 % 10 = 7 ∨ 1117 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1117 k).Prime ∧ (cat k 1117).Prime :=
  ⟨1, by norm_num, by rw [show cat 1117 1 = 11171 by decide]; norm_num, by rw [show cat 1 1117 = 11117 by decide]; norm_num⟩
private theorem exists_1118 (hd : 1118 % 10 = 1 ∨ 1118 % 10 = 3 ∨ 1118 % 10 = 7 ∨ 1118 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1118 k).Prime ∧ (cat k 1118).Prime :=
  by omega
private theorem exists_1119 (hd : 1119 % 10 = 1 ∨ 1119 % 10 = 3 ∨ 1119 % 10 = 7 ∨ 1119 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1119 k).Prime ∧ (cat k 1119).Prime :=
  ⟨7, by norm_num, by rw [show cat 1119 7 = 11197 by decide]; norm_num, by rw [show cat 7 1119 = 71119 by decide]; norm_num⟩
private theorem exists_1120 (hd : 1120 % 10 = 1 ∨ 1120 % 10 = 3 ∨ 1120 % 10 = 7 ∨ 1120 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1120 k).Prime ∧ (cat k 1120).Prime :=
  by omega
private theorem exists_1121 (hd : 1121 % 10 = 1 ∨ 1121 % 10 = 3 ∨ 1121 % 10 = 7 ∨ 1121 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1121 k).Prime ∧ (cat k 1121).Prime :=
  ⟨3, by norm_num, by rw [show cat 1121 3 = 11213 by decide]; norm_num, by rw [show cat 3 1121 = 31121 by decide]; norm_num⟩
private theorem exists_1122 (hd : 1122 % 10 = 1 ∨ 1122 % 10 = 3 ∨ 1122 % 10 = 7 ∨ 1122 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1122 k).Prime ∧ (cat k 1122).Prime :=
  by omega
private theorem exists_1123 (hd : 1123 % 10 = 1 ∨ 1123 % 10 = 3 ∨ 1123 % 10 = 7 ∨ 1123 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1123 k).Prime ∧ (cat k 1123).Prime :=
  ⟨31, by norm_num, by rw [show cat 1123 31 = 112331 by decide]; norm_num, by rw [show cat 31 1123 = 311123 by decide]; norm_num⟩
private theorem exists_1124 (hd : 1124 % 10 = 1 ∨ 1124 % 10 = 3 ∨ 1124 % 10 = 7 ∨ 1124 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1124 k).Prime ∧ (cat k 1124).Prime :=
  by omega
private theorem exists_1125 (hd : 1125 % 10 = 1 ∨ 1125 % 10 = 3 ∨ 1125 % 10 = 7 ∨ 1125 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1125 k).Prime ∧ (cat k 1125).Prime :=
  by omega
private theorem exists_1126 (hd : 1126 % 10 = 1 ∨ 1126 % 10 = 3 ∨ 1126 % 10 = 7 ∨ 1126 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1126 k).Prime ∧ (cat k 1126).Prime :=
  by omega
private theorem exists_1127 (hd : 1127 % 10 = 1 ∨ 1127 % 10 = 3 ∨ 1127 % 10 = 7 ∨ 1127 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1127 k).Prime ∧ (cat k 1127).Prime :=
  ⟨9, by norm_num, by rw [show cat 1127 9 = 11279 by decide]; norm_num, by rw [show cat 9 1127 = 91127 by decide]; norm_num⟩
private theorem exists_1128 (hd : 1128 % 10 = 1 ∨ 1128 % 10 = 3 ∨ 1128 % 10 = 7 ∨ 1128 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1128 k).Prime ∧ (cat k 1128).Prime :=
  by omega
private theorem exists_1129 (hd : 1129 % 10 = 1 ∨ 1129 % 10 = 3 ∨ 1129 % 10 = 7 ∨ 1129 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1129 k).Prime ∧ (cat k 1129).Prime :=
  ⟨9, by norm_num, by rw [show cat 1129 9 = 11299 by decide]; norm_num, by rw [show cat 9 1129 = 91129 by decide]; norm_num⟩
private theorem exists_1130 (hd : 1130 % 10 = 1 ∨ 1130 % 10 = 3 ∨ 1130 % 10 = 7 ∨ 1130 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1130 k).Prime ∧ (cat k 1130).Prime :=
  by omega
private theorem exists_1131 (hd : 1131 % 10 = 1 ∨ 1131 % 10 = 3 ∨ 1131 % 10 = 7 ∨ 1131 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1131 k).Prime ∧ (cat k 1131).Prime :=
  ⟨1, by norm_num, by rw [show cat 1131 1 = 11311 by decide]; norm_num, by rw [show cat 1 1131 = 11131 by decide]; norm_num⟩
private theorem exists_1132 (hd : 1132 % 10 = 1 ∨ 1132 % 10 = 3 ∨ 1132 % 10 = 7 ∨ 1132 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1132 k).Prime ∧ (cat k 1132).Prime :=
  by omega
private theorem exists_1133 (hd : 1133 % 10 = 1 ∨ 1133 % 10 = 3 ∨ 1133 % 10 = 7 ∨ 1133 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1133 k).Prime ∧ (cat k 1133).Prime :=
  ⟨57, by norm_num, by rw [show cat 1133 57 = 113357 by decide]; norm_num, by rw [show cat 57 1133 = 571133 by decide]; norm_num⟩
private theorem exists_1134 (hd : 1134 % 10 = 1 ∨ 1134 % 10 = 3 ∨ 1134 % 10 = 7 ∨ 1134 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1134 k).Prime ∧ (cat k 1134).Prime :=
  by omega
private theorem exists_1135 (hd : 1135 % 10 = 1 ∨ 1135 % 10 = 3 ∨ 1135 % 10 = 7 ∨ 1135 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1135 k).Prime ∧ (cat k 1135).Prime :=
  by omega
private theorem exists_1136 (hd : 1136 % 10 = 1 ∨ 1136 % 10 = 3 ∨ 1136 % 10 = 7 ∨ 1136 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1136 k).Prime ∧ (cat k 1136).Prime :=
  by omega
private theorem exists_1137 (hd : 1137 % 10 = 1 ∨ 1137 % 10 = 3 ∨ 1137 % 10 = 7 ∨ 1137 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1137 k).Prime ∧ (cat k 1137).Prime :=
  ⟨19, by norm_num, by rw [show cat 1137 19 = 113719 by decide]; norm_num, by rw [show cat 19 1137 = 191137 by decide]; norm_num⟩
private theorem exists_1138 (hd : 1138 % 10 = 1 ∨ 1138 % 10 = 3 ∨ 1138 % 10 = 7 ∨ 1138 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1138 k).Prime ∧ (cat k 1138).Prime :=
  by omega
private theorem exists_1139 (hd : 1139 % 10 = 1 ∨ 1139 % 10 = 3 ∨ 1139 % 10 = 7 ∨ 1139 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1139 k).Prime ∧ (cat k 1139).Prime :=
  ⟨3, by norm_num, by rw [show cat 1139 3 = 11393 by decide]; norm_num, by rw [show cat 3 1139 = 31139 by decide]; norm_num⟩
private theorem exists_1140 (hd : 1140 % 10 = 1 ∨ 1140 % 10 = 3 ∨ 1140 % 10 = 7 ∨ 1140 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1140 k).Prime ∧ (cat k 1140).Prime :=
  by omega
private theorem exists_1141 (hd : 1141 % 10 = 1 ∨ 1141 % 10 = 3 ∨ 1141 % 10 = 7 ∨ 1141 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1141 k).Prime ∧ (cat k 1141).Prime :=
  ⟨43, by norm_num, by rw [show cat 1141 43 = 114143 by decide]; norm_num, by rw [show cat 43 1141 = 431141 by decide]; norm_num⟩
private theorem exists_1142 (hd : 1142 % 10 = 1 ∨ 1142 % 10 = 3 ∨ 1142 % 10 = 7 ∨ 1142 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1142 k).Prime ∧ (cat k 1142).Prime :=
  by omega
private theorem exists_1143 (hd : 1143 % 10 = 1 ∨ 1143 % 10 = 3 ∨ 1143 % 10 = 7 ∨ 1143 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1143 k).Prime ∧ (cat k 1143).Prime :=
  ⟨7, by norm_num, by rw [show cat 1143 7 = 11437 by decide]; norm_num, by rw [show cat 7 1143 = 71143 by decide]; norm_num⟩
private theorem exists_1144 (hd : 1144 % 10 = 1 ∨ 1144 % 10 = 3 ∨ 1144 % 10 = 7 ∨ 1144 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1144 k).Prime ∧ (cat k 1144).Prime :=
  by omega
private theorem exists_1145 (hd : 1145 % 10 = 1 ∨ 1145 % 10 = 3 ∨ 1145 % 10 = 7 ∨ 1145 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1145 k).Prime ∧ (cat k 1145).Prime :=
  by omega
private theorem exists_1146 (hd : 1146 % 10 = 1 ∨ 1146 % 10 = 3 ∨ 1146 % 10 = 7 ∨ 1146 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1146 k).Prime ∧ (cat k 1146).Prime :=
  by omega
private theorem exists_1147 (hd : 1147 % 10 = 1 ∨ 1147 % 10 = 3 ∨ 1147 % 10 = 7 ∨ 1147 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1147 k).Prime ∧ (cat k 1147).Prime :=
  ⟨43, by norm_num, by rw [show cat 1147 43 = 114743 by decide]; norm_num, by rw [show cat 43 1147 = 431147 by decide]; norm_num⟩
private theorem exists_1148 (hd : 1148 % 10 = 1 ∨ 1148 % 10 = 3 ∨ 1148 % 10 = 7 ∨ 1148 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1148 k).Prime ∧ (cat k 1148).Prime :=
  by omega
private theorem exists_1149 (hd : 1149 % 10 = 1 ∨ 1149 % 10 = 3 ∨ 1149 % 10 = 7 ∨ 1149 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1149 k).Prime ∧ (cat k 1149).Prime :=
  ⟨1, by norm_num, by rw [show cat 1149 1 = 11491 by decide]; norm_num, by rw [show cat 1 1149 = 11149 by decide]; norm_num⟩
private theorem exists_1150 (hd : 1150 % 10 = 1 ∨ 1150 % 10 = 3 ∨ 1150 % 10 = 7 ∨ 1150 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1150 k).Prime ∧ (cat k 1150).Prime :=
  by omega
private theorem exists_1151 (hd : 1151 % 10 = 1 ∨ 1151 % 10 = 3 ∨ 1151 % 10 = 7 ∨ 1151 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1151 k).Prime ∧ (cat k 1151).Prime :=
  ⟨9, by norm_num, by rw [show cat 1151 9 = 11519 by decide]; norm_num, by rw [show cat 9 1151 = 91151 by decide]; norm_num⟩
private theorem exists_1152 (hd : 1152 % 10 = 1 ∨ 1152 % 10 = 3 ∨ 1152 % 10 = 7 ∨ 1152 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1152 k).Prime ∧ (cat k 1152).Prime :=
  by omega
private theorem exists_1153 (hd : 1153 % 10 = 1 ∨ 1153 % 10 = 3 ∨ 1153 % 10 = 7 ∨ 1153 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1153 k).Prime ∧ (cat k 1153).Prime :=
  ⟨21, by norm_num, by rw [show cat 1153 21 = 115321 by decide]; norm_num, by rw [show cat 21 1153 = 211153 by decide]; norm_num⟩
private theorem exists_1154 (hd : 1154 % 10 = 1 ∨ 1154 % 10 = 3 ∨ 1154 % 10 = 7 ∨ 1154 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1154 k).Prime ∧ (cat k 1154).Prime :=
  by omega
private theorem exists_1155 (hd : 1155 % 10 = 1 ∨ 1155 % 10 = 3 ∨ 1155 % 10 = 7 ∨ 1155 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1155 k).Prime ∧ (cat k 1155).Prime :=
  by omega
private theorem exists_1156 (hd : 1156 % 10 = 1 ∨ 1156 % 10 = 3 ∨ 1156 % 10 = 7 ∨ 1156 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1156 k).Prime ∧ (cat k 1156).Prime :=
  by omega
private theorem exists_1157 (hd : 1157 % 10 = 1 ∨ 1157 % 10 = 3 ∨ 1157 % 10 = 7 ∨ 1157 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1157 k).Prime ∧ (cat k 1157).Prime :=
  ⟨41, by norm_num, by rw [show cat 1157 41 = 115741 by decide]; norm_num, by rw [show cat 41 1157 = 411157 by decide]; norm_num⟩
private theorem exists_1158 (hd : 1158 % 10 = 1 ∨ 1158 % 10 = 3 ∨ 1158 % 10 = 7 ∨ 1158 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1158 k).Prime ∧ (cat k 1158).Prime :=
  by omega
private theorem exists_1159 (hd : 1159 % 10 = 1 ∨ 1159 % 10 = 3 ∨ 1159 % 10 = 7 ∨ 1159 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1159 k).Prime ∧ (cat k 1159).Prime :=
  ⟨3, by norm_num, by rw [show cat 1159 3 = 11593 by decide]; norm_num, by rw [show cat 3 1159 = 31159 by decide]; norm_num⟩
private theorem exists_1160 (hd : 1160 % 10 = 1 ∨ 1160 % 10 = 3 ∨ 1160 % 10 = 7 ∨ 1160 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1160 k).Prime ∧ (cat k 1160).Prime :=
  by omega
private theorem exists_1161 (hd : 1161 % 10 = 1 ∨ 1161 % 10 = 3 ∨ 1161 % 10 = 7 ∨ 1161 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1161 k).Prime ∧ (cat k 1161).Prime :=
  ⟨7, by norm_num, by rw [show cat 1161 7 = 11617 by decide]; norm_num, by rw [show cat 7 1161 = 71161 by decide]; norm_num⟩
private theorem exists_1162 (hd : 1162 % 10 = 1 ∨ 1162 % 10 = 3 ∨ 1162 % 10 = 7 ∨ 1162 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1162 k).Prime ∧ (cat k 1162).Prime :=
  by omega
private theorem exists_1163 (hd : 1163 % 10 = 1 ∨ 1163 % 10 = 3 ∨ 1163 % 10 = 7 ∨ 1163 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1163 k).Prime ∧ (cat k 1163).Prime :=
  ⟨51, by norm_num, by rw [show cat 1163 51 = 116351 by decide]; norm_num, by rw [show cat 51 1163 = 511163 by decide]; norm_num⟩
private theorem exists_1164 (hd : 1164 % 10 = 1 ∨ 1164 % 10 = 3 ∨ 1164 % 10 = 7 ∨ 1164 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1164 k).Prime ∧ (cat k 1164).Prime :=
  by omega
private theorem exists_1165 (hd : 1165 % 10 = 1 ∨ 1165 % 10 = 3 ∨ 1165 % 10 = 7 ∨ 1165 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1165 k).Prime ∧ (cat k 1165).Prime :=
  by omega
private theorem exists_1166 (hd : 1166 % 10 = 1 ∨ 1166 % 10 = 3 ∨ 1166 % 10 = 7 ∨ 1166 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1166 k).Prime ∧ (cat k 1166).Prime :=
  by omega
private theorem exists_1167 (hd : 1167 % 10 = 1 ∨ 1167 % 10 = 3 ∨ 1167 % 10 = 7 ∨ 1167 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1167 k).Prime ∧ (cat k 1167).Prime :=
  ⟨7, by norm_num, by rw [show cat 1167 7 = 11677 by decide]; norm_num, by rw [show cat 7 1167 = 71167 by decide]; norm_num⟩
private theorem exists_1168 (hd : 1168 % 10 = 1 ∨ 1168 % 10 = 3 ∨ 1168 % 10 = 7 ∨ 1168 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1168 k).Prime ∧ (cat k 1168).Prime :=
  by omega
private theorem exists_1169 (hd : 1169 % 10 = 1 ∨ 1169 % 10 = 3 ∨ 1169 % 10 = 7 ∨ 1169 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1169 k).Prime ∧ (cat k 1169).Prime :=
  ⟨23, by norm_num, by rw [show cat 1169 23 = 116923 by decide]; norm_num, by rw [show cat 23 1169 = 231169 by decide]; norm_num⟩
private theorem exists_1170 (hd : 1170 % 10 = 1 ∨ 1170 % 10 = 3 ∨ 1170 % 10 = 7 ∨ 1170 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1170 k).Prime ∧ (cat k 1170).Prime :=
  by omega
private theorem exists_1171 (hd : 1171 % 10 = 1 ∨ 1171 % 10 = 3 ∨ 1171 % 10 = 7 ∨ 1171 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1171 k).Prime ∧ (cat k 1171).Prime :=
  ⟨7, by norm_num, by rw [show cat 1171 7 = 11717 by decide]; norm_num, by rw [show cat 7 1171 = 71171 by decide]; norm_num⟩
private theorem exists_1172 (hd : 1172 % 10 = 1 ∨ 1172 % 10 = 3 ∨ 1172 % 10 = 7 ∨ 1172 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1172 k).Prime ∧ (cat k 1172).Prime :=
  by omega
private theorem exists_1173 (hd : 1173 % 10 = 1 ∨ 1173 % 10 = 3 ∨ 1173 % 10 = 7 ∨ 1173 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1173 k).Prime ∧ (cat k 1173).Prime :=
  ⟨1, by norm_num, by rw [show cat 1173 1 = 11731 by decide]; norm_num, by rw [show cat 1 1173 = 11173 by decide]; norm_num⟩
private theorem exists_1174 (hd : 1174 % 10 = 1 ∨ 1174 % 10 = 3 ∨ 1174 % 10 = 7 ∨ 1174 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1174 k).Prime ∧ (cat k 1174).Prime :=
  by omega
private theorem exists_1175 (hd : 1175 % 10 = 1 ∨ 1175 % 10 = 3 ∨ 1175 % 10 = 7 ∨ 1175 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1175 k).Prime ∧ (cat k 1175).Prime :=
  by omega
private theorem exists_1176 (hd : 1176 % 10 = 1 ∨ 1176 % 10 = 3 ∨ 1176 % 10 = 7 ∨ 1176 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1176 k).Prime ∧ (cat k 1176).Prime :=
  by omega
private theorem exists_1177 (hd : 1177 % 10 = 1 ∨ 1177 % 10 = 3 ∨ 1177 % 10 = 7 ∨ 1177 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1177 k).Prime ∧ (cat k 1177).Prime :=
  ⟨21, by norm_num, by rw [show cat 1177 21 = 117721 by decide]; norm_num, by rw [show cat 21 1177 = 211177 by decide]; norm_num⟩
private theorem exists_1178 (hd : 1178 % 10 = 1 ∨ 1178 % 10 = 3 ∨ 1178 % 10 = 7 ∨ 1178 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1178 k).Prime ∧ (cat k 1178).Prime :=
  by omega
private theorem exists_1179 (hd : 1179 % 10 = 1 ∨ 1179 % 10 = 3 ∨ 1179 % 10 = 7 ∨ 1179 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1179 k).Prime ∧ (cat k 1179).Prime :=
  ⟨17, by norm_num, by rw [show cat 1179 17 = 117917 by decide]; norm_num, by rw [show cat 17 1179 = 171179 by decide]; norm_num⟩
private theorem exists_1180 (hd : 1180 % 10 = 1 ∨ 1180 % 10 = 3 ∨ 1180 % 10 = 7 ∨ 1180 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1180 k).Prime ∧ (cat k 1180).Prime :=
  by omega
private theorem exists_1181 (hd : 1181 % 10 = 1 ∨ 1181 % 10 = 3 ∨ 1181 % 10 = 7 ∨ 1181 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1181 k).Prime ∧ (cat k 1181).Prime :=
  ⟨3, by norm_num, by rw [show cat 1181 3 = 11813 by decide]; norm_num, by rw [show cat 3 1181 = 31181 by decide]; norm_num⟩
private theorem exists_1182 (hd : 1182 % 10 = 1 ∨ 1182 % 10 = 3 ∨ 1182 % 10 = 7 ∨ 1182 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1182 k).Prime ∧ (cat k 1182).Prime :=
  by omega
private theorem exists_1183 (hd : 1183 % 10 = 1 ∨ 1183 % 10 = 3 ∨ 1183 % 10 = 7 ∨ 1183 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1183 k).Prime ∧ (cat k 1183).Prime :=
  ⟨3, by norm_num, by rw [show cat 1183 3 = 11833 by decide]; norm_num, by rw [show cat 3 1183 = 31183 by decide]; norm_num⟩
private theorem exists_1184 (hd : 1184 % 10 = 1 ∨ 1184 % 10 = 3 ∨ 1184 % 10 = 7 ∨ 1184 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1184 k).Prime ∧ (cat k 1184).Prime :=
  by omega
private theorem exists_1185 (hd : 1185 % 10 = 1 ∨ 1185 % 10 = 3 ∨ 1185 % 10 = 7 ∨ 1185 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1185 k).Prime ∧ (cat k 1185).Prime :=
  by omega
private theorem exists_1186 (hd : 1186 % 10 = 1 ∨ 1186 % 10 = 3 ∨ 1186 % 10 = 7 ∨ 1186 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1186 k).Prime ∧ (cat k 1186).Prime :=
  by omega
private theorem exists_1187 (hd : 1187 % 10 = 1 ∨ 1187 % 10 = 3 ∨ 1187 % 10 = 7 ∨ 1187 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1187 k).Prime ∧ (cat k 1187).Prime :=
  ⟨47, by norm_num, by rw [show cat 1187 47 = 118747 by decide]; norm_num, by rw [show cat 47 1187 = 471187 by decide]; norm_num⟩
private theorem exists_1188 (hd : 1188 % 10 = 1 ∨ 1188 % 10 = 3 ∨ 1188 % 10 = 7 ∨ 1188 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1188 k).Prime ∧ (cat k 1188).Prime :=
  by omega
private theorem exists_1189 (hd : 1189 % 10 = 1 ∨ 1189 % 10 = 3 ∨ 1189 % 10 = 7 ∨ 1189 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1189 k).Prime ∧ (cat k 1189).Prime :=
  ⟨31, by norm_num, by rw [show cat 1189 31 = 118931 by decide]; norm_num, by rw [show cat 31 1189 = 311189 by decide]; norm_num⟩
private theorem exists_1190 (hd : 1190 % 10 = 1 ∨ 1190 % 10 = 3 ∨ 1190 % 10 = 7 ∨ 1190 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1190 k).Prime ∧ (cat k 1190).Prime :=
  by omega
private theorem exists_1191 (hd : 1191 % 10 = 1 ∨ 1191 % 10 = 3 ∨ 1191 % 10 = 7 ∨ 1191 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1191 k).Prime ∧ (cat k 1191).Prime :=
  ⟨29, by norm_num, by rw [show cat 1191 29 = 119129 by decide]; norm_num, by rw [show cat 29 1191 = 291191 by decide]; norm_num⟩
private theorem exists_1192 (hd : 1192 % 10 = 1 ∨ 1192 % 10 = 3 ∨ 1192 % 10 = 7 ∨ 1192 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1192 k).Prime ∧ (cat k 1192).Prime :=
  by omega
private theorem exists_1193 (hd : 1193 % 10 = 1 ∨ 1193 % 10 = 3 ∨ 1193 % 10 = 7 ∨ 1193 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1193 k).Prime ∧ (cat k 1193).Prime :=
  ⟨3, by norm_num, by rw [show cat 1193 3 = 11933 by decide]; norm_num, by rw [show cat 3 1193 = 31193 by decide]; norm_num⟩
private theorem exists_1194 (hd : 1194 % 10 = 1 ∨ 1194 % 10 = 3 ∨ 1194 % 10 = 7 ∨ 1194 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1194 k).Prime ∧ (cat k 1194).Prime :=
  by omega
private theorem exists_1195 (hd : 1195 % 10 = 1 ∨ 1195 % 10 = 3 ∨ 1195 % 10 = 7 ∨ 1195 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1195 k).Prime ∧ (cat k 1195).Prime :=
  by omega
private theorem exists_1196 (hd : 1196 % 10 = 1 ∨ 1196 % 10 = 3 ∨ 1196 % 10 = 7 ∨ 1196 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1196 k).Prime ∧ (cat k 1196).Prime :=
  by omega
private theorem exists_1197 (hd : 1197 % 10 = 1 ∨ 1197 % 10 = 3 ∨ 1197 % 10 = 7 ∨ 1197 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1197 k).Prime ∧ (cat k 1197).Prime :=
  ⟨1, by norm_num, by rw [show cat 1197 1 = 11971 by decide]; norm_num, by rw [show cat 1 1197 = 11197 by decide]; norm_num⟩
private theorem exists_1198 (hd : 1198 % 10 = 1 ∨ 1198 % 10 = 3 ∨ 1198 % 10 = 7 ∨ 1198 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1198 k).Prime ∧ (cat k 1198).Prime :=
  by omega
private theorem exists_1199 (hd : 1199 % 10 = 1 ∨ 1199 % 10 = 3 ∨ 1199 % 10 = 7 ∨ 1199 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1199 k).Prime ∧ (cat k 1199).Prime :=
  ⟨21, by norm_num, by rw [show cat 1199 21 = 119921 by decide]; norm_num, by rw [show cat 21 1199 = 211199 by decide]; norm_num⟩
private theorem exists_1200 (hd : 1200 % 10 = 1 ∨ 1200 % 10 = 3 ∨ 1200 % 10 = 7 ∨ 1200 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1200 k).Prime ∧ (cat k 1200).Prime :=
  by omega
private theorem exists_1201 (hd : 1201 % 10 = 1 ∨ 1201 % 10 = 3 ∨ 1201 % 10 = 7 ∨ 1201 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1201 k).Prime ∧ (cat k 1201).Prime :=
  ⟨57, by norm_num, by rw [show cat 1201 57 = 120157 by decide]; norm_num, by rw [show cat 57 1201 = 571201 by decide]; norm_num⟩
private theorem exists_1202 (hd : 1202 % 10 = 1 ∨ 1202 % 10 = 3 ∨ 1202 % 10 = 7 ∨ 1202 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1202 k).Prime ∧ (cat k 1202).Prime :=
  by omega
private theorem exists_1203 (hd : 1203 % 10 = 1 ∨ 1203 % 10 = 3 ∨ 1203 % 10 = 7 ∨ 1203 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1203 k).Prime ∧ (cat k 1203).Prime :=
  ⟨31, by norm_num, by rw [show cat 1203 31 = 120331 by decide]; norm_num, by rw [show cat 31 1203 = 311203 by decide]; norm_num⟩
private theorem exists_1204 (hd : 1204 % 10 = 1 ∨ 1204 % 10 = 3 ∨ 1204 % 10 = 7 ∨ 1204 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1204 k).Prime ∧ (cat k 1204).Prime :=
  by omega
private theorem exists_1205 (hd : 1205 % 10 = 1 ∨ 1205 % 10 = 3 ∨ 1205 % 10 = 7 ∨ 1205 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1205 k).Prime ∧ (cat k 1205).Prime :=
  by omega
private theorem exists_1206 (hd : 1206 % 10 = 1 ∨ 1206 % 10 = 3 ∨ 1206 % 10 = 7 ∨ 1206 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1206 k).Prime ∧ (cat k 1206).Prime :=
  by omega
private theorem exists_1207 (hd : 1207 % 10 = 1 ∨ 1207 % 10 = 3 ∨ 1207 % 10 = 7 ∨ 1207 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1207 k).Prime ∧ (cat k 1207).Prime :=
  ⟨117, by norm_num, by rw [show cat 1207 117 = 1207117 by decide]; norm_num, by rw [show cat 117 1207 = 1171207 by decide]; norm_num⟩
private theorem exists_1208 (hd : 1208 % 10 = 1 ∨ 1208 % 10 = 3 ∨ 1208 % 10 = 7 ∨ 1208 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1208 k).Prime ∧ (cat k 1208).Prime :=
  by omega
private theorem exists_1209 (hd : 1209 % 10 = 1 ∨ 1209 % 10 = 3 ∨ 1209 % 10 = 7 ∨ 1209 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1209 k).Prime ∧ (cat k 1209).Prime :=
  ⟨7, by norm_num, by rw [show cat 1209 7 = 12097 by decide]; norm_num, by rw [show cat 7 1209 = 71209 by decide]; norm_num⟩
private theorem exists_1210 (hd : 1210 % 10 = 1 ∨ 1210 % 10 = 3 ∨ 1210 % 10 = 7 ∨ 1210 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1210 k).Prime ∧ (cat k 1210).Prime :=
  by omega
private theorem exists_1211 (hd : 1211 % 10 = 1 ∨ 1211 % 10 = 3 ∨ 1211 % 10 = 7 ∨ 1211 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1211 k).Prime ∧ (cat k 1211).Prime :=
  ⟨51, by norm_num, by rw [show cat 1211 51 = 121151 by decide]; norm_num, by rw [show cat 51 1211 = 511211 by decide]; norm_num⟩
private theorem exists_1212 (hd : 1212 % 10 = 1 ∨ 1212 % 10 = 3 ∨ 1212 % 10 = 7 ∨ 1212 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1212 k).Prime ∧ (cat k 1212).Prime :=
  by omega
private theorem exists_1213 (hd : 1213 % 10 = 1 ∨ 1213 % 10 = 3 ∨ 1213 % 10 = 7 ∨ 1213 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1213 k).Prime ∧ (cat k 1213).Prime :=
  ⟨13, by norm_num, by rw [show cat 1213 13 = 121313 by decide]; norm_num, by rw [show cat 13 1213 = 131213 by decide]; norm_num⟩
private theorem exists_1214 (hd : 1214 % 10 = 1 ∨ 1214 % 10 = 3 ∨ 1214 % 10 = 7 ∨ 1214 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1214 k).Prime ∧ (cat k 1214).Prime :=
  by omega
private theorem exists_1215 (hd : 1215 % 10 = 1 ∨ 1215 % 10 = 3 ∨ 1215 % 10 = 7 ∨ 1215 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1215 k).Prime ∧ (cat k 1215).Prime :=
  by omega
private theorem exists_1216 (hd : 1216 % 10 = 1 ∨ 1216 % 10 = 3 ∨ 1216 % 10 = 7 ∨ 1216 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1216 k).Prime ∧ (cat k 1216).Prime :=
  by omega
private theorem exists_1217 (hd : 1217 % 10 = 1 ∨ 1217 % 10 = 3 ∨ 1217 % 10 = 7 ∨ 1217 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1217 k).Prime ∧ (cat k 1217).Prime :=
  ⟨11, by norm_num, by rw [show cat 1217 11 = 121711 by decide]; norm_num, by rw [show cat 11 1217 = 111217 by decide]; norm_num⟩
private theorem exists_1218 (hd : 1218 % 10 = 1 ∨ 1218 % 10 = 3 ∨ 1218 % 10 = 7 ∨ 1218 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1218 k).Prime ∧ (cat k 1218).Prime :=
  by omega
private theorem exists_1219 (hd : 1219 % 10 = 1 ∨ 1219 % 10 = 3 ∨ 1219 % 10 = 7 ∨ 1219 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1219 k).Prime ∧ (cat k 1219).Prime :=
  ⟨21, by norm_num, by rw [show cat 1219 21 = 121921 by decide]; norm_num, by rw [show cat 21 1219 = 211219 by decide]; norm_num⟩
private theorem exists_1220 (hd : 1220 % 10 = 1 ∨ 1220 % 10 = 3 ∨ 1220 % 10 = 7 ∨ 1220 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1220 k).Prime ∧ (cat k 1220).Prime :=
  by omega
private theorem exists_1221 (hd : 1221 % 10 = 1 ∨ 1221 % 10 = 3 ∨ 1221 % 10 = 7 ∨ 1221 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1221 k).Prime ∧ (cat k 1221).Prime :=
  ⟨119, by norm_num, by rw [show cat 1221 119 = 1221119 by decide]; norm_num, by rw [show cat 119 1221 = 1191221 by decide]; norm_num⟩
private theorem exists_1222 (hd : 1222 % 10 = 1 ∨ 1222 % 10 = 3 ∨ 1222 % 10 = 7 ∨ 1222 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1222 k).Prime ∧ (cat k 1222).Prime :=
  by omega
private theorem exists_1223 (hd : 1223 % 10 = 1 ∨ 1223 % 10 = 3 ∨ 1223 % 10 = 7 ∨ 1223 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1223 k).Prime ∧ (cat k 1223).Prime :=
  ⟨23, by norm_num, by rw [show cat 1223 23 = 122323 by decide]; norm_num, by rw [show cat 23 1223 = 231223 by decide]; norm_num⟩
private theorem exists_1224 (hd : 1224 % 10 = 1 ∨ 1224 % 10 = 3 ∨ 1224 % 10 = 7 ∨ 1224 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1224 k).Prime ∧ (cat k 1224).Prime :=
  by omega
private theorem exists_1225 (hd : 1225 % 10 = 1 ∨ 1225 % 10 = 3 ∨ 1225 % 10 = 7 ∨ 1225 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1225 k).Prime ∧ (cat k 1225).Prime :=
  by omega
private theorem exists_1226 (hd : 1226 % 10 = 1 ∨ 1226 % 10 = 3 ∨ 1226 % 10 = 7 ∨ 1226 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1226 k).Prime ∧ (cat k 1226).Prime :=
  by omega
private theorem exists_1227 (hd : 1227 % 10 = 1 ∨ 1227 % 10 = 3 ∨ 1227 % 10 = 7 ∨ 1227 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1227 k).Prime ∧ (cat k 1227).Prime :=
  ⟨19, by norm_num, by rw [show cat 1227 19 = 122719 by decide]; norm_num, by rw [show cat 19 1227 = 191227 by decide]; norm_num⟩
private theorem exists_1228 (hd : 1228 % 10 = 1 ∨ 1228 % 10 = 3 ∨ 1228 % 10 = 7 ∨ 1228 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1228 k).Prime ∧ (cat k 1228).Prime :=
  by omega
private theorem exists_1229 (hd : 1229 % 10 = 1 ∨ 1229 % 10 = 3 ∨ 1229 % 10 = 7 ∨ 1229 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1229 k).Prime ∧ (cat k 1229).Prime :=
  ⟨21, by norm_num, by rw [show cat 1229 21 = 122921 by decide]; norm_num, by rw [show cat 21 1229 = 211229 by decide]; norm_num⟩
private theorem exists_1230 (hd : 1230 % 10 = 1 ∨ 1230 % 10 = 3 ∨ 1230 % 10 = 7 ∨ 1230 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1230 k).Prime ∧ (cat k 1230).Prime :=
  by omega
private theorem exists_1231 (hd : 1231 % 10 = 1 ∨ 1231 % 10 = 3 ∨ 1231 % 10 = 7 ∨ 1231 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1231 k).Prime ∧ (cat k 1231).Prime :=
  ⟨13, by norm_num, by rw [show cat 1231 13 = 123113 by decide]; norm_num, by rw [show cat 13 1231 = 131231 by decide]; norm_num⟩
private theorem exists_1232 (hd : 1232 % 10 = 1 ∨ 1232 % 10 = 3 ∨ 1232 % 10 = 7 ∨ 1232 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1232 k).Prime ∧ (cat k 1232).Prime :=
  by omega
private theorem exists_1233 (hd : 1233 % 10 = 1 ∨ 1233 % 10 = 3 ∨ 1233 % 10 = 7 ∨ 1233 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1233 k).Prime ∧ (cat k 1233).Prime :=
  ⟨41, by norm_num, by rw [show cat 1233 41 = 123341 by decide]; norm_num, by rw [show cat 41 1233 = 411233 by decide]; norm_num⟩
private theorem exists_1234 (hd : 1234 % 10 = 1 ∨ 1234 % 10 = 3 ∨ 1234 % 10 = 7 ∨ 1234 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1234 k).Prime ∧ (cat k 1234).Prime :=
  by omega
private theorem exists_1235 (hd : 1235 % 10 = 1 ∨ 1235 % 10 = 3 ∨ 1235 % 10 = 7 ∨ 1235 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1235 k).Prime ∧ (cat k 1235).Prime :=
  by omega
private theorem exists_1236 (hd : 1236 % 10 = 1 ∨ 1236 % 10 = 3 ∨ 1236 % 10 = 7 ∨ 1236 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1236 k).Prime ∧ (cat k 1236).Prime :=
  by omega
private theorem exists_1237 (hd : 1237 % 10 = 1 ∨ 1237 % 10 = 3 ∨ 1237 % 10 = 7 ∨ 1237 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1237 k).Prime ∧ (cat k 1237).Prime :=
  ⟨3, by norm_num, by rw [show cat 1237 3 = 12373 by decide]; norm_num, by rw [show cat 3 1237 = 31237 by decide]; norm_num⟩
private theorem exists_1238 (hd : 1238 % 10 = 1 ∨ 1238 % 10 = 3 ∨ 1238 % 10 = 7 ∨ 1238 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1238 k).Prime ∧ (cat k 1238).Prime :=
  by omega
private theorem exists_1239 (hd : 1239 % 10 = 1 ∨ 1239 % 10 = 3 ∨ 1239 % 10 = 7 ∨ 1239 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1239 k).Prime ∧ (cat k 1239).Prime :=
  ⟨1, by norm_num, by rw [show cat 1239 1 = 12391 by decide]; norm_num, by rw [show cat 1 1239 = 11239 by decide]; norm_num⟩
private theorem exists_1240 (hd : 1240 % 10 = 1 ∨ 1240 % 10 = 3 ∨ 1240 % 10 = 7 ∨ 1240 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1240 k).Prime ∧ (cat k 1240).Prime :=
  by omega
private theorem exists_1241 (hd : 1241 % 10 = 1 ∨ 1241 % 10 = 3 ∨ 1241 % 10 = 7 ∨ 1241 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1241 k).Prime ∧ (cat k 1241).Prime :=
  ⟨21, by norm_num, by rw [show cat 1241 21 = 124121 by decide]; norm_num, by rw [show cat 21 1241 = 211241 by decide]; norm_num⟩
private theorem exists_1242 (hd : 1242 % 10 = 1 ∨ 1242 % 10 = 3 ∨ 1242 % 10 = 7 ∨ 1242 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1242 k).Prime ∧ (cat k 1242).Prime :=
  by omega
private theorem exists_1243 (hd : 1243 % 10 = 1 ∨ 1243 % 10 = 3 ∨ 1243 % 10 = 7 ∨ 1243 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1243 k).Prime ∧ (cat k 1243).Prime :=
  ⟨51, by norm_num, by rw [show cat 1243 51 = 124351 by decide]; norm_num, by rw [show cat 51 1243 = 511243 by decide]; norm_num⟩
private theorem exists_1244 (hd : 1244 % 10 = 1 ∨ 1244 % 10 = 3 ∨ 1244 % 10 = 7 ∨ 1244 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1244 k).Prime ∧ (cat k 1244).Prime :=
  by omega
private theorem exists_1245 (hd : 1245 % 10 = 1 ∨ 1245 % 10 = 3 ∨ 1245 % 10 = 7 ∨ 1245 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1245 k).Prime ∧ (cat k 1245).Prime :=
  by omega
private theorem exists_1246 (hd : 1246 % 10 = 1 ∨ 1246 % 10 = 3 ∨ 1246 % 10 = 7 ∨ 1246 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1246 k).Prime ∧ (cat k 1246).Prime :=
  by omega
private theorem exists_1247 (hd : 1247 % 10 = 1 ∨ 1247 % 10 = 3 ∨ 1247 % 10 = 7 ∨ 1247 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1247 k).Prime ∧ (cat k 1247).Prime :=
  ⟨3, by norm_num, by rw [show cat 1247 3 = 12473 by decide]; norm_num, by rw [show cat 3 1247 = 31247 by decide]; norm_num⟩
private theorem exists_1248 (hd : 1248 % 10 = 1 ∨ 1248 % 10 = 3 ∨ 1248 % 10 = 7 ∨ 1248 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1248 k).Prime ∧ (cat k 1248).Prime :=
  by omega
private theorem exists_1249 (hd : 1249 % 10 = 1 ∨ 1249 % 10 = 3 ∨ 1249 % 10 = 7 ∨ 1249 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1249 k).Prime ∧ (cat k 1249).Prime :=
  ⟨7, by norm_num, by rw [show cat 1249 7 = 12497 by decide]; norm_num, by rw [show cat 7 1249 = 71249 by decide]; norm_num⟩
private theorem exists_1250 (hd : 1250 % 10 = 1 ∨ 1250 % 10 = 3 ∨ 1250 % 10 = 7 ∨ 1250 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1250 k).Prime ∧ (cat k 1250).Prime :=
  by omega

private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_1101 h1
  · exact exists_1102 h1
  · exact exists_1103 h1
  · exact exists_1104 h1
  · exact exists_1105 h1
  · exact exists_1106 h1
  · exact exists_1107 h1
  · exact exists_1108 h1
  · exact exists_1109 h1
  · exact exists_1110 h1
  · exact exists_1111 h1
  · exact exists_1112 h1
  · exact exists_1113 h1
  · exact exists_1114 h1
  · exact exists_1115 h1
  · exact exists_1116 h1
  · exact exists_1117 h1
  · exact exists_1118 h1
  · exact exists_1119 h1
  · exact exists_1120 h1
  · exact exists_1121 h1
  · exact exists_1122 h1
  · exact exists_1123 h1
  · exact exists_1124 h1
  · exact exists_1125 h1
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_1126 h1
  · exact exists_1127 h1
  · exact exists_1128 h1
  · exact exists_1129 h1
  · exact exists_1130 h1
  · exact exists_1131 h1
  · exact exists_1132 h1
  · exact exists_1133 h1
  · exact exists_1134 h1
  · exact exists_1135 h1
  · exact exists_1136 h1
  · exact exists_1137 h1
  · exact exists_1138 h1
  · exact exists_1139 h1
  · exact exists_1140 h1
  · exact exists_1141 h1
  · exact exists_1142 h1
  · exact exists_1143 h1
  · exact exists_1144 h1
  · exact exists_1145 h1
  · exact exists_1146 h1
  · exact exists_1147 h1
  · exact exists_1148 h1
  · exact exists_1149 h1
  · exact exists_1150 h1
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_1151 h1
  · exact exists_1152 h1
  · exact exists_1153 h1
  · exact exists_1154 h1
  · exact exists_1155 h1
  · exact exists_1156 h1
  · exact exists_1157 h1
  · exact exists_1158 h1
  · exact exists_1159 h1
  · exact exists_1160 h1
  · exact exists_1161 h1
  · exact exists_1162 h1
  · exact exists_1163 h1
  · exact exists_1164 h1
  · exact exists_1165 h1
  · exact exists_1166 h1
  · exact exists_1167 h1
  · exact exists_1168 h1
  · exact exists_1169 h1
  · exact exists_1170 h1
  · exact exists_1171 h1
  · exact exists_1172 h1
  · exact exists_1173 h1
  · exact exists_1174 h1
  · exact exists_1175 h1
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_1176 h1
  · exact exists_1177 h1
  · exact exists_1178 h1
  · exact exists_1179 h1
  · exact exists_1180 h1
  · exact exists_1181 h1
  · exact exists_1182 h1
  · exact exists_1183 h1
  · exact exists_1184 h1
  · exact exists_1185 h1
  · exact exists_1186 h1
  · exact exists_1187 h1
  · exact exists_1188 h1
  · exact exists_1189 h1
  · exact exists_1190 h1
  · exact exists_1191 h1
  · exact exists_1192 h1
  · exact exists_1193 h1
  · exact exists_1194 h1
  · exact exists_1195 h1
  · exact exists_1196 h1
  · exact exists_1197 h1
  · exact exists_1198 h1
  · exact exists_1199 h1
  · exact exists_1200 h1
private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_1201 h1
  · exact exists_1202 h1
  · exact exists_1203 h1
  · exact exists_1204 h1
  · exact exists_1205 h1
  · exact exists_1206 h1
  · exact exists_1207 h1
  · exact exists_1208 h1
  · exact exists_1209 h1
  · exact exists_1210 h1
  · exact exists_1211 h1
  · exact exists_1212 h1
  · exact exists_1213 h1
  · exact exists_1214 h1
  · exact exists_1215 h1
  · exact exists_1216 h1
  · exact exists_1217 h1
  · exact exists_1218 h1
  · exact exists_1219 h1
  · exact exists_1220 h1
  · exact exists_1221 h1
  · exact exists_1222 h1
  · exact exists_1223 h1
  · exact exists_1224 h1
  · exact exists_1225 h1
private theorem block_1226_1250 (n : ℕ) (hlo : 1226 ≤ n) (hhi : n ≤ 1250) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_1226 h1
  · exact exists_1227 h1
  · exact exists_1228 h1
  · exact exists_1229 h1
  · exact exists_1230 h1
  · exact exists_1231 h1
  · exact exists_1232 h1
  · exact exists_1233 h1
  · exact exists_1234 h1
  · exact exists_1235 h1
  · exact exists_1236 h1
  · exact exists_1237 h1
  · exact exists_1238 h1
  · exact exists_1239 h1
  · exact exists_1240 h1
  · exact exists_1241 h1
  · exact exists_1242 h1
  · exact exists_1243 h1
  · exact exists_1244 h1
  · exact exists_1245 h1
  · exact exists_1246 h1
  · exact exists_1247 h1
  · exact exists_1248 h1
  · exact exists_1249 h1
  · exact exists_1250 h1

private theorem of_range (n : ℕ) (hlo : 1101 ≤ n) (hN : n ≤ 1250) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n hlo (Nat.lt_succ_iff.mp h1126) h0 h1
  rcases Nat.lt_or_ge n 1151 with h1151 | h1151
  · exact block_1126_1150 n h1126 (Nat.lt_succ_iff.mp h1151) h0 h1
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n h1151 (Nat.lt_succ_iff.mp h1176) h0 h1
  rcases Nat.lt_or_ge n 1201 with h1201 | h1201
  · exact block_1176_1200 n h1176 (Nat.lt_succ_iff.mp h1201) h0 h1
  rcases Nat.lt_or_ge n 1226 with h1226 | h1226
  · exact block_1201_1225 n h1201 (Nat.lt_succ_iff.mp h1226) h0 h1
  exact block_1226_1250 n h1226 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 1100 < n → n ≤ 1250 → 0 < n → n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9 → ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime

def H2 : Prop := ∀ n : ℕ, 1250 < n → 0 < n → n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9 → ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 1101 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a243374_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1250
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a243374_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
