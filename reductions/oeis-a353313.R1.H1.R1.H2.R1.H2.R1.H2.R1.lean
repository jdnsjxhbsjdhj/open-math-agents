import OMAReductions.R_oeis_a353313_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a353313.R1.H1.R1.H2.R1.H2.R1 at n = 1237 (cases in [1088, 1237]). -/

namespace OMA.R_oeis_a353313_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_1088 (hr : 1088 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1088 ∧ step^[p] (step^[t] 1088) = step^[t] 1088 :=
  absurd hr (by decide)
private theorem exists_1089 (hr : 1089 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1089 ∧ step^[p] (step^[t] 1089) = step^[t] 1089 :=
  absurd hr (by decide)
private theorem exists_1090 (hr : 1090 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1090 ∧ step^[p] (step^[t] 1090) = step^[t] 1090 :=
  absurd hr (by decide)
private theorem exists_1091 (hr : 1091 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1091 ∧ step^[p] (step^[t] 1091) = step^[t] 1091 :=
  absurd hr (by decide)
private theorem exists_1092 (hr : 1092 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1092 ∧ step^[p] (step^[t] 1092) = step^[t] 1092 :=
  absurd hr (by decide)
private theorem exists_1093 (hr : 1093 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1093 ∧ step^[p] (step^[t] 1093) = step^[t] 1093 :=
  absurd hr (by decide)
private theorem exists_1094 (hr : 1094 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1094 ∧ step^[p] (step^[t] 1094) = step^[t] 1094 :=
  absurd hr (by decide)
private theorem exists_1095 (hr : 1095 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1095 ∧ step^[p] (step^[t] 1095) = step^[t] 1095 :=
  absurd hr (by decide)
private theorem exists_1096 (hr : 1096 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1096 ∧ step^[p] (step^[t] 1096) = step^[t] 1096 :=
  absurd hr (by decide)
private theorem exists_1097 (hr : 1097 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1097 ∧ step^[p] (step^[t] 1097) = step^[t] 1097 :=
  absurd hr (by decide)
private theorem exists_1098 (hr : 1098 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1098 ∧ step^[p] (step^[t] 1098) = step^[t] 1098 :=
  absurd hr (by decide)
private theorem exists_1099 (hr : 1099 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1099 ∧ step^[p] (step^[t] 1099) = step^[t] 1099 :=
  mk_cycle (by omega) (by decide) (by decide : step^[10] 1099 = 60) (by decide : step^[3] 60 = 60)
private theorem exists_1100 (hr : 1100 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1100 ∧ step^[p] (step^[t] 1100) = step^[t] 1100 :=
  absurd hr (by decide)
private theorem exists_1101 (hr : 1101 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1101 ∧ step^[p] (step^[t] 1101) = step^[t] 1101 :=
  absurd hr (by decide)
private theorem exists_1102 (hr : 1102 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1102 ∧ step^[p] (step^[t] 1102) = step^[t] 1102 :=
  absurd hr (by decide)
private theorem exists_1103 (hr : 1103 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1103 ∧ step^[p] (step^[t] 1103) = step^[t] 1103 :=
  absurd hr (by decide)
private theorem exists_1104 (hr : 1104 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1104 ∧ step^[p] (step^[t] 1104) = step^[t] 1104 :=
  absurd hr (by decide)
private theorem exists_1105 (hr : 1105 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1105 ∧ step^[p] (step^[t] 1105) = step^[t] 1105 :=
  absurd hr (by decide)
private theorem exists_1106 (hr : 1106 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1106 ∧ step^[p] (step^[t] 1106) = step^[t] 1106 :=
  absurd hr (by decide)
private theorem exists_1107 (hr : 1107 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1107 ∧ step^[p] (step^[t] 1107) = step^[t] 1107 :=
  absurd hr (by decide)
private theorem exists_1108 (hr : 1108 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1108 ∧ step^[p] (step^[t] 1108) = step^[t] 1108 :=
  absurd hr (by decide)
private theorem exists_1109 (hr : 1109 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1109 ∧ step^[p] (step^[t] 1109) = step^[t] 1109 :=
  absurd hr (by decide)
private theorem exists_1110 (hr : 1110 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1110 ∧ step^[p] (step^[t] 1110) = step^[t] 1110 :=
  absurd hr (by decide)
private theorem exists_1111 (hr : 1111 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1111 ∧ step^[p] (step^[t] 1111) = step^[t] 1111 :=
  absurd hr (by decide)
private theorem exists_1112 (hr : 1112 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1112 ∧ step^[p] (step^[t] 1112) = step^[t] 1112 :=
  absurd hr (by decide)
private theorem exists_1113 (hr : 1113 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1113 ∧ step^[p] (step^[t] 1113) = step^[t] 1113 :=
  absurd hr (by decide)
private theorem exists_1114 (hr : 1114 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1114 ∧ step^[p] (step^[t] 1114) = step^[t] 1114 :=
  absurd hr (by decide)
private theorem exists_1115 (hr : 1115 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1115 ∧ step^[p] (step^[t] 1115) = step^[t] 1115 :=
  absurd hr (by decide)
private theorem exists_1116 (hr : 1116 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1116 ∧ step^[p] (step^[t] 1116) = step^[t] 1116 :=
  absurd hr (by decide)
private theorem exists_1117 (hr : 1117 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1117 ∧ step^[p] (step^[t] 1117) = step^[t] 1117 :=
  absurd hr (by decide)
private theorem exists_1118 (hr : 1118 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1118 ∧ step^[p] (step^[t] 1118) = step^[t] 1118 :=
  absurd hr (by decide)
private theorem exists_1119 (hr : 1119 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1119 ∧ step^[p] (step^[t] 1119) = step^[t] 1119 :=
  absurd hr (by decide)
private theorem exists_1120 (hr : 1120 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1120 ∧ step^[p] (step^[t] 1120) = step^[t] 1120 :=
  absurd hr (by decide)
private theorem exists_1121 (hr : 1121 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1121 ∧ step^[p] (step^[t] 1121) = step^[t] 1121 :=
  absurd hr (by decide)
private theorem exists_1122 (hr : 1122 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1122 ∧ step^[p] (step^[t] 1122) = step^[t] 1122 :=
  absurd hr (by decide)
private theorem exists_1123 (hr : 1123 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1123 ∧ step^[p] (step^[t] 1123) = step^[t] 1123 :=
  absurd hr (by decide)
private theorem exists_1124 (hr : 1124 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1124 ∧ step^[p] (step^[t] 1124) = step^[t] 1124 :=
  absurd hr (by decide)
private theorem exists_1125 (hr : 1125 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1125 ∧ step^[p] (step^[t] 1125) = step^[t] 1125 :=
  absurd hr (by decide)
private theorem exists_1126 (hr : 1126 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1126 ∧ step^[p] (step^[t] 1126) = step^[t] 1126 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1126 = 770) (by decide : step^[15] 770 = 534)) (step_trans (by decide : step^[15] 534 = 374) (by decide : step^[15] 374 = 270))) (by decide : step^[15] 270 = 6144)) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_1127 (hr : 1127 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1127 ∧ step^[p] (step^[t] 1127) = step^[t] 1127 :=
  absurd hr (by decide)
private theorem exists_1128 (hr : 1128 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1128 ∧ step^[p] (step^[t] 1128) = step^[t] 1128 :=
  absurd hr (by decide)
private theorem exists_1129 (hr : 1129 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1129 ∧ step^[p] (step^[t] 1129) = step^[t] 1129 :=
  absurd hr (by decide)
private theorem exists_1130 (hr : 1130 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1130 ∧ step^[p] (step^[t] 1130) = step^[t] 1130 :=
  absurd hr (by decide)
private theorem exists_1131 (hr : 1131 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1131 ∧ step^[p] (step^[t] 1131) = step^[t] 1131 :=
  absurd hr (by decide)
private theorem exists_1132 (hr : 1132 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1132 ∧ step^[p] (step^[t] 1132) = step^[t] 1132 :=
  absurd hr (by decide)
private theorem exists_1133 (hr : 1133 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1133 ∧ step^[p] (step^[t] 1133) = step^[t] 1133 :=
  absurd hr (by decide)
private theorem exists_1134 (hr : 1134 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1134 ∧ step^[p] (step^[t] 1134) = step^[t] 1134 :=
  absurd hr (by decide)
private theorem exists_1135 (hr : 1135 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1135 ∧ step^[p] (step^[t] 1135) = step^[t] 1135 :=
  absurd hr (by decide)
private theorem exists_1136 (hr : 1136 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1136 ∧ step^[p] (step^[t] 1136) = step^[t] 1136 :=
  absurd hr (by decide)
private theorem exists_1137 (hr : 1137 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1137 ∧ step^[p] (step^[t] 1137) = step^[t] 1137 :=
  absurd hr (by decide)
private theorem exists_1138 (hr : 1138 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1138 ∧ step^[p] (step^[t] 1138) = step^[t] 1138 :=
  absurd hr (by decide)
private theorem exists_1139 (hr : 1139 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1139 ∧ step^[p] (step^[t] 1139) = step^[t] 1139 :=
  absurd hr (by decide)
private theorem exists_1140 (hr : 1140 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1140 ∧ step^[p] (step^[t] 1140) = step^[t] 1140 :=
  absurd hr (by decide)
private theorem exists_1141 (hr : 1141 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1141 ∧ step^[p] (step^[t] 1141) = step^[t] 1141 :=
  absurd hr (by decide)
private theorem exists_1142 (hr : 1142 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1142 ∧ step^[p] (step^[t] 1142) = step^[t] 1142 :=
  absurd hr (by decide)
private theorem exists_1143 (hr : 1143 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1143 ∧ step^[p] (step^[t] 1143) = step^[t] 1143 :=
  absurd hr (by decide)
private theorem exists_1144 (hr : 1144 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1144 ∧ step^[p] (step^[t] 1144) = step^[t] 1144 :=
  absurd hr (by decide)
private theorem exists_1145 (hr : 1145 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1145 ∧ step^[p] (step^[t] 1145) = step^[t] 1145 :=
  absurd hr (by decide)
private theorem exists_1146 (hr : 1146 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1146 ∧ step^[p] (step^[t] 1146) = step^[t] 1146 :=
  absurd hr (by decide)
private theorem exists_1147 (hr : 1147 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1147 ∧ step^[p] (step^[t] 1147) = step^[t] 1147 :=
  absurd hr (by decide)
private theorem exists_1148 (hr : 1148 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1148 ∧ step^[p] (step^[t] 1148) = step^[t] 1148 :=
  absurd hr (by decide)
private theorem exists_1149 (hr : 1149 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1149 ∧ step^[p] (step^[t] 1149) = step^[t] 1149 :=
  absurd hr (by decide)
private theorem exists_1150 (hr : 1150 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1150 ∧ step^[p] (step^[t] 1150) = step^[t] 1150 :=
  absurd hr (by decide)
private theorem exists_1151 (hr : 1151 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1151 ∧ step^[p] (step^[t] 1151) = step^[t] 1151 :=
  absurd hr (by decide)
private theorem exists_1152 (hr : 1152 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1152 ∧ step^[p] (step^[t] 1152) = step^[t] 1152 :=
  absurd hr (by decide)
private theorem exists_1153 (hr : 1153 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1153 ∧ step^[p] (step^[t] 1153) = step^[t] 1153 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1153 = 19735) (by decide : step^[15] 19735 = 13445)) (step_trans (by decide : step^[15] 13445 = 1840) (by decide : step^[15] 1840 = 1294))) (step_trans (step_trans (by decide : step^[15] 1294 = 185) (by decide : step^[15] 185 = 169)) (by decide : step^[7] 169 = 6144))) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_1154 (hr : 1154 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1154 ∧ step^[p] (step^[t] 1154) = step^[t] 1154 :=
  absurd hr (by decide)
private theorem exists_1155 (hr : 1155 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1155 ∧ step^[p] (step^[t] 1155) = step^[t] 1155 :=
  absurd hr (by decide)
private theorem exists_1156 (hr : 1156 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1156 ∧ step^[p] (step^[t] 1156) = step^[t] 1156 :=
  absurd hr (by decide)
private theorem exists_1157 (hr : 1157 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1157 ∧ step^[p] (step^[t] 1157) = step^[t] 1157 :=
  absurd hr (by decide)
private theorem exists_1158 (hr : 1158 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1158 ∧ step^[p] (step^[t] 1158) = step^[t] 1158 :=
  absurd hr (by decide)
private theorem exists_1159 (hr : 1159 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1159 ∧ step^[p] (step^[t] 1159) = step^[t] 1159 :=
  absurd hr (by decide)
private theorem exists_1160 (hr : 1160 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1160 ∧ step^[p] (step^[t] 1160) = step^[t] 1160 :=
  absurd hr (by decide)
private theorem exists_1161 (hr : 1161 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1161 ∧ step^[p] (step^[t] 1161) = step^[t] 1161 :=
  absurd hr (by decide)
private theorem exists_1162 (hr : 1162 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1162 ∧ step^[p] (step^[t] 1162) = step^[t] 1162 :=
  absurd hr (by decide)
private theorem exists_1163 (hr : 1163 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1163 ∧ step^[p] (step^[t] 1163) = step^[t] 1163 :=
  absurd hr (by decide)
private theorem exists_1164 (hr : 1164 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1164 ∧ step^[p] (step^[t] 1164) = step^[t] 1164 :=
  absurd hr (by decide)
private theorem exists_1165 (hr : 1165 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1165 ∧ step^[p] (step^[t] 1165) = step^[t] 1165 :=
  absurd hr (by decide)
private theorem exists_1166 (hr : 1166 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1166 ∧ step^[p] (step^[t] 1166) = step^[t] 1166 :=
  absurd hr (by decide)
private theorem exists_1167 (hr : 1167 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1167 ∧ step^[p] (step^[t] 1167) = step^[t] 1167 :=
  absurd hr (by decide)
private theorem exists_1168 (hr : 1168 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1168 ∧ step^[p] (step^[t] 1168) = step^[t] 1168 :=
  absurd hr (by decide)
private theorem exists_1169 (hr : 1169 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1169 ∧ step^[p] (step^[t] 1169) = step^[t] 1169 :=
  absurd hr (by decide)
private theorem exists_1170 (hr : 1170 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1170 ∧ step^[p] (step^[t] 1170) = step^[t] 1170 :=
  absurd hr (by decide)
private theorem exists_1171 (hr : 1171 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1171 ∧ step^[p] (step^[t] 1171) = step^[t] 1171 :=
  absurd hr (by decide)
private theorem exists_1172 (hr : 1172 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1172 ∧ step^[p] (step^[t] 1172) = step^[t] 1172 :=
  absurd hr (by decide)
private theorem exists_1173 (hr : 1173 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1173 ∧ step^[p] (step^[t] 1173) = step^[t] 1173 :=
  absurd hr (by decide)
private theorem exists_1174 (hr : 1174 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1174 ∧ step^[p] (step^[t] 1174) = step^[t] 1174 :=
  absurd hr (by decide)
private theorem exists_1175 (hr : 1175 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1175 ∧ step^[p] (step^[t] 1175) = step^[t] 1175 :=
  absurd hr (by decide)
private theorem exists_1176 (hr : 1176 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1176 ∧ step^[p] (step^[t] 1176) = step^[t] 1176 :=
  absurd hr (by decide)
private theorem exists_1177 (hr : 1177 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1177 ∧ step^[p] (step^[t] 1177) = step^[t] 1177 :=
  absurd hr (by decide)
private theorem exists_1178 (hr : 1178 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1178 ∧ step^[p] (step^[t] 1178) = step^[t] 1178 :=
  absurd hr (by decide)
private theorem exists_1179 (hr : 1179 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1179 ∧ step^[p] (step^[t] 1179) = step^[t] 1179 :=
  absurd hr (by decide)
private theorem exists_1180 (hr : 1180 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1180 ∧ step^[p] (step^[t] 1180) = step^[t] 1180 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1180 = 4059) (by decide : step^[15] 4059 = 2799)) (step_trans (by decide : step^[15] 2799 = 48069) (by decide : step^[15] 48069 = 32809))) (step_trans (by decide : step^[15] 32809 = 180) (by decide : step^[1] 180 = 60))) (by decide : step^[3] 60 = 60)
private theorem exists_1181 (hr : 1181 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1181 ∧ step^[p] (step^[t] 1181) = step^[t] 1181 :=
  absurd hr (by decide)
private theorem exists_1182 (hr : 1182 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1182 ∧ step^[p] (step^[t] 1182) = step^[t] 1182 :=
  absurd hr (by decide)
private theorem exists_1183 (hr : 1183 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1183 ∧ step^[p] (step^[t] 1183) = step^[t] 1183 :=
  absurd hr (by decide)
private theorem exists_1184 (hr : 1184 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1184 ∧ step^[p] (step^[t] 1184) = step^[t] 1184 :=
  absurd hr (by decide)
private theorem exists_1185 (hr : 1185 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1185 ∧ step^[p] (step^[t] 1185) = step^[t] 1185 :=
  absurd hr (by decide)
private theorem exists_1186 (hr : 1186 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1186 ∧ step^[p] (step^[t] 1186) = step^[t] 1186 :=
  absurd hr (by decide)
private theorem exists_1187 (hr : 1187 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1187 ∧ step^[p] (step^[t] 1187) = step^[t] 1187 :=
  absurd hr (by decide)
private theorem exists_1188 (hr : 1188 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1188 ∧ step^[p] (step^[t] 1188) = step^[t] 1188 :=
  absurd hr (by decide)
private theorem exists_1189 (hr : 1189 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1189 ∧ step^[p] (step^[t] 1189) = step^[t] 1189 :=
  absurd hr (by decide)
private theorem exists_1190 (hr : 1190 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1190 ∧ step^[p] (step^[t] 1190) = step^[t] 1190 :=
  absurd hr (by decide)
private theorem exists_1191 (hr : 1191 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1191 ∧ step^[p] (step^[t] 1191) = step^[t] 1191 :=
  absurd hr (by decide)
private theorem exists_1192 (hr : 1192 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1192 ∧ step^[p] (step^[t] 1192) = step^[t] 1192 :=
  absurd hr (by decide)
private theorem exists_1193 (hr : 1193 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1193 ∧ step^[p] (step^[t] 1193) = step^[t] 1193 :=
  absurd hr (by decide)
private theorem exists_1194 (hr : 1194 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1194 ∧ step^[p] (step^[t] 1194) = step^[t] 1194 :=
  absurd hr (by decide)
private theorem exists_1195 (hr : 1195 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1195 ∧ step^[p] (step^[t] 1195) = step^[t] 1195 :=
  absurd hr (by decide)
private theorem exists_1196 (hr : 1196 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1196 ∧ step^[p] (step^[t] 1196) = step^[t] 1196 :=
  absurd hr (by decide)
private theorem exists_1197 (hr : 1197 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1197 ∧ step^[p] (step^[t] 1197) = step^[t] 1197 :=
  absurd hr (by decide)
private theorem exists_1198 (hr : 1198 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1198 ∧ step^[p] (step^[t] 1198) = step^[t] 1198 :=
  absurd hr (by decide)
private theorem exists_1199 (hr : 1199 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1199 ∧ step^[p] (step^[t] 1199) = step^[t] 1199 :=
  absurd hr (by decide)
private theorem exists_1200 (hr : 1200 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1200 ∧ step^[p] (step^[t] 1200) = step^[t] 1200 :=
  absurd hr (by decide)
private theorem exists_1201 (hr : 1201 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1201 ∧ step^[p] (step^[t] 1201) = step^[t] 1201 :=
  absurd hr (by decide)
private theorem exists_1202 (hr : 1202 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1202 ∧ step^[p] (step^[t] 1202) = step^[t] 1202 :=
  absurd hr (by decide)
private theorem exists_1203 (hr : 1203 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1203 ∧ step^[p] (step^[t] 1203) = step^[t] 1203 :=
  absurd hr (by decide)
private theorem exists_1204 (hr : 1204 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1204 ∧ step^[p] (step^[t] 1204) = step^[t] 1204 :=
  absurd hr (by decide)
private theorem exists_1205 (hr : 1205 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1205 ∧ step^[p] (step^[t] 1205) = step^[t] 1205 :=
  absurd hr (by decide)
private theorem exists_1206 (hr : 1206 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1206 ∧ step^[p] (step^[t] 1206) = step^[t] 1206 :=
  absurd hr (by decide)
private theorem exists_1207 (hr : 1207 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1207 ∧ step^[p] (step^[t] 1207) = step^[t] 1207 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1207 = 20595) (by decide : step^[15] 20595 = 1753184)) (step_trans (by decide : step^[15] 1753184 = 238659) (by decide : step^[15] 238659 = 812210))) (step_trans (step_trans (by decide : step^[15] 812210 = 2763915) (by decide : step^[15] 2763915 = 376220)) (step_trans (by decide : step^[15] 376220 = 256060) (by decide : step^[15] 256060 = 108920544)))) (step_trans (step_trans (step_trans (by decide : step^[15] 108920544 = 46330935934) (by decide : step^[15] 46330935934 = 31532056600)) (step_trans (by decide : step^[15] 31532056600 = 858407534) (by decide : step^[15] 858407534 = 4673743))) (step_trans (step_trans (by decide : step^[15] 4673743 = 636176) (by decide : step^[15] 636176 = 10824340)) (step_trans (by decide : step^[15] 10824340 = 920858575) (by decide : step^[15] 920858575 = 125344200))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 125344200 = 85307178) (by decide : step^[15] 85307178 = 58058684)) (step_trans (by decide : step^[15] 58058684 = 39513794) (by decide : step^[15] 39513794 = 5378491))) (step_trans (step_trans (by decide : step^[15] 5378491 = 18302584) (by decide : step^[15] 18302584 = 62282183)) (step_trans (by decide : step^[15] 62282183 = 5298526210) (by decide : step^[15] 5298526210 = 721217585)))) (step_trans (step_trans (step_trans (by decide : step^[15] 721217585 = 490848573) (by decide : step^[15] 490848573 = 334063335)) (step_trans (by decide : step^[15] 334063335 = 227357919) (by decide : step^[15] 227357919 = 154736019))) (step_trans (step_trans (by decide : step^[15] 154736019 = 4212435) (by decide : step^[15] 4212435 = 71672999)) (step_trans (by decide : step^[15] 71672999 = 48779441) (by decide : step^[15] 48779441 = 33198485)))))) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 33198485 = 22594335) (by decide : step^[15] 22594335 = 15377335)) (step_trans (by decide : step^[15] 15377335 = 52327810) (by decide : step^[15] 52327810 = 178067165))) (step_trans (step_trans (by decide : step^[15] 178067165 = 605947620) (by decide : step^[15] 605947620 = 16495914)) (step_trans (by decide : step^[15] 16495914 = 280671208) (by decide : step^[15] 280671208 = 191020144)))) (step_trans (step_trans (step_trans (by decide : step^[15] 191020144 = 208010) (by decide : step^[15] 208010 = 3539254)) (step_trans (by decide : step^[15] 3539254 = 60219040) (by decide : step^[15] 60219040 = 8196825))) (step_trans (step_trans (by decide : step^[15] 8196825 = 5578635) (by decide : step^[15] 5578635 = 3796749)) (step_trans (by decide : step^[15] 3796749 = 2584085) (by decide : step^[15] 2584085 = 8793460))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8793460 = 18702135585) (by decide : step^[15] 18702135585 = 814615)) (step_trans (by decide : step^[15] 814615 = 4436) (by decide : step^[15] 4436 = 3044))) (step_trans (step_trans (by decide : step^[15] 3044 = 2100) (by decide : step^[15] 2100 = 1450)) (step_trans (by decide : step^[15] 1450 = 4949) (by decide : step^[15] 4949 = 16884)))) (by decide : step^[11] 16884 = 60)))) (by decide : step^[3] 60 = 60)
private theorem exists_1208 (hr : 1208 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1208 ∧ step^[p] (step^[t] 1208) = step^[t] 1208 :=
  absurd hr (by decide)
private theorem exists_1209 (hr : 1209 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1209 ∧ step^[p] (step^[t] 1209) = step^[t] 1209 :=
  absurd hr (by decide)
private theorem exists_1210 (hr : 1210 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1210 ∧ step^[p] (step^[t] 1210) = step^[t] 1210 :=
  absurd hr (by decide)
private theorem exists_1211 (hr : 1211 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1211 ∧ step^[p] (step^[t] 1211) = step^[t] 1211 :=
  absurd hr (by decide)
private theorem exists_1212 (hr : 1212 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1212 ∧ step^[p] (step^[t] 1212) = step^[t] 1212 :=
  absurd hr (by decide)
private theorem exists_1213 (hr : 1213 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1213 ∧ step^[p] (step^[t] 1213) = step^[t] 1213 :=
  absurd hr (by decide)
private theorem exists_1214 (hr : 1214 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1214 ∧ step^[p] (step^[t] 1214) = step^[t] 1214 :=
  absurd hr (by decide)
private theorem exists_1215 (hr : 1215 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1215 ∧ step^[p] (step^[t] 1215) = step^[t] 1215 :=
  absurd hr (by decide)
private theorem exists_1216 (hr : 1216 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1216 ∧ step^[p] (step^[t] 1216) = step^[t] 1216 :=
  absurd hr (by decide)
private theorem exists_1217 (hr : 1217 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1217 ∧ step^[p] (step^[t] 1217) = step^[t] 1217 :=
  absurd hr (by decide)
private theorem exists_1218 (hr : 1218 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1218 ∧ step^[p] (step^[t] 1218) = step^[t] 1218 :=
  absurd hr (by decide)
private theorem exists_1219 (hr : 1219 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1219 ∧ step^[p] (step^[t] 1219) = step^[t] 1219 :=
  absurd hr (by decide)
private theorem exists_1220 (hr : 1220 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1220 ∧ step^[p] (step^[t] 1220) = step^[t] 1220 :=
  absurd hr (by decide)
private theorem exists_1221 (hr : 1221 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1221 ∧ step^[p] (step^[t] 1221) = step^[t] 1221 :=
  absurd hr (by decide)
private theorem exists_1222 (hr : 1222 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1222 ∧ step^[p] (step^[t] 1222) = step^[t] 1222 :=
  absurd hr (by decide)
private theorem exists_1223 (hr : 1223 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1223 ∧ step^[p] (step^[t] 1223) = step^[t] 1223 :=
  absurd hr (by decide)
private theorem exists_1224 (hr : 1224 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1224 ∧ step^[p] (step^[t] 1224) = step^[t] 1224 :=
  absurd hr (by decide)
private theorem exists_1225 (hr : 1225 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1225 ∧ step^[p] (step^[t] 1225) = step^[t] 1225 :=
  absurd hr (by decide)
private theorem exists_1226 (hr : 1226 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1226 ∧ step^[p] (step^[t] 1226) = step^[t] 1226 :=
  absurd hr (by decide)
private theorem exists_1227 (hr : 1227 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1227 ∧ step^[p] (step^[t] 1227) = step^[t] 1227 :=
  absurd hr (by decide)
private theorem exists_1228 (hr : 1228 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1228 ∧ step^[p] (step^[t] 1228) = step^[t] 1228 :=
  absurd hr (by decide)
private theorem exists_1229 (hr : 1229 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1229 ∧ step^[p] (step^[t] 1229) = step^[t] 1229 :=
  absurd hr (by decide)
private theorem exists_1230 (hr : 1230 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1230 ∧ step^[p] (step^[t] 1230) = step^[t] 1230 :=
  absurd hr (by decide)
private theorem exists_1231 (hr : 1231 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1231 ∧ step^[p] (step^[t] 1231) = step^[t] 1231 :=
  absurd hr (by decide)
private theorem exists_1232 (hr : 1232 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1232 ∧ step^[p] (step^[t] 1232) = step^[t] 1232 :=
  absurd hr (by decide)
private theorem exists_1233 (hr : 1233 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1233 ∧ step^[p] (step^[t] 1233) = step^[t] 1233 :=
  absurd hr (by decide)
private theorem exists_1234 (hr : 1234 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1234 ∧ step^[p] (step^[t] 1234) = step^[t] 1234 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1234 = 105309) (by decide : step^[15] 105309 = 14340)) (step_trans (by decide : step^[15] 14340 = 398) (by decide : step^[15] 398 = 278))) (step_trans (step_trans (by decide : step^[15] 278 = 210) (by decide : step^[15] 210 = 18685)) (step_trans (by decide : step^[15] 18685 = 2548) (by decide : step^[15] 2548 = 1740)))) (by decide : step^[6] 1740 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_1235 (hr : 1235 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1235 ∧ step^[p] (step^[t] 1235) = step^[t] 1235 :=
  absurd hr (by decide)
private theorem exists_1236 (hr : 1236 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1236 ∧ step^[p] (step^[t] 1236) = step^[t] 1236 :=
  absurd hr (by decide)
private theorem exists_1237 (hr : 1237 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1237 ∧ step^[p] (step^[t] 1237) = step^[t] 1237 :=
  absurd hr (by decide)

private theorem block_1088_1112 (n : ℕ) (hlo : 1088 ≤ n) (hhi : n ≤ 1112) (h0 : n % 27 = 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
private theorem block_1113_1137 (n : ℕ) (hlo : 1113 ≤ n) (hhi : n ≤ 1137) (h0 : n % 27 = 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
private theorem block_1138_1162 (n : ℕ) (hlo : 1138 ≤ n) (hhi : n ≤ 1162) (h0 : n % 27 = 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
private theorem block_1163_1187 (n : ℕ) (hlo : 1163 ≤ n) (hhi : n ≤ 1187) (h0 : n % 27 = 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
private theorem block_1188_1212 (n : ℕ) (hlo : 1188 ≤ n) (hhi : n ≤ 1212) (h0 : n % 27 = 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
private theorem block_1213_1237 (n : ℕ) (hlo : 1213 ≤ n) (hhi : n ≤ 1237) (h0 : n % 27 = 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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

private theorem of_range (n : ℕ) (hlo : 1088 ≤ n) (hN : n ≤ 1237) (h0 : n % 27 = 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  rcases Nat.lt_or_ge n 1113 with h1113 | h1113
  · exact block_1088_1112 n hlo (Nat.lt_succ_iff.mp h1113) h0
  rcases Nat.lt_or_ge n 1138 with h1138 | h1138
  · exact block_1113_1137 n h1113 (Nat.lt_succ_iff.mp h1138) h0
  rcases Nat.lt_or_ge n 1163 with h1163 | h1163
  · exact block_1138_1162 n h1138 (Nat.lt_succ_iff.mp h1163) h0
  rcases Nat.lt_or_ge n 1188 with h1188 | h1188
  · exact block_1163_1187 n h1163 (Nat.lt_succ_iff.mp h1188) h0
  rcases Nat.lt_or_ge n 1213 with h1213 | h1213
  · exact block_1188_1212 n h1188 (Nat.lt_succ_iff.mp h1213) h0
  exact block_1213_1237 n h1213 hN h0

def H1 : Prop := ∀ n : ℕ, 1087 < n → n ≤ 1237 → n % 27 = 19 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop := ∀ n : ℕ, 1237 < n → n % 27 = 19 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1088 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1237
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a353313_R1_H1_R1_H2_R1_H2_R1_H2_R1
