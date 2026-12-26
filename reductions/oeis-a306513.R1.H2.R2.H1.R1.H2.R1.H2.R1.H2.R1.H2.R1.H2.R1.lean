import OMAReductions.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306513.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1250 (cases in [1101, 1250]). -/

namespace OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1101 (ho : Odd 1101) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1101 + 2 :=
  ⟨43, 2161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 (ho : Odd 1102) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1102 + 2 :=
  absurd ho (by decide)
private theorem exists_1103 (ho : Odd 1103) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1103 + 2 :=
  ⟨5, 2203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 (ho : Odd 1104) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1104 + 2 :=
  absurd ho (by decide)
private theorem exists_1105 (ho : Odd 1105) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1105 + 2 :=
  ⟨5, 2207, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 (ho : Odd 1106) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1106 + 2 :=
  absurd ho (by decide)
private theorem exists_1107 (ho : Odd 1107) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1107 + 2 :=
  ⟨3, 2213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 (ho : Odd 1108) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1108 + 2 :=
  absurd ho (by decide)
private theorem exists_1109 (ho : Odd 1109) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1109 + 2 :=
  ⟨7, 2213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 (ho : Odd 1110) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1110 + 2 :=
  absurd ho (by decide)
private theorem exists_1111 (ho : Odd 1111) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1111 + 2 :=
  ⟨3, 2221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 (ho : Odd 1112) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1112 + 2 :=
  absurd ho (by decide)
private theorem exists_1113 (ho : Odd 1113) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1113 + 2 :=
  ⟨7, 2221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 (ho : Odd 1114) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1114 + 2 :=
  absurd ho (by decide)
private theorem exists_1115 (ho : Odd 1115) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1115 + 2 :=
  ⟨11, 2221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 (ho : Odd 1116) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1116 + 2 :=
  absurd ho (by decide)
private theorem exists_1117 (ho : Odd 1117) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1117 + 2 :=
  ⟨23, 2213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 (ho : Odd 1118) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1118 + 2 :=
  absurd ho (by decide)
private theorem exists_1119 (ho : Odd 1119) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1119 + 2 :=
  ⟨3, 2237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 (ho : Odd 1120) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1120 + 2 :=
  absurd ho (by decide)
private theorem exists_1121 (ho : Odd 1121) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1121 + 2 :=
  ⟨5, 2239, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 (ho : Odd 1122) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1122 + 2 :=
  absurd ho (by decide)
private theorem exists_1123 (ho : Odd 1123) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1123 + 2 :=
  ⟨5, 2243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 (ho : Odd 1124) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1124 + 2 :=
  absurd ho (by decide)
private theorem exists_1125 (ho : Odd 1125) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1125 + 2 :=
  ⟨13, 2239, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 (ho : Odd 1126) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1126 + 2 :=
  absurd ho (by decide)
private theorem exists_1127 (ho : Odd 1127) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1127 + 2 :=
  ⟨5, 2251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 (ho : Odd 1128) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1128 + 2 :=
  absurd ho (by decide)
private theorem exists_1129 (ho : Odd 1129) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1129 + 2 :=
  ⟨17, 2243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 (ho : Odd 1130) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1130 + 2 :=
  absurd ho (by decide)
private theorem exists_1131 (ho : Odd 1131) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1131 + 2 :=
  ⟨13, 2251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 (ho : Odd 1132) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1132 + 2 :=
  absurd ho (by decide)
private theorem exists_1133 (ho : Odd 1133) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1133 + 2 :=
  ⟨17, 2251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 (ho : Odd 1134) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1134 + 2 :=
  absurd ho (by decide)
private theorem exists_1135 (ho : Odd 1135) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1135 + 2 :=
  ⟨3, 2269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 (ho : Odd 1136) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1136 + 2 :=
  absurd ho (by decide)
private theorem exists_1137 (ho : Odd 1137) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1137 + 2 :=
  ⟨3, 2273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 (ho : Odd 1138) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1138 + 2 :=
  absurd ho (by decide)
private theorem exists_1139 (ho : Odd 1139) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1139 + 2 :=
  ⟨7, 2273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 (ho : Odd 1140) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1140 + 2 :=
  absurd ho (by decide)
private theorem exists_1141 (ho : Odd 1141) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1141 + 2 :=
  ⟨3, 2281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 (ho : Odd 1142) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1142 + 2 :=
  absurd ho (by decide)
private theorem exists_1143 (ho : Odd 1143) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1143 + 2 :=
  ⟨7, 2281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 (ho : Odd 1144) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1144 + 2 :=
  absurd ho (by decide)
private theorem exists_1145 (ho : Odd 1145) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1145 + 2 :=
  ⟨5, 2287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 (ho : Odd 1146) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1146 + 2 :=
  absurd ho (by decide)
private theorem exists_1147 (ho : Odd 1147) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1147 + 2 :=
  ⟨3, 2293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 (ho : Odd 1148) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1148 + 2 :=
  absurd ho (by decide)
private theorem exists_1149 (ho : Odd 1149) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1149 + 2 :=
  ⟨3, 2297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 (ho : Odd 1150) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1150 + 2 :=
  absurd ho (by decide)
private theorem exists_1151 (ho : Odd 1151) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1151 + 2 :=
  ⟨7, 2297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 (ho : Odd 1152) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1152 + 2 :=
  absurd ho (by decide)
private theorem exists_1153 (ho : Odd 1153) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1153 + 2 :=
  ⟨11, 2297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 (ho : Odd 1154) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1154 + 2 :=
  absurd ho (by decide)
private theorem exists_1155 (ho : Odd 1155) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1155 + 2 :=
  ⟨3, 2309, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 (ho : Odd 1156) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1156 + 2 :=
  absurd ho (by decide)
private theorem exists_1157 (ho : Odd 1157) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1157 + 2 :=
  ⟨5, 2311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 (ho : Odd 1158) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1158 + 2 :=
  absurd ho (by decide)
private theorem exists_1159 (ho : Odd 1159) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1159 + 2 :=
  ⟨11, 2309, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 (ho : Odd 1160) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1160 + 2 :=
  absurd ho (by decide)
private theorem exists_1161 (ho : Odd 1161) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1161 + 2 :=
  ⟨13, 2311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 (ho : Odd 1162) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1162 + 2 :=
  absurd ho (by decide)
private theorem exists_1163 (ho : Odd 1163) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1163 + 2 :=
  ⟨17, 2311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 (ho : Odd 1164) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1164 + 2 :=
  absurd ho (by decide)
private theorem exists_1165 (ho : Odd 1165) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1165 + 2 :=
  ⟨23, 2309, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 (ho : Odd 1166) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1166 + 2 :=
  absurd ho (by decide)
private theorem exists_1167 (ho : Odd 1167) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1167 + 2 :=
  ⟨3, 2333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 (ho : Odd 1168) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1168 + 2 :=
  absurd ho (by decide)
private theorem exists_1169 (ho : Odd 1169) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1169 + 2 :=
  ⟨7, 2333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 (ho : Odd 1170) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1170 + 2 :=
  absurd ho (by decide)
private theorem exists_1171 (ho : Odd 1171) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1171 + 2 :=
  ⟨3, 2341, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 (ho : Odd 1172) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1172 + 2 :=
  absurd ho (by decide)
private theorem exists_1173 (ho : Odd 1173) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1173 + 2 :=
  ⟨7, 2341, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 (ho : Odd 1174) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1174 + 2 :=
  absurd ho (by decide)
private theorem exists_1175 (ho : Odd 1175) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1175 + 2 :=
  ⟨5, 2347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 (ho : Odd 1176) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1176 + 2 :=
  absurd ho (by decide)
private theorem exists_1177 (ho : Odd 1177) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1177 + 2 :=
  ⟨5, 2351, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 (ho : Odd 1178) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1178 + 2 :=
  absurd ho (by decide)
private theorem exists_1179 (ho : Odd 1179) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1179 + 2 :=
  ⟨3, 2357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 (ho : Odd 1180) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1180 + 2 :=
  absurd ho (by decide)
private theorem exists_1181 (ho : Odd 1181) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1181 + 2 :=
  ⟨7, 2357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 (ho : Odd 1182) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1182 + 2 :=
  absurd ho (by decide)
private theorem exists_1183 (ho : Odd 1183) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1183 + 2 :=
  ⟨11, 2357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 (ho : Odd 1184) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1184 + 2 :=
  absurd ho (by decide)
private theorem exists_1185 (ho : Odd 1185) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1185 + 2 :=
  ⟨31, 2341, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 (ho : Odd 1186) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1186 + 2 :=
  absurd ho (by decide)
private theorem exists_1187 (ho : Odd 1187) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1187 + 2 :=
  ⟨5, 2371, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 (ho : Odd 1188) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1188 + 2 :=
  absurd ho (by decide)
private theorem exists_1189 (ho : Odd 1189) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1189 + 2 :=
  ⟨3, 2377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 (ho : Odd 1190) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1190 + 2 :=
  absurd ho (by decide)
private theorem exists_1191 (ho : Odd 1191) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1191 + 2 :=
  ⟨3, 2381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 (ho : Odd 1192) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1192 + 2 :=
  absurd ho (by decide)
private theorem exists_1193 (ho : Odd 1193) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1193 + 2 :=
  ⟨5, 2383, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 (ho : Odd 1194) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1194 + 2 :=
  absurd ho (by decide)
private theorem exists_1195 (ho : Odd 1195) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1195 + 2 :=
  ⟨3, 2389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 (ho : Odd 1196) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1196 + 2 :=
  absurd ho (by decide)
private theorem exists_1197 (ho : Odd 1197) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1197 + 2 :=
  ⟨3, 2393, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 (ho : Odd 1198) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1198 + 2 :=
  absurd ho (by decide)
private theorem exists_1199 (ho : Odd 1199) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1199 + 2 :=
  ⟨7, 2393, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 (ho : Odd 1200) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1200 + 2 :=
  absurd ho (by decide)
private theorem exists_1201 (ho : Odd 1201) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1201 + 2 :=
  ⟨5, 2399, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 (ho : Odd 1202) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1202 + 2 :=
  absurd ho (by decide)
private theorem exists_1203 (ho : Odd 1203) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1203 + 2 :=
  ⟨19, 2389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 (ho : Odd 1204) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1204 + 2 :=
  absurd ho (by decide)
private theorem exists_1205 (ho : Odd 1205) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1205 + 2 :=
  ⟨13, 2399, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 (ho : Odd 1206) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1206 + 2 :=
  absurd ho (by decide)
private theorem exists_1207 (ho : Odd 1207) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1207 + 2 :=
  ⟨5, 2411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 (ho : Odd 1208) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1208 + 2 :=
  absurd ho (by decide)
private theorem exists_1209 (ho : Odd 1209) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1209 + 2 :=
  ⟨3, 2417, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 (ho : Odd 1210) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1210 + 2 :=
  absurd ho (by decide)
private theorem exists_1211 (ho : Odd 1211) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1211 + 2 :=
  ⟨7, 2417, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 (ho : Odd 1212) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1212 + 2 :=
  absurd ho (by decide)
private theorem exists_1213 (ho : Odd 1213) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1213 + 2 :=
  ⟨5, 2423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 (ho : Odd 1214) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1214 + 2 :=
  absurd ho (by decide)
private theorem exists_1215 (ho : Odd 1215) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1215 + 2 :=
  ⟨43, 2389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 (ho : Odd 1216) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1216 + 2 :=
  absurd ho (by decide)
private theorem exists_1217 (ho : Odd 1217) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1217 + 2 :=
  ⟨13, 2423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 (ho : Odd 1218) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1218 + 2 :=
  absurd ho (by decide)
private theorem exists_1219 (ho : Odd 1219) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1219 + 2 :=
  ⟨3, 2437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 (ho : Odd 1220) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1220 + 2 :=
  absurd ho (by decide)
private theorem exists_1221 (ho : Odd 1221) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1221 + 2 :=
  ⟨3, 2441, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 (ho : Odd 1222) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1222 + 2 :=
  absurd ho (by decide)
private theorem exists_1223 (ho : Odd 1223) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1223 + 2 :=
  ⟨7, 2441, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 (ho : Odd 1224) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1224 + 2 :=
  absurd ho (by decide)
private theorem exists_1225 (ho : Odd 1225) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1225 + 2 :=
  ⟨5, 2447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1226 (ho : Odd 1226) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1226 + 2 :=
  absurd ho (by decide)
private theorem exists_1227 (ho : Odd 1227) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1227 + 2 :=
  ⟨19, 2437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 (ho : Odd 1228) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1228 + 2 :=
  absurd ho (by decide)
private theorem exists_1229 (ho : Odd 1229) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1229 + 2 :=
  ⟨13, 2447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 (ho : Odd 1230) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1230 + 2 :=
  absurd ho (by decide)
private theorem exists_1231 (ho : Odd 1231) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1231 + 2 :=
  ⟨5, 2459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 (ho : Odd 1232) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1232 + 2 :=
  absurd ho (by decide)
private theorem exists_1233 (ho : Odd 1233) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1233 + 2 :=
  ⟨31, 2437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 (ho : Odd 1234) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1234 + 2 :=
  absurd ho (by decide)
private theorem exists_1235 (ho : Odd 1235) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1235 + 2 :=
  ⟨5, 2467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 (ho : Odd 1236) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1236 + 2 :=
  absurd ho (by decide)
private theorem exists_1237 (ho : Odd 1237) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1237 + 2 :=
  ⟨3, 2473, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 (ho : Odd 1238) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1238 + 2 :=
  absurd ho (by decide)
private theorem exists_1239 (ho : Odd 1239) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1239 + 2 :=
  ⟨3, 2477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 (ho : Odd 1240) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1240 + 2 :=
  absurd ho (by decide)
private theorem exists_1241 (ho : Odd 1241) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1241 + 2 :=
  ⟨7, 2477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 (ho : Odd 1242) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1242 + 2 :=
  absurd ho (by decide)
private theorem exists_1243 (ho : Odd 1243) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1243 + 2 :=
  ⟨11, 2477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 (ho : Odd 1244) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1244 + 2 :=
  absurd ho (by decide)
private theorem exists_1245 (ho : Odd 1245) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1245 + 2 :=
  ⟨19, 2473, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 (ho : Odd 1246) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1246 + 2 :=
  absurd ho (by decide)
private theorem exists_1247 (ho : Odd 1247) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1247 + 2 :=
  ⟨19, 2477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 (ho : Odd 1248) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1248 + 2 :=
  absurd ho (by decide)
private theorem exists_1249 (ho : Odd 1249) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1249 + 2 :=
  ⟨23, 2477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 (ho : Odd 1250) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 1250 + 2 :=
  absurd ho (by decide)

private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
private theorem block_1226_1250 (n : ℕ) (hlo : 1226 ≤ n) (hhi : n ≤ 1250) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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

private theorem of_range (n : ℕ) (hlo : 1101 ≤ n) (hN : n ≤ 1250) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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

def H1 : Prop := ∀ n : ℕ, 1100 < n → n ≤ 1250 → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2

def H2 : Prop := ∀ n : ℕ, 1250 < n → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1101 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1250
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
