import OMAReductions.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a064915.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 1280 (cases in [1131, 1280]). -/

namespace OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1131 (hd : (¬ 5 ∣ 1131)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1131 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1132 (hd : (¬ 5 ∣ 1132)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1132 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1133 (hd : (¬ 5 ∣ 1133)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1133 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1134 (hd : (¬ 5 ∣ 1134)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1134 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1135 (hd : (¬ 5 ∣ 1135)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1135 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1136 (hd : (¬ 5 ∣ 1136)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1136 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1137 (hd : (¬ 5 ∣ 1137)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1137 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1138 (hd : (¬ 5 ∣ 1138)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1138 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1139 (hd : (¬ 5 ∣ 1139)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1139 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1140 (hd : (¬ 5 ∣ 1140)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1140 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1141 (hd : (¬ 5 ∣ 1141)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1141 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1142 (hd : (¬ 5 ∣ 1142)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1142 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1143 (hd : (¬ 5 ∣ 1143)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1143 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1144 (hd : (¬ 5 ∣ 1144)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1144 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1145 (hd : (¬ 5 ∣ 1145)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1145 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1146 (hd : (¬ 5 ∣ 1146)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1146 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1147 (hd : (¬ 5 ∣ 1147)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1147 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1148 (hd : (¬ 5 ∣ 1148)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1148 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1149 (hd : (¬ 5 ∣ 1149)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1149 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1150 (hd : (¬ 5 ∣ 1150)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1150 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1151 (hd : (¬ 5 ∣ 1151)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1151 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1152 (hd : (¬ 5 ∣ 1152)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1152 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1153 (hd : (¬ 5 ∣ 1153)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1153 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1154 (hd : (¬ 5 ∣ 1154)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1154 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1155 (hd : (¬ 5 ∣ 1155)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1155 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1156 (hd : (¬ 5 ∣ 1156)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1156 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1157 (hd : (¬ 5 ∣ 1157)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1157 - q * 25).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_1158 (hd : (¬ 5 ∣ 1158)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1158 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1159 (hd : (¬ 5 ∣ 1159)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1159 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1160 (hd : (¬ 5 ∣ 1160)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1160 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1161 (hd : (¬ 5 ∣ 1161)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1161 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1162 (hd : (¬ 5 ∣ 1162)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1162 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1163 (hd : (¬ 5 ∣ 1163)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1163 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1164 (hd : (¬ 5 ∣ 1164)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1164 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1165 (hd : (¬ 5 ∣ 1165)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1165 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1166 (hd : (¬ 5 ∣ 1166)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1166 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1167 (hd : (¬ 5 ∣ 1167)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1167 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1168 (hd : (¬ 5 ∣ 1168)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1168 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1169 (hd : (¬ 5 ∣ 1169)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1169 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1170 (hd : (¬ 5 ∣ 1170)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1170 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1171 (hd : (¬ 5 ∣ 1171)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1171 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1172 (hd : (¬ 5 ∣ 1172)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1172 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1173 (hd : (¬ 5 ∣ 1173)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1173 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1174 (hd : (¬ 5 ∣ 1174)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1174 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1175 (hd : (¬ 5 ∣ 1175)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1175 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1176 (hd : (¬ 5 ∣ 1176)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1176 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1177 (hd : (¬ 5 ∣ 1177)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1177 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1178 (hd : (¬ 5 ∣ 1178)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1178 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1179 (hd : (¬ 5 ∣ 1179)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1179 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1180 (hd : (¬ 5 ∣ 1180)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1180 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1181 (hd : (¬ 5 ∣ 1181)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1181 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1182 (hd : (¬ 5 ∣ 1182)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1182 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1183 (hd : (¬ 5 ∣ 1183)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1183 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1184 (hd : (¬ 5 ∣ 1184)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1184 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1185 (hd : (¬ 5 ∣ 1185)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1185 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1186 (hd : (¬ 5 ∣ 1186)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1186 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1187 (hd : (¬ 5 ∣ 1187)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1187 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1188 (hd : (¬ 5 ∣ 1188)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1188 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1189 (hd : (¬ 5 ∣ 1189)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1189 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1190 (hd : (¬ 5 ∣ 1190)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1190 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1191 (hd : (¬ 5 ∣ 1191)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1191 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1192 (hd : (¬ 5 ∣ 1192)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1192 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1193 (hd : (¬ 5 ∣ 1193)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1193 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1194 (hd : (¬ 5 ∣ 1194)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1194 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1195 (hd : (¬ 5 ∣ 1195)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1195 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1196 (hd : (¬ 5 ∣ 1196)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1196 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1197 (hd : (¬ 5 ∣ 1197)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1197 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1198 (hd : (¬ 5 ∣ 1198)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1198 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1199 (hd : (¬ 5 ∣ 1199)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1199 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1200 (hd : (¬ 5 ∣ 1200)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1200 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1201 (hd : (¬ 5 ∣ 1201)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1201 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1202 (hd : (¬ 5 ∣ 1202)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1202 - q * 25).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1203 (hd : (¬ 5 ∣ 1203)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1203 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1204 (hd : (¬ 5 ∣ 1204)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1204 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1205 (hd : (¬ 5 ∣ 1205)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1205 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1206 (hd : (¬ 5 ∣ 1206)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1206 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1207 (hd : (¬ 5 ∣ 1207)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1207 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1208 (hd : (¬ 5 ∣ 1208)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1208 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1209 (hd : (¬ 5 ∣ 1209)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1209 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1210 (hd : (¬ 5 ∣ 1210)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1210 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1211 (hd : (¬ 5 ∣ 1211)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1211 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1212 (hd : (¬ 5 ∣ 1212)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1212 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1213 (hd : (¬ 5 ∣ 1213)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1213 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1214 (hd : (¬ 5 ∣ 1214)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1214 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1215 (hd : (¬ 5 ∣ 1215)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1215 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1216 (hd : (¬ 5 ∣ 1216)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1216 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1217 (hd : (¬ 5 ∣ 1217)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1217 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1218 (hd : (¬ 5 ∣ 1218)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1218 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1219 (hd : (¬ 5 ∣ 1219)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1219 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1220 (hd : (¬ 5 ∣ 1220)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1220 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1221 (hd : (¬ 5 ∣ 1221)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1221 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1222 (hd : (¬ 5 ∣ 1222)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1222 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1223 (hd : (¬ 5 ∣ 1223)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1223 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1224 (hd : (¬ 5 ∣ 1224)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1224 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1225 (hd : (¬ 5 ∣ 1225)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1225 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1226 (hd : (¬ 5 ∣ 1226)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1226 - q * 25).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_1227 (hd : (¬ 5 ∣ 1227)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1227 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1228 (hd : (¬ 5 ∣ 1228)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1228 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1229 (hd : (¬ 5 ∣ 1229)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1229 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1230 (hd : (¬ 5 ∣ 1230)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1230 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1231 (hd : (¬ 5 ∣ 1231)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1231 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1232 (hd : (¬ 5 ∣ 1232)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1232 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1233 (hd : (¬ 5 ∣ 1233)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1233 - q * 25).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_1234 (hd : (¬ 5 ∣ 1234)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1234 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1235 (hd : (¬ 5 ∣ 1235)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1235 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1236 (hd : (¬ 5 ∣ 1236)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1236 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1237 (hd : (¬ 5 ∣ 1237)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1237 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1238 (hd : (¬ 5 ∣ 1238)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1238 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1239 (hd : (¬ 5 ∣ 1239)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1239 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1240 (hd : (¬ 5 ∣ 1240)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1240 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1241 (hd : (¬ 5 ∣ 1241)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1241 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1242 (hd : (¬ 5 ∣ 1242)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1242 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1243 (hd : (¬ 5 ∣ 1243)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1243 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1244 (hd : (¬ 5 ∣ 1244)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1244 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1245 (hd : (¬ 5 ∣ 1245)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1245 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1246 (hd : (¬ 5 ∣ 1246)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1246 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1247 (hd : (¬ 5 ∣ 1247)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1247 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1248 (hd : (¬ 5 ∣ 1248)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1248 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1249 (hd : (¬ 5 ∣ 1249)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1249 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1250 (hd : (¬ 5 ∣ 1250)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1250 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1251 (hd : (¬ 5 ∣ 1251)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1251 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1252 (hd : (¬ 5 ∣ 1252)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1252 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1253 (hd : (¬ 5 ∣ 1253)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1253 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1254 (hd : (¬ 5 ∣ 1254)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1254 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1255 (hd : (¬ 5 ∣ 1255)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1255 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1256 (hd : (¬ 5 ∣ 1256)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1256 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1257 (hd : (¬ 5 ∣ 1257)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1257 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1258 (hd : (¬ 5 ∣ 1258)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1258 - q * 25).Prime :=
  ⟨29, by norm_num, by norm_num⟩
private theorem exists_1259 (hd : (¬ 5 ∣ 1259)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1259 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1260 (hd : (¬ 5 ∣ 1260)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1260 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1261 (hd : (¬ 5 ∣ 1261)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1261 - q * 25).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_1262 (hd : (¬ 5 ∣ 1262)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1262 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1263 (hd : (¬ 5 ∣ 1263)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1263 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1264 (hd : (¬ 5 ∣ 1264)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1264 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1265 (hd : (¬ 5 ∣ 1265)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1265 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1266 (hd : (¬ 5 ∣ 1266)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1266 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1267 (hd : (¬ 5 ∣ 1267)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1267 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1268 (hd : (¬ 5 ∣ 1268)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1268 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1269 (hd : (¬ 5 ∣ 1269)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1269 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1270 (hd : (¬ 5 ∣ 1270)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1270 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1271 (hd : (¬ 5 ∣ 1271)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1271 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1272 (hd : (¬ 5 ∣ 1272)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1272 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1273 (hd : (¬ 5 ∣ 1273)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1273 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1274 (hd : (¬ 5 ∣ 1274)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1274 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1275 (hd : (¬ 5 ∣ 1275)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1275 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1276 (hd : (¬ 5 ∣ 1276)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1276 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1277 (hd : (¬ 5 ∣ 1277)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1277 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1278 (hd : (¬ 5 ∣ 1278)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1278 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1279 (hd : (¬ 5 ∣ 1279)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1279 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1280 (hd : (¬ 5 ∣ 1280)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1280 - q * 25).Prime :=
  absurd hd (by norm_num)

private theorem block_1131_1155 (m : ℕ) (hlo : 1131 ≤ m) (hhi : m ≤ 1155) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
  · exact exists_1151 h0
  · exact exists_1152 h0
  · exact exists_1153 h0
  · exact exists_1154 h0
  · exact exists_1155 h0
private theorem block_1156_1180 (m : ℕ) (hlo : 1156 ≤ m) (hhi : m ≤ 1180) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
  · exact exists_1176 h0
  · exact exists_1177 h0
  · exact exists_1178 h0
  · exact exists_1179 h0
  · exact exists_1180 h0
private theorem block_1181_1205 (m : ℕ) (hlo : 1181 ≤ m) (hhi : m ≤ 1205) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
  · exact exists_1201 h0
  · exact exists_1202 h0
  · exact exists_1203 h0
  · exact exists_1204 h0
  · exact exists_1205 h0
private theorem block_1206_1230 (m : ℕ) (hlo : 1206 ≤ m) (hhi : m ≤ 1230) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
  · exact exists_1226 h0
  · exact exists_1227 h0
  · exact exists_1228 h0
  · exact exists_1229 h0
  · exact exists_1230 h0
private theorem block_1231_1255 (m : ℕ) (hlo : 1231 ≤ m) (hhi : m ≤ 1255) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
  · exact exists_1251 h0
  · exact exists_1252 h0
  · exact exists_1253 h0
  · exact exists_1254 h0
  · exact exists_1255 h0
private theorem block_1256_1280 (m : ℕ) (hlo : 1256 ≤ m) (hhi : m ≤ 1280) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
  · exact exists_1256 h0
  · exact exists_1257 h0
  · exact exists_1258 h0
  · exact exists_1259 h0
  · exact exists_1260 h0
  · exact exists_1261 h0
  · exact exists_1262 h0
  · exact exists_1263 h0
  · exact exists_1264 h0
  · exact exists_1265 h0
  · exact exists_1266 h0
  · exact exists_1267 h0
  · exact exists_1268 h0
  · exact exists_1269 h0
  · exact exists_1270 h0
  · exact exists_1271 h0
  · exact exists_1272 h0
  · exact exists_1273 h0
  · exact exists_1274 h0
  · exact exists_1275 h0
  · exact exists_1276 h0
  · exact exists_1277 h0
  · exact exists_1278 h0
  · exact exists_1279 h0
  · exact exists_1280 h0

private theorem of_range (m : ℕ) (hlo : 1131 ≤ m) (hN : m ≤ 1280) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  rcases Nat.lt_or_ge m 1156 with h1156 | h1156
  · exact block_1131_1155 m hlo (Nat.lt_succ_iff.mp h1156) h0
  rcases Nat.lt_or_ge m 1181 with h1181 | h1181
  · exact block_1156_1180 m h1156 (Nat.lt_succ_iff.mp h1181) h0
  rcases Nat.lt_or_ge m 1206 with h1206 | h1206
  · exact block_1181_1205 m h1181 (Nat.lt_succ_iff.mp h1206) h0
  rcases Nat.lt_or_ge m 1231 with h1231 | h1231
  · exact block_1206_1230 m h1206 (Nat.lt_succ_iff.mp h1231) h0
  rcases Nat.lt_or_ge m 1256 with h1256 | h1256
  · exact block_1231_1255 m h1231 (Nat.lt_succ_iff.mp h1256) h0
  exact block_1256_1280 m h1256 hN h0

def H1 : Prop := ∀ m : ℕ, 1130 < m → m ≤ 1280 → (¬ 5 ∣ m) → ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime

def H2 : Prop := ∀ m : ℕ, 1280 < m → (¬ 5 ∣ m) → ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 1131 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 1280
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
