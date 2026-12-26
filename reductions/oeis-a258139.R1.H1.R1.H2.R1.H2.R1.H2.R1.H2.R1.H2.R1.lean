import OMAReductions.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a258139.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1300 (cases in [1151, 1300]). -/

namespace OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1151 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1151 + r :=
  ⟨1, 7, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1152 + r :=
  ⟨0, 7, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1153 + r :=
  ⟨1, 5, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1154 + r :=
  ⟨0, 5, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1155 + r :=
  ⟨0, 2, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1156 + r :=
  ⟨1, 2, 1153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1157 + r :=
  ⟨0, 2, 1153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1158 + r :=
  ⟨0, 7, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1159 + r :=
  ⟨1, 3, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1160 + r :=
  ⟨0, 3, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1161 + r :=
  ⟨1, 3, 1153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1162 + r :=
  ⟨0, 3, 1153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1163 + r :=
  ⟨3, 7, 1117, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1164 + r :=
  ⟨2, 7, 1117, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1165 + r :=
  ⟨1, 7, 1117, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1166 + r :=
  ⟨0, 7, 1117, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1167 + r :=
  ⟨0, 2, 1163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1168 + r :=
  ⟨2, 11, 1049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1169 + r :=
  ⟨1, 11, 1049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1170 + r :=
  ⟨0, 11, 1049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1171 + r :=
  ⟨1, 3, 1163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1172 + r :=
  ⟨0, 3, 1163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1173 + r :=
  ⟨2, 2, 1171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1174 + r :=
  ⟨1, 2, 1171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1175 + r :=
  ⟨0, 2, 1171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1176 + r :=
  ⟨0, 5, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1177 + r :=
  ⟨1, 5, 1153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1178 + r :=
  ⟨0, 5, 1153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1179 + r :=
  ⟨1, 3, 1171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1180 + r :=
  ⟨0, 3, 1171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1181 + r :=
  ⟨1, 11, 1061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1182 + r :=
  ⟨0, 11, 1061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1183 + r :=
  ⟨1, 11, 1063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1184 + r :=
  ⟨0, 11, 1063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1185 + r :=
  ⟨0, 2, 1181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1186 + r :=
  ⟨2, 5, 1163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1187 + r :=
  ⟨1, 5, 1163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1188 + r :=
  ⟨0, 5, 1163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1189 + r :=
  ⟨1, 3, 1181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1190 + r :=
  ⟨0, 3, 1181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1191 + r :=
  ⟨0, 2, 1187, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1192 + r :=
  ⟨2, 29, 353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1193 + r :=
  ⟨1, 29, 353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1194 + r :=
  ⟨0, 29, 353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1195 + r :=
  ⟨1, 3, 1187, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1196 + r :=
  ⟨0, 3, 1187, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1197 + r :=
  ⟨0, 2, 1193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1198 + r :=
  ⟨2, 7, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1199 + r :=
  ⟨1, 7, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1200 + r :=
  ⟨0, 7, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1201 + r :=
  ⟨1, 3, 1193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1202 + r :=
  ⟨0, 3, 1193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1203 + r :=
  ⟨2, 2, 1201, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1204 + r :=
  ⟨1, 2, 1201, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1205 + r :=
  ⟨0, 2, 1201, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1206 + r :=
  ⟨0, 5, 1181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1207 + r :=
  ⟨1, 11, 1087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1208 + r :=
  ⟨0, 11, 1087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1209 + r :=
  ⟨1, 3, 1201, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1210 + r :=
  ⟨0, 3, 1201, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1211 + r :=
  ⟨1, 5, 1187, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1212 + r :=
  ⟨0, 5, 1187, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1213 + r :=
  ⟨1, 11, 1093, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1214 + r :=
  ⟨0, 11, 1093, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1215 + r :=
  ⟨2, 2, 1213, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1216 + r :=
  ⟨1, 2, 1213, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1217 + r :=
  ⟨0, 2, 1213, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1218 + r :=
  ⟨0, 5, 1193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1219 + r :=
  ⟨1, 7, 1171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1220 + r :=
  ⟨0, 7, 1171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1221 + r :=
  ⟨0, 2, 1217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1222 + r :=
  ⟨0, 3, 1213, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1223 + r :=
  ⟨1, 11, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1224 + r :=
  ⟨0, 11, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1225 + r :=
  ⟨1, 3, 1217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1226 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1226 + r :=
  ⟨0, 3, 1217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1227 + r :=
  ⟨0, 2, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1228 + r :=
  ⟨2, 7, 1181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1229 + r :=
  ⟨1, 7, 1181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1230 + r :=
  ⟨0, 7, 1181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1231 + r :=
  ⟨1, 3, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1232 + r :=
  ⟨0, 3, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1233 + r :=
  ⟨0, 2, 1229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1234 + r :=
  ⟨1, 2, 1231, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1235 + r :=
  ⟨0, 2, 1231, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1236 + r :=
  ⟨0, 7, 1187, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1237 + r :=
  ⟨1, 3, 1229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1238 + r :=
  ⟨0, 3, 1229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1239 + r :=
  ⟨1, 3, 1231, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1240 + r :=
  ⟨0, 3, 1231, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1241 + r :=
  ⟨0, 2, 1237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1242 + r :=
  ⟨0, 5, 1217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1243 + r :=
  ⟨1, 11, 1123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1244 + r :=
  ⟨0, 11, 1123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1245 + r :=
  ⟨1, 3, 1237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1246 + r :=
  ⟨0, 3, 1237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1247 + r :=
  ⟨1, 5, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1248 + r :=
  ⟨0, 5, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1249 + r :=
  ⟨1, 7, 1201, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1250 + r :=
  ⟨0, 7, 1201, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1251 + r :=
  ⟨2, 2, 1249, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1252 + r :=
  ⟨1, 2, 1249, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1253 + r :=
  ⟨0, 2, 1249, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1254 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1254 + r :=
  ⟨0, 5, 1229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1255 + r :=
  ⟨1, 5, 1231, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1256 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1256 + r :=
  ⟨0, 5, 1231, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1257 + r :=
  ⟨1, 3, 1249, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1258 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1258 + r :=
  ⟨0, 3, 1249, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1259 + r :=
  ⟨1, 13, 1091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1260 + r :=
  ⟨0, 13, 1091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1261 + r :=
  ⟨1, 5, 1237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1262 + r :=
  ⟨0, 5, 1237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1263 + r :=
  ⟨0, 2, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1264 + r :=
  ⟨2, 7, 1217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1265 + r :=
  ⟨1, 7, 1217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1266 + r :=
  ⟨0, 7, 1217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1267 + r :=
  ⟨1, 3, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1268 + r :=
  ⟨0, 3, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1269 + r :=
  ⟨3, 7, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1270 + r :=
  ⟨2, 7, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1271 + r :=
  ⟨1, 7, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1272 + r :=
  ⟨0, 7, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1273 + r :=
  ⟨1, 5, 1249, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1274 + r :=
  ⟨0, 5, 1249, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1275 + r :=
  ⟨3, 7, 1229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1276 + r :=
  ⟨2, 7, 1229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1277 + r :=
  ⟨1, 7, 1229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1278 + r :=
  ⟨0, 7, 1229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1279 + r :=
  ⟨1, 7, 1231, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1280 + r :=
  ⟨0, 7, 1231, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1281 + r :=
  ⟨0, 2, 1277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1282 + r :=
  ⟨1, 2, 1279, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1283 + r :=
  ⟨0, 2, 1279, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1284 + r :=
  ⟨0, 5, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1285 + r :=
  ⟨1, 3, 1277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1286 + r :=
  ⟨0, 3, 1277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1287 + r :=
  ⟨0, 2, 1283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1288 + r :=
  ⟨0, 3, 1279, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1289 + r :=
  ⟨1, 19, 929, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1290 + r :=
  ⟨0, 19, 929, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1291 + r :=
  ⟨1, 3, 1283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1292 + r :=
  ⟨0, 3, 1283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1293 + r :=
  ⟨0, 2, 1289, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1294 + r :=
  ⟨1, 2, 1291, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1295 + r :=
  ⟨0, 2, 1291, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1296 + r :=
  ⟨2, 3, 1289, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1297 + r :=
  ⟨1, 3, 1289, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1298 + r :=
  ⟨0, 3, 1289, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1299 + r :=
  ⟨1, 3, 1291, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1300 + r :=
  ⟨0, 3, 1291, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  interval_cases n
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
  · exact exists_1221
  · exact exists_1222
  · exact exists_1223
  · exact exists_1224
  · exact exists_1225
private theorem block_1226_1250 (n : ℕ) (hlo : 1226 ≤ n) (hhi : n ≤ 1250) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  interval_cases n
  · exact exists_1226
  · exact exists_1227
  · exact exists_1228
  · exact exists_1229
  · exact exists_1230
  · exact exists_1231
  · exact exists_1232
  · exact exists_1233
  · exact exists_1234
  · exact exists_1235
  · exact exists_1236
  · exact exists_1237
  · exact exists_1238
  · exact exists_1239
  · exact exists_1240
  · exact exists_1241
  · exact exists_1242
  · exact exists_1243
  · exact exists_1244
  · exact exists_1245
  · exact exists_1246
  · exact exists_1247
  · exact exists_1248
  · exact exists_1249
  · exact exists_1250
private theorem block_1251_1275 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1275) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  interval_cases n
  · exact exists_1251
  · exact exists_1252
  · exact exists_1253
  · exact exists_1254
  · exact exists_1255
  · exact exists_1256
  · exact exists_1257
  · exact exists_1258
  · exact exists_1259
  · exact exists_1260
  · exact exists_1261
  · exact exists_1262
  · exact exists_1263
  · exact exists_1264
  · exact exists_1265
  · exact exists_1266
  · exact exists_1267
  · exact exists_1268
  · exact exists_1269
  · exact exists_1270
  · exact exists_1271
  · exact exists_1272
  · exact exists_1273
  · exact exists_1274
  · exact exists_1275
private theorem block_1276_1300 (n : ℕ) (hlo : 1276 ≤ n) (hhi : n ≤ 1300) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  interval_cases n
  · exact exists_1276
  · exact exists_1277
  · exact exists_1278
  · exact exists_1279
  · exact exists_1280
  · exact exists_1281
  · exact exists_1282
  · exact exists_1283
  · exact exists_1284
  · exact exists_1285
  · exact exists_1286
  · exact exists_1287
  · exact exists_1288
  · exact exists_1289
  · exact exists_1290
  · exact exists_1291
  · exact exists_1292
  · exact exists_1293
  · exact exists_1294
  · exact exists_1295
  · exact exists_1296
  · exact exists_1297
  · exact exists_1298
  · exact exists_1299
  · exact exists_1300

private theorem of_range (n : ℕ) (hlo : 1151 ≤ n) (hN : n ≤ 1300) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n hlo (Nat.lt_succ_iff.mp h1176) h0
  rcases Nat.lt_or_ge n 1201 with h1201 | h1201
  · exact block_1176_1200 n h1176 (Nat.lt_succ_iff.mp h1201) h0
  rcases Nat.lt_or_ge n 1226 with h1226 | h1226
  · exact block_1201_1225 n h1201 (Nat.lt_succ_iff.mp h1226) h0
  rcases Nat.lt_or_ge n 1251 with h1251 | h1251
  · exact block_1226_1250 n h1226 (Nat.lt_succ_iff.mp h1251) h0
  rcases Nat.lt_or_ge n 1276 with h1276 | h1276
  · exact block_1251_1275 n h1251 (Nat.lt_succ_iff.mp h1276) h0
  exact block_1276_1300 n h1276 hN h0

def H1 : Prop := ∀ n : ℕ, 1150 < n → n ≤ 1300 → 0 < n → ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

def H2 : Prop := ∀ n : ℕ, 1300 < n → 0 < n → ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1151 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1300
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
