import OMAReductions.R_oeis_a144590_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a144590.R1.H2.R1.H2.R1.H2.R1.H2.R1 at p = 1300 (cases in [1151, 1300]). -/

namespace OMA.R_oeis_a144590_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1151 (hp : Nat.Prime 1151) (h1 : ¬ (1151 - 2).Prime) (h2 : ¬ (1151 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1151 :=
  ⟨1109, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 (hp : Nat.Prime 1152) (h1 : ¬ (1152 - 2).Prime) (h2 : ¬ (1152 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1152 :=
  by exact absurd hp (by norm_num)
private theorem exists_1153 (hp : Nat.Prime 1153) (h1 : ¬ (1153 - 2).Prime) (h2 : ¬ (1153 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1153 :=
  by exact absurd (by norm_num : Nat.Prime 1151) h1
private theorem exists_1154 (hp : Nat.Prime 1154) (h1 : ¬ (1154 - 2).Prime) (h2 : ¬ (1154 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1154 :=
  by exact absurd hp (by norm_num)
private theorem exists_1155 (hp : Nat.Prime 1155) (h1 : ¬ (1155 - 2).Prime) (h2 : ¬ (1155 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1155 :=
  by exact absurd hp (by norm_num)
private theorem exists_1156 (hp : Nat.Prime 1156) (h1 : ¬ (1156 - 2).Prime) (h2 : ¬ (1156 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1156 :=
  by exact absurd hp (by norm_num)
private theorem exists_1157 (hp : Nat.Prime 1157) (h1 : ¬ (1157 - 2).Prime) (h2 : ¬ (1157 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1157 :=
  by exact absurd hp (by norm_num)
private theorem exists_1158 (hp : Nat.Prime 1158) (h1 : ¬ (1158 - 2).Prime) (h2 : ¬ (1158 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1158 :=
  by exact absurd hp (by norm_num)
private theorem exists_1159 (hp : Nat.Prime 1159) (h1 : ¬ (1159 - 2).Prime) (h2 : ¬ (1159 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1159 :=
  by exact absurd hp (by norm_num)
private theorem exists_1160 (hp : Nat.Prime 1160) (h1 : ¬ (1160 - 2).Prime) (h2 : ¬ (1160 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1160 :=
  by exact absurd hp (by norm_num)
private theorem exists_1161 (hp : Nat.Prime 1161) (h1 : ¬ (1161 - 2).Prime) (h2 : ¬ (1161 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1161 :=
  by exact absurd hp (by norm_num)
private theorem exists_1162 (hp : Nat.Prime 1162) (h1 : ¬ (1162 - 2).Prime) (h2 : ¬ (1162 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1162 :=
  by exact absurd hp (by norm_num)
private theorem exists_1163 (hp : Nat.Prime 1163) (h1 : ¬ (1163 - 2).Prime) (h2 : ¬ (1163 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1163 :=
  ⟨1151, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 (hp : Nat.Prime 1164) (h1 : ¬ (1164 - 2).Prime) (h2 : ¬ (1164 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1164 :=
  by exact absurd hp (by norm_num)
private theorem exists_1165 (hp : Nat.Prime 1165) (h1 : ¬ (1165 - 2).Prime) (h2 : ¬ (1165 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1165 :=
  by exact absurd hp (by norm_num)
private theorem exists_1166 (hp : Nat.Prime 1166) (h1 : ¬ (1166 - 2).Prime) (h2 : ¬ (1166 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1166 :=
  by exact absurd hp (by norm_num)
private theorem exists_1167 (hp : Nat.Prime 1167) (h1 : ¬ (1167 - 2).Prime) (h2 : ¬ (1167 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1167 :=
  by exact absurd hp (by norm_num)
private theorem exists_1168 (hp : Nat.Prime 1168) (h1 : ¬ (1168 - 2).Prime) (h2 : ¬ (1168 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1168 :=
  by exact absurd hp (by norm_num)
private theorem exists_1169 (hp : Nat.Prime 1169) (h1 : ¬ (1169 - 2).Prime) (h2 : ¬ (1169 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1169 :=
  by exact absurd hp (by norm_num)
private theorem exists_1170 (hp : Nat.Prime 1170) (h1 : ¬ (1170 - 2).Prime) (h2 : ¬ (1170 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1170 :=
  by exact absurd hp (by norm_num)
private theorem exists_1171 (hp : Nat.Prime 1171) (h1 : ¬ (1171 - 2).Prime) (h2 : ¬ (1171 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1171 :=
  ⟨1151, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 (hp : Nat.Prime 1172) (h1 : ¬ (1172 - 2).Prime) (h2 : ¬ (1172 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1172 :=
  by exact absurd hp (by norm_num)
private theorem exists_1173 (hp : Nat.Prime 1173) (h1 : ¬ (1173 - 2).Prime) (h2 : ¬ (1173 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1173 :=
  by exact absurd hp (by norm_num)
private theorem exists_1174 (hp : Nat.Prime 1174) (h1 : ¬ (1174 - 2).Prime) (h2 : ¬ (1174 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1174 :=
  by exact absurd hp (by norm_num)
private theorem exists_1175 (hp : Nat.Prime 1175) (h1 : ¬ (1175 - 2).Prime) (h2 : ¬ (1175 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1175 :=
  by exact absurd hp (by norm_num)
private theorem exists_1176 (hp : Nat.Prime 1176) (h1 : ¬ (1176 - 2).Prime) (h2 : ¬ (1176 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1176 :=
  by exact absurd hp (by norm_num)
private theorem exists_1177 (hp : Nat.Prime 1177) (h1 : ¬ (1177 - 2).Prime) (h2 : ¬ (1177 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1177 :=
  by exact absurd hp (by norm_num)
private theorem exists_1178 (hp : Nat.Prime 1178) (h1 : ¬ (1178 - 2).Prime) (h2 : ¬ (1178 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1178 :=
  by exact absurd hp (by norm_num)
private theorem exists_1179 (hp : Nat.Prime 1179) (h1 : ¬ (1179 - 2).Prime) (h2 : ¬ (1179 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1179 :=
  by exact absurd hp (by norm_num)
private theorem exists_1180 (hp : Nat.Prime 1180) (h1 : ¬ (1180 - 2).Prime) (h2 : ¬ (1180 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1180 :=
  by exact absurd hp (by norm_num)
private theorem exists_1181 (hp : Nat.Prime 1181) (h1 : ¬ (1181 - 2).Prime) (h2 : ¬ (1181 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1181 :=
  ⟨1151, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 (hp : Nat.Prime 1182) (h1 : ¬ (1182 - 2).Prime) (h2 : ¬ (1182 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1182 :=
  by exact absurd hp (by norm_num)
private theorem exists_1183 (hp : Nat.Prime 1183) (h1 : ¬ (1183 - 2).Prime) (h2 : ¬ (1183 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1183 :=
  by exact absurd hp (by norm_num)
private theorem exists_1184 (hp : Nat.Prime 1184) (h1 : ¬ (1184 - 2).Prime) (h2 : ¬ (1184 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1184 :=
  by exact absurd hp (by norm_num)
private theorem exists_1185 (hp : Nat.Prime 1185) (h1 : ¬ (1185 - 2).Prime) (h2 : ¬ (1185 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1185 :=
  by exact absurd hp (by norm_num)
private theorem exists_1186 (hp : Nat.Prime 1186) (h1 : ¬ (1186 - 2).Prime) (h2 : ¬ (1186 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1186 :=
  by exact absurd hp (by norm_num)
private theorem exists_1187 (hp : Nat.Prime 1187) (h1 : ¬ (1187 - 2).Prime) (h2 : ¬ (1187 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1187 :=
  by exact absurd (by norm_num : Nat.Prime 1181) h2
private theorem exists_1188 (hp : Nat.Prime 1188) (h1 : ¬ (1188 - 2).Prime) (h2 : ¬ (1188 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1188 :=
  by exact absurd hp (by norm_num)
private theorem exists_1189 (hp : Nat.Prime 1189) (h1 : ¬ (1189 - 2).Prime) (h2 : ¬ (1189 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1189 :=
  by exact absurd hp (by norm_num)
private theorem exists_1190 (hp : Nat.Prime 1190) (h1 : ¬ (1190 - 2).Prime) (h2 : ¬ (1190 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1190 :=
  by exact absurd hp (by norm_num)
private theorem exists_1191 (hp : Nat.Prime 1191) (h1 : ¬ (1191 - 2).Prime) (h2 : ¬ (1191 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1191 :=
  by exact absurd hp (by norm_num)
private theorem exists_1192 (hp : Nat.Prime 1192) (h1 : ¬ (1192 - 2).Prime) (h2 : ¬ (1192 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1192 :=
  by exact absurd hp (by norm_num)
private theorem exists_1193 (hp : Nat.Prime 1193) (h1 : ¬ (1193 - 2).Prime) (h2 : ¬ (1193 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1193 :=
  by exact absurd (by norm_num : Nat.Prime 1187) h2
private theorem exists_1194 (hp : Nat.Prime 1194) (h1 : ¬ (1194 - 2).Prime) (h2 : ¬ (1194 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1194 :=
  by exact absurd hp (by norm_num)
private theorem exists_1195 (hp : Nat.Prime 1195) (h1 : ¬ (1195 - 2).Prime) (h2 : ¬ (1195 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1195 :=
  by exact absurd hp (by norm_num)
private theorem exists_1196 (hp : Nat.Prime 1196) (h1 : ¬ (1196 - 2).Prime) (h2 : ¬ (1196 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1196 :=
  by exact absurd hp (by norm_num)
private theorem exists_1197 (hp : Nat.Prime 1197) (h1 : ¬ (1197 - 2).Prime) (h2 : ¬ (1197 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1197 :=
  by exact absurd hp (by norm_num)
private theorem exists_1198 (hp : Nat.Prime 1198) (h1 : ¬ (1198 - 2).Prime) (h2 : ¬ (1198 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1198 :=
  by exact absurd hp (by norm_num)
private theorem exists_1199 (hp : Nat.Prime 1199) (h1 : ¬ (1199 - 2).Prime) (h2 : ¬ (1199 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1199 :=
  by exact absurd hp (by norm_num)
private theorem exists_1200 (hp : Nat.Prime 1200) (h1 : ¬ (1200 - 2).Prime) (h2 : ¬ (1200 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1200 :=
  by exact absurd hp (by norm_num)
private theorem exists_1201 (hp : Nat.Prime 1201) (h1 : ¬ (1201 - 2).Prime) (h2 : ¬ (1201 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1201 :=
  ⟨1181, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 (hp : Nat.Prime 1202) (h1 : ¬ (1202 - 2).Prime) (h2 : ¬ (1202 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1202 :=
  by exact absurd hp (by norm_num)
private theorem exists_1203 (hp : Nat.Prime 1203) (h1 : ¬ (1203 - 2).Prime) (h2 : ¬ (1203 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1203 :=
  by exact absurd hp (by norm_num)
private theorem exists_1204 (hp : Nat.Prime 1204) (h1 : ¬ (1204 - 2).Prime) (h2 : ¬ (1204 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1204 :=
  by exact absurd hp (by norm_num)
private theorem exists_1205 (hp : Nat.Prime 1205) (h1 : ¬ (1205 - 2).Prime) (h2 : ¬ (1205 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1205 :=
  by exact absurd hp (by norm_num)
private theorem exists_1206 (hp : Nat.Prime 1206) (h1 : ¬ (1206 - 2).Prime) (h2 : ¬ (1206 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1206 :=
  by exact absurd hp (by norm_num)
private theorem exists_1207 (hp : Nat.Prime 1207) (h1 : ¬ (1207 - 2).Prime) (h2 : ¬ (1207 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1207 :=
  by exact absurd hp (by norm_num)
private theorem exists_1208 (hp : Nat.Prime 1208) (h1 : ¬ (1208 - 2).Prime) (h2 : ¬ (1208 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1208 :=
  by exact absurd hp (by norm_num)
private theorem exists_1209 (hp : Nat.Prime 1209) (h1 : ¬ (1209 - 2).Prime) (h2 : ¬ (1209 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1209 :=
  by exact absurd hp (by norm_num)
private theorem exists_1210 (hp : Nat.Prime 1210) (h1 : ¬ (1210 - 2).Prime) (h2 : ¬ (1210 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1210 :=
  by exact absurd hp (by norm_num)
private theorem exists_1211 (hp : Nat.Prime 1211) (h1 : ¬ (1211 - 2).Prime) (h2 : ¬ (1211 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1211 :=
  by exact absurd hp (by norm_num)
private theorem exists_1212 (hp : Nat.Prime 1212) (h1 : ¬ (1212 - 2).Prime) (h2 : ¬ (1212 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1212 :=
  by exact absurd hp (by norm_num)
private theorem exists_1213 (hp : Nat.Prime 1213) (h1 : ¬ (1213 - 2).Prime) (h2 : ¬ (1213 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1213 :=
  ⟨1201, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 (hp : Nat.Prime 1214) (h1 : ¬ (1214 - 2).Prime) (h2 : ¬ (1214 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1214 :=
  by exact absurd hp (by norm_num)
private theorem exists_1215 (hp : Nat.Prime 1215) (h1 : ¬ (1215 - 2).Prime) (h2 : ¬ (1215 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1215 :=
  by exact absurd hp (by norm_num)
private theorem exists_1216 (hp : Nat.Prime 1216) (h1 : ¬ (1216 - 2).Prime) (h2 : ¬ (1216 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1216 :=
  by exact absurd hp (by norm_num)
private theorem exists_1217 (hp : Nat.Prime 1217) (h1 : ¬ (1217 - 2).Prime) (h2 : ¬ (1217 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1217 :=
  ⟨1187, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 (hp : Nat.Prime 1218) (h1 : ¬ (1218 - 2).Prime) (h2 : ¬ (1218 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1218 :=
  by exact absurd hp (by norm_num)
private theorem exists_1219 (hp : Nat.Prime 1219) (h1 : ¬ (1219 - 2).Prime) (h2 : ¬ (1219 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1219 :=
  by exact absurd hp (by norm_num)
private theorem exists_1220 (hp : Nat.Prime 1220) (h1 : ¬ (1220 - 2).Prime) (h2 : ¬ (1220 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1220 :=
  by exact absurd hp (by norm_num)
private theorem exists_1221 (hp : Nat.Prime 1221) (h1 : ¬ (1221 - 2).Prime) (h2 : ¬ (1221 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1221 :=
  by exact absurd hp (by norm_num)
private theorem exists_1222 (hp : Nat.Prime 1222) (h1 : ¬ (1222 - 2).Prime) (h2 : ¬ (1222 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1222 :=
  by exact absurd hp (by norm_num)
private theorem exists_1223 (hp : Nat.Prime 1223) (h1 : ¬ (1223 - 2).Prime) (h2 : ¬ (1223 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1223 :=
  by exact absurd (by norm_num : Nat.Prime 1217) h2
private theorem exists_1224 (hp : Nat.Prime 1224) (h1 : ¬ (1224 - 2).Prime) (h2 : ¬ (1224 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1224 :=
  by exact absurd hp (by norm_num)
private theorem exists_1225 (hp : Nat.Prime 1225) (h1 : ¬ (1225 - 2).Prime) (h2 : ¬ (1225 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1225 :=
  by exact absurd hp (by norm_num)
private theorem exists_1226 (hp : Nat.Prime 1226) (h1 : ¬ (1226 - 2).Prime) (h2 : ¬ (1226 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1226 :=
  by exact absurd hp (by norm_num)
private theorem exists_1227 (hp : Nat.Prime 1227) (h1 : ¬ (1227 - 2).Prime) (h2 : ¬ (1227 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1227 :=
  by exact absurd hp (by norm_num)
private theorem exists_1228 (hp : Nat.Prime 1228) (h1 : ¬ (1228 - 2).Prime) (h2 : ¬ (1228 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1228 :=
  by exact absurd hp (by norm_num)
private theorem exists_1229 (hp : Nat.Prime 1229) (h1 : ¬ (1229 - 2).Prime) (h2 : ¬ (1229 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1229 :=
  by exact absurd (by norm_num : Nat.Prime 1223) h2
private theorem exists_1230 (hp : Nat.Prime 1230) (h1 : ¬ (1230 - 2).Prime) (h2 : ¬ (1230 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1230 :=
  by exact absurd hp (by norm_num)
private theorem exists_1231 (hp : Nat.Prime 1231) (h1 : ¬ (1231 - 2).Prime) (h2 : ¬ (1231 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1231 :=
  by exact absurd (by norm_num : Nat.Prime 1229) h1
private theorem exists_1232 (hp : Nat.Prime 1232) (h1 : ¬ (1232 - 2).Prime) (h2 : ¬ (1232 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1232 :=
  by exact absurd hp (by norm_num)
private theorem exists_1233 (hp : Nat.Prime 1233) (h1 : ¬ (1233 - 2).Prime) (h2 : ¬ (1233 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1233 :=
  by exact absurd hp (by norm_num)
private theorem exists_1234 (hp : Nat.Prime 1234) (h1 : ¬ (1234 - 2).Prime) (h2 : ¬ (1234 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1234 :=
  by exact absurd hp (by norm_num)
private theorem exists_1235 (hp : Nat.Prime 1235) (h1 : ¬ (1235 - 2).Prime) (h2 : ¬ (1235 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1235 :=
  by exact absurd hp (by norm_num)
private theorem exists_1236 (hp : Nat.Prime 1236) (h1 : ¬ (1236 - 2).Prime) (h2 : ¬ (1236 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1236 :=
  by exact absurd hp (by norm_num)
private theorem exists_1237 (hp : Nat.Prime 1237) (h1 : ¬ (1237 - 2).Prime) (h2 : ¬ (1237 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1237 :=
  by exact absurd (by norm_num : Nat.Prime 1231) h2
private theorem exists_1238 (hp : Nat.Prime 1238) (h1 : ¬ (1238 - 2).Prime) (h2 : ¬ (1238 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1238 :=
  by exact absurd hp (by norm_num)
private theorem exists_1239 (hp : Nat.Prime 1239) (h1 : ¬ (1239 - 2).Prime) (h2 : ¬ (1239 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1239 :=
  by exact absurd hp (by norm_num)
private theorem exists_1240 (hp : Nat.Prime 1240) (h1 : ¬ (1240 - 2).Prime) (h2 : ¬ (1240 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1240 :=
  by exact absurd hp (by norm_num)
private theorem exists_1241 (hp : Nat.Prime 1241) (h1 : ¬ (1241 - 2).Prime) (h2 : ¬ (1241 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1241 :=
  by exact absurd hp (by norm_num)
private theorem exists_1242 (hp : Nat.Prime 1242) (h1 : ¬ (1242 - 2).Prime) (h2 : ¬ (1242 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1242 :=
  by exact absurd hp (by norm_num)
private theorem exists_1243 (hp : Nat.Prime 1243) (h1 : ¬ (1243 - 2).Prime) (h2 : ¬ (1243 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1243 :=
  by exact absurd hp (by norm_num)
private theorem exists_1244 (hp : Nat.Prime 1244) (h1 : ¬ (1244 - 2).Prime) (h2 : ¬ (1244 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1244 :=
  by exact absurd hp (by norm_num)
private theorem exists_1245 (hp : Nat.Prime 1245) (h1 : ¬ (1245 - 2).Prime) (h2 : ¬ (1245 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1245 :=
  by exact absurd hp (by norm_num)
private theorem exists_1246 (hp : Nat.Prime 1246) (h1 : ¬ (1246 - 2).Prime) (h2 : ¬ (1246 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1246 :=
  by exact absurd hp (by norm_num)
private theorem exists_1247 (hp : Nat.Prime 1247) (h1 : ¬ (1247 - 2).Prime) (h2 : ¬ (1247 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1247 :=
  by exact absurd hp (by norm_num)
private theorem exists_1248 (hp : Nat.Prime 1248) (h1 : ¬ (1248 - 2).Prime) (h2 : ¬ (1248 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1248 :=
  by exact absurd hp (by norm_num)
private theorem exists_1249 (hp : Nat.Prime 1249) (h1 : ¬ (1249 - 2).Prime) (h2 : ¬ (1249 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1249 :=
  ⟨1237, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 (hp : Nat.Prime 1250) (h1 : ¬ (1250 - 2).Prime) (h2 : ¬ (1250 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1250 :=
  by exact absurd hp (by norm_num)
private theorem exists_1251 (hp : Nat.Prime 1251) (h1 : ¬ (1251 - 2).Prime) (h2 : ¬ (1251 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1251 :=
  by exact absurd hp (by norm_num)
private theorem exists_1252 (hp : Nat.Prime 1252) (h1 : ¬ (1252 - 2).Prime) (h2 : ¬ (1252 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1252 :=
  by exact absurd hp (by norm_num)
private theorem exists_1253 (hp : Nat.Prime 1253) (h1 : ¬ (1253 - 2).Prime) (h2 : ¬ (1253 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1253 :=
  by exact absurd hp (by norm_num)
private theorem exists_1254 (hp : Nat.Prime 1254) (h1 : ¬ (1254 - 2).Prime) (h2 : ¬ (1254 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1254 :=
  by exact absurd hp (by norm_num)
private theorem exists_1255 (hp : Nat.Prime 1255) (h1 : ¬ (1255 - 2).Prime) (h2 : ¬ (1255 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1255 :=
  by exact absurd hp (by norm_num)
private theorem exists_1256 (hp : Nat.Prime 1256) (h1 : ¬ (1256 - 2).Prime) (h2 : ¬ (1256 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1256 :=
  by exact absurd hp (by norm_num)
private theorem exists_1257 (hp : Nat.Prime 1257) (h1 : ¬ (1257 - 2).Prime) (h2 : ¬ (1257 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1257 :=
  by exact absurd hp (by norm_num)
private theorem exists_1258 (hp : Nat.Prime 1258) (h1 : ¬ (1258 - 2).Prime) (h2 : ¬ (1258 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1258 :=
  by exact absurd hp (by norm_num)
private theorem exists_1259 (hp : Nat.Prime 1259) (h1 : ¬ (1259 - 2).Prime) (h2 : ¬ (1259 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1259 :=
  ⟨1229, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 (hp : Nat.Prime 1260) (h1 : ¬ (1260 - 2).Prime) (h2 : ¬ (1260 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1260 :=
  by exact absurd hp (by norm_num)
private theorem exists_1261 (hp : Nat.Prime 1261) (h1 : ¬ (1261 - 2).Prime) (h2 : ¬ (1261 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1261 :=
  by exact absurd hp (by norm_num)
private theorem exists_1262 (hp : Nat.Prime 1262) (h1 : ¬ (1262 - 2).Prime) (h2 : ¬ (1262 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1262 :=
  by exact absurd hp (by norm_num)
private theorem exists_1263 (hp : Nat.Prime 1263) (h1 : ¬ (1263 - 2).Prime) (h2 : ¬ (1263 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1263 :=
  by exact absurd hp (by norm_num)
private theorem exists_1264 (hp : Nat.Prime 1264) (h1 : ¬ (1264 - 2).Prime) (h2 : ¬ (1264 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1264 :=
  by exact absurd hp (by norm_num)
private theorem exists_1265 (hp : Nat.Prime 1265) (h1 : ¬ (1265 - 2).Prime) (h2 : ¬ (1265 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1265 :=
  by exact absurd hp (by norm_num)
private theorem exists_1266 (hp : Nat.Prime 1266) (h1 : ¬ (1266 - 2).Prime) (h2 : ¬ (1266 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1266 :=
  by exact absurd hp (by norm_num)
private theorem exists_1267 (hp : Nat.Prime 1267) (h1 : ¬ (1267 - 2).Prime) (h2 : ¬ (1267 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1267 :=
  by exact absurd hp (by norm_num)
private theorem exists_1268 (hp : Nat.Prime 1268) (h1 : ¬ (1268 - 2).Prime) (h2 : ¬ (1268 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1268 :=
  by exact absurd hp (by norm_num)
private theorem exists_1269 (hp : Nat.Prime 1269) (h1 : ¬ (1269 - 2).Prime) (h2 : ¬ (1269 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1269 :=
  by exact absurd hp (by norm_num)
private theorem exists_1270 (hp : Nat.Prime 1270) (h1 : ¬ (1270 - 2).Prime) (h2 : ¬ (1270 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1270 :=
  by exact absurd hp (by norm_num)
private theorem exists_1271 (hp : Nat.Prime 1271) (h1 : ¬ (1271 - 2).Prime) (h2 : ¬ (1271 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1271 :=
  by exact absurd hp (by norm_num)
private theorem exists_1272 (hp : Nat.Prime 1272) (h1 : ¬ (1272 - 2).Prime) (h2 : ¬ (1272 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1272 :=
  by exact absurd hp (by norm_num)
private theorem exists_1273 (hp : Nat.Prime 1273) (h1 : ¬ (1273 - 2).Prime) (h2 : ¬ (1273 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1273 :=
  by exact absurd hp (by norm_num)
private theorem exists_1274 (hp : Nat.Prime 1274) (h1 : ¬ (1274 - 2).Prime) (h2 : ¬ (1274 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1274 :=
  by exact absurd hp (by norm_num)
private theorem exists_1275 (hp : Nat.Prime 1275) (h1 : ¬ (1275 - 2).Prime) (h2 : ¬ (1275 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1275 :=
  by exact absurd hp (by norm_num)
private theorem exists_1276 (hp : Nat.Prime 1276) (h1 : ¬ (1276 - 2).Prime) (h2 : ¬ (1276 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1276 :=
  by exact absurd hp (by norm_num)
private theorem exists_1277 (hp : Nat.Prime 1277) (h1 : ¬ (1277 - 2).Prime) (h2 : ¬ (1277 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1277 :=
  ⟨1187, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 (hp : Nat.Prime 1278) (h1 : ¬ (1278 - 2).Prime) (h2 : ¬ (1278 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1278 :=
  by exact absurd hp (by norm_num)
private theorem exists_1279 (hp : Nat.Prime 1279) (h1 : ¬ (1279 - 2).Prime) (h2 : ¬ (1279 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1279 :=
  by exact absurd (by norm_num : Nat.Prime 1277) h1
private theorem exists_1280 (hp : Nat.Prime 1280) (h1 : ¬ (1280 - 2).Prime) (h2 : ¬ (1280 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1280 :=
  by exact absurd hp (by norm_num)
private theorem exists_1281 (hp : Nat.Prime 1281) (h1 : ¬ (1281 - 2).Prime) (h2 : ¬ (1281 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1281 :=
  by exact absurd hp (by norm_num)
private theorem exists_1282 (hp : Nat.Prime 1282) (h1 : ¬ (1282 - 2).Prime) (h2 : ¬ (1282 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1282 :=
  by exact absurd hp (by norm_num)
private theorem exists_1283 (hp : Nat.Prime 1283) (h1 : ¬ (1283 - 2).Prime) (h2 : ¬ (1283 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1283 :=
  by exact absurd (by norm_num : Nat.Prime 1277) h2
private theorem exists_1284 (hp : Nat.Prime 1284) (h1 : ¬ (1284 - 2).Prime) (h2 : ¬ (1284 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1284 :=
  by exact absurd hp (by norm_num)
private theorem exists_1285 (hp : Nat.Prime 1285) (h1 : ¬ (1285 - 2).Prime) (h2 : ¬ (1285 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1285 :=
  by exact absurd hp (by norm_num)
private theorem exists_1286 (hp : Nat.Prime 1286) (h1 : ¬ (1286 - 2).Prime) (h2 : ¬ (1286 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1286 :=
  by exact absurd hp (by norm_num)
private theorem exists_1287 (hp : Nat.Prime 1287) (h1 : ¬ (1287 - 2).Prime) (h2 : ¬ (1287 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1287 :=
  by exact absurd hp (by norm_num)
private theorem exists_1288 (hp : Nat.Prime 1288) (h1 : ¬ (1288 - 2).Prime) (h2 : ¬ (1288 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1288 :=
  by exact absurd hp (by norm_num)
private theorem exists_1289 (hp : Nat.Prime 1289) (h1 : ¬ (1289 - 2).Prime) (h2 : ¬ (1289 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1289 :=
  by exact absurd (by norm_num : Nat.Prime 1283) h2
private theorem exists_1290 (hp : Nat.Prime 1290) (h1 : ¬ (1290 - 2).Prime) (h2 : ¬ (1290 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1290 :=
  by exact absurd hp (by norm_num)
private theorem exists_1291 (hp : Nat.Prime 1291) (h1 : ¬ (1291 - 2).Prime) (h2 : ¬ (1291 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1291 :=
  by exact absurd (by norm_num : Nat.Prime 1289) h1
private theorem exists_1292 (hp : Nat.Prime 1292) (h1 : ¬ (1292 - 2).Prime) (h2 : ¬ (1292 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1292 :=
  by exact absurd hp (by norm_num)
private theorem exists_1293 (hp : Nat.Prime 1293) (h1 : ¬ (1293 - 2).Prime) (h2 : ¬ (1293 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1293 :=
  by exact absurd hp (by norm_num)
private theorem exists_1294 (hp : Nat.Prime 1294) (h1 : ¬ (1294 - 2).Prime) (h2 : ¬ (1294 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1294 :=
  by exact absurd hp (by norm_num)
private theorem exists_1295 (hp : Nat.Prime 1295) (h1 : ¬ (1295 - 2).Prime) (h2 : ¬ (1295 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1295 :=
  by exact absurd hp (by norm_num)
private theorem exists_1296 (hp : Nat.Prime 1296) (h1 : ¬ (1296 - 2).Prime) (h2 : ¬ (1296 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1296 :=
  by exact absurd hp (by norm_num)
private theorem exists_1297 (hp : Nat.Prime 1297) (h1 : ¬ (1297 - 2).Prime) (h2 : ¬ (1297 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1297 :=
  by exact absurd (by norm_num : Nat.Prime 1291) h2
private theorem exists_1298 (hp : Nat.Prime 1298) (h1 : ¬ (1298 - 2).Prime) (h2 : ¬ (1298 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1298 :=
  by exact absurd hp (by norm_num)
private theorem exists_1299 (hp : Nat.Prime 1299) (h1 : ¬ (1299 - 2).Prime) (h2 : ¬ (1299 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1299 :=
  by exact absurd hp (by norm_num)
private theorem exists_1300 (hp : Nat.Prime 1300) (h1 : ¬ (1300 - 2).Prime) (h2 : ¬ (1300 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1300 :=
  by exact absurd hp (by norm_num)

private theorem block_1151_1175 (p : ℕ) (hlo : 1151 ≤ p) (hhi : p ≤ 1175) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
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
private theorem block_1176_1200 (p : ℕ) (hlo : 1176 ≤ p) (hhi : p ≤ 1200) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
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
private theorem block_1201_1225 (p : ℕ) (hlo : 1201 ≤ p) (hhi : p ≤ 1225) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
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
private theorem block_1226_1250 (p : ℕ) (hlo : 1226 ≤ p) (hhi : p ≤ 1250) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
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
private theorem block_1251_1275 (p : ℕ) (hlo : 1251 ≤ p) (hhi : p ≤ 1275) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1251 h0 h1 h2
  · exact exists_1252 h0 h1 h2
  · exact exists_1253 h0 h1 h2
  · exact exists_1254 h0 h1 h2
  · exact exists_1255 h0 h1 h2
  · exact exists_1256 h0 h1 h2
  · exact exists_1257 h0 h1 h2
  · exact exists_1258 h0 h1 h2
  · exact exists_1259 h0 h1 h2
  · exact exists_1260 h0 h1 h2
  · exact exists_1261 h0 h1 h2
  · exact exists_1262 h0 h1 h2
  · exact exists_1263 h0 h1 h2
  · exact exists_1264 h0 h1 h2
  · exact exists_1265 h0 h1 h2
  · exact exists_1266 h0 h1 h2
  · exact exists_1267 h0 h1 h2
  · exact exists_1268 h0 h1 h2
  · exact exists_1269 h0 h1 h2
  · exact exists_1270 h0 h1 h2
  · exact exists_1271 h0 h1 h2
  · exact exists_1272 h0 h1 h2
  · exact exists_1273 h0 h1 h2
  · exact exists_1274 h0 h1 h2
  · exact exists_1275 h0 h1 h2
private theorem block_1276_1300 (p : ℕ) (hlo : 1276 ≤ p) (hhi : p ≤ 1300) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1276 h0 h1 h2
  · exact exists_1277 h0 h1 h2
  · exact exists_1278 h0 h1 h2
  · exact exists_1279 h0 h1 h2
  · exact exists_1280 h0 h1 h2
  · exact exists_1281 h0 h1 h2
  · exact exists_1282 h0 h1 h2
  · exact exists_1283 h0 h1 h2
  · exact exists_1284 h0 h1 h2
  · exact exists_1285 h0 h1 h2
  · exact exists_1286 h0 h1 h2
  · exact exists_1287 h0 h1 h2
  · exact exists_1288 h0 h1 h2
  · exact exists_1289 h0 h1 h2
  · exact exists_1290 h0 h1 h2
  · exact exists_1291 h0 h1 h2
  · exact exists_1292 h0 h1 h2
  · exact exists_1293 h0 h1 h2
  · exact exists_1294 h0 h1 h2
  · exact exists_1295 h0 h1 h2
  · exact exists_1296 h0 h1 h2
  · exact exists_1297 h0 h1 h2
  · exact exists_1298 h0 h1 h2
  · exact exists_1299 h0 h1 h2
  · exact exists_1300 h0 h1 h2

private theorem of_range (p : ℕ) (hlo : 1151 ≤ p) (hN : p ≤ 1300) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  rcases Nat.lt_or_ge p 1176 with h1176 | h1176
  · exact block_1151_1175 p hlo (Nat.lt_succ_iff.mp h1176) h0 h1 h2
  rcases Nat.lt_or_ge p 1201 with h1201 | h1201
  · exact block_1176_1200 p h1176 (Nat.lt_succ_iff.mp h1201) h0 h1 h2
  rcases Nat.lt_or_ge p 1226 with h1226 | h1226
  · exact block_1201_1225 p h1201 (Nat.lt_succ_iff.mp h1226) h0 h1 h2
  rcases Nat.lt_or_ge p 1251 with h1251 | h1251
  · exact block_1226_1250 p h1226 (Nat.lt_succ_iff.mp h1251) h0 h1 h2
  rcases Nat.lt_or_ge p 1276 with h1276 | h1276
  · exact block_1251_1275 p h1251 (Nat.lt_succ_iff.mp h1276) h0 h1 h2
  exact block_1276_1300 p h1276 hN h0 h1 h2

def H1 : Prop := ∀ p : ℕ, 1150 < p → p ≤ 1300 → p.Prime → ¬ (p - 2).Prime → ¬ (p - 6).Prime → ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p

def H2 : Prop := ∀ p : ℕ, 1300 < p → p.Prime → ¬ (p - 2).Prime → ¬ (p - 6).Prime → ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p

theorem H1_holds : H1 := by
  intro p hlo hhi h0 h1 h2
  have hl : 1151 ≤ p := by omega
  exact of_range p hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a144590_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo a0 a1 a2
  by_cases hle : p ≤ 1300
  · exact h1 p hlo hle a0 a1 a2
  · exact h2 p (by omega) a0 a1 a2

end OMA.R_oeis_a144590_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
