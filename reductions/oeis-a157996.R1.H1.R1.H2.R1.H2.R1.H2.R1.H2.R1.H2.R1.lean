import OMAReductions.R_oeis_a157996_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a157996.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at q = 1300 (cases in [1151, 1300]). -/

namespace OMA.R_oeis_a157996_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1151 (hp : Nat.Prime 1151) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1151 = 1 + p₁ + p₂ :=
  ⟨41, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 (hp : Nat.Prime 1152) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1152 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1153 (hp : Nat.Prime 1153) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1153 = 1 + p₁ + p₂ :=
  ⟨23, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 (hp : Nat.Prime 1154) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1154 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1155 (hp : Nat.Prime 1155) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1155 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1156 (hp : Nat.Prime 1156) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1156 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1157 (hp : Nat.Prime 1157) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1157 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1158 (hp : Nat.Prime 1158) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1158 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1159 (hp : Nat.Prime 1159) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1159 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1160 (hp : Nat.Prime 1160) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1160 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1161 (hp : Nat.Prime 1161) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1161 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1162 (hp : Nat.Prime 1162) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1162 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1163 (hp : Nat.Prime 1163) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1163 = 1 + p₁ + p₂ :=
  ⟨11, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 (hp : Nat.Prime 1164) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1164 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1165 (hp : Nat.Prime 1165) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1165 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1166 (hp : Nat.Prime 1166) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1166 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1167 (hp : Nat.Prime 1167) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1167 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1168 (hp : Nat.Prime 1168) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1168 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1169 (hp : Nat.Prime 1169) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1169 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1170 (hp : Nat.Prime 1170) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1170 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1171 (hp : Nat.Prime 1171) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1171 = 1 + p₁ + p₂ :=
  ⟨7, 1163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 (hp : Nat.Prime 1172) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1172 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1173 (hp : Nat.Prime 1173) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1173 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1174 (hp : Nat.Prime 1174) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1174 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1175 (hp : Nat.Prime 1175) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1175 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1176 (hp : Nat.Prime 1176) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1176 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1177 (hp : Nat.Prime 1177) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1177 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1178 (hp : Nat.Prime 1178) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1178 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1179 (hp : Nat.Prime 1179) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1179 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1180 (hp : Nat.Prime 1180) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1180 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1181 (hp : Nat.Prime 1181) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1181 = 1 + p₁ + p₂ :=
  ⟨17, 1163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 (hp : Nat.Prime 1182) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1182 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1183 (hp : Nat.Prime 1183) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1183 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1184 (hp : Nat.Prime 1184) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1184 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1185 (hp : Nat.Prime 1185) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1185 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1186 (hp : Nat.Prime 1186) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1186 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1187 (hp : Nat.Prime 1187) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1187 = 1 + p₁ + p₂ :=
  ⟨5, 1181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 (hp : Nat.Prime 1188) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1188 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1189 (hp : Nat.Prime 1189) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1189 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1190 (hp : Nat.Prime 1190) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1190 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1191 (hp : Nat.Prime 1191) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1191 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1192 (hp : Nat.Prime 1192) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1192 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1193 (hp : Nat.Prime 1193) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1193 = 1 + p₁ + p₂ :=
  ⟨5, 1187, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 (hp : Nat.Prime 1194) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1194 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1195 (hp : Nat.Prime 1195) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1195 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1196 (hp : Nat.Prime 1196) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1196 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1197 (hp : Nat.Prime 1197) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1197 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1198 (hp : Nat.Prime 1198) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1198 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1199 (hp : Nat.Prime 1199) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1199 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1200 (hp : Nat.Prime 1200) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1200 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1201 (hp : Nat.Prime 1201) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1201 = 1 + p₁ + p₂ :=
  ⟨7, 1193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 (hp : Nat.Prime 1202) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1202 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1203 (hp : Nat.Prime 1203) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1203 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1204 (hp : Nat.Prime 1204) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1204 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1205 (hp : Nat.Prime 1205) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1205 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1206 (hp : Nat.Prime 1206) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1206 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1207 (hp : Nat.Prime 1207) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1207 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1208 (hp : Nat.Prime 1208) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1208 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1209 (hp : Nat.Prime 1209) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1209 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1210 (hp : Nat.Prime 1210) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1210 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1211 (hp : Nat.Prime 1211) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1211 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1212 (hp : Nat.Prime 1212) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1212 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1213 (hp : Nat.Prime 1213) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1213 = 1 + p₁ + p₂ :=
  ⟨11, 1201, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 (hp : Nat.Prime 1214) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1214 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1215 (hp : Nat.Prime 1215) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1215 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1216 (hp : Nat.Prime 1216) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1216 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1217 (hp : Nat.Prime 1217) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1217 = 1 + p₁ + p₂ :=
  ⟨3, 1213, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 (hp : Nat.Prime 1218) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1218 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1219 (hp : Nat.Prime 1219) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1219 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1220 (hp : Nat.Prime 1220) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1220 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1221 (hp : Nat.Prime 1221) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1221 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1222 (hp : Nat.Prime 1222) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1222 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1223 (hp : Nat.Prime 1223) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1223 = 1 + p₁ + p₂ :=
  ⟨5, 1217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 (hp : Nat.Prime 1224) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1224 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1225 (hp : Nat.Prime 1225) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1225 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1226 (hp : Nat.Prime 1226) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1226 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1227 (hp : Nat.Prime 1227) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1227 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1228 (hp : Nat.Prime 1228) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1228 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1229 (hp : Nat.Prime 1229) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1229 = 1 + p₁ + p₂ :=
  ⟨5, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 (hp : Nat.Prime 1230) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1230 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1231 (hp : Nat.Prime 1231) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1231 = 1 + p₁ + p₂ :=
  ⟨7, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 (hp : Nat.Prime 1232) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1232 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1233 (hp : Nat.Prime 1233) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1233 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1234 (hp : Nat.Prime 1234) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1234 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1235 (hp : Nat.Prime 1235) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1235 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1236 (hp : Nat.Prime 1236) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1236 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1237 (hp : Nat.Prime 1237) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1237 = 1 + p₁ + p₂ :=
  ⟨5, 1231, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 (hp : Nat.Prime 1238) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1238 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1239 (hp : Nat.Prime 1239) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1239 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1240 (hp : Nat.Prime 1240) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1240 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1241 (hp : Nat.Prime 1241) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1241 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1242 (hp : Nat.Prime 1242) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1242 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1243 (hp : Nat.Prime 1243) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1243 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1244 (hp : Nat.Prime 1244) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1244 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1245 (hp : Nat.Prime 1245) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1245 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1246 (hp : Nat.Prime 1246) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1246 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1247 (hp : Nat.Prime 1247) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1247 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1248 (hp : Nat.Prime 1248) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1248 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1249 (hp : Nat.Prime 1249) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1249 = 1 + p₁ + p₂ :=
  ⟨11, 1237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 (hp : Nat.Prime 1250) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1250 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1251 (hp : Nat.Prime 1251) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1251 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1252 (hp : Nat.Prime 1252) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1252 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1253 (hp : Nat.Prime 1253) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1253 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1254 (hp : Nat.Prime 1254) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1254 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1255 (hp : Nat.Prime 1255) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1255 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1256 (hp : Nat.Prime 1256) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1256 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1257 (hp : Nat.Prime 1257) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1257 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1258 (hp : Nat.Prime 1258) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1258 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1259 (hp : Nat.Prime 1259) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1259 = 1 + p₁ + p₂ :=
  ⟨29, 1229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 (hp : Nat.Prime 1260) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1260 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1261 (hp : Nat.Prime 1261) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1261 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1262 (hp : Nat.Prime 1262) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1262 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1263 (hp : Nat.Prime 1263) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1263 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1264 (hp : Nat.Prime 1264) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1264 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1265 (hp : Nat.Prime 1265) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1265 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1266 (hp : Nat.Prime 1266) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1266 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1267 (hp : Nat.Prime 1267) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1267 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1268 (hp : Nat.Prime 1268) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1268 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1269 (hp : Nat.Prime 1269) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1269 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1270 (hp : Nat.Prime 1270) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1270 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1271 (hp : Nat.Prime 1271) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1271 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1272 (hp : Nat.Prime 1272) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1272 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1273 (hp : Nat.Prime 1273) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1273 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1274 (hp : Nat.Prime 1274) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1274 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1275 (hp : Nat.Prime 1275) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1275 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1276 (hp : Nat.Prime 1276) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1276 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1277 (hp : Nat.Prime 1277) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1277 = 1 + p₁ + p₂ :=
  ⟨17, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 (hp : Nat.Prime 1278) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1278 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1279 (hp : Nat.Prime 1279) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1279 = 1 + p₁ + p₂ :=
  ⟨19, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 (hp : Nat.Prime 1280) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1280 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1281 (hp : Nat.Prime 1281) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1281 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1282 (hp : Nat.Prime 1282) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1282 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1283 (hp : Nat.Prime 1283) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1283 = 1 + p₁ + p₂ :=
  ⟨3, 1279, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 (hp : Nat.Prime 1284) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1284 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1285 (hp : Nat.Prime 1285) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1285 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1286 (hp : Nat.Prime 1286) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1286 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1287 (hp : Nat.Prime 1287) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1287 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1288 (hp : Nat.Prime 1288) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1288 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1289 (hp : Nat.Prime 1289) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1289 = 1 + p₁ + p₂ :=
  ⟨5, 1283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 (hp : Nat.Prime 1290) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1290 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1291 (hp : Nat.Prime 1291) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1291 = 1 + p₁ + p₂ :=
  ⟨7, 1283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 (hp : Nat.Prime 1292) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1292 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1293 (hp : Nat.Prime 1293) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1293 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1294 (hp : Nat.Prime 1294) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1294 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1295 (hp : Nat.Prime 1295) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1295 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1296 (hp : Nat.Prime 1296) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1296 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1297 (hp : Nat.Prime 1297) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1297 = 1 + p₁ + p₂ :=
  ⟨5, 1291, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 (hp : Nat.Prime 1298) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1298 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1299 (hp : Nat.Prime 1299) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1299 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_1300 (hp : Nat.Prime 1300) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 1300 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)

private theorem block_1151_1175 (q : ℕ) (hlo : 1151 ≤ q) (hhi : q ≤ 1175) (h0 : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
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
private theorem block_1176_1200 (q : ℕ) (hlo : 1176 ≤ q) (hhi : q ≤ 1200) (h0 : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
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
private theorem block_1201_1225 (q : ℕ) (hlo : 1201 ≤ q) (hhi : q ≤ 1225) (h0 : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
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
private theorem block_1226_1250 (q : ℕ) (hlo : 1226 ≤ q) (hhi : q ≤ 1250) (h0 : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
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
private theorem block_1251_1275 (q : ℕ) (hlo : 1251 ≤ q) (hhi : q ≤ 1275) (h0 : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact exists_1251 h0
  · exact exists_1252 h0
  · exact exists_1253 h0
  · exact exists_1254 h0
  · exact exists_1255 h0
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
private theorem block_1276_1300 (q : ℕ) (hlo : 1276 ≤ q) (hhi : q ≤ 1300) (h0 : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact exists_1276 h0
  · exact exists_1277 h0
  · exact exists_1278 h0
  · exact exists_1279 h0
  · exact exists_1280 h0
  · exact exists_1281 h0
  · exact exists_1282 h0
  · exact exists_1283 h0
  · exact exists_1284 h0
  · exact exists_1285 h0
  · exact exists_1286 h0
  · exact exists_1287 h0
  · exact exists_1288 h0
  · exact exists_1289 h0
  · exact exists_1290 h0
  · exact exists_1291 h0
  · exact exists_1292 h0
  · exact exists_1293 h0
  · exact exists_1294 h0
  · exact exists_1295 h0
  · exact exists_1296 h0
  · exact exists_1297 h0
  · exact exists_1298 h0
  · exact exists_1299 h0
  · exact exists_1300 h0

private theorem of_range (q : ℕ) (hlo : 1151 ≤ q) (hN : q ≤ 1300) (h0 : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  rcases Nat.lt_or_ge q 1176 with h1176 | h1176
  · exact block_1151_1175 q hlo (Nat.lt_succ_iff.mp h1176) h0
  rcases Nat.lt_or_ge q 1201 with h1201 | h1201
  · exact block_1176_1200 q h1176 (Nat.lt_succ_iff.mp h1201) h0
  rcases Nat.lt_or_ge q 1226 with h1226 | h1226
  · exact block_1201_1225 q h1201 (Nat.lt_succ_iff.mp h1226) h0
  rcases Nat.lt_or_ge q 1251 with h1251 | h1251
  · exact block_1226_1250 q h1226 (Nat.lt_succ_iff.mp h1251) h0
  rcases Nat.lt_or_ge q 1276 with h1276 | h1276
  · exact block_1251_1275 q h1251 (Nat.lt_succ_iff.mp h1276) h0
  exact block_1276_1300 q h1276 hN h0

def H1 : Prop := ∀ q : ℕ, 1150 < q → q ≤ 1300 → q.Prime → ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂

def H2 : Prop := ∀ q : ℕ, 1300 < q → q.Prime → ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂

theorem H1_holds : H1 := by
  intro q hlo hhi h0
  have hl : 1151 ≤ q := by omega
  exact of_range q hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a157996_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 q hlo a0
  by_cases hle : q ≤ 1300
  · exact h1 q hlo hle a0
  · exact h2 q (by omega) a0

end OMA.R_oeis_a157996_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
