import OMAReductions.R_oeis_a353313_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a353313.R1.H3.R1.H1.R1.H2.R1.H2.R1 at n = 1319 (cases in [1170, 1319]). -/

namespace OMA.R_oeis_a353313_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_1170 (hr : 1170 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1170 ∧ step^[p] (step^[t] 1170) = step^[t] 1170 :=
  absurd hr (by decide)
private theorem exists_1171 (hr : 1171 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1171 ∧ step^[p] (step^[t] 1171) = step^[t] 1171 :=
  absurd hr (by decide)
private theorem exists_1172 (hr : 1172 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1172 ∧ step^[p] (step^[t] 1172) = step^[t] 1172 :=
  absurd hr (by decide)
private theorem exists_1173 (hr : 1173 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1173 ∧ step^[p] (step^[t] 1173) = step^[t] 1173 :=
  absurd hr (by decide)
private theorem exists_1174 (hr : 1174 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1174 ∧ step^[p] (step^[t] 1174) = step^[t] 1174 :=
  absurd hr (by decide)
private theorem exists_1175 (hr : 1175 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1175 ∧ step^[p] (step^[t] 1175) = step^[t] 1175 :=
  absurd hr (by decide)
private theorem exists_1176 (hr : 1176 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1176 ∧ step^[p] (step^[t] 1176) = step^[t] 1176 :=
  absurd hr (by decide)
private theorem exists_1177 (hr : 1177 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1177 ∧ step^[p] (step^[t] 1177) = step^[t] 1177 :=
  absurd hr (by decide)
private theorem exists_1178 (hr : 1178 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1178 ∧ step^[p] (step^[t] 1178) = step^[t] 1178 :=
  absurd hr (by decide)
private theorem exists_1179 (hr : 1179 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1179 ∧ step^[p] (step^[t] 1179) = step^[t] 1179 :=
  absurd hr (by decide)
private theorem exists_1180 (hr : 1180 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1180 ∧ step^[p] (step^[t] 1180) = step^[t] 1180 :=
  absurd hr (by decide)
private theorem exists_1181 (hr : 1181 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1181 ∧ step^[p] (step^[t] 1181) = step^[t] 1181 :=
  absurd hr (by decide)
private theorem exists_1182 (hr : 1182 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1182 ∧ step^[p] (step^[t] 1182) = step^[t] 1182 :=
  absurd hr (by decide)
private theorem exists_1183 (hr : 1183 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1183 ∧ step^[p] (step^[t] 1183) = step^[t] 1183 :=
  absurd hr (by decide)
private theorem exists_1184 (hr : 1184 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1184 ∧ step^[p] (step^[t] 1184) = step^[t] 1184 :=
  absurd hr (by decide)
private theorem exists_1185 (hr : 1185 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1185 ∧ step^[p] (step^[t] 1185) = step^[t] 1185 :=
  absurd hr (by decide)
private theorem exists_1186 (hr : 1186 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1186 ∧ step^[p] (step^[t] 1186) = step^[t] 1186 :=
  absurd hr (by decide)
private theorem exists_1187 (hr : 1187 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1187 ∧ step^[p] (step^[t] 1187) = step^[t] 1187 :=
  absurd hr (by decide)
private theorem exists_1188 (hr : 1188 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1188 ∧ step^[p] (step^[t] 1188) = step^[t] 1188 :=
  absurd hr (by decide)
private theorem exists_1189 (hr : 1189 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1189 ∧ step^[p] (step^[t] 1189) = step^[t] 1189 :=
  absurd hr (by decide)
private theorem exists_1190 (hr : 1190 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1190 ∧ step^[p] (step^[t] 1190) = step^[t] 1190 :=
  absurd hr (by decide)
private theorem exists_1191 (hr : 1191 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1191 ∧ step^[p] (step^[t] 1191) = step^[t] 1191 :=
  absurd hr (by decide)
private theorem exists_1192 (hr : 1192 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1192 ∧ step^[p] (step^[t] 1192) = step^[t] 1192 :=
  absurd hr (by decide)
private theorem exists_1193 (hr : 1193 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1193 ∧ step^[p] (step^[t] 1193) = step^[t] 1193 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1193 = 835) (by decide : step^[15] 835 = 116)) (step_trans (by decide : step^[15] 116 = 19) (by decide : step^[11] 19 = 6144))) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_1194 (hr : 1194 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1194 ∧ step^[p] (step^[t] 1194) = step^[t] 1194 :=
  absurd hr (by decide)
private theorem exists_1195 (hr : 1195 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1195 ∧ step^[p] (step^[t] 1195) = step^[t] 1195 :=
  absurd hr (by decide)
private theorem exists_1196 (hr : 1196 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1196 ∧ step^[p] (step^[t] 1196) = step^[t] 1196 :=
  absurd hr (by decide)
private theorem exists_1197 (hr : 1197 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1197 ∧ step^[p] (step^[t] 1197) = step^[t] 1197 :=
  absurd hr (by decide)
private theorem exists_1198 (hr : 1198 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1198 ∧ step^[p] (step^[t] 1198) = step^[t] 1198 :=
  absurd hr (by decide)
private theorem exists_1199 (hr : 1199 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1199 ∧ step^[p] (step^[t] 1199) = step^[t] 1199 :=
  absurd hr (by decide)
private theorem exists_1200 (hr : 1200 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1200 ∧ step^[p] (step^[t] 1200) = step^[t] 1200 :=
  absurd hr (by decide)
private theorem exists_1201 (hr : 1201 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1201 ∧ step^[p] (step^[t] 1201) = step^[t] 1201 :=
  absurd hr (by decide)
private theorem exists_1202 (hr : 1202 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1202 ∧ step^[p] (step^[t] 1202) = step^[t] 1202 :=
  absurd hr (by decide)
private theorem exists_1203 (hr : 1203 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1203 ∧ step^[p] (step^[t] 1203) = step^[t] 1203 :=
  absurd hr (by decide)
private theorem exists_1204 (hr : 1204 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1204 ∧ step^[p] (step^[t] 1204) = step^[t] 1204 :=
  absurd hr (by decide)
private theorem exists_1205 (hr : 1205 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1205 ∧ step^[p] (step^[t] 1205) = step^[t] 1205 :=
  absurd hr (by decide)
private theorem exists_1206 (hr : 1206 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1206 ∧ step^[p] (step^[t] 1206) = step^[t] 1206 :=
  absurd hr (by decide)
private theorem exists_1207 (hr : 1207 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1207 ∧ step^[p] (step^[t] 1207) = step^[t] 1207 :=
  absurd hr (by decide)
private theorem exists_1208 (hr : 1208 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1208 ∧ step^[p] (step^[t] 1208) = step^[t] 1208 :=
  absurd hr (by decide)
private theorem exists_1209 (hr : 1209 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1209 ∧ step^[p] (step^[t] 1209) = step^[t] 1209 :=
  absurd hr (by decide)
private theorem exists_1210 (hr : 1210 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1210 ∧ step^[p] (step^[t] 1210) = step^[t] 1210 :=
  absurd hr (by decide)
private theorem exists_1211 (hr : 1211 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1211 ∧ step^[p] (step^[t] 1211) = step^[t] 1211 :=
  absurd hr (by decide)
private theorem exists_1212 (hr : 1212 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1212 ∧ step^[p] (step^[t] 1212) = step^[t] 1212 :=
  absurd hr (by decide)
private theorem exists_1213 (hr : 1213 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1213 ∧ step^[p] (step^[t] 1213) = step^[t] 1213 :=
  absurd hr (by decide)
private theorem exists_1214 (hr : 1214 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1214 ∧ step^[p] (step^[t] 1214) = step^[t] 1214 :=
  absurd hr (by decide)
private theorem exists_1215 (hr : 1215 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1215 ∧ step^[p] (step^[t] 1215) = step^[t] 1215 :=
  absurd hr (by decide)
private theorem exists_1216 (hr : 1216 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1216 ∧ step^[p] (step^[t] 1216) = step^[t] 1216 :=
  absurd hr (by decide)
private theorem exists_1217 (hr : 1217 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1217 ∧ step^[p] (step^[t] 1217) = step^[t] 1217 :=
  absurd hr (by decide)
private theorem exists_1218 (hr : 1218 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1218 ∧ step^[p] (step^[t] 1218) = step^[t] 1218 :=
  absurd hr (by decide)
private theorem exists_1219 (hr : 1219 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1219 ∧ step^[p] (step^[t] 1219) = step^[t] 1219 :=
  absurd hr (by decide)
private theorem exists_1220 (hr : 1220 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1220 ∧ step^[p] (step^[t] 1220) = step^[t] 1220 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1220 = 4165) (by decide : step^[15] 4165 = 354598)) (step_trans (by decide : step^[15] 354598 = 6033434) (by decide : step^[15] 6033434 = 20531283))) (step_trans (step_trans (by decide : step^[15] 20531283 = 558945) (by decide : step^[15] 558945 = 380435)) (step_trans (by decide : step^[15] 380435 = 258923) (by decide : step^[15] 258923 = 35248)))) (step_trans (step_trans (step_trans (by decide : step^[15] 35248 = 4825) (by decide : step^[15] 4825 = 16460)) (step_trans (by decide : step^[15] 16460 = 280178) (by decide : step^[15] 280178 = 1529))) (step_trans (by decide : step^[15] 1529 = 1053) (by decide : step^[7] 1053 = 15)))) (step_trans (step_trans (step_trans (by decide : step^[15] 15 = 2048) (by decide : step^[15] 2048 = 174935)) (step_trans (by decide : step^[15] 174935 = 595300) (by decide : step^[15] 595300 = 81185))) (step_trans (step_trans (by decide : step^[15] 81185 = 276294) (by decide : step^[15] 276294 = 7534)) (by decide : step^[13] 7534 = 15)))
private theorem exists_1221 (hr : 1221 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1221 ∧ step^[p] (step^[t] 1221) = step^[t] 1221 :=
  absurd hr (by decide)
private theorem exists_1222 (hr : 1222 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1222 ∧ step^[p] (step^[t] 1222) = step^[t] 1222 :=
  absurd hr (by decide)
private theorem exists_1223 (hr : 1223 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1223 ∧ step^[p] (step^[t] 1223) = step^[t] 1223 :=
  absurd hr (by decide)
private theorem exists_1224 (hr : 1224 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1224 ∧ step^[p] (step^[t] 1224) = step^[t] 1224 :=
  absurd hr (by decide)
private theorem exists_1225 (hr : 1225 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1225 ∧ step^[p] (step^[t] 1225) = step^[t] 1225 :=
  absurd hr (by decide)
private theorem exists_1226 (hr : 1226 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1226 ∧ step^[p] (step^[t] 1226) = step^[t] 1226 :=
  absurd hr (by decide)
private theorem exists_1227 (hr : 1227 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1227 ∧ step^[p] (step^[t] 1227) = step^[t] 1227 :=
  absurd hr (by decide)
private theorem exists_1228 (hr : 1228 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1228 ∧ step^[p] (step^[t] 1228) = step^[t] 1228 :=
  absurd hr (by decide)
private theorem exists_1229 (hr : 1229 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1229 ∧ step^[p] (step^[t] 1229) = step^[t] 1229 :=
  absurd hr (by decide)
private theorem exists_1230 (hr : 1230 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1230 ∧ step^[p] (step^[t] 1230) = step^[t] 1230 :=
  absurd hr (by decide)
private theorem exists_1231 (hr : 1231 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1231 ∧ step^[p] (step^[t] 1231) = step^[t] 1231 :=
  absurd hr (by decide)
private theorem exists_1232 (hr : 1232 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1232 ∧ step^[p] (step^[t] 1232) = step^[t] 1232 :=
  absurd hr (by decide)
private theorem exists_1233 (hr : 1233 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1233 ∧ step^[p] (step^[t] 1233) = step^[t] 1233 :=
  absurd hr (by decide)
private theorem exists_1234 (hr : 1234 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1234 ∧ step^[p] (step^[t] 1234) = step^[t] 1234 :=
  absurd hr (by decide)
private theorem exists_1235 (hr : 1235 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1235 ∧ step^[p] (step^[t] 1235) = step^[t] 1235 :=
  absurd hr (by decide)
private theorem exists_1236 (hr : 1236 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1236 ∧ step^[p] (step^[t] 1236) = step^[t] 1236 :=
  absurd hr (by decide)
private theorem exists_1237 (hr : 1237 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1237 ∧ step^[p] (step^[t] 1237) = step^[t] 1237 :=
  absurd hr (by decide)
private theorem exists_1238 (hr : 1238 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1238 ∧ step^[p] (step^[t] 1238) = step^[t] 1238 :=
  absurd hr (by decide)
private theorem exists_1239 (hr : 1239 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1239 ∧ step^[p] (step^[t] 1239) = step^[t] 1239 :=
  absurd hr (by decide)
private theorem exists_1240 (hr : 1240 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1240 ∧ step^[p] (step^[t] 1240) = step^[t] 1240 :=
  absurd hr (by decide)
private theorem exists_1241 (hr : 1241 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1241 ∧ step^[p] (step^[t] 1241) = step^[t] 1241 :=
  absurd hr (by decide)
private theorem exists_1242 (hr : 1242 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1242 ∧ step^[p] (step^[t] 1242) = step^[t] 1242 :=
  absurd hr (by decide)
private theorem exists_1243 (hr : 1243 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1243 ∧ step^[p] (step^[t] 1243) = step^[t] 1243 :=
  absurd hr (by decide)
private theorem exists_1244 (hr : 1244 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1244 ∧ step^[p] (step^[t] 1244) = step^[t] 1244 :=
  absurd hr (by decide)
private theorem exists_1245 (hr : 1245 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1245 ∧ step^[p] (step^[t] 1245) = step^[t] 1245 :=
  absurd hr (by decide)
private theorem exists_1246 (hr : 1246 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1246 ∧ step^[p] (step^[t] 1246) = step^[t] 1246 :=
  absurd hr (by decide)
private theorem exists_1247 (hr : 1247 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1247 ∧ step^[p] (step^[t] 1247) = step^[t] 1247 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1247 = 4260) (by decide : step^[15] 4260 = 72810)) (step_trans (by decide : step^[15] 72810 = 248159) (by decide : step^[15] 248159 = 4222419))) (step_trans (step_trans (by decide : step^[15] 4222419 = 71843059) (by decide : step^[15] 71843059 = 391164)) (step_trans (by decide : step^[15] 391164 = 1331185) (by decide : step^[15] 1331185 = 4530060)))) (step_trans (step_trans (step_trans (by decide : step^[15] 4530060 = 123334) (by decide : step^[15] 123334 = 3360)) (step_trans (by decide : step^[15] 3360 = 2300) (by decide : step^[15] 2300 = 196075))) (step_trans (step_trans (by decide : step^[15] 196075 = 26700) (by decide : step^[15] 26700 = 3669)) (by decide : step^[14] 3669 = 15)))) (step_trans (step_trans (step_trans (by decide : step^[15] 15 = 2048) (by decide : step^[15] 2048 = 174935)) (step_trans (by decide : step^[15] 174935 = 595300) (by decide : step^[15] 595300 = 81185))) (step_trans (step_trans (by decide : step^[15] 81185 = 276294) (by decide : step^[15] 276294 = 7534)) (by decide : step^[13] 7534 = 15)))
private theorem exists_1248 (hr : 1248 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1248 ∧ step^[p] (step^[t] 1248) = step^[t] 1248 :=
  absurd hr (by decide)
private theorem exists_1249 (hr : 1249 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1249 ∧ step^[p] (step^[t] 1249) = step^[t] 1249 :=
  absurd hr (by decide)
private theorem exists_1250 (hr : 1250 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1250 ∧ step^[p] (step^[t] 1250) = step^[t] 1250 :=
  absurd hr (by decide)
private theorem exists_1251 (hr : 1251 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1251 ∧ step^[p] (step^[t] 1251) = step^[t] 1251 :=
  absurd hr (by decide)
private theorem exists_1252 (hr : 1252 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1252 ∧ step^[p] (step^[t] 1252) = step^[t] 1252 :=
  absurd hr (by decide)
private theorem exists_1253 (hr : 1253 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1253 ∧ step^[p] (step^[t] 1253) = step^[t] 1253 :=
  absurd hr (by decide)
private theorem exists_1254 (hr : 1254 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1254 ∧ step^[p] (step^[t] 1254) = step^[t] 1254 :=
  absurd hr (by decide)
private theorem exists_1255 (hr : 1255 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1255 ∧ step^[p] (step^[t] 1255) = step^[t] 1255 :=
  absurd hr (by decide)
private theorem exists_1256 (hr : 1256 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1256 ∧ step^[p] (step^[t] 1256) = step^[t] 1256 :=
  absurd hr (by decide)
private theorem exists_1257 (hr : 1257 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1257 ∧ step^[p] (step^[t] 1257) = step^[t] 1257 :=
  absurd hr (by decide)
private theorem exists_1258 (hr : 1258 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1258 ∧ step^[p] (step^[t] 1258) = step^[t] 1258 :=
  absurd hr (by decide)
private theorem exists_1259 (hr : 1259 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1259 ∧ step^[p] (step^[t] 1259) = step^[t] 1259 :=
  absurd hr (by decide)
private theorem exists_1260 (hr : 1260 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1260 ∧ step^[p] (step^[t] 1260) = step^[t] 1260 :=
  absurd hr (by decide)
private theorem exists_1261 (hr : 1261 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1261 ∧ step^[p] (step^[t] 1261) = step^[t] 1261 :=
  absurd hr (by decide)
private theorem exists_1262 (hr : 1262 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1262 ∧ step^[p] (step^[t] 1262) = step^[t] 1262 :=
  absurd hr (by decide)
private theorem exists_1263 (hr : 1263 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1263 ∧ step^[p] (step^[t] 1263) = step^[t] 1263 :=
  absurd hr (by decide)
private theorem exists_1264 (hr : 1264 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1264 ∧ step^[p] (step^[t] 1264) = step^[t] 1264 :=
  absurd hr (by decide)
private theorem exists_1265 (hr : 1265 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1265 ∧ step^[p] (step^[t] 1265) = step^[t] 1265 :=
  absurd hr (by decide)
private theorem exists_1266 (hr : 1266 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1266 ∧ step^[p] (step^[t] 1266) = step^[t] 1266 :=
  absurd hr (by decide)
private theorem exists_1267 (hr : 1267 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1267 ∧ step^[p] (step^[t] 1267) = step^[t] 1267 :=
  absurd hr (by decide)
private theorem exists_1268 (hr : 1268 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1268 ∧ step^[p] (step^[t] 1268) = step^[t] 1268 :=
  absurd hr (by decide)
private theorem exists_1269 (hr : 1269 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1269 ∧ step^[p] (step^[t] 1269) = step^[t] 1269 :=
  absurd hr (by decide)
private theorem exists_1270 (hr : 1270 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1270 ∧ step^[p] (step^[t] 1270) = step^[t] 1270 :=
  absurd hr (by decide)
private theorem exists_1271 (hr : 1271 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1271 ∧ step^[p] (step^[t] 1271) = step^[t] 1271 :=
  absurd hr (by decide)
private theorem exists_1272 (hr : 1272 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1272 ∧ step^[p] (step^[t] 1272) = step^[t] 1272 :=
  absurd hr (by decide)
private theorem exists_1273 (hr : 1273 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1273 ∧ step^[p] (step^[t] 1273) = step^[t] 1273 :=
  absurd hr (by decide)
private theorem exists_1274 (hr : 1274 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1274 ∧ step^[p] (step^[t] 1274) = step^[t] 1274 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1274 = 870) (by decide : step^[15] 870 = 794)) (by decide : step^[4] 794 = 6144)) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_1275 (hr : 1275 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1275 ∧ step^[p] (step^[t] 1275) = step^[t] 1275 :=
  absurd hr (by decide)
private theorem exists_1276 (hr : 1276 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1276 ∧ step^[p] (step^[t] 1276) = step^[t] 1276 :=
  absurd hr (by decide)
private theorem exists_1277 (hr : 1277 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1277 ∧ step^[p] (step^[t] 1277) = step^[t] 1277 :=
  absurd hr (by decide)
private theorem exists_1278 (hr : 1278 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1278 ∧ step^[p] (step^[t] 1278) = step^[t] 1278 :=
  absurd hr (by decide)
private theorem exists_1279 (hr : 1279 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1279 ∧ step^[p] (step^[t] 1279) = step^[t] 1279 :=
  absurd hr (by decide)
private theorem exists_1280 (hr : 1280 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1280 ∧ step^[p] (step^[t] 1280) = step^[t] 1280 :=
  absurd hr (by decide)
private theorem exists_1281 (hr : 1281 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1281 ∧ step^[p] (step^[t] 1281) = step^[t] 1281 :=
  absurd hr (by decide)
private theorem exists_1282 (hr : 1282 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1282 ∧ step^[p] (step^[t] 1282) = step^[t] 1282 :=
  absurd hr (by decide)
private theorem exists_1283 (hr : 1283 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1283 ∧ step^[p] (step^[t] 1283) = step^[t] 1283 :=
  absurd hr (by decide)
private theorem exists_1284 (hr : 1284 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1284 ∧ step^[p] (step^[t] 1284) = step^[t] 1284 :=
  absurd hr (by decide)
private theorem exists_1285 (hr : 1285 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1285 ∧ step^[p] (step^[t] 1285) = step^[t] 1285 :=
  absurd hr (by decide)
private theorem exists_1286 (hr : 1286 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1286 ∧ step^[p] (step^[t] 1286) = step^[t] 1286 :=
  absurd hr (by decide)
private theorem exists_1287 (hr : 1287 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1287 ∧ step^[p] (step^[t] 1287) = step^[t] 1287 :=
  absurd hr (by decide)
private theorem exists_1288 (hr : 1288 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1288 ∧ step^[p] (step^[t] 1288) = step^[t] 1288 :=
  absurd hr (by decide)
private theorem exists_1289 (hr : 1289 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1289 ∧ step^[p] (step^[t] 1289) = step^[t] 1289 :=
  absurd hr (by decide)
private theorem exists_1290 (hr : 1290 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1290 ∧ step^[p] (step^[t] 1290) = step^[t] 1290 :=
  absurd hr (by decide)
private theorem exists_1291 (hr : 1291 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1291 ∧ step^[p] (step^[t] 1291) = step^[t] 1291 :=
  absurd hr (by decide)
private theorem exists_1292 (hr : 1292 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1292 ∧ step^[p] (step^[t] 1292) = step^[t] 1292 :=
  absurd hr (by decide)
private theorem exists_1293 (hr : 1293 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1293 ∧ step^[p] (step^[t] 1293) = step^[t] 1293 :=
  absurd hr (by decide)
private theorem exists_1294 (hr : 1294 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1294 ∧ step^[p] (step^[t] 1294) = step^[t] 1294 :=
  absurd hr (by decide)
private theorem exists_1295 (hr : 1295 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1295 ∧ step^[p] (step^[t] 1295) = step^[t] 1295 :=
  absurd hr (by decide)
private theorem exists_1296 (hr : 1296 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1296 ∧ step^[p] (step^[t] 1296) = step^[t] 1296 :=
  absurd hr (by decide)
private theorem exists_1297 (hr : 1297 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1297 ∧ step^[p] (step^[t] 1297) = step^[t] 1297 :=
  absurd hr (by decide)
private theorem exists_1298 (hr : 1298 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1298 ∧ step^[p] (step^[t] 1298) = step^[t] 1298 :=
  absurd hr (by decide)
private theorem exists_1299 (hr : 1299 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1299 ∧ step^[p] (step^[t] 1299) = step^[t] 1299 :=
  absurd hr (by decide)
private theorem exists_1300 (hr : 1300 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1300 ∧ step^[p] (step^[t] 1300) = step^[t] 1300 :=
  absurd hr (by decide)
private theorem exists_1301 (hr : 1301 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1301 ∧ step^[p] (step^[t] 1301) = step^[t] 1301 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1301 = 4450) (by decide : step^[15] 4450 = 3044)) (step_trans (by decide : step^[15] 3044 = 2100) (by decide : step^[15] 2100 = 1450))) (step_trans (step_trans (by decide : step^[15] 1450 = 4949) (by decide : step^[15] 4949 = 16884)) (by decide : step^[11] 16884 = 60))) (by decide : step^[3] 60 = 60)
private theorem exists_1302 (hr : 1302 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1302 ∧ step^[p] (step^[t] 1302) = step^[t] 1302 :=
  absurd hr (by decide)
private theorem exists_1303 (hr : 1303 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1303 ∧ step^[p] (step^[t] 1303) = step^[t] 1303 :=
  absurd hr (by decide)
private theorem exists_1304 (hr : 1304 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1304 ∧ step^[p] (step^[t] 1304) = step^[t] 1304 :=
  absurd hr (by decide)
private theorem exists_1305 (hr : 1305 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1305 ∧ step^[p] (step^[t] 1305) = step^[t] 1305 :=
  absurd hr (by decide)
private theorem exists_1306 (hr : 1306 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1306 ∧ step^[p] (step^[t] 1306) = step^[t] 1306 :=
  absurd hr (by decide)
private theorem exists_1307 (hr : 1307 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1307 ∧ step^[p] (step^[t] 1307) = step^[t] 1307 :=
  absurd hr (by decide)
private theorem exists_1308 (hr : 1308 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1308 ∧ step^[p] (step^[t] 1308) = step^[t] 1308 :=
  absurd hr (by decide)
private theorem exists_1309 (hr : 1309 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1309 ∧ step^[p] (step^[t] 1309) = step^[t] 1309 :=
  absurd hr (by decide)
private theorem exists_1310 (hr : 1310 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1310 ∧ step^[p] (step^[t] 1310) = step^[t] 1310 :=
  absurd hr (by decide)
private theorem exists_1311 (hr : 1311 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1311 ∧ step^[p] (step^[t] 1311) = step^[t] 1311 :=
  absurd hr (by decide)
private theorem exists_1312 (hr : 1312 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1312 ∧ step^[p] (step^[t] 1312) = step^[t] 1312 :=
  absurd hr (by decide)
private theorem exists_1313 (hr : 1313 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1313 ∧ step^[p] (step^[t] 1313) = step^[t] 1313 :=
  absurd hr (by decide)
private theorem exists_1314 (hr : 1314 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1314 ∧ step^[p] (step^[t] 1314) = step^[t] 1314 :=
  absurd hr (by decide)
private theorem exists_1315 (hr : 1315 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1315 ∧ step^[p] (step^[t] 1315) = step^[t] 1315 :=
  absurd hr (by decide)
private theorem exists_1316 (hr : 1316 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1316 ∧ step^[p] (step^[t] 1316) = step^[t] 1316 :=
  absurd hr (by decide)
private theorem exists_1317 (hr : 1317 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1317 ∧ step^[p] (step^[t] 1317) = step^[t] 1317 :=
  absurd hr (by decide)
private theorem exists_1318 (hr : 1318 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1318 ∧ step^[p] (step^[t] 1318) = step^[t] 1318 :=
  absurd hr (by decide)
private theorem exists_1319 (hr : 1319 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1319 ∧ step^[p] (step^[t] 1319) = step^[t] 1319 :=
  absurd hr (by decide)

private theorem block_1170_1194 (n : ℕ) (hlo : 1170 ≤ n) (hhi : n ≤ 1194) (h0 : n % 27 = 5) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1188 h0
  · exact exists_1189 h0
  · exact exists_1190 h0
  · exact exists_1191 h0
  · exact exists_1192 h0
  · exact exists_1193 h0
  · exact exists_1194 h0
private theorem block_1195_1219 (n : ℕ) (hlo : 1195 ≤ n) (hhi : n ≤ 1219) (h0 : n % 27 = 5) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1213 h0
  · exact exists_1214 h0
  · exact exists_1215 h0
  · exact exists_1216 h0
  · exact exists_1217 h0
  · exact exists_1218 h0
  · exact exists_1219 h0
private theorem block_1220_1244 (n : ℕ) (hlo : 1220 ≤ n) (hhi : n ≤ 1244) (h0 : n % 27 = 5) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1238 h0
  · exact exists_1239 h0
  · exact exists_1240 h0
  · exact exists_1241 h0
  · exact exists_1242 h0
  · exact exists_1243 h0
  · exact exists_1244 h0
private theorem block_1245_1269 (n : ℕ) (hlo : 1245 ≤ n) (hhi : n ≤ 1269) (h0 : n % 27 = 5) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
private theorem block_1270_1294 (n : ℕ) (hlo : 1270 ≤ n) (hhi : n ≤ 1294) (h0 : n % 27 = 5) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
private theorem block_1295_1319 (n : ℕ) (hlo : 1295 ≤ n) (hhi : n ≤ 1319) (h0 : n % 27 = 5) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1295 h0
  · exact exists_1296 h0
  · exact exists_1297 h0
  · exact exists_1298 h0
  · exact exists_1299 h0
  · exact exists_1300 h0
  · exact exists_1301 h0
  · exact exists_1302 h0
  · exact exists_1303 h0
  · exact exists_1304 h0
  · exact exists_1305 h0
  · exact exists_1306 h0
  · exact exists_1307 h0
  · exact exists_1308 h0
  · exact exists_1309 h0
  · exact exists_1310 h0
  · exact exists_1311 h0
  · exact exists_1312 h0
  · exact exists_1313 h0
  · exact exists_1314 h0
  · exact exists_1315 h0
  · exact exists_1316 h0
  · exact exists_1317 h0
  · exact exists_1318 h0
  · exact exists_1319 h0

private theorem of_range (n : ℕ) (hlo : 1170 ≤ n) (hN : n ≤ 1319) (h0 : n % 27 = 5) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  rcases Nat.lt_or_ge n 1195 with h1195 | h1195
  · exact block_1170_1194 n hlo (Nat.lt_succ_iff.mp h1195) h0
  rcases Nat.lt_or_ge n 1220 with h1220 | h1220
  · exact block_1195_1219 n h1195 (Nat.lt_succ_iff.mp h1220) h0
  rcases Nat.lt_or_ge n 1245 with h1245 | h1245
  · exact block_1220_1244 n h1220 (Nat.lt_succ_iff.mp h1245) h0
  rcases Nat.lt_or_ge n 1270 with h1270 | h1270
  · exact block_1245_1269 n h1245 (Nat.lt_succ_iff.mp h1270) h0
  rcases Nat.lt_or_ge n 1295 with h1295 | h1295
  · exact block_1270_1294 n h1270 (Nat.lt_succ_iff.mp h1295) h0
  exact block_1295_1319 n h1295 hN h0

def H1 : Prop := ∀ n : ℕ, 1169 < n → n ≤ 1319 → n % 27 = 5 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop := ∀ n : ℕ, 1319 < n → n % 27 = 5 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1170 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1319
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a353313_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
