import OMAReductions.R_oeis_a248568_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a248568.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at p = 1350 (cases in [1201, 1350]). -/

namespace OMA.R_oeis_a248568_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1201 (hp : Nat.Prime 1201) (hnp : ¬ (2 * 1201 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1201 :=
  ⟨3, 2399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 (hp : Nat.Prime 1202) (hnp : ¬ (2 * 1202 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1202 :=
  by exact absurd hp (by norm_num)
private theorem exists_1203 (hp : Nat.Prime 1203) (hnp : ¬ (2 * 1203 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1203 :=
  by exact absurd hp (by norm_num)
private theorem exists_1204 (hp : Nat.Prime 1204) (hnp : ¬ (2 * 1204 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1204 :=
  by exact absurd hp (by norm_num)
private theorem exists_1205 (hp : Nat.Prime 1205) (hnp : ¬ (2 * 1205 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1205 :=
  by exact absurd hp (by norm_num)
private theorem exists_1206 (hp : Nat.Prime 1206) (hnp : ¬ (2 * 1206 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1206 :=
  by exact absurd hp (by norm_num)
private theorem exists_1207 (hp : Nat.Prime 1207) (hnp : ¬ (2 * 1207 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1207 :=
  by exact absurd hp (by norm_num)
private theorem exists_1208 (hp : Nat.Prime 1208) (hnp : ¬ (2 * 1208 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1208 :=
  by exact absurd hp (by norm_num)
private theorem exists_1209 (hp : Nat.Prime 1209) (hnp : ¬ (2 * 1209 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1209 :=
  by exact absurd hp (by norm_num)
private theorem exists_1210 (hp : Nat.Prime 1210) (hnp : ¬ (2 * 1210 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1210 :=
  by exact absurd hp (by norm_num)
private theorem exists_1211 (hp : Nat.Prime 1211) (hnp : ¬ (2 * 1211 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1211 :=
  by exact absurd hp (by norm_num)
private theorem exists_1212 (hp : Nat.Prime 1212) (hnp : ¬ (2 * 1212 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1212 :=
  by exact absurd hp (by norm_num)
private theorem exists_1213 (hp : Nat.Prime 1213) (hnp : ¬ (2 * 1213 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1213 :=
  ⟨3, 2423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 (hp : Nat.Prime 1214) (hnp : ¬ (2 * 1214 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1214 :=
  by exact absurd hp (by norm_num)
private theorem exists_1215 (hp : Nat.Prime 1215) (hnp : ¬ (2 * 1215 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1215 :=
  by exact absurd hp (by norm_num)
private theorem exists_1216 (hp : Nat.Prime 1216) (hnp : ¬ (2 * 1216 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1216 :=
  by exact absurd hp (by norm_num)
private theorem exists_1217 (hp : Nat.Prime 1217) (hnp : ¬ (2 * 1217 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1217 :=
  ⟨11, 2423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 (hp : Nat.Prime 1218) (hnp : ¬ (2 * 1218 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1218 :=
  by exact absurd hp (by norm_num)
private theorem exists_1219 (hp : Nat.Prime 1219) (hnp : ¬ (2 * 1219 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1219 :=
  by exact absurd hp (by norm_num)
private theorem exists_1220 (hp : Nat.Prime 1220) (hnp : ¬ (2 * 1220 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1220 :=
  by exact absurd hp (by norm_num)
private theorem exists_1221 (hp : Nat.Prime 1221) (hnp : ¬ (2 * 1221 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1221 :=
  by exact absurd hp (by norm_num)
private theorem exists_1222 (hp : Nat.Prime 1222) (hnp : ¬ (2 * 1222 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1222 :=
  by exact absurd hp (by norm_num)
private theorem exists_1223 (hp : Nat.Prime 1223) (hnp : ¬ (2 * 1223 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1223 :=
  ⟨5, 2441, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 (hp : Nat.Prime 1224) (hnp : ¬ (2 * 1224 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1224 :=
  by exact absurd hp (by norm_num)
private theorem exists_1225 (hp : Nat.Prime 1225) (hnp : ¬ (2 * 1225 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1225 :=
  by exact absurd hp (by norm_num)
private theorem exists_1226 (hp : Nat.Prime 1226) (hnp : ¬ (2 * 1226 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1226 :=
  by exact absurd hp (by norm_num)
private theorem exists_1227 (hp : Nat.Prime 1227) (hnp : ¬ (2 * 1227 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1227 :=
  by exact absurd hp (by norm_num)
private theorem exists_1228 (hp : Nat.Prime 1228) (hnp : ¬ (2 * 1228 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1228 :=
  by exact absurd hp (by norm_num)
private theorem exists_1229 (hp : Nat.Prime 1229) (hnp : ¬ (2 * 1229 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1229 :=
  ⟨11, 2447, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 (hp : Nat.Prime 1230) (hnp : ¬ (2 * 1230 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1230 :=
  by exact absurd hp (by norm_num)
private theorem exists_1231 (hp : Nat.Prime 1231) (hnp : ¬ (2 * 1231 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1231 :=
  ⟨3, 2459, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 (hp : Nat.Prime 1232) (hnp : ¬ (2 * 1232 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1232 :=
  by exact absurd hp (by norm_num)
private theorem exists_1233 (hp : Nat.Prime 1233) (hnp : ¬ (2 * 1233 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1233 :=
  by exact absurd hp (by norm_num)
private theorem exists_1234 (hp : Nat.Prime 1234) (hnp : ¬ (2 * 1234 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1234 :=
  by exact absurd hp (by norm_num)
private theorem exists_1235 (hp : Nat.Prime 1235) (hnp : ¬ (2 * 1235 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1235 :=
  by exact absurd hp (by norm_num)
private theorem exists_1236 (hp : Nat.Prime 1236) (hnp : ¬ (2 * 1236 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1236 :=
  by exact absurd hp (by norm_num)
private theorem exists_1237 (hp : Nat.Prime 1237) (hnp : ¬ (2 * 1237 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1237 :=
  by exact absurd (by norm_num : Nat.Prime 2473) hnp
private theorem exists_1238 (hp : Nat.Prime 1238) (hnp : ¬ (2 * 1238 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1238 :=
  by exact absurd hp (by norm_num)
private theorem exists_1239 (hp : Nat.Prime 1239) (hnp : ¬ (2 * 1239 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1239 :=
  by exact absurd hp (by norm_num)
private theorem exists_1240 (hp : Nat.Prime 1240) (hnp : ¬ (2 * 1240 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1240 :=
  by exact absurd hp (by norm_num)
private theorem exists_1241 (hp : Nat.Prime 1241) (hnp : ¬ (2 * 1241 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1241 :=
  by exact absurd hp (by norm_num)
private theorem exists_1242 (hp : Nat.Prime 1242) (hnp : ¬ (2 * 1242 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1242 :=
  by exact absurd hp (by norm_num)
private theorem exists_1243 (hp : Nat.Prime 1243) (hnp : ¬ (2 * 1243 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1243 :=
  by exact absurd hp (by norm_num)
private theorem exists_1244 (hp : Nat.Prime 1244) (hnp : ¬ (2 * 1244 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1244 :=
  by exact absurd hp (by norm_num)
private theorem exists_1245 (hp : Nat.Prime 1245) (hnp : ¬ (2 * 1245 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1245 :=
  by exact absurd hp (by norm_num)
private theorem exists_1246 (hp : Nat.Prime 1246) (hnp : ¬ (2 * 1246 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1246 :=
  by exact absurd hp (by norm_num)
private theorem exists_1247 (hp : Nat.Prime 1247) (hnp : ¬ (2 * 1247 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1247 :=
  by exact absurd hp (by norm_num)
private theorem exists_1248 (hp : Nat.Prime 1248) (hnp : ¬ (2 * 1248 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1248 :=
  by exact absurd hp (by norm_num)
private theorem exists_1249 (hp : Nat.Prime 1249) (hnp : ¬ (2 * 1249 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1249 :=
  ⟨31, 2467, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 (hp : Nat.Prime 1250) (hnp : ¬ (2 * 1250 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1250 :=
  by exact absurd hp (by norm_num)
private theorem exists_1251 (hp : Nat.Prime 1251) (hnp : ¬ (2 * 1251 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1251 :=
  by exact absurd hp (by norm_num)
private theorem exists_1252 (hp : Nat.Prime 1252) (hnp : ¬ (2 * 1252 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1252 :=
  by exact absurd hp (by norm_num)
private theorem exists_1253 (hp : Nat.Prime 1253) (hnp : ¬ (2 * 1253 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1253 :=
  by exact absurd hp (by norm_num)
private theorem exists_1254 (hp : Nat.Prime 1254) (hnp : ¬ (2 * 1254 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1254 :=
  by exact absurd hp (by norm_num)
private theorem exists_1255 (hp : Nat.Prime 1255) (hnp : ¬ (2 * 1255 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1255 :=
  by exact absurd hp (by norm_num)
private theorem exists_1256 (hp : Nat.Prime 1256) (hnp : ¬ (2 * 1256 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1256 :=
  by exact absurd hp (by norm_num)
private theorem exists_1257 (hp : Nat.Prime 1257) (hnp : ¬ (2 * 1257 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1257 :=
  by exact absurd hp (by norm_num)
private theorem exists_1258 (hp : Nat.Prime 1258) (hnp : ¬ (2 * 1258 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1258 :=
  by exact absurd hp (by norm_num)
private theorem exists_1259 (hp : Nat.Prime 1259) (hnp : ¬ (2 * 1259 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1259 :=
  ⟨41, 2477, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 (hp : Nat.Prime 1260) (hnp : ¬ (2 * 1260 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1260 :=
  by exact absurd hp (by norm_num)
private theorem exists_1261 (hp : Nat.Prime 1261) (hnp : ¬ (2 * 1261 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1261 :=
  by exact absurd hp (by norm_num)
private theorem exists_1262 (hp : Nat.Prime 1262) (hnp : ¬ (2 * 1262 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1262 :=
  by exact absurd hp (by norm_num)
private theorem exists_1263 (hp : Nat.Prime 1263) (hnp : ¬ (2 * 1263 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1263 :=
  by exact absurd hp (by norm_num)
private theorem exists_1264 (hp : Nat.Prime 1264) (hnp : ¬ (2 * 1264 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1264 :=
  by exact absurd hp (by norm_num)
private theorem exists_1265 (hp : Nat.Prime 1265) (hnp : ¬ (2 * 1265 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1265 :=
  by exact absurd hp (by norm_num)
private theorem exists_1266 (hp : Nat.Prime 1266) (hnp : ¬ (2 * 1266 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1266 :=
  by exact absurd hp (by norm_num)
private theorem exists_1267 (hp : Nat.Prime 1267) (hnp : ¬ (2 * 1267 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1267 :=
  by exact absurd hp (by norm_num)
private theorem exists_1268 (hp : Nat.Prime 1268) (hnp : ¬ (2 * 1268 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1268 :=
  by exact absurd hp (by norm_num)
private theorem exists_1269 (hp : Nat.Prime 1269) (hnp : ¬ (2 * 1269 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1269 :=
  by exact absurd hp (by norm_num)
private theorem exists_1270 (hp : Nat.Prime 1270) (hnp : ¬ (2 * 1270 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1270 :=
  by exact absurd hp (by norm_num)
private theorem exists_1271 (hp : Nat.Prime 1271) (hnp : ¬ (2 * 1271 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1271 :=
  by exact absurd hp (by norm_num)
private theorem exists_1272 (hp : Nat.Prime 1272) (hnp : ¬ (2 * 1272 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1272 :=
  by exact absurd hp (by norm_num)
private theorem exists_1273 (hp : Nat.Prime 1273) (hnp : ¬ (2 * 1273 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1273 :=
  by exact absurd hp (by norm_num)
private theorem exists_1274 (hp : Nat.Prime 1274) (hnp : ¬ (2 * 1274 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1274 :=
  by exact absurd hp (by norm_num)
private theorem exists_1275 (hp : Nat.Prime 1275) (hnp : ¬ (2 * 1275 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1275 :=
  by exact absurd hp (by norm_num)
private theorem exists_1276 (hp : Nat.Prime 1276) (hnp : ¬ (2 * 1276 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1276 :=
  by exact absurd hp (by norm_num)
private theorem exists_1277 (hp : Nat.Prime 1277) (hnp : ¬ (2 * 1277 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1277 :=
  ⟨3, 2551, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 (hp : Nat.Prime 1278) (hnp : ¬ (2 * 1278 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1278 :=
  by exact absurd hp (by norm_num)
private theorem exists_1279 (hp : Nat.Prime 1279) (hnp : ¬ (2 * 1279 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1279 :=
  by exact absurd (by norm_num : Nat.Prime 2557) hnp
private theorem exists_1280 (hp : Nat.Prime 1280) (hnp : ¬ (2 * 1280 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1280 :=
  by exact absurd hp (by norm_num)
private theorem exists_1281 (hp : Nat.Prime 1281) (hnp : ¬ (2 * 1281 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1281 :=
  by exact absurd hp (by norm_num)
private theorem exists_1282 (hp : Nat.Prime 1282) (hnp : ¬ (2 * 1282 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1282 :=
  by exact absurd hp (by norm_num)
private theorem exists_1283 (hp : Nat.Prime 1283) (hnp : ¬ (2 * 1283 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1283 :=
  ⟨17, 2549, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 (hp : Nat.Prime 1284) (hnp : ¬ (2 * 1284 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1284 :=
  by exact absurd hp (by norm_num)
private theorem exists_1285 (hp : Nat.Prime 1285) (hnp : ¬ (2 * 1285 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1285 :=
  by exact absurd hp (by norm_num)
private theorem exists_1286 (hp : Nat.Prime 1286) (hnp : ¬ (2 * 1286 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1286 :=
  by exact absurd hp (by norm_num)
private theorem exists_1287 (hp : Nat.Prime 1287) (hnp : ¬ (2 * 1287 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1287 :=
  by exact absurd hp (by norm_num)
private theorem exists_1288 (hp : Nat.Prime 1288) (hnp : ¬ (2 * 1288 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1288 :=
  by exact absurd hp (by norm_num)
private theorem exists_1289 (hp : Nat.Prime 1289) (hnp : ¬ (2 * 1289 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1289 :=
  ⟨29, 2549, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 (hp : Nat.Prime 1290) (hnp : ¬ (2 * 1290 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1290 :=
  by exact absurd hp (by norm_num)
private theorem exists_1291 (hp : Nat.Prime 1291) (hnp : ¬ (2 * 1291 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1291 :=
  ⟨3, 2579, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 (hp : Nat.Prime 1292) (hnp : ¬ (2 * 1292 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1292 :=
  by exact absurd hp (by norm_num)
private theorem exists_1293 (hp : Nat.Prime 1293) (hnp : ¬ (2 * 1293 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1293 :=
  by exact absurd hp (by norm_num)
private theorem exists_1294 (hp : Nat.Prime 1294) (hnp : ¬ (2 * 1294 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1294 :=
  by exact absurd hp (by norm_num)
private theorem exists_1295 (hp : Nat.Prime 1295) (hnp : ¬ (2 * 1295 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1295 :=
  by exact absurd hp (by norm_num)
private theorem exists_1296 (hp : Nat.Prime 1296) (hnp : ¬ (2 * 1296 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1296 :=
  by exact absurd hp (by norm_num)
private theorem exists_1297 (hp : Nat.Prime 1297) (hnp : ¬ (2 * 1297 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1297 :=
  by exact absurd (by norm_num : Nat.Prime 2593) hnp
private theorem exists_1298 (hp : Nat.Prime 1298) (hnp : ¬ (2 * 1298 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1298 :=
  by exact absurd hp (by norm_num)
private theorem exists_1299 (hp : Nat.Prime 1299) (hnp : ¬ (2 * 1299 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1299 :=
  by exact absurd hp (by norm_num)
private theorem exists_1300 (hp : Nat.Prime 1300) (hnp : ¬ (2 * 1300 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1300 :=
  by exact absurd hp (by norm_num)
private theorem exists_1301 (hp : Nat.Prime 1301) (hnp : ¬ (2 * 1301 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1301 :=
  ⟨11, 2591, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 (hp : Nat.Prime 1302) (hnp : ¬ (2 * 1302 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1302 :=
  by exact absurd hp (by norm_num)
private theorem exists_1303 (hp : Nat.Prime 1303) (hnp : ¬ (2 * 1303 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1303 :=
  ⟨13, 2593, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 (hp : Nat.Prime 1304) (hnp : ¬ (2 * 1304 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1304 :=
  by exact absurd hp (by norm_num)
private theorem exists_1305 (hp : Nat.Prime 1305) (hnp : ¬ (2 * 1305 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1305 :=
  by exact absurd hp (by norm_num)
private theorem exists_1306 (hp : Nat.Prime 1306) (hnp : ¬ (2 * 1306 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1306 :=
  by exact absurd hp (by norm_num)
private theorem exists_1307 (hp : Nat.Prime 1307) (hnp : ¬ (2 * 1307 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1307 :=
  ⟨5, 2609, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1308 (hp : Nat.Prime 1308) (hnp : ¬ (2 * 1308 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1308 :=
  by exact absurd hp (by norm_num)
private theorem exists_1309 (hp : Nat.Prime 1309) (hnp : ¬ (2 * 1309 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1309 :=
  by exact absurd hp (by norm_num)
private theorem exists_1310 (hp : Nat.Prime 1310) (hnp : ¬ (2 * 1310 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1310 :=
  by exact absurd hp (by norm_num)
private theorem exists_1311 (hp : Nat.Prime 1311) (hnp : ¬ (2 * 1311 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1311 :=
  by exact absurd hp (by norm_num)
private theorem exists_1312 (hp : Nat.Prime 1312) (hnp : ¬ (2 * 1312 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1312 :=
  by exact absurd hp (by norm_num)
private theorem exists_1313 (hp : Nat.Prime 1313) (hnp : ¬ (2 * 1313 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1313 :=
  by exact absurd hp (by norm_num)
private theorem exists_1314 (hp : Nat.Prime 1314) (hnp : ¬ (2 * 1314 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1314 :=
  by exact absurd hp (by norm_num)
private theorem exists_1315 (hp : Nat.Prime 1315) (hnp : ¬ (2 * 1315 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1315 :=
  by exact absurd hp (by norm_num)
private theorem exists_1316 (hp : Nat.Prime 1316) (hnp : ¬ (2 * 1316 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1316 :=
  by exact absurd hp (by norm_num)
private theorem exists_1317 (hp : Nat.Prime 1317) (hnp : ¬ (2 * 1317 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1317 :=
  by exact absurd hp (by norm_num)
private theorem exists_1318 (hp : Nat.Prime 1318) (hnp : ¬ (2 * 1318 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1318 :=
  by exact absurd hp (by norm_num)
private theorem exists_1319 (hp : Nat.Prime 1319) (hnp : ¬ (2 * 1319 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1319 :=
  ⟨5, 2633, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 (hp : Nat.Prime 1320) (hnp : ¬ (2 * 1320 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1320 :=
  by exact absurd hp (by norm_num)
private theorem exists_1321 (hp : Nat.Prime 1321) (hnp : ¬ (2 * 1321 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1321 :=
  ⟨103, 2539, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1322 (hp : Nat.Prime 1322) (hnp : ¬ (2 * 1322 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1322 :=
  by exact absurd hp (by norm_num)
private theorem exists_1323 (hp : Nat.Prime 1323) (hnp : ¬ (2 * 1323 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1323 :=
  by exact absurd hp (by norm_num)
private theorem exists_1324 (hp : Nat.Prime 1324) (hnp : ¬ (2 * 1324 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1324 :=
  by exact absurd hp (by norm_num)
private theorem exists_1325 (hp : Nat.Prime 1325) (hnp : ¬ (2 * 1325 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1325 :=
  by exact absurd hp (by norm_num)
private theorem exists_1326 (hp : Nat.Prime 1326) (hnp : ¬ (2 * 1326 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1326 :=
  by exact absurd hp (by norm_num)
private theorem exists_1327 (hp : Nat.Prime 1327) (hnp : ¬ (2 * 1327 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1327 :=
  ⟨7, 2647, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1328 (hp : Nat.Prime 1328) (hnp : ¬ (2 * 1328 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1328 :=
  by exact absurd hp (by norm_num)
private theorem exists_1329 (hp : Nat.Prime 1329) (hnp : ¬ (2 * 1329 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1329 :=
  by exact absurd hp (by norm_num)
private theorem exists_1330 (hp : Nat.Prime 1330) (hnp : ¬ (2 * 1330 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1330 :=
  by exact absurd hp (by norm_num)
private theorem exists_1331 (hp : Nat.Prime 1331) (hnp : ¬ (2 * 1331 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1331 :=
  by exact absurd hp (by norm_num)
private theorem exists_1332 (hp : Nat.Prime 1332) (hnp : ¬ (2 * 1332 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1332 :=
  by exact absurd hp (by norm_num)
private theorem exists_1333 (hp : Nat.Prime 1333) (hnp : ¬ (2 * 1333 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1333 :=
  by exact absurd hp (by norm_num)
private theorem exists_1334 (hp : Nat.Prime 1334) (hnp : ¬ (2 * 1334 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1334 :=
  by exact absurd hp (by norm_num)
private theorem exists_1335 (hp : Nat.Prime 1335) (hnp : ¬ (2 * 1335 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1335 :=
  by exact absurd hp (by norm_num)
private theorem exists_1336 (hp : Nat.Prime 1336) (hnp : ¬ (2 * 1336 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1336 :=
  by exact absurd hp (by norm_num)
private theorem exists_1337 (hp : Nat.Prime 1337) (hnp : ¬ (2 * 1337 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1337 :=
  by exact absurd hp (by norm_num)
private theorem exists_1338 (hp : Nat.Prime 1338) (hnp : ¬ (2 * 1338 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1338 :=
  by exact absurd hp (by norm_num)
private theorem exists_1339 (hp : Nat.Prime 1339) (hnp : ¬ (2 * 1339 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1339 :=
  by exact absurd hp (by norm_num)
private theorem exists_1340 (hp : Nat.Prime 1340) (hnp : ¬ (2 * 1340 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1340 :=
  by exact absurd hp (by norm_num)
private theorem exists_1341 (hp : Nat.Prime 1341) (hnp : ¬ (2 * 1341 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1341 :=
  by exact absurd hp (by norm_num)
private theorem exists_1342 (hp : Nat.Prime 1342) (hnp : ¬ (2 * 1342 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1342 :=
  by exact absurd hp (by norm_num)
private theorem exists_1343 (hp : Nat.Prime 1343) (hnp : ¬ (2 * 1343 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1343 :=
  by exact absurd hp (by norm_num)
private theorem exists_1344 (hp : Nat.Prime 1344) (hnp : ¬ (2 * 1344 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1344 :=
  by exact absurd hp (by norm_num)
private theorem exists_1345 (hp : Nat.Prime 1345) (hnp : ¬ (2 * 1345 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1345 :=
  by exact absurd hp (by norm_num)
private theorem exists_1346 (hp : Nat.Prime 1346) (hnp : ¬ (2 * 1346 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1346 :=
  by exact absurd hp (by norm_num)
private theorem exists_1347 (hp : Nat.Prime 1347) (hnp : ¬ (2 * 1347 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1347 :=
  by exact absurd hp (by norm_num)
private theorem exists_1348 (hp : Nat.Prime 1348) (hnp : ¬ (2 * 1348 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1348 :=
  by exact absurd hp (by norm_num)
private theorem exists_1349 (hp : Nat.Prime 1349) (hnp : ¬ (2 * 1349 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1349 :=
  by exact absurd hp (by norm_num)
private theorem exists_1350 (hp : Nat.Prime 1350) (hnp : ¬ (2 * 1350 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1350 :=
  by exact absurd hp (by norm_num)

private theorem block_1201_1225 (p : ℕ) (hlo : 1201 ≤ p) (hhi : p ≤ 1225) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_1201 h0 h1
  · exact exists_1202 h0 h1
  · exact exists_1203 h0 h1
  · exact exists_1204 h0 h1
  · exact exists_1205 h0 h1
  · exact exists_1206 h0 h1
  · exact exists_1207 h0 h1
  · exact exists_1208 h0 h1
  · exact exists_1209 h0 h1
  · exact exists_1210 h0 h1
  · exact exists_1211 h0 h1
  · exact exists_1212 h0 h1
  · exact exists_1213 h0 h1
  · exact exists_1214 h0 h1
  · exact exists_1215 h0 h1
  · exact exists_1216 h0 h1
  · exact exists_1217 h0 h1
  · exact exists_1218 h0 h1
  · exact exists_1219 h0 h1
  · exact exists_1220 h0 h1
  · exact exists_1221 h0 h1
  · exact exists_1222 h0 h1
  · exact exists_1223 h0 h1
  · exact exists_1224 h0 h1
  · exact exists_1225 h0 h1
private theorem block_1226_1250 (p : ℕ) (hlo : 1226 ≤ p) (hhi : p ≤ 1250) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_1226 h0 h1
  · exact exists_1227 h0 h1
  · exact exists_1228 h0 h1
  · exact exists_1229 h0 h1
  · exact exists_1230 h0 h1
  · exact exists_1231 h0 h1
  · exact exists_1232 h0 h1
  · exact exists_1233 h0 h1
  · exact exists_1234 h0 h1
  · exact exists_1235 h0 h1
  · exact exists_1236 h0 h1
  · exact exists_1237 h0 h1
  · exact exists_1238 h0 h1
  · exact exists_1239 h0 h1
  · exact exists_1240 h0 h1
  · exact exists_1241 h0 h1
  · exact exists_1242 h0 h1
  · exact exists_1243 h0 h1
  · exact exists_1244 h0 h1
  · exact exists_1245 h0 h1
  · exact exists_1246 h0 h1
  · exact exists_1247 h0 h1
  · exact exists_1248 h0 h1
  · exact exists_1249 h0 h1
  · exact exists_1250 h0 h1
private theorem block_1251_1275 (p : ℕ) (hlo : 1251 ≤ p) (hhi : p ≤ 1275) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_1251 h0 h1
  · exact exists_1252 h0 h1
  · exact exists_1253 h0 h1
  · exact exists_1254 h0 h1
  · exact exists_1255 h0 h1
  · exact exists_1256 h0 h1
  · exact exists_1257 h0 h1
  · exact exists_1258 h0 h1
  · exact exists_1259 h0 h1
  · exact exists_1260 h0 h1
  · exact exists_1261 h0 h1
  · exact exists_1262 h0 h1
  · exact exists_1263 h0 h1
  · exact exists_1264 h0 h1
  · exact exists_1265 h0 h1
  · exact exists_1266 h0 h1
  · exact exists_1267 h0 h1
  · exact exists_1268 h0 h1
  · exact exists_1269 h0 h1
  · exact exists_1270 h0 h1
  · exact exists_1271 h0 h1
  · exact exists_1272 h0 h1
  · exact exists_1273 h0 h1
  · exact exists_1274 h0 h1
  · exact exists_1275 h0 h1
private theorem block_1276_1300 (p : ℕ) (hlo : 1276 ≤ p) (hhi : p ≤ 1300) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_1276 h0 h1
  · exact exists_1277 h0 h1
  · exact exists_1278 h0 h1
  · exact exists_1279 h0 h1
  · exact exists_1280 h0 h1
  · exact exists_1281 h0 h1
  · exact exists_1282 h0 h1
  · exact exists_1283 h0 h1
  · exact exists_1284 h0 h1
  · exact exists_1285 h0 h1
  · exact exists_1286 h0 h1
  · exact exists_1287 h0 h1
  · exact exists_1288 h0 h1
  · exact exists_1289 h0 h1
  · exact exists_1290 h0 h1
  · exact exists_1291 h0 h1
  · exact exists_1292 h0 h1
  · exact exists_1293 h0 h1
  · exact exists_1294 h0 h1
  · exact exists_1295 h0 h1
  · exact exists_1296 h0 h1
  · exact exists_1297 h0 h1
  · exact exists_1298 h0 h1
  · exact exists_1299 h0 h1
  · exact exists_1300 h0 h1
private theorem block_1301_1325 (p : ℕ) (hlo : 1301 ≤ p) (hhi : p ≤ 1325) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_1301 h0 h1
  · exact exists_1302 h0 h1
  · exact exists_1303 h0 h1
  · exact exists_1304 h0 h1
  · exact exists_1305 h0 h1
  · exact exists_1306 h0 h1
  · exact exists_1307 h0 h1
  · exact exists_1308 h0 h1
  · exact exists_1309 h0 h1
  · exact exists_1310 h0 h1
  · exact exists_1311 h0 h1
  · exact exists_1312 h0 h1
  · exact exists_1313 h0 h1
  · exact exists_1314 h0 h1
  · exact exists_1315 h0 h1
  · exact exists_1316 h0 h1
  · exact exists_1317 h0 h1
  · exact exists_1318 h0 h1
  · exact exists_1319 h0 h1
  · exact exists_1320 h0 h1
  · exact exists_1321 h0 h1
  · exact exists_1322 h0 h1
  · exact exists_1323 h0 h1
  · exact exists_1324 h0 h1
  · exact exists_1325 h0 h1
private theorem block_1326_1350 (p : ℕ) (hlo : 1326 ≤ p) (hhi : p ≤ 1350) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_1326 h0 h1
  · exact exists_1327 h0 h1
  · exact exists_1328 h0 h1
  · exact exists_1329 h0 h1
  · exact exists_1330 h0 h1
  · exact exists_1331 h0 h1
  · exact exists_1332 h0 h1
  · exact exists_1333 h0 h1
  · exact exists_1334 h0 h1
  · exact exists_1335 h0 h1
  · exact exists_1336 h0 h1
  · exact exists_1337 h0 h1
  · exact exists_1338 h0 h1
  · exact exists_1339 h0 h1
  · exact exists_1340 h0 h1
  · exact exists_1341 h0 h1
  · exact exists_1342 h0 h1
  · exact exists_1343 h0 h1
  · exact exists_1344 h0 h1
  · exact exists_1345 h0 h1
  · exact exists_1346 h0 h1
  · exact exists_1347 h0 h1
  · exact exists_1348 h0 h1
  · exact exists_1349 h0 h1
  · exact exists_1350 h0 h1

private theorem of_range (p : ℕ) (hlo : 1201 ≤ p) (hN : p ≤ 1350) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  rcases Nat.lt_or_ge p 1226 with h1226 | h1226
  · exact block_1201_1225 p hlo (Nat.lt_succ_iff.mp h1226) h0 h1
  rcases Nat.lt_or_ge p 1251 with h1251 | h1251
  · exact block_1226_1250 p h1226 (Nat.lt_succ_iff.mp h1251) h0 h1
  rcases Nat.lt_or_ge p 1276 with h1276 | h1276
  · exact block_1251_1275 p h1251 (Nat.lt_succ_iff.mp h1276) h0 h1
  rcases Nat.lt_or_ge p 1301 with h1301 | h1301
  · exact block_1276_1300 p h1276 (Nat.lt_succ_iff.mp h1301) h0 h1
  rcases Nat.lt_or_ge p 1326 with h1326 | h1326
  · exact block_1301_1325 p h1301 (Nat.lt_succ_iff.mp h1326) h0 h1
  exact block_1326_1350 p h1326 hN h0 h1

def H1 : Prop := ∀ p : ℕ, 1200 < p → p ≤ 1350 → p.Prime → ¬ (2 * p - 1).Prime → ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p

def H2 : Prop := ∀ p : ℕ, 1350 < p → p.Prime → ¬ (2 * p - 1).Prime → ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p

theorem H1_holds : H1 := by
  intro p hlo hhi h0 h1
  have hl : 1201 ≤ p := by omega
  exact of_range p hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a248568_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo a0 a1
  by_cases hle : p ≤ 1350
  · exact h1 p hlo hle a0 a1
  · exact h2 p (by omega) a0 a1

end OMA.R_oeis_a248568_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
