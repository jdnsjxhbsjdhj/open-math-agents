import OMAReductions.R_oeis_a263977_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a263977.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at d = 1350 (cases in [1201, 1350]). -/

namespace OMA.R_oeis_a263977_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1201 (he : Even 1201) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1201 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1202 (he : Even 1202) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1202 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 (he : Even 1203) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1203 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1204 (he : Even 1204) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1204 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 (he : Even 1205) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1205 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1206 (he : Even 1206) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1206 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 (he : Even 1207) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1207 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1208 (he : Even 1208) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1208 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 (he : Even 1209) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1209 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1210 (he : Even 1210) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1210 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 (he : Even 1211) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1211 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1212 (he : Even 1212) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1212 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 (he : Even 1213) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1213 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1214 (he : Even 1214) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1214 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 (he : Even 1215) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1215 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1216 (he : Even 1216) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1216 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 (he : Even 1217) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1217 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1218 (he : Even 1218) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1218 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 (he : Even 1219) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1219 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1220 (he : Even 1220) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1220 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 (he : Even 1221) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1221 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1222 (he : Even 1222) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1222 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 (he : Even 1223) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1223 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1224 (he : Even 1224) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1224 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 (he : Even 1225) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1225 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1226 (he : Even 1226) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1226 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 (he : Even 1227) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1227 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1228 (he : Even 1228) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1228 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 (he : Even 1229) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1229 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1230 (he : Even 1230) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1230 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 (he : Even 1231) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1231 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1232 (he : Even 1232) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1232 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 (he : Even 1233) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1233 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1234 (he : Even 1234) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1234 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 (he : Even 1235) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1235 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1236 (he : Even 1236) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1236 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 (he : Even 1237) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1237 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1238 (he : Even 1238) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1238 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 (he : Even 1239) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1239 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1240 (he : Even 1240) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1240 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 (he : Even 1241) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1241 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1242 (he : Even 1242) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1242 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 (he : Even 1243) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1243 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1244 (he : Even 1244) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1244 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 (he : Even 1245) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1245 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1246 (he : Even 1246) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1246 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 (he : Even 1247) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1247 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1248 (he : Even 1248) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1248 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 (he : Even 1249) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1249 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1250 (he : Even 1250) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1250 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 (he : Even 1251) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1251 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1252 (he : Even 1252) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1252 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 (he : Even 1253) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1253 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1254 (he : Even 1254) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1254 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 (he : Even 1255) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1255 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1256 (he : Even 1256) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1256 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 (he : Even 1257) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1257 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1258 (he : Even 1258) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1258 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 (he : Even 1259) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1259 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1260 (he : Even 1260) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1260 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 (he : Even 1261) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1261 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1262 (he : Even 1262) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1262 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 (he : Even 1263) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1263 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1264 (he : Even 1264) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1264 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 (he : Even 1265) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1265 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1266 (he : Even 1266) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1266 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 (he : Even 1267) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1267 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1268 (he : Even 1268) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1268 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 (he : Even 1269) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1269 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1270 (he : Even 1270) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1270 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 (he : Even 1271) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1271 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1272 (he : Even 1272) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1272 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 (he : Even 1273) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1273 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1274 (he : Even 1274) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1274 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 (he : Even 1275) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1275 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1276 (he : Even 1276) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1276 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 (he : Even 1277) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1277 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1278 (he : Even 1278) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1278 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 (he : Even 1279) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1279 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1280 (he : Even 1280) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1280 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 (he : Even 1281) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1281 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1282 (he : Even 1282) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1282 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 (he : Even 1283) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1283 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1284 (he : Even 1284) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1284 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 (he : Even 1285) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1285 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1286 (he : Even 1286) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1286 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 (he : Even 1287) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1287 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1288 (he : Even 1288) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1288 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 (he : Even 1289) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1289 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1290 (he : Even 1290) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1290 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 (he : Even 1291) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1291 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1292 (he : Even 1292) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1292 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 (he : Even 1293) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1293 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1294 (he : Even 1294) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1294 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 (he : Even 1295) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1295 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1296 (he : Even 1296) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1296 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 (he : Even 1297) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1297 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1298 (he : Even 1298) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1298 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 (he : Even 1299) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1299 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1300 (he : Even 1300) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1300 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1301 (he : Even 1301) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1301 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1302 (he : Even 1302) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1302 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 (he : Even 1303) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1303 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1304 (he : Even 1304) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1304 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 (he : Even 1305) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1305 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1306 (he : Even 1306) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1306 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1307 (he : Even 1307) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1307 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1308 (he : Even 1308) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1308 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 (he : Even 1309) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1309 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1310 (he : Even 1310) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1310 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1311 (he : Even 1311) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1311 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1312 (he : Even 1312) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1312 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 (he : Even 1313) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1313 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1314 (he : Even 1314) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1314 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1315 (he : Even 1315) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1315 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1316 (he : Even 1316) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1316 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 (he : Even 1317) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1317 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1318 (he : Even 1318) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1318 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 (he : Even 1319) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1319 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1320 (he : Even 1320) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1320 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1321 (he : Even 1321) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1321 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1322 (he : Even 1322) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1322 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1323 (he : Even 1323) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1323 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1324 (he : Even 1324) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1324 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1325 (he : Even 1325) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1325 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1326 (he : Even 1326) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1326 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1327 (he : Even 1327) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1327 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1328 (he : Even 1328) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1328 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1329 (he : Even 1329) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1329 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1330 (he : Even 1330) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1330 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1331 (he : Even 1331) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1331 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1332 (he : Even 1332) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1332 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1333 (he : Even 1333) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1333 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1334 (he : Even 1334) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1334 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1335 (he : Even 1335) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1335 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1336 (he : Even 1336) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1336 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1337 (he : Even 1337) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1337 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1338 (he : Even 1338) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1338 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1339 (he : Even 1339) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1339 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1340 (he : Even 1340) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1340 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1341 (he : Even 1341) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1341 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1342 (he : Even 1342) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1342 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1343 (he : Even 1343) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1343 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1344 (he : Even 1344) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1344 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 (he : Even 1345) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1345 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1346 (he : Even 1346) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1346 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1347 (he : Even 1347) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1347 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1348 (he : Even 1348) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1348 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1349 (he : Even 1349) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1349 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1350 (he : Even 1350) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1350 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩

private theorem block_1201_1225 (d : ℕ) (hlo : 1201 ≤ d) (hhi : d ≤ 1225) (h0 : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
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
private theorem block_1226_1250 (d : ℕ) (hlo : 1226 ≤ d) (hhi : d ≤ 1250) (h0 : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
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
private theorem block_1251_1275 (d : ℕ) (hlo : 1251 ≤ d) (hhi : d ≤ 1275) (h0 : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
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
private theorem block_1276_1300 (d : ℕ) (hlo : 1276 ≤ d) (hhi : d ≤ 1300) (h0 : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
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
private theorem block_1301_1325 (d : ℕ) (hlo : 1301 ≤ d) (hhi : d ≤ 1325) (h0 : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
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
  · exact exists_1320 h0
  · exact exists_1321 h0
  · exact exists_1322 h0
  · exact exists_1323 h0
  · exact exists_1324 h0
  · exact exists_1325 h0
private theorem block_1326_1350 (d : ℕ) (hlo : 1326 ≤ d) (hhi : d ≤ 1350) (h0 : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
  · exact exists_1326 h0
  · exact exists_1327 h0
  · exact exists_1328 h0
  · exact exists_1329 h0
  · exact exists_1330 h0
  · exact exists_1331 h0
  · exact exists_1332 h0
  · exact exists_1333 h0
  · exact exists_1334 h0
  · exact exists_1335 h0
  · exact exists_1336 h0
  · exact exists_1337 h0
  · exact exists_1338 h0
  · exact exists_1339 h0
  · exact exists_1340 h0
  · exact exists_1341 h0
  · exact exists_1342 h0
  · exact exists_1343 h0
  · exact exists_1344 h0
  · exact exists_1345 h0
  · exact exists_1346 h0
  · exact exists_1347 h0
  · exact exists_1348 h0
  · exact exists_1349 h0
  · exact exists_1350 h0

private theorem of_range (d : ℕ) (hlo : 1201 ≤ d) (hN : d ≤ 1350) (h0 : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  rcases Nat.lt_or_ge d 1226 with h1226 | h1226
  · exact block_1201_1225 d hlo (Nat.lt_succ_iff.mp h1226) h0
  rcases Nat.lt_or_ge d 1251 with h1251 | h1251
  · exact block_1226_1250 d h1226 (Nat.lt_succ_iff.mp h1251) h0
  rcases Nat.lt_or_ge d 1276 with h1276 | h1276
  · exact block_1251_1275 d h1251 (Nat.lt_succ_iff.mp h1276) h0
  rcases Nat.lt_or_ge d 1301 with h1301 | h1301
  · exact block_1276_1300 d h1276 (Nat.lt_succ_iff.mp h1301) h0
  rcases Nat.lt_or_ge d 1326 with h1326 | h1326
  · exact block_1301_1325 d h1301 (Nat.lt_succ_iff.mp h1326) h0
  exact block_1326_1350 d h1326 hN h0

def H1 : Prop := ∀ d : ℕ, 1200 < d → d ≤ 1350 → Even d → ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime

def H2 : Prop := ∀ d : ℕ, 1350 < d → Even d → ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime

theorem H1_holds : H1 := by
  intro d hlo hhi h0
  have hl : 1201 ≤ d := by omega
  exact of_range d hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a263977_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 d hlo a0
  by_cases hle : d ≤ 1350
  · exact h1 d hlo hle a0
  · exact h2 d (by omega) a0

end OMA.R_oeis_a263977_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
