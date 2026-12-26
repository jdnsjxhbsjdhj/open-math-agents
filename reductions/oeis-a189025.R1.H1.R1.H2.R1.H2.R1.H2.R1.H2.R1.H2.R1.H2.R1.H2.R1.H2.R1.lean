import OMAReductions.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a189025.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1353 (cases in [1204, 1353]). -/

namespace OMA.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1204 (he : Even 1204) : ∃ p : ℕ, p.Prime ∧ p ≤ 1204 ∧ (1204 - p) ^ 2 < 4 * 1204 :=
  ⟨1201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 (he : Even 1205) : ∃ p : ℕ, p.Prime ∧ p ≤ 1205 ∧ (1205 - p) ^ 2 < 4 * 1205 :=
  by exact absurd he (by decide)
private theorem exists_1206 (he : Even 1206) : ∃ p : ℕ, p.Prime ∧ p ≤ 1206 ∧ (1206 - p) ^ 2 < 4 * 1206 :=
  ⟨1201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 (he : Even 1207) : ∃ p : ℕ, p.Prime ∧ p ≤ 1207 ∧ (1207 - p) ^ 2 < 4 * 1207 :=
  by exact absurd he (by decide)
private theorem exists_1208 (he : Even 1208) : ∃ p : ℕ, p.Prime ∧ p ≤ 1208 ∧ (1208 - p) ^ 2 < 4 * 1208 :=
  ⟨1201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 (he : Even 1209) : ∃ p : ℕ, p.Prime ∧ p ≤ 1209 ∧ (1209 - p) ^ 2 < 4 * 1209 :=
  by exact absurd he (by decide)
private theorem exists_1210 (he : Even 1210) : ∃ p : ℕ, p.Prime ∧ p ≤ 1210 ∧ (1210 - p) ^ 2 < 4 * 1210 :=
  ⟨1201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 (he : Even 1211) : ∃ p : ℕ, p.Prime ∧ p ≤ 1211 ∧ (1211 - p) ^ 2 < 4 * 1211 :=
  by exact absurd he (by decide)
private theorem exists_1212 (he : Even 1212) : ∃ p : ℕ, p.Prime ∧ p ≤ 1212 ∧ (1212 - p) ^ 2 < 4 * 1212 :=
  ⟨1201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 (he : Even 1213) : ∃ p : ℕ, p.Prime ∧ p ≤ 1213 ∧ (1213 - p) ^ 2 < 4 * 1213 :=
  by exact absurd he (by decide)
private theorem exists_1214 (he : Even 1214) : ∃ p : ℕ, p.Prime ∧ p ≤ 1214 ∧ (1214 - p) ^ 2 < 4 * 1214 :=
  ⟨1213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 (he : Even 1215) : ∃ p : ℕ, p.Prime ∧ p ≤ 1215 ∧ (1215 - p) ^ 2 < 4 * 1215 :=
  by exact absurd he (by decide)
private theorem exists_1216 (he : Even 1216) : ∃ p : ℕ, p.Prime ∧ p ≤ 1216 ∧ (1216 - p) ^ 2 < 4 * 1216 :=
  ⟨1213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 (he : Even 1217) : ∃ p : ℕ, p.Prime ∧ p ≤ 1217 ∧ (1217 - p) ^ 2 < 4 * 1217 :=
  by exact absurd he (by decide)
private theorem exists_1218 (he : Even 1218) : ∃ p : ℕ, p.Prime ∧ p ≤ 1218 ∧ (1218 - p) ^ 2 < 4 * 1218 :=
  ⟨1217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 (he : Even 1219) : ∃ p : ℕ, p.Prime ∧ p ≤ 1219 ∧ (1219 - p) ^ 2 < 4 * 1219 :=
  by exact absurd he (by decide)
private theorem exists_1220 (he : Even 1220) : ∃ p : ℕ, p.Prime ∧ p ≤ 1220 ∧ (1220 - p) ^ 2 < 4 * 1220 :=
  ⟨1217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 (he : Even 1221) : ∃ p : ℕ, p.Prime ∧ p ≤ 1221 ∧ (1221 - p) ^ 2 < 4 * 1221 :=
  by exact absurd he (by decide)
private theorem exists_1222 (he : Even 1222) : ∃ p : ℕ, p.Prime ∧ p ≤ 1222 ∧ (1222 - p) ^ 2 < 4 * 1222 :=
  ⟨1217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 (he : Even 1223) : ∃ p : ℕ, p.Prime ∧ p ≤ 1223 ∧ (1223 - p) ^ 2 < 4 * 1223 :=
  by exact absurd he (by decide)
private theorem exists_1224 (he : Even 1224) : ∃ p : ℕ, p.Prime ∧ p ≤ 1224 ∧ (1224 - p) ^ 2 < 4 * 1224 :=
  ⟨1223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 (he : Even 1225) : ∃ p : ℕ, p.Prime ∧ p ≤ 1225 ∧ (1225 - p) ^ 2 < 4 * 1225 :=
  by exact absurd he (by decide)
private theorem exists_1226 (he : Even 1226) : ∃ p : ℕ, p.Prime ∧ p ≤ 1226 ∧ (1226 - p) ^ 2 < 4 * 1226 :=
  ⟨1223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 (he : Even 1227) : ∃ p : ℕ, p.Prime ∧ p ≤ 1227 ∧ (1227 - p) ^ 2 < 4 * 1227 :=
  by exact absurd he (by decide)
private theorem exists_1228 (he : Even 1228) : ∃ p : ℕ, p.Prime ∧ p ≤ 1228 ∧ (1228 - p) ^ 2 < 4 * 1228 :=
  ⟨1223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 (he : Even 1229) : ∃ p : ℕ, p.Prime ∧ p ≤ 1229 ∧ (1229 - p) ^ 2 < 4 * 1229 :=
  by exact absurd he (by decide)
private theorem exists_1230 (he : Even 1230) : ∃ p : ℕ, p.Prime ∧ p ≤ 1230 ∧ (1230 - p) ^ 2 < 4 * 1230 :=
  ⟨1229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 (he : Even 1231) : ∃ p : ℕ, p.Prime ∧ p ≤ 1231 ∧ (1231 - p) ^ 2 < 4 * 1231 :=
  by exact absurd he (by decide)
private theorem exists_1232 (he : Even 1232) : ∃ p : ℕ, p.Prime ∧ p ≤ 1232 ∧ (1232 - p) ^ 2 < 4 * 1232 :=
  ⟨1231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 (he : Even 1233) : ∃ p : ℕ, p.Prime ∧ p ≤ 1233 ∧ (1233 - p) ^ 2 < 4 * 1233 :=
  by exact absurd he (by decide)
private theorem exists_1234 (he : Even 1234) : ∃ p : ℕ, p.Prime ∧ p ≤ 1234 ∧ (1234 - p) ^ 2 < 4 * 1234 :=
  ⟨1231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 (he : Even 1235) : ∃ p : ℕ, p.Prime ∧ p ≤ 1235 ∧ (1235 - p) ^ 2 < 4 * 1235 :=
  by exact absurd he (by decide)
private theorem exists_1236 (he : Even 1236) : ∃ p : ℕ, p.Prime ∧ p ≤ 1236 ∧ (1236 - p) ^ 2 < 4 * 1236 :=
  ⟨1231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 (he : Even 1237) : ∃ p : ℕ, p.Prime ∧ p ≤ 1237 ∧ (1237 - p) ^ 2 < 4 * 1237 :=
  by exact absurd he (by decide)
private theorem exists_1238 (he : Even 1238) : ∃ p : ℕ, p.Prime ∧ p ≤ 1238 ∧ (1238 - p) ^ 2 < 4 * 1238 :=
  ⟨1237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 (he : Even 1239) : ∃ p : ℕ, p.Prime ∧ p ≤ 1239 ∧ (1239 - p) ^ 2 < 4 * 1239 :=
  by exact absurd he (by decide)
private theorem exists_1240 (he : Even 1240) : ∃ p : ℕ, p.Prime ∧ p ≤ 1240 ∧ (1240 - p) ^ 2 < 4 * 1240 :=
  ⟨1237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 (he : Even 1241) : ∃ p : ℕ, p.Prime ∧ p ≤ 1241 ∧ (1241 - p) ^ 2 < 4 * 1241 :=
  by exact absurd he (by decide)
private theorem exists_1242 (he : Even 1242) : ∃ p : ℕ, p.Prime ∧ p ≤ 1242 ∧ (1242 - p) ^ 2 < 4 * 1242 :=
  ⟨1237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 (he : Even 1243) : ∃ p : ℕ, p.Prime ∧ p ≤ 1243 ∧ (1243 - p) ^ 2 < 4 * 1243 :=
  by exact absurd he (by decide)
private theorem exists_1244 (he : Even 1244) : ∃ p : ℕ, p.Prime ∧ p ≤ 1244 ∧ (1244 - p) ^ 2 < 4 * 1244 :=
  ⟨1237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 (he : Even 1245) : ∃ p : ℕ, p.Prime ∧ p ≤ 1245 ∧ (1245 - p) ^ 2 < 4 * 1245 :=
  by exact absurd he (by decide)
private theorem exists_1246 (he : Even 1246) : ∃ p : ℕ, p.Prime ∧ p ≤ 1246 ∧ (1246 - p) ^ 2 < 4 * 1246 :=
  ⟨1237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 (he : Even 1247) : ∃ p : ℕ, p.Prime ∧ p ≤ 1247 ∧ (1247 - p) ^ 2 < 4 * 1247 :=
  by exact absurd he (by decide)
private theorem exists_1248 (he : Even 1248) : ∃ p : ℕ, p.Prime ∧ p ≤ 1248 ∧ (1248 - p) ^ 2 < 4 * 1248 :=
  ⟨1237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 (he : Even 1249) : ∃ p : ℕ, p.Prime ∧ p ≤ 1249 ∧ (1249 - p) ^ 2 < 4 * 1249 :=
  by exact absurd he (by decide)
private theorem exists_1250 (he : Even 1250) : ∃ p : ℕ, p.Prime ∧ p ≤ 1250 ∧ (1250 - p) ^ 2 < 4 * 1250 :=
  ⟨1249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 (he : Even 1251) : ∃ p : ℕ, p.Prime ∧ p ≤ 1251 ∧ (1251 - p) ^ 2 < 4 * 1251 :=
  by exact absurd he (by decide)
private theorem exists_1252 (he : Even 1252) : ∃ p : ℕ, p.Prime ∧ p ≤ 1252 ∧ (1252 - p) ^ 2 < 4 * 1252 :=
  ⟨1249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 (he : Even 1253) : ∃ p : ℕ, p.Prime ∧ p ≤ 1253 ∧ (1253 - p) ^ 2 < 4 * 1253 :=
  by exact absurd he (by decide)
private theorem exists_1254 (he : Even 1254) : ∃ p : ℕ, p.Prime ∧ p ≤ 1254 ∧ (1254 - p) ^ 2 < 4 * 1254 :=
  ⟨1249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 (he : Even 1255) : ∃ p : ℕ, p.Prime ∧ p ≤ 1255 ∧ (1255 - p) ^ 2 < 4 * 1255 :=
  by exact absurd he (by decide)
private theorem exists_1256 (he : Even 1256) : ∃ p : ℕ, p.Prime ∧ p ≤ 1256 ∧ (1256 - p) ^ 2 < 4 * 1256 :=
  ⟨1249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 (he : Even 1257) : ∃ p : ℕ, p.Prime ∧ p ≤ 1257 ∧ (1257 - p) ^ 2 < 4 * 1257 :=
  by exact absurd he (by decide)
private theorem exists_1258 (he : Even 1258) : ∃ p : ℕ, p.Prime ∧ p ≤ 1258 ∧ (1258 - p) ^ 2 < 4 * 1258 :=
  ⟨1249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 (he : Even 1259) : ∃ p : ℕ, p.Prime ∧ p ≤ 1259 ∧ (1259 - p) ^ 2 < 4 * 1259 :=
  by exact absurd he (by decide)
private theorem exists_1260 (he : Even 1260) : ∃ p : ℕ, p.Prime ∧ p ≤ 1260 ∧ (1260 - p) ^ 2 < 4 * 1260 :=
  ⟨1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 (he : Even 1261) : ∃ p : ℕ, p.Prime ∧ p ≤ 1261 ∧ (1261 - p) ^ 2 < 4 * 1261 :=
  by exact absurd he (by decide)
private theorem exists_1262 (he : Even 1262) : ∃ p : ℕ, p.Prime ∧ p ≤ 1262 ∧ (1262 - p) ^ 2 < 4 * 1262 :=
  ⟨1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 (he : Even 1263) : ∃ p : ℕ, p.Prime ∧ p ≤ 1263 ∧ (1263 - p) ^ 2 < 4 * 1263 :=
  by exact absurd he (by decide)
private theorem exists_1264 (he : Even 1264) : ∃ p : ℕ, p.Prime ∧ p ≤ 1264 ∧ (1264 - p) ^ 2 < 4 * 1264 :=
  ⟨1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 (he : Even 1265) : ∃ p : ℕ, p.Prime ∧ p ≤ 1265 ∧ (1265 - p) ^ 2 < 4 * 1265 :=
  by exact absurd he (by decide)
private theorem exists_1266 (he : Even 1266) : ∃ p : ℕ, p.Prime ∧ p ≤ 1266 ∧ (1266 - p) ^ 2 < 4 * 1266 :=
  ⟨1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 (he : Even 1267) : ∃ p : ℕ, p.Prime ∧ p ≤ 1267 ∧ (1267 - p) ^ 2 < 4 * 1267 :=
  by exact absurd he (by decide)
private theorem exists_1268 (he : Even 1268) : ∃ p : ℕ, p.Prime ∧ p ≤ 1268 ∧ (1268 - p) ^ 2 < 4 * 1268 :=
  ⟨1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 (he : Even 1269) : ∃ p : ℕ, p.Prime ∧ p ≤ 1269 ∧ (1269 - p) ^ 2 < 4 * 1269 :=
  by exact absurd he (by decide)
private theorem exists_1270 (he : Even 1270) : ∃ p : ℕ, p.Prime ∧ p ≤ 1270 ∧ (1270 - p) ^ 2 < 4 * 1270 :=
  ⟨1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 (he : Even 1271) : ∃ p : ℕ, p.Prime ∧ p ≤ 1271 ∧ (1271 - p) ^ 2 < 4 * 1271 :=
  by exact absurd he (by decide)
private theorem exists_1272 (he : Even 1272) : ∃ p : ℕ, p.Prime ∧ p ≤ 1272 ∧ (1272 - p) ^ 2 < 4 * 1272 :=
  ⟨1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 (he : Even 1273) : ∃ p : ℕ, p.Prime ∧ p ≤ 1273 ∧ (1273 - p) ^ 2 < 4 * 1273 :=
  by exact absurd he (by decide)
private theorem exists_1274 (he : Even 1274) : ∃ p : ℕ, p.Prime ∧ p ≤ 1274 ∧ (1274 - p) ^ 2 < 4 * 1274 :=
  ⟨1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 (he : Even 1275) : ∃ p : ℕ, p.Prime ∧ p ≤ 1275 ∧ (1275 - p) ^ 2 < 4 * 1275 :=
  by exact absurd he (by decide)
private theorem exists_1276 (he : Even 1276) : ∃ p : ℕ, p.Prime ∧ p ≤ 1276 ∧ (1276 - p) ^ 2 < 4 * 1276 :=
  ⟨1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 (he : Even 1277) : ∃ p : ℕ, p.Prime ∧ p ≤ 1277 ∧ (1277 - p) ^ 2 < 4 * 1277 :=
  by exact absurd he (by decide)
private theorem exists_1278 (he : Even 1278) : ∃ p : ℕ, p.Prime ∧ p ≤ 1278 ∧ (1278 - p) ^ 2 < 4 * 1278 :=
  ⟨1277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 (he : Even 1279) : ∃ p : ℕ, p.Prime ∧ p ≤ 1279 ∧ (1279 - p) ^ 2 < 4 * 1279 :=
  by exact absurd he (by decide)
private theorem exists_1280 (he : Even 1280) : ∃ p : ℕ, p.Prime ∧ p ≤ 1280 ∧ (1280 - p) ^ 2 < 4 * 1280 :=
  ⟨1279, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 (he : Even 1281) : ∃ p : ℕ, p.Prime ∧ p ≤ 1281 ∧ (1281 - p) ^ 2 < 4 * 1281 :=
  by exact absurd he (by decide)
private theorem exists_1282 (he : Even 1282) : ∃ p : ℕ, p.Prime ∧ p ≤ 1282 ∧ (1282 - p) ^ 2 < 4 * 1282 :=
  ⟨1279, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 (he : Even 1283) : ∃ p : ℕ, p.Prime ∧ p ≤ 1283 ∧ (1283 - p) ^ 2 < 4 * 1283 :=
  by exact absurd he (by decide)
private theorem exists_1284 (he : Even 1284) : ∃ p : ℕ, p.Prime ∧ p ≤ 1284 ∧ (1284 - p) ^ 2 < 4 * 1284 :=
  ⟨1283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 (he : Even 1285) : ∃ p : ℕ, p.Prime ∧ p ≤ 1285 ∧ (1285 - p) ^ 2 < 4 * 1285 :=
  by exact absurd he (by decide)
private theorem exists_1286 (he : Even 1286) : ∃ p : ℕ, p.Prime ∧ p ≤ 1286 ∧ (1286 - p) ^ 2 < 4 * 1286 :=
  ⟨1283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 (he : Even 1287) : ∃ p : ℕ, p.Prime ∧ p ≤ 1287 ∧ (1287 - p) ^ 2 < 4 * 1287 :=
  by exact absurd he (by decide)
private theorem exists_1288 (he : Even 1288) : ∃ p : ℕ, p.Prime ∧ p ≤ 1288 ∧ (1288 - p) ^ 2 < 4 * 1288 :=
  ⟨1283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 (he : Even 1289) : ∃ p : ℕ, p.Prime ∧ p ≤ 1289 ∧ (1289 - p) ^ 2 < 4 * 1289 :=
  by exact absurd he (by decide)
private theorem exists_1290 (he : Even 1290) : ∃ p : ℕ, p.Prime ∧ p ≤ 1290 ∧ (1290 - p) ^ 2 < 4 * 1290 :=
  ⟨1289, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 (he : Even 1291) : ∃ p : ℕ, p.Prime ∧ p ≤ 1291 ∧ (1291 - p) ^ 2 < 4 * 1291 :=
  by exact absurd he (by decide)
private theorem exists_1292 (he : Even 1292) : ∃ p : ℕ, p.Prime ∧ p ≤ 1292 ∧ (1292 - p) ^ 2 < 4 * 1292 :=
  ⟨1291, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 (he : Even 1293) : ∃ p : ℕ, p.Prime ∧ p ≤ 1293 ∧ (1293 - p) ^ 2 < 4 * 1293 :=
  by exact absurd he (by decide)
private theorem exists_1294 (he : Even 1294) : ∃ p : ℕ, p.Prime ∧ p ≤ 1294 ∧ (1294 - p) ^ 2 < 4 * 1294 :=
  ⟨1291, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 (he : Even 1295) : ∃ p : ℕ, p.Prime ∧ p ≤ 1295 ∧ (1295 - p) ^ 2 < 4 * 1295 :=
  by exact absurd he (by decide)
private theorem exists_1296 (he : Even 1296) : ∃ p : ℕ, p.Prime ∧ p ≤ 1296 ∧ (1296 - p) ^ 2 < 4 * 1296 :=
  ⟨1291, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 (he : Even 1297) : ∃ p : ℕ, p.Prime ∧ p ≤ 1297 ∧ (1297 - p) ^ 2 < 4 * 1297 :=
  by exact absurd he (by decide)
private theorem exists_1298 (he : Even 1298) : ∃ p : ℕ, p.Prime ∧ p ≤ 1298 ∧ (1298 - p) ^ 2 < 4 * 1298 :=
  ⟨1297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 (he : Even 1299) : ∃ p : ℕ, p.Prime ∧ p ≤ 1299 ∧ (1299 - p) ^ 2 < 4 * 1299 :=
  by exact absurd he (by decide)
private theorem exists_1300 (he : Even 1300) : ∃ p : ℕ, p.Prime ∧ p ≤ 1300 ∧ (1300 - p) ^ 2 < 4 * 1300 :=
  ⟨1297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1301 (he : Even 1301) : ∃ p : ℕ, p.Prime ∧ p ≤ 1301 ∧ (1301 - p) ^ 2 < 4 * 1301 :=
  by exact absurd he (by decide)
private theorem exists_1302 (he : Even 1302) : ∃ p : ℕ, p.Prime ∧ p ≤ 1302 ∧ (1302 - p) ^ 2 < 4 * 1302 :=
  ⟨1301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 (he : Even 1303) : ∃ p : ℕ, p.Prime ∧ p ≤ 1303 ∧ (1303 - p) ^ 2 < 4 * 1303 :=
  by exact absurd he (by decide)
private theorem exists_1304 (he : Even 1304) : ∃ p : ℕ, p.Prime ∧ p ≤ 1304 ∧ (1304 - p) ^ 2 < 4 * 1304 :=
  ⟨1303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 (he : Even 1305) : ∃ p : ℕ, p.Prime ∧ p ≤ 1305 ∧ (1305 - p) ^ 2 < 4 * 1305 :=
  by exact absurd he (by decide)
private theorem exists_1306 (he : Even 1306) : ∃ p : ℕ, p.Prime ∧ p ≤ 1306 ∧ (1306 - p) ^ 2 < 4 * 1306 :=
  ⟨1303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1307 (he : Even 1307) : ∃ p : ℕ, p.Prime ∧ p ≤ 1307 ∧ (1307 - p) ^ 2 < 4 * 1307 :=
  by exact absurd he (by decide)
private theorem exists_1308 (he : Even 1308) : ∃ p : ℕ, p.Prime ∧ p ≤ 1308 ∧ (1308 - p) ^ 2 < 4 * 1308 :=
  ⟨1307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 (he : Even 1309) : ∃ p : ℕ, p.Prime ∧ p ≤ 1309 ∧ (1309 - p) ^ 2 < 4 * 1309 :=
  by exact absurd he (by decide)
private theorem exists_1310 (he : Even 1310) : ∃ p : ℕ, p.Prime ∧ p ≤ 1310 ∧ (1310 - p) ^ 2 < 4 * 1310 :=
  ⟨1307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1311 (he : Even 1311) : ∃ p : ℕ, p.Prime ∧ p ≤ 1311 ∧ (1311 - p) ^ 2 < 4 * 1311 :=
  by exact absurd he (by decide)
private theorem exists_1312 (he : Even 1312) : ∃ p : ℕ, p.Prime ∧ p ≤ 1312 ∧ (1312 - p) ^ 2 < 4 * 1312 :=
  ⟨1307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 (he : Even 1313) : ∃ p : ℕ, p.Prime ∧ p ≤ 1313 ∧ (1313 - p) ^ 2 < 4 * 1313 :=
  by exact absurd he (by decide)
private theorem exists_1314 (he : Even 1314) : ∃ p : ℕ, p.Prime ∧ p ≤ 1314 ∧ (1314 - p) ^ 2 < 4 * 1314 :=
  ⟨1307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1315 (he : Even 1315) : ∃ p : ℕ, p.Prime ∧ p ≤ 1315 ∧ (1315 - p) ^ 2 < 4 * 1315 :=
  by exact absurd he (by decide)
private theorem exists_1316 (he : Even 1316) : ∃ p : ℕ, p.Prime ∧ p ≤ 1316 ∧ (1316 - p) ^ 2 < 4 * 1316 :=
  ⟨1307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 (he : Even 1317) : ∃ p : ℕ, p.Prime ∧ p ≤ 1317 ∧ (1317 - p) ^ 2 < 4 * 1317 :=
  by exact absurd he (by decide)
private theorem exists_1318 (he : Even 1318) : ∃ p : ℕ, p.Prime ∧ p ≤ 1318 ∧ (1318 - p) ^ 2 < 4 * 1318 :=
  ⟨1307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 (he : Even 1319) : ∃ p : ℕ, p.Prime ∧ p ≤ 1319 ∧ (1319 - p) ^ 2 < 4 * 1319 :=
  by exact absurd he (by decide)
private theorem exists_1320 (he : Even 1320) : ∃ p : ℕ, p.Prime ∧ p ≤ 1320 ∧ (1320 - p) ^ 2 < 4 * 1320 :=
  ⟨1319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1321 (he : Even 1321) : ∃ p : ℕ, p.Prime ∧ p ≤ 1321 ∧ (1321 - p) ^ 2 < 4 * 1321 :=
  by exact absurd he (by decide)
private theorem exists_1322 (he : Even 1322) : ∃ p : ℕ, p.Prime ∧ p ≤ 1322 ∧ (1322 - p) ^ 2 < 4 * 1322 :=
  ⟨1321, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1323 (he : Even 1323) : ∃ p : ℕ, p.Prime ∧ p ≤ 1323 ∧ (1323 - p) ^ 2 < 4 * 1323 :=
  by exact absurd he (by decide)
private theorem exists_1324 (he : Even 1324) : ∃ p : ℕ, p.Prime ∧ p ≤ 1324 ∧ (1324 - p) ^ 2 < 4 * 1324 :=
  ⟨1321, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1325 (he : Even 1325) : ∃ p : ℕ, p.Prime ∧ p ≤ 1325 ∧ (1325 - p) ^ 2 < 4 * 1325 :=
  by exact absurd he (by decide)
private theorem exists_1326 (he : Even 1326) : ∃ p : ℕ, p.Prime ∧ p ≤ 1326 ∧ (1326 - p) ^ 2 < 4 * 1326 :=
  ⟨1321, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1327 (he : Even 1327) : ∃ p : ℕ, p.Prime ∧ p ≤ 1327 ∧ (1327 - p) ^ 2 < 4 * 1327 :=
  by exact absurd he (by decide)
private theorem exists_1328 (he : Even 1328) : ∃ p : ℕ, p.Prime ∧ p ≤ 1328 ∧ (1328 - p) ^ 2 < 4 * 1328 :=
  ⟨1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1329 (he : Even 1329) : ∃ p : ℕ, p.Prime ∧ p ≤ 1329 ∧ (1329 - p) ^ 2 < 4 * 1329 :=
  by exact absurd he (by decide)
private theorem exists_1330 (he : Even 1330) : ∃ p : ℕ, p.Prime ∧ p ≤ 1330 ∧ (1330 - p) ^ 2 < 4 * 1330 :=
  ⟨1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1331 (he : Even 1331) : ∃ p : ℕ, p.Prime ∧ p ≤ 1331 ∧ (1331 - p) ^ 2 < 4 * 1331 :=
  by exact absurd he (by decide)
private theorem exists_1332 (he : Even 1332) : ∃ p : ℕ, p.Prime ∧ p ≤ 1332 ∧ (1332 - p) ^ 2 < 4 * 1332 :=
  ⟨1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1333 (he : Even 1333) : ∃ p : ℕ, p.Prime ∧ p ≤ 1333 ∧ (1333 - p) ^ 2 < 4 * 1333 :=
  by exact absurd he (by decide)
private theorem exists_1334 (he : Even 1334) : ∃ p : ℕ, p.Prime ∧ p ≤ 1334 ∧ (1334 - p) ^ 2 < 4 * 1334 :=
  ⟨1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1335 (he : Even 1335) : ∃ p : ℕ, p.Prime ∧ p ≤ 1335 ∧ (1335 - p) ^ 2 < 4 * 1335 :=
  by exact absurd he (by decide)
private theorem exists_1336 (he : Even 1336) : ∃ p : ℕ, p.Prime ∧ p ≤ 1336 ∧ (1336 - p) ^ 2 < 4 * 1336 :=
  ⟨1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1337 (he : Even 1337) : ∃ p : ℕ, p.Prime ∧ p ≤ 1337 ∧ (1337 - p) ^ 2 < 4 * 1337 :=
  by exact absurd he (by decide)
private theorem exists_1338 (he : Even 1338) : ∃ p : ℕ, p.Prime ∧ p ≤ 1338 ∧ (1338 - p) ^ 2 < 4 * 1338 :=
  ⟨1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1339 (he : Even 1339) : ∃ p : ℕ, p.Prime ∧ p ≤ 1339 ∧ (1339 - p) ^ 2 < 4 * 1339 :=
  by exact absurd he (by decide)
private theorem exists_1340 (he : Even 1340) : ∃ p : ℕ, p.Prime ∧ p ≤ 1340 ∧ (1340 - p) ^ 2 < 4 * 1340 :=
  ⟨1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1341 (he : Even 1341) : ∃ p : ℕ, p.Prime ∧ p ≤ 1341 ∧ (1341 - p) ^ 2 < 4 * 1341 :=
  by exact absurd he (by decide)
private theorem exists_1342 (he : Even 1342) : ∃ p : ℕ, p.Prime ∧ p ≤ 1342 ∧ (1342 - p) ^ 2 < 4 * 1342 :=
  ⟨1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1343 (he : Even 1343) : ∃ p : ℕ, p.Prime ∧ p ≤ 1343 ∧ (1343 - p) ^ 2 < 4 * 1343 :=
  by exact absurd he (by decide)
private theorem exists_1344 (he : Even 1344) : ∃ p : ℕ, p.Prime ∧ p ≤ 1344 ∧ (1344 - p) ^ 2 < 4 * 1344 :=
  ⟨1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 (he : Even 1345) : ∃ p : ℕ, p.Prime ∧ p ≤ 1345 ∧ (1345 - p) ^ 2 < 4 * 1345 :=
  by exact absurd he (by decide)
private theorem exists_1346 (he : Even 1346) : ∃ p : ℕ, p.Prime ∧ p ≤ 1346 ∧ (1346 - p) ^ 2 < 4 * 1346 :=
  ⟨1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1347 (he : Even 1347) : ∃ p : ℕ, p.Prime ∧ p ≤ 1347 ∧ (1347 - p) ^ 2 < 4 * 1347 :=
  by exact absurd he (by decide)
private theorem exists_1348 (he : Even 1348) : ∃ p : ℕ, p.Prime ∧ p ≤ 1348 ∧ (1348 - p) ^ 2 < 4 * 1348 :=
  ⟨1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1349 (he : Even 1349) : ∃ p : ℕ, p.Prime ∧ p ≤ 1349 ∧ (1349 - p) ^ 2 < 4 * 1349 :=
  by exact absurd he (by decide)
private theorem exists_1350 (he : Even 1350) : ∃ p : ℕ, p.Prime ∧ p ≤ 1350 ∧ (1350 - p) ^ 2 < 4 * 1350 :=
  ⟨1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1351 (he : Even 1351) : ∃ p : ℕ, p.Prime ∧ p ≤ 1351 ∧ (1351 - p) ^ 2 < 4 * 1351 :=
  by exact absurd he (by decide)
private theorem exists_1352 (he : Even 1352) : ∃ p : ℕ, p.Prime ∧ p ≤ 1352 ∧ (1352 - p) ^ 2 < 4 * 1352 :=
  ⟨1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1353 (he : Even 1353) : ∃ p : ℕ, p.Prime ∧ p ≤ 1353 ∧ (1353 - p) ^ 2 < 4 * 1353 :=
  by exact absurd he (by decide)

private theorem block_1204_1228 (n : ℕ) (hlo : 1204 ≤ n) (hhi : n ≤ 1228) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_1226 h0
  · exact exists_1227 h0
  · exact exists_1228 h0
private theorem block_1229_1253 (n : ℕ) (hlo : 1229 ≤ n) (hhi : n ≤ 1253) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_1251 h0
  · exact exists_1252 h0
  · exact exists_1253 h0
private theorem block_1254_1278 (n : ℕ) (hlo : 1254 ≤ n) (hhi : n ≤ 1278) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_1276 h0
  · exact exists_1277 h0
  · exact exists_1278 h0
private theorem block_1279_1303 (n : ℕ) (hlo : 1279 ≤ n) (hhi : n ≤ 1303) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_1301 h0
  · exact exists_1302 h0
  · exact exists_1303 h0
private theorem block_1304_1328 (n : ℕ) (hlo : 1304 ≤ n) (hhi : n ≤ 1328) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_1326 h0
  · exact exists_1327 h0
  · exact exists_1328 h0
private theorem block_1329_1353 (n : ℕ) (hlo : 1329 ≤ n) (hhi : n ≤ 1353) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_1351 h0
  · exact exists_1352 h0
  · exact exists_1353 h0

private theorem of_range (n : ℕ) (hlo : 1204 ≤ n) (hN : n ≤ 1353) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  rcases Nat.lt_or_ge n 1229 with h1229 | h1229
  · exact block_1204_1228 n hlo (Nat.lt_succ_iff.mp h1229) h0
  rcases Nat.lt_or_ge n 1254 with h1254 | h1254
  · exact block_1229_1253 n h1229 (Nat.lt_succ_iff.mp h1254) h0
  rcases Nat.lt_or_ge n 1279 with h1279 | h1279
  · exact block_1254_1278 n h1254 (Nat.lt_succ_iff.mp h1279) h0
  rcases Nat.lt_or_ge n 1304 with h1304 | h1304
  · exact block_1279_1303 n h1279 (Nat.lt_succ_iff.mp h1304) h0
  rcases Nat.lt_or_ge n 1329 with h1329 | h1329
  · exact block_1304_1328 n h1304 (Nat.lt_succ_iff.mp h1329) h0
  exact block_1329_1353 n h1329 hN h0

def H1 : Prop := ∀ n : ℕ, 1203 < n → n ≤ 1353 → Even n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n

def H2 : Prop := ∀ n : ℕ, 1353 < n → Even n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1204 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1353
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
