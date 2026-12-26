import OMAReductions.R_oeis_a353313_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a353313.R1.H1.R1.H2.R1.H2.R1.H2.R1 at n = 1387 (cases in [1238, 1387]). -/

namespace OMA.R_oeis_a353313_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_1238 (hr : 1238 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1238 ∧ step^[p] (step^[t] 1238) = step^[t] 1238 :=
  absurd hr (by decide)
private theorem exists_1239 (hr : 1239 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1239 ∧ step^[p] (step^[t] 1239) = step^[t] 1239 :=
  absurd hr (by decide)
private theorem exists_1240 (hr : 1240 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1240 ∧ step^[p] (step^[t] 1240) = step^[t] 1240 :=
  absurd hr (by decide)
private theorem exists_1241 (hr : 1241 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1241 ∧ step^[p] (step^[t] 1241) = step^[t] 1241 :=
  absurd hr (by decide)
private theorem exists_1242 (hr : 1242 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1242 ∧ step^[p] (step^[t] 1242) = step^[t] 1242 :=
  absurd hr (by decide)
private theorem exists_1243 (hr : 1243 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1243 ∧ step^[p] (step^[t] 1243) = step^[t] 1243 :=
  absurd hr (by decide)
private theorem exists_1244 (hr : 1244 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1244 ∧ step^[p] (step^[t] 1244) = step^[t] 1244 :=
  absurd hr (by decide)
private theorem exists_1245 (hr : 1245 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1245 ∧ step^[p] (step^[t] 1245) = step^[t] 1245 :=
  absurd hr (by decide)
private theorem exists_1246 (hr : 1246 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1246 ∧ step^[p] (step^[t] 1246) = step^[t] 1246 :=
  absurd hr (by decide)
private theorem exists_1247 (hr : 1247 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1247 ∧ step^[p] (step^[t] 1247) = step^[t] 1247 :=
  absurd hr (by decide)
private theorem exists_1248 (hr : 1248 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1248 ∧ step^[p] (step^[t] 1248) = step^[t] 1248 :=
  absurd hr (by decide)
private theorem exists_1249 (hr : 1249 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1249 ∧ step^[p] (step^[t] 1249) = step^[t] 1249 :=
  absurd hr (by decide)
private theorem exists_1250 (hr : 1250 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1250 ∧ step^[p] (step^[t] 1250) = step^[t] 1250 :=
  absurd hr (by decide)
private theorem exists_1251 (hr : 1251 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1251 ∧ step^[p] (step^[t] 1251) = step^[t] 1251 :=
  absurd hr (by decide)
private theorem exists_1252 (hr : 1252 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1252 ∧ step^[p] (step^[t] 1252) = step^[t] 1252 :=
  absurd hr (by decide)
private theorem exists_1253 (hr : 1253 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1253 ∧ step^[p] (step^[t] 1253) = step^[t] 1253 :=
  absurd hr (by decide)
private theorem exists_1254 (hr : 1254 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1254 ∧ step^[p] (step^[t] 1254) = step^[t] 1254 :=
  absurd hr (by decide)
private theorem exists_1255 (hr : 1255 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1255 ∧ step^[p] (step^[t] 1255) = step^[t] 1255 :=
  absurd hr (by decide)
private theorem exists_1256 (hr : 1256 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1256 ∧ step^[p] (step^[t] 1256) = step^[t] 1256 :=
  absurd hr (by decide)
private theorem exists_1257 (hr : 1257 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1257 ∧ step^[p] (step^[t] 1257) = step^[t] 1257 :=
  absurd hr (by decide)
private theorem exists_1258 (hr : 1258 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1258 ∧ step^[p] (step^[t] 1258) = step^[t] 1258 :=
  absurd hr (by decide)
private theorem exists_1259 (hr : 1259 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1259 ∧ step^[p] (step^[t] 1259) = step^[t] 1259 :=
  absurd hr (by decide)
private theorem exists_1260 (hr : 1260 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1260 ∧ step^[p] (step^[t] 1260) = step^[t] 1260 :=
  absurd hr (by decide)
private theorem exists_1261 (hr : 1261 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1261 ∧ step^[p] (step^[t] 1261) = step^[t] 1261 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1261 = 869) (by decide : step^[15] 869 = 2968)) (step_trans (by decide : step^[15] 2968 = 10129) (by decide : step^[12] 10129 = 60))) (by decide : step^[3] 60 = 60)
private theorem exists_1262 (hr : 1262 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1262 ∧ step^[p] (step^[t] 1262) = step^[t] 1262 :=
  absurd hr (by decide)
private theorem exists_1263 (hr : 1263 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1263 ∧ step^[p] (step^[t] 1263) = step^[t] 1263 :=
  absurd hr (by decide)
private theorem exists_1264 (hr : 1264 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1264 ∧ step^[p] (step^[t] 1264) = step^[t] 1264 :=
  absurd hr (by decide)
private theorem exists_1265 (hr : 1265 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1265 ∧ step^[p] (step^[t] 1265) = step^[t] 1265 :=
  absurd hr (by decide)
private theorem exists_1266 (hr : 1266 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1266 ∧ step^[p] (step^[t] 1266) = step^[t] 1266 :=
  absurd hr (by decide)
private theorem exists_1267 (hr : 1267 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1267 ∧ step^[p] (step^[t] 1267) = step^[t] 1267 :=
  absurd hr (by decide)
private theorem exists_1268 (hr : 1268 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1268 ∧ step^[p] (step^[t] 1268) = step^[t] 1268 :=
  absurd hr (by decide)
private theorem exists_1269 (hr : 1269 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1269 ∧ step^[p] (step^[t] 1269) = step^[t] 1269 :=
  absurd hr (by decide)
private theorem exists_1270 (hr : 1270 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1270 ∧ step^[p] (step^[t] 1270) = step^[t] 1270 :=
  absurd hr (by decide)
private theorem exists_1271 (hr : 1271 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1271 ∧ step^[p] (step^[t] 1271) = step^[t] 1271 :=
  absurd hr (by decide)
private theorem exists_1272 (hr : 1272 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1272 ∧ step^[p] (step^[t] 1272) = step^[t] 1272 :=
  absurd hr (by decide)
private theorem exists_1273 (hr : 1273 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1273 ∧ step^[p] (step^[t] 1273) = step^[t] 1273 :=
  absurd hr (by decide)
private theorem exists_1274 (hr : 1274 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1274 ∧ step^[p] (step^[t] 1274) = step^[t] 1274 :=
  absurd hr (by decide)
private theorem exists_1275 (hr : 1275 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1275 ∧ step^[p] (step^[t] 1275) = step^[t] 1275 :=
  absurd hr (by decide)
private theorem exists_1276 (hr : 1276 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1276 ∧ step^[p] (step^[t] 1276) = step^[t] 1276 :=
  absurd hr (by decide)
private theorem exists_1277 (hr : 1277 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1277 ∧ step^[p] (step^[t] 1277) = step^[t] 1277 :=
  absurd hr (by decide)
private theorem exists_1278 (hr : 1278 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1278 ∧ step^[p] (step^[t] 1278) = step^[t] 1278 :=
  absurd hr (by decide)
private theorem exists_1279 (hr : 1279 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1279 ∧ step^[p] (step^[t] 1279) = step^[t] 1279 :=
  absurd hr (by decide)
private theorem exists_1280 (hr : 1280 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1280 ∧ step^[p] (step^[t] 1280) = step^[t] 1280 :=
  absurd hr (by decide)
private theorem exists_1281 (hr : 1281 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1281 ∧ step^[p] (step^[t] 1281) = step^[t] 1281 :=
  absurd hr (by decide)
private theorem exists_1282 (hr : 1282 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1282 ∧ step^[p] (step^[t] 1282) = step^[t] 1282 :=
  absurd hr (by decide)
private theorem exists_1283 (hr : 1283 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1283 ∧ step^[p] (step^[t] 1283) = step^[t] 1283 :=
  absurd hr (by decide)
private theorem exists_1284 (hr : 1284 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1284 ∧ step^[p] (step^[t] 1284) = step^[t] 1284 :=
  absurd hr (by decide)
private theorem exists_1285 (hr : 1285 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1285 ∧ step^[p] (step^[t] 1285) = step^[t] 1285 :=
  absurd hr (by decide)
private theorem exists_1286 (hr : 1286 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1286 ∧ step^[p] (step^[t] 1286) = step^[t] 1286 :=
  absurd hr (by decide)
private theorem exists_1287 (hr : 1287 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1287 ∧ step^[p] (step^[t] 1287) = step^[t] 1287 :=
  absurd hr (by decide)
private theorem exists_1288 (hr : 1288 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1288 ∧ step^[p] (step^[t] 1288) = step^[t] 1288 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1288 = 894) (by decide : step^[15] 894 = 129)) (step_trans (by decide : step^[15] 129 = 2419) (by decide : step^[15] 2419 = 8250))) (step_trans (by decide : step^[15] 8250 = 5628) (by decide : step^[10] 5628 = 60))) (by decide : step^[3] 60 = 60)
private theorem exists_1289 (hr : 1289 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1289 ∧ step^[p] (step^[t] 1289) = step^[t] 1289 :=
  absurd hr (by decide)
private theorem exists_1290 (hr : 1290 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1290 ∧ step^[p] (step^[t] 1290) = step^[t] 1290 :=
  absurd hr (by decide)
private theorem exists_1291 (hr : 1291 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1291 ∧ step^[p] (step^[t] 1291) = step^[t] 1291 :=
  absurd hr (by decide)
private theorem exists_1292 (hr : 1292 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1292 ∧ step^[p] (step^[t] 1292) = step^[t] 1292 :=
  absurd hr (by decide)
private theorem exists_1293 (hr : 1293 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1293 ∧ step^[p] (step^[t] 1293) = step^[t] 1293 :=
  absurd hr (by decide)
private theorem exists_1294 (hr : 1294 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1294 ∧ step^[p] (step^[t] 1294) = step^[t] 1294 :=
  absurd hr (by decide)
private theorem exists_1295 (hr : 1295 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1295 ∧ step^[p] (step^[t] 1295) = step^[t] 1295 :=
  absurd hr (by decide)
private theorem exists_1296 (hr : 1296 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1296 ∧ step^[p] (step^[t] 1296) = step^[t] 1296 :=
  absurd hr (by decide)
private theorem exists_1297 (hr : 1297 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1297 ∧ step^[p] (step^[t] 1297) = step^[t] 1297 :=
  absurd hr (by decide)
private theorem exists_1298 (hr : 1298 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1298 ∧ step^[p] (step^[t] 1298) = step^[t] 1298 :=
  absurd hr (by decide)
private theorem exists_1299 (hr : 1299 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1299 ∧ step^[p] (step^[t] 1299) = step^[t] 1299 :=
  absurd hr (by decide)
private theorem exists_1300 (hr : 1300 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1300 ∧ step^[p] (step^[t] 1300) = step^[t] 1300 :=
  absurd hr (by decide)
private theorem exists_1301 (hr : 1301 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1301 ∧ step^[p] (step^[t] 1301) = step^[t] 1301 :=
  absurd hr (by decide)
private theorem exists_1302 (hr : 1302 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1302 ∧ step^[p] (step^[t] 1302) = step^[t] 1302 :=
  absurd hr (by decide)
private theorem exists_1303 (hr : 1303 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1303 ∧ step^[p] (step^[t] 1303) = step^[t] 1303 :=
  absurd hr (by decide)
private theorem exists_1304 (hr : 1304 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1304 ∧ step^[p] (step^[t] 1304) = step^[t] 1304 :=
  absurd hr (by decide)
private theorem exists_1305 (hr : 1305 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1305 ∧ step^[p] (step^[t] 1305) = step^[t] 1305 :=
  absurd hr (by decide)
private theorem exists_1306 (hr : 1306 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1306 ∧ step^[p] (step^[t] 1306) = step^[t] 1306 :=
  absurd hr (by decide)
private theorem exists_1307 (hr : 1307 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1307 ∧ step^[p] (step^[t] 1307) = step^[t] 1307 :=
  absurd hr (by decide)
private theorem exists_1308 (hr : 1308 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1308 ∧ step^[p] (step^[t] 1308) = step^[t] 1308 :=
  absurd hr (by decide)
private theorem exists_1309 (hr : 1309 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1309 ∧ step^[p] (step^[t] 1309) = step^[t] 1309 :=
  absurd hr (by decide)
private theorem exists_1310 (hr : 1310 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1310 ∧ step^[p] (step^[t] 1310) = step^[t] 1310 :=
  absurd hr (by decide)
private theorem exists_1311 (hr : 1311 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1311 ∧ step^[p] (step^[t] 1311) = step^[t] 1311 :=
  absurd hr (by decide)
private theorem exists_1312 (hr : 1312 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1312 ∧ step^[p] (step^[t] 1312) = step^[t] 1312 :=
  absurd hr (by decide)
private theorem exists_1313 (hr : 1313 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1313 ∧ step^[p] (step^[t] 1313) = step^[t] 1313 :=
  absurd hr (by decide)
private theorem exists_1314 (hr : 1314 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1314 ∧ step^[p] (step^[t] 1314) = step^[t] 1314 :=
  absurd hr (by decide)
private theorem exists_1315 (hr : 1315 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1315 ∧ step^[p] (step^[t] 1315) = step^[t] 1315 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1315 = 112210) (by decide : step^[15] 112210 = 3060)) (step_trans (by decide : step^[15] 3060 = 10519) (by decide : step^[6] 10519 = 225519))) (step_trans (step_trans (step_trans (by decide : step^[15] 225519 = 153499) (by decide : step^[15] 153499 = 20934)) (step_trans (by decide : step^[15] 20934 = 34) (by decide : step^[15] 34 = 3165))) (step_trans (step_trans (by decide : step^[15] 3165 = 1349825) (by decide : step^[15] 1349825 = 36747)) (by decide : step^[13] 36747 = 225519)))
private theorem exists_1316 (hr : 1316 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1316 ∧ step^[p] (step^[t] 1316) = step^[t] 1316 :=
  absurd hr (by decide)
private theorem exists_1317 (hr : 1317 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1317 ∧ step^[p] (step^[t] 1317) = step^[t] 1317 :=
  absurd hr (by decide)
private theorem exists_1318 (hr : 1318 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1318 ∧ step^[p] (step^[t] 1318) = step^[t] 1318 :=
  absurd hr (by decide)
private theorem exists_1319 (hr : 1319 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1319 ∧ step^[p] (step^[t] 1319) = step^[t] 1319 :=
  absurd hr (by decide)
private theorem exists_1320 (hr : 1320 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1320 ∧ step^[p] (step^[t] 1320) = step^[t] 1320 :=
  absurd hr (by decide)
private theorem exists_1321 (hr : 1321 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1321 ∧ step^[p] (step^[t] 1321) = step^[t] 1321 :=
  absurd hr (by decide)
private theorem exists_1322 (hr : 1322 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1322 ∧ step^[p] (step^[t] 1322) = step^[t] 1322 :=
  absurd hr (by decide)
private theorem exists_1323 (hr : 1323 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1323 ∧ step^[p] (step^[t] 1323) = step^[t] 1323 :=
  absurd hr (by decide)
private theorem exists_1324 (hr : 1324 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1324 ∧ step^[p] (step^[t] 1324) = step^[t] 1324 :=
  absurd hr (by decide)
private theorem exists_1325 (hr : 1325 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1325 ∧ step^[p] (step^[t] 1325) = step^[t] 1325 :=
  absurd hr (by decide)
private theorem exists_1326 (hr : 1326 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1326 ∧ step^[p] (step^[t] 1326) = step^[t] 1326 :=
  absurd hr (by decide)
private theorem exists_1327 (hr : 1327 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1327 ∧ step^[p] (step^[t] 1327) = step^[t] 1327 :=
  absurd hr (by decide)
private theorem exists_1328 (hr : 1328 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1328 ∧ step^[p] (step^[t] 1328) = step^[t] 1328 :=
  absurd hr (by decide)
private theorem exists_1329 (hr : 1329 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1329 ∧ step^[p] (step^[t] 1329) = step^[t] 1329 :=
  absurd hr (by decide)
private theorem exists_1330 (hr : 1330 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1330 ∧ step^[p] (step^[t] 1330) = step^[t] 1330 :=
  absurd hr (by decide)
private theorem exists_1331 (hr : 1331 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1331 ∧ step^[p] (step^[t] 1331) = step^[t] 1331 :=
  absurd hr (by decide)
private theorem exists_1332 (hr : 1332 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1332 ∧ step^[p] (step^[t] 1332) = step^[t] 1332 :=
  absurd hr (by decide)
private theorem exists_1333 (hr : 1333 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1333 ∧ step^[p] (step^[t] 1333) = step^[t] 1333 :=
  absurd hr (by decide)
private theorem exists_1334 (hr : 1334 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1334 ∧ step^[p] (step^[t] 1334) = step^[t] 1334 :=
  absurd hr (by decide)
private theorem exists_1335 (hr : 1335 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1335 ∧ step^[p] (step^[t] 1335) = step^[t] 1335 :=
  absurd hr (by decide)
private theorem exists_1336 (hr : 1336 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1336 ∧ step^[p] (step^[t] 1336) = step^[t] 1336 :=
  absurd hr (by decide)
private theorem exists_1337 (hr : 1337 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1337 ∧ step^[p] (step^[t] 1337) = step^[t] 1337 :=
  absurd hr (by decide)
private theorem exists_1338 (hr : 1338 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1338 ∧ step^[p] (step^[t] 1338) = step^[t] 1338 :=
  absurd hr (by decide)
private theorem exists_1339 (hr : 1339 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1339 ∧ step^[p] (step^[t] 1339) = step^[t] 1339 :=
  absurd hr (by decide)
private theorem exists_1340 (hr : 1340 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1340 ∧ step^[p] (step^[t] 1340) = step^[t] 1340 :=
  absurd hr (by decide)
private theorem exists_1341 (hr : 1341 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1341 ∧ step^[p] (step^[t] 1341) = step^[t] 1341 :=
  absurd hr (by decide)
private theorem exists_1342 (hr : 1342 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1342 ∧ step^[p] (step^[t] 1342) = step^[t] 1342 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1342 = 924) (by decide : step^[15] 924 = 3225)) (step_trans (by decide : step^[15] 3225 = 99) (by decide : step^[5] 99 = 60))) (by decide : step^[3] 60 = 60)
private theorem exists_1343 (hr : 1343 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1343 ∧ step^[p] (step^[t] 1343) = step^[t] 1343 :=
  absurd hr (by decide)
private theorem exists_1344 (hr : 1344 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1344 ∧ step^[p] (step^[t] 1344) = step^[t] 1344 :=
  absurd hr (by decide)
private theorem exists_1345 (hr : 1345 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1345 ∧ step^[p] (step^[t] 1345) = step^[t] 1345 :=
  absurd hr (by decide)
private theorem exists_1346 (hr : 1346 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1346 ∧ step^[p] (step^[t] 1346) = step^[t] 1346 :=
  absurd hr (by decide)
private theorem exists_1347 (hr : 1347 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1347 ∧ step^[p] (step^[t] 1347) = step^[t] 1347 :=
  absurd hr (by decide)
private theorem exists_1348 (hr : 1348 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1348 ∧ step^[p] (step^[t] 1348) = step^[t] 1348 :=
  absurd hr (by decide)
private theorem exists_1349 (hr : 1349 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1349 ∧ step^[p] (step^[t] 1349) = step^[t] 1349 :=
  absurd hr (by decide)
private theorem exists_1350 (hr : 1350 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1350 ∧ step^[p] (step^[t] 1350) = step^[t] 1350 :=
  absurd hr (by decide)
private theorem exists_1351 (hr : 1351 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1351 ∧ step^[p] (step^[t] 1351) = step^[t] 1351 :=
  absurd hr (by decide)
private theorem exists_1352 (hr : 1352 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1352 ∧ step^[p] (step^[t] 1352) = step^[t] 1352 :=
  absurd hr (by decide)
private theorem exists_1353 (hr : 1353 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1353 ∧ step^[p] (step^[t] 1353) = step^[t] 1353 :=
  absurd hr (by decide)
private theorem exists_1354 (hr : 1354 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1354 ∧ step^[p] (step^[t] 1354) = step^[t] 1354 :=
  absurd hr (by decide)
private theorem exists_1355 (hr : 1355 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1355 ∧ step^[p] (step^[t] 1355) = step^[t] 1355 :=
  absurd hr (by decide)
private theorem exists_1356 (hr : 1356 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1356 ∧ step^[p] (step^[t] 1356) = step^[t] 1356 :=
  absurd hr (by decide)
private theorem exists_1357 (hr : 1357 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1357 ∧ step^[p] (step^[t] 1357) = step^[t] 1357 :=
  absurd hr (by decide)
private theorem exists_1358 (hr : 1358 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1358 ∧ step^[p] (step^[t] 1358) = step^[t] 1358 :=
  absurd hr (by decide)
private theorem exists_1359 (hr : 1359 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1359 ∧ step^[p] (step^[t] 1359) = step^[t] 1359 :=
  absurd hr (by decide)
private theorem exists_1360 (hr : 1360 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1360 ∧ step^[p] (step^[t] 1360) = step^[t] 1360 :=
  absurd hr (by decide)
private theorem exists_1361 (hr : 1361 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1361 ∧ step^[p] (step^[t] 1361) = step^[t] 1361 :=
  absurd hr (by decide)
private theorem exists_1362 (hr : 1362 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1362 ∧ step^[p] (step^[t] 1362) = step^[t] 1362 :=
  absurd hr (by decide)
private theorem exists_1363 (hr : 1363 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1363 ∧ step^[p] (step^[t] 1363) = step^[t] 1363 :=
  absurd hr (by decide)
private theorem exists_1364 (hr : 1364 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1364 ∧ step^[p] (step^[t] 1364) = step^[t] 1364 :=
  absurd hr (by decide)
private theorem exists_1365 (hr : 1365 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1365 ∧ step^[p] (step^[t] 1365) = step^[t] 1365 :=
  absurd hr (by decide)
private theorem exists_1366 (hr : 1366 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1366 ∧ step^[p] (step^[t] 1366) = step^[t] 1366 :=
  absurd hr (by decide)
private theorem exists_1367 (hr : 1367 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1367 ∧ step^[p] (step^[t] 1367) = step^[t] 1367 :=
  absurd hr (by decide)
private theorem exists_1368 (hr : 1368 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1368 ∧ step^[p] (step^[t] 1368) = step^[t] 1368 :=
  absurd hr (by decide)
private theorem exists_1369 (hr : 1369 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1369 ∧ step^[p] (step^[t] 1369) = step^[t] 1369 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1369 = 583809) (by decide : step^[15] 583809 = 9933419)) (step_trans (by decide : step^[15] 9933419 = 33802604) (by decide : step^[15] 33802604 = 23005494))) (step_trans (step_trans (by decide : step^[15] 23005494 = 626294) (by decide : step^[15] 626294 = 10656194)) (step_trans (by decide : step^[15] 10656194 = 181310820) (by decide : step^[15] 181310820 = 24679421)))) (step_trans (step_trans (step_trans (by decide : step^[15] 24679421 = 3359294) (by decide : step^[15] 3359294 = 2286298)) (step_trans (by decide : step^[15] 2286298 = 62244) (by decide : step^[15] 62244 = 70))) (step_trans (step_trans (by decide : step^[15] 70 = 31144) (by decide : step^[15] 31144 = 4249)) (step_trans (by decide : step^[15] 4249 = 580) (by decide : step^[5] 580 = 60))))) (by decide : step^[3] 60 = 60)
private theorem exists_1370 (hr : 1370 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1370 ∧ step^[p] (step^[t] 1370) = step^[t] 1370 :=
  absurd hr (by decide)
private theorem exists_1371 (hr : 1371 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1371 ∧ step^[p] (step^[t] 1371) = step^[t] 1371 :=
  absurd hr (by decide)
private theorem exists_1372 (hr : 1372 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1372 ∧ step^[p] (step^[t] 1372) = step^[t] 1372 :=
  absurd hr (by decide)
private theorem exists_1373 (hr : 1373 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1373 ∧ step^[p] (step^[t] 1373) = step^[t] 1373 :=
  absurd hr (by decide)
private theorem exists_1374 (hr : 1374 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1374 ∧ step^[p] (step^[t] 1374) = step^[t] 1374 :=
  absurd hr (by decide)
private theorem exists_1375 (hr : 1375 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1375 ∧ step^[p] (step^[t] 1375) = step^[t] 1375 :=
  absurd hr (by decide)
private theorem exists_1376 (hr : 1376 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1376 ∧ step^[p] (step^[t] 1376) = step^[t] 1376 :=
  absurd hr (by decide)
private theorem exists_1377 (hr : 1377 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1377 ∧ step^[p] (step^[t] 1377) = step^[t] 1377 :=
  absurd hr (by decide)
private theorem exists_1378 (hr : 1378 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1378 ∧ step^[p] (step^[t] 1378) = step^[t] 1378 :=
  absurd hr (by decide)
private theorem exists_1379 (hr : 1379 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1379 ∧ step^[p] (step^[t] 1379) = step^[t] 1379 :=
  absurd hr (by decide)
private theorem exists_1380 (hr : 1380 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1380 ∧ step^[p] (step^[t] 1380) = step^[t] 1380 :=
  absurd hr (by decide)
private theorem exists_1381 (hr : 1381 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1381 ∧ step^[p] (step^[t] 1381) = step^[t] 1381 :=
  absurd hr (by decide)
private theorem exists_1382 (hr : 1382 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1382 ∧ step^[p] (step^[t] 1382) = step^[t] 1382 :=
  absurd hr (by decide)
private theorem exists_1383 (hr : 1383 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1383 ∧ step^[p] (step^[t] 1383) = step^[t] 1383 :=
  absurd hr (by decide)
private theorem exists_1384 (hr : 1384 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1384 ∧ step^[p] (step^[t] 1384) = step^[t] 1384 :=
  absurd hr (by decide)
private theorem exists_1385 (hr : 1385 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1385 ∧ step^[p] (step^[t] 1385) = step^[t] 1385 :=
  absurd hr (by decide)
private theorem exists_1386 (hr : 1386 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1386 ∧ step^[p] (step^[t] 1386) = step^[t] 1386 :=
  absurd hr (by decide)
private theorem exists_1387 (hr : 1387 % 27 = 19) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1387 ∧ step^[p] (step^[t] 1387) = step^[t] 1387 :=
  absurd hr (by decide)

private theorem block_1238_1262 (n : ℕ) (hlo : 1238 ≤ n) (hhi : n ≤ 1262) (h0 : n % 27 = 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1256 h0
  · exact exists_1257 h0
  · exact exists_1258 h0
  · exact exists_1259 h0
  · exact exists_1260 h0
  · exact exists_1261 h0
  · exact exists_1262 h0
private theorem block_1263_1287 (n : ℕ) (hlo : 1263 ≤ n) (hhi : n ≤ 1287) (h0 : n % 27 = 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1281 h0
  · exact exists_1282 h0
  · exact exists_1283 h0
  · exact exists_1284 h0
  · exact exists_1285 h0
  · exact exists_1286 h0
  · exact exists_1287 h0
private theorem block_1288_1312 (n : ℕ) (hlo : 1288 ≤ n) (hhi : n ≤ 1312) (h0 : n % 27 = 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1304 h0
  · exact exists_1305 h0
  · exact exists_1306 h0
  · exact exists_1307 h0
  · exact exists_1308 h0
  · exact exists_1309 h0
  · exact exists_1310 h0
  · exact exists_1311 h0
  · exact exists_1312 h0
private theorem block_1313_1337 (n : ℕ) (hlo : 1313 ≤ n) (hhi : n ≤ 1337) (h0 : n % 27 = 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1329 h0
  · exact exists_1330 h0
  · exact exists_1331 h0
  · exact exists_1332 h0
  · exact exists_1333 h0
  · exact exists_1334 h0
  · exact exists_1335 h0
  · exact exists_1336 h0
  · exact exists_1337 h0
private theorem block_1338_1362 (n : ℕ) (hlo : 1338 ≤ n) (hhi : n ≤ 1362) (h0 : n % 27 = 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1354 h0
  · exact exists_1355 h0
  · exact exists_1356 h0
  · exact exists_1357 h0
  · exact exists_1358 h0
  · exact exists_1359 h0
  · exact exists_1360 h0
  · exact exists_1361 h0
  · exact exists_1362 h0
private theorem block_1363_1387 (n : ℕ) (hlo : 1363 ≤ n) (hhi : n ≤ 1387) (h0 : n % 27 = 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1363 h0
  · exact exists_1364 h0
  · exact exists_1365 h0
  · exact exists_1366 h0
  · exact exists_1367 h0
  · exact exists_1368 h0
  · exact exists_1369 h0
  · exact exists_1370 h0
  · exact exists_1371 h0
  · exact exists_1372 h0
  · exact exists_1373 h0
  · exact exists_1374 h0
  · exact exists_1375 h0
  · exact exists_1376 h0
  · exact exists_1377 h0
  · exact exists_1378 h0
  · exact exists_1379 h0
  · exact exists_1380 h0
  · exact exists_1381 h0
  · exact exists_1382 h0
  · exact exists_1383 h0
  · exact exists_1384 h0
  · exact exists_1385 h0
  · exact exists_1386 h0
  · exact exists_1387 h0

private theorem of_range (n : ℕ) (hlo : 1238 ≤ n) (hN : n ≤ 1387) (h0 : n % 27 = 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  rcases Nat.lt_or_ge n 1263 with h1263 | h1263
  · exact block_1238_1262 n hlo (Nat.lt_succ_iff.mp h1263) h0
  rcases Nat.lt_or_ge n 1288 with h1288 | h1288
  · exact block_1263_1287 n h1263 (Nat.lt_succ_iff.mp h1288) h0
  rcases Nat.lt_or_ge n 1313 with h1313 | h1313
  · exact block_1288_1312 n h1288 (Nat.lt_succ_iff.mp h1313) h0
  rcases Nat.lt_or_ge n 1338 with h1338 | h1338
  · exact block_1313_1337 n h1313 (Nat.lt_succ_iff.mp h1338) h0
  rcases Nat.lt_or_ge n 1363 with h1363 | h1363
  · exact block_1338_1362 n h1338 (Nat.lt_succ_iff.mp h1363) h0
  exact block_1363_1387 n h1363 hN h0

def H1 : Prop := ∀ n : ℕ, 1237 < n → n ≤ 1387 → n % 27 = 19 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop := ∀ n : ℕ, 1387 < n → n % 27 = 19 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1238 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1387
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a353313_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
