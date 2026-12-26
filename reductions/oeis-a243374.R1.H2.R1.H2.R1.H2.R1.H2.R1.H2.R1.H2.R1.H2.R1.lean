import OMAReductions.R_oeis_a243374_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a243374.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1400 (cases in [1251, 1400]). -/

open OMA.S_oeis_a243374

namespace OMA.R_oeis_a243374_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1251 (hd : 1251 % 10 = 1 ∨ 1251 % 10 = 3 ∨ 1251 % 10 = 7 ∨ 1251 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1251 k).Prime ∧ (cat k 1251).Prime :=
  ⟨1, by norm_num, by rw [show cat 1251 1 = 12511 by decide]; norm_num, by rw [show cat 1 1251 = 11251 by decide]; norm_num⟩
private theorem exists_1252 (hd : 1252 % 10 = 1 ∨ 1252 % 10 = 3 ∨ 1252 % 10 = 7 ∨ 1252 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1252 k).Prime ∧ (cat k 1252).Prime :=
  by omega
private theorem exists_1253 (hd : 1253 % 10 = 1 ∨ 1253 % 10 = 3 ∨ 1253 % 10 = 7 ∨ 1253 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1253 k).Prime ∧ (cat k 1253).Prime :=
  ⟨9, by norm_num, by rw [show cat 1253 9 = 12539 by decide]; norm_num, by rw [show cat 9 1253 = 91253 by decide]; norm_num⟩
private theorem exists_1254 (hd : 1254 % 10 = 1 ∨ 1254 % 10 = 3 ∨ 1254 % 10 = 7 ∨ 1254 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1254 k).Prime ∧ (cat k 1254).Prime :=
  by omega
private theorem exists_1255 (hd : 1255 % 10 = 1 ∨ 1255 % 10 = 3 ∨ 1255 % 10 = 7 ∨ 1255 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1255 k).Prime ∧ (cat k 1255).Prime :=
  by omega
private theorem exists_1256 (hd : 1256 % 10 = 1 ∨ 1256 % 10 = 3 ∨ 1256 % 10 = 7 ∨ 1256 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1256 k).Prime ∧ (cat k 1256).Prime :=
  by omega
private theorem exists_1257 (hd : 1257 % 10 = 1 ∨ 1257 % 10 = 3 ∨ 1257 % 10 = 7 ∨ 1257 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1257 k).Prime ∧ (cat k 1257).Prime :=
  ⟨7, by norm_num, by rw [show cat 1257 7 = 12577 by decide]; norm_num, by rw [show cat 7 1257 = 71257 by decide]; norm_num⟩
private theorem exists_1258 (hd : 1258 % 10 = 1 ∨ 1258 % 10 = 3 ∨ 1258 % 10 = 7 ∨ 1258 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1258 k).Prime ∧ (cat k 1258).Prime :=
  by omega
private theorem exists_1259 (hd : 1259 % 10 = 1 ∨ 1259 % 10 = 3 ∨ 1259 % 10 = 7 ∨ 1259 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1259 k).Prime ∧ (cat k 1259).Prime :=
  ⟨33, by norm_num, by rw [show cat 1259 33 = 125933 by decide]; norm_num, by rw [show cat 33 1259 = 331259 by decide]; norm_num⟩
private theorem exists_1260 (hd : 1260 % 10 = 1 ∨ 1260 % 10 = 3 ∨ 1260 % 10 = 7 ∨ 1260 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1260 k).Prime ∧ (cat k 1260).Prime :=
  by omega
private theorem exists_1261 (hd : 1261 % 10 = 1 ∨ 1261 % 10 = 3 ∨ 1261 % 10 = 7 ∨ 1261 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1261 k).Prime ∧ (cat k 1261).Prime :=
  ⟨1, by norm_num, by rw [show cat 1261 1 = 12611 by decide]; norm_num, by rw [show cat 1 1261 = 11261 by decide]; norm_num⟩
private theorem exists_1262 (hd : 1262 % 10 = 1 ∨ 1262 % 10 = 3 ∨ 1262 % 10 = 7 ∨ 1262 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1262 k).Prime ∧ (cat k 1262).Prime :=
  by omega
private theorem exists_1263 (hd : 1263 % 10 = 1 ∨ 1263 % 10 = 3 ∨ 1263 % 10 = 7 ∨ 1263 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1263 k).Prime ∧ (cat k 1263).Prime :=
  ⟨7, by norm_num, by rw [show cat 1263 7 = 12637 by decide]; norm_num, by rw [show cat 7 1263 = 71263 by decide]; norm_num⟩
private theorem exists_1264 (hd : 1264 % 10 = 1 ∨ 1264 % 10 = 3 ∨ 1264 % 10 = 7 ∨ 1264 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1264 k).Prime ∧ (cat k 1264).Prime :=
  by omega
private theorem exists_1265 (hd : 1265 % 10 = 1 ∨ 1265 % 10 = 3 ∨ 1265 % 10 = 7 ∨ 1265 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1265 k).Prime ∧ (cat k 1265).Prime :=
  by omega
private theorem exists_1266 (hd : 1266 % 10 = 1 ∨ 1266 % 10 = 3 ∨ 1266 % 10 = 7 ∨ 1266 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1266 k).Prime ∧ (cat k 1266).Prime :=
  by omega
private theorem exists_1267 (hd : 1267 % 10 = 1 ∨ 1267 % 10 = 3 ∨ 1267 % 10 = 7 ∨ 1267 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1267 k).Prime ∧ (cat k 1267).Prime :=
  ⟨13, by norm_num, by rw [show cat 1267 13 = 126713 by decide]; norm_num, by rw [show cat 13 1267 = 131267 by decide]; norm_num⟩
private theorem exists_1268 (hd : 1268 % 10 = 1 ∨ 1268 % 10 = 3 ∨ 1268 % 10 = 7 ∨ 1268 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1268 k).Prime ∧ (cat k 1268).Prime :=
  by omega
private theorem exists_1269 (hd : 1269 % 10 = 1 ∨ 1269 % 10 = 3 ∨ 1269 % 10 = 7 ∨ 1269 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1269 k).Prime ∧ (cat k 1269).Prime :=
  ⟨23, by norm_num, by rw [show cat 1269 23 = 126923 by decide]; norm_num, by rw [show cat 23 1269 = 231269 by decide]; norm_num⟩
private theorem exists_1270 (hd : 1270 % 10 = 1 ∨ 1270 % 10 = 3 ∨ 1270 % 10 = 7 ∨ 1270 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1270 k).Prime ∧ (cat k 1270).Prime :=
  by omega
private theorem exists_1271 (hd : 1271 % 10 = 1 ∨ 1271 % 10 = 3 ∨ 1271 % 10 = 7 ∨ 1271 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1271 k).Prime ∧ (cat k 1271).Prime :=
  ⟨3, by norm_num, by rw [show cat 1271 3 = 12713 by decide]; norm_num, by rw [show cat 3 1271 = 31271 by decide]; norm_num⟩
private theorem exists_1272 (hd : 1272 % 10 = 1 ∨ 1272 % 10 = 3 ∨ 1272 % 10 = 7 ∨ 1272 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1272 k).Prime ∧ (cat k 1272).Prime :=
  by omega
private theorem exists_1273 (hd : 1273 % 10 = 1 ∨ 1273 % 10 = 3 ∨ 1273 % 10 = 7 ∨ 1273 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1273 k).Prime ∧ (cat k 1273).Prime :=
  ⟨63, by norm_num, by rw [show cat 1273 63 = 127363 by decide]; norm_num, by rw [show cat 63 1273 = 631273 by decide]; norm_num⟩
private theorem exists_1274 (hd : 1274 % 10 = 1 ∨ 1274 % 10 = 3 ∨ 1274 % 10 = 7 ∨ 1274 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1274 k).Prime ∧ (cat k 1274).Prime :=
  by omega
private theorem exists_1275 (hd : 1275 % 10 = 1 ∨ 1275 % 10 = 3 ∨ 1275 % 10 = 7 ∨ 1275 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1275 k).Prime ∧ (cat k 1275).Prime :=
  by omega
private theorem exists_1276 (hd : 1276 % 10 = 1 ∨ 1276 % 10 = 3 ∨ 1276 % 10 = 7 ∨ 1276 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1276 k).Prime ∧ (cat k 1276).Prime :=
  by omega
private theorem exists_1277 (hd : 1277 % 10 = 1 ∨ 1277 % 10 = 3 ∨ 1277 % 10 = 7 ∨ 1277 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1277 k).Prime ∧ (cat k 1277).Prime :=
  ⟨27, by norm_num, by rw [show cat 1277 27 = 127727 by decide]; norm_num, by rw [show cat 27 1277 = 271277 by decide]; norm_num⟩
private theorem exists_1278 (hd : 1278 % 10 = 1 ∨ 1278 % 10 = 3 ∨ 1278 % 10 = 7 ∨ 1278 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1278 k).Prime ∧ (cat k 1278).Prime :=
  by omega
private theorem exists_1279 (hd : 1279 % 10 = 1 ∨ 1279 % 10 = 3 ∨ 1279 % 10 = 7 ∨ 1279 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1279 k).Prime ∧ (cat k 1279).Prime :=
  ⟨1, by norm_num, by rw [show cat 1279 1 = 12791 by decide]; norm_num, by rw [show cat 1 1279 = 11279 by decide]; norm_num⟩
private theorem exists_1280 (hd : 1280 % 10 = 1 ∨ 1280 % 10 = 3 ∨ 1280 % 10 = 7 ∨ 1280 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1280 k).Prime ∧ (cat k 1280).Prime :=
  by omega
private theorem exists_1281 (hd : 1281 % 10 = 1 ∨ 1281 % 10 = 3 ∨ 1281 % 10 = 7 ∨ 1281 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1281 k).Prime ∧ (cat k 1281).Prime :=
  ⟨19, by norm_num, by rw [show cat 1281 19 = 128119 by decide]; norm_num, by rw [show cat 19 1281 = 191281 by decide]; norm_num⟩
private theorem exists_1282 (hd : 1282 % 10 = 1 ∨ 1282 % 10 = 3 ∨ 1282 % 10 = 7 ∨ 1282 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1282 k).Prime ∧ (cat k 1282).Prime :=
  by omega
private theorem exists_1283 (hd : 1283 % 10 = 1 ∨ 1283 % 10 = 3 ∨ 1283 % 10 = 7 ∨ 1283 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1283 k).Prime ∧ (cat k 1283).Prime :=
  ⟨21, by norm_num, by rw [show cat 1283 21 = 128321 by decide]; norm_num, by rw [show cat 21 1283 = 211283 by decide]; norm_num⟩
private theorem exists_1284 (hd : 1284 % 10 = 1 ∨ 1284 % 10 = 3 ∨ 1284 % 10 = 7 ∨ 1284 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1284 k).Prime ∧ (cat k 1284).Prime :=
  by omega
private theorem exists_1285 (hd : 1285 % 10 = 1 ∨ 1285 % 10 = 3 ∨ 1285 % 10 = 7 ∨ 1285 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1285 k).Prime ∧ (cat k 1285).Prime :=
  by omega
private theorem exists_1286 (hd : 1286 % 10 = 1 ∨ 1286 % 10 = 3 ∨ 1286 % 10 = 7 ∨ 1286 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1286 k).Prime ∧ (cat k 1286).Prime :=
  by omega
private theorem exists_1287 (hd : 1287 % 10 = 1 ∨ 1287 % 10 = 3 ∨ 1287 % 10 = 7 ∨ 1287 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1287 k).Prime ∧ (cat k 1287).Prime :=
  ⟨67, by norm_num, by rw [show cat 1287 67 = 128767 by decide]; norm_num, by rw [show cat 67 1287 = 671287 by decide]; norm_num⟩
private theorem exists_1288 (hd : 1288 % 10 = 1 ∨ 1288 % 10 = 3 ∨ 1288 % 10 = 7 ∨ 1288 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1288 k).Prime ∧ (cat k 1288).Prime :=
  by omega
private theorem exists_1289 (hd : 1289 % 10 = 1 ∨ 1289 % 10 = 3 ∨ 1289 % 10 = 7 ∨ 1289 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1289 k).Prime ∧ (cat k 1289).Prime :=
  ⟨23, by norm_num, by rw [show cat 1289 23 = 128923 by decide]; norm_num, by rw [show cat 23 1289 = 231289 by decide]; norm_num⟩
private theorem exists_1290 (hd : 1290 % 10 = 1 ∨ 1290 % 10 = 3 ∨ 1290 % 10 = 7 ∨ 1290 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1290 k).Prime ∧ (cat k 1290).Prime :=
  by omega
private theorem exists_1291 (hd : 1291 % 10 = 1 ∨ 1291 % 10 = 3 ∨ 1291 % 10 = 7 ∨ 1291 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1291 k).Prime ∧ (cat k 1291).Prime :=
  ⟨9, by norm_num, by rw [show cat 1291 9 = 12919 by decide]; norm_num, by rw [show cat 9 1291 = 91291 by decide]; norm_num⟩
private theorem exists_1292 (hd : 1292 % 10 = 1 ∨ 1292 % 10 = 3 ∨ 1292 % 10 = 7 ∨ 1292 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1292 k).Prime ∧ (cat k 1292).Prime :=
  by omega
private theorem exists_1293 (hd : 1293 % 10 = 1 ∨ 1293 % 10 = 3 ∨ 1293 % 10 = 7 ∨ 1293 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1293 k).Prime ∧ (cat k 1293).Prime :=
  ⟨13, by norm_num, by rw [show cat 1293 13 = 129313 by decide]; norm_num, by rw [show cat 13 1293 = 131293 by decide]; norm_num⟩
private theorem exists_1294 (hd : 1294 % 10 = 1 ∨ 1294 % 10 = 3 ∨ 1294 % 10 = 7 ∨ 1294 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1294 k).Prime ∧ (cat k 1294).Prime :=
  by omega
private theorem exists_1295 (hd : 1295 % 10 = 1 ∨ 1295 % 10 = 3 ∨ 1295 % 10 = 7 ∨ 1295 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1295 k).Prime ∧ (cat k 1295).Prime :=
  by omega
private theorem exists_1296 (hd : 1296 % 10 = 1 ∨ 1296 % 10 = 3 ∨ 1296 % 10 = 7 ∨ 1296 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1296 k).Prime ∧ (cat k 1296).Prime :=
  by omega
private theorem exists_1297 (hd : 1297 % 10 = 1 ∨ 1297 % 10 = 3 ∨ 1297 % 10 = 7 ∨ 1297 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1297 k).Prime ∧ (cat k 1297).Prime :=
  ⟨9, by norm_num, by rw [show cat 1297 9 = 12979 by decide]; norm_num, by rw [show cat 9 1297 = 91297 by decide]; norm_num⟩
private theorem exists_1298 (hd : 1298 % 10 = 1 ∨ 1298 % 10 = 3 ∨ 1298 % 10 = 7 ∨ 1298 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1298 k).Prime ∧ (cat k 1298).Prime :=
  by omega
private theorem exists_1299 (hd : 1299 % 10 = 1 ∨ 1299 % 10 = 3 ∨ 1299 % 10 = 7 ∨ 1299 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1299 k).Prime ∧ (cat k 1299).Prime :=
  ⟨17, by norm_num, by rw [show cat 1299 17 = 129917 by decide]; norm_num, by rw [show cat 17 1299 = 171299 by decide]; norm_num⟩
private theorem exists_1300 (hd : 1300 % 10 = 1 ∨ 1300 % 10 = 3 ∨ 1300 % 10 = 7 ∨ 1300 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1300 k).Prime ∧ (cat k 1300).Prime :=
  by omega
private theorem exists_1301 (hd : 1301 % 10 = 1 ∨ 1301 % 10 = 3 ∨ 1301 % 10 = 7 ∨ 1301 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1301 k).Prime ∧ (cat k 1301).Prime :=
  ⟨47, by norm_num, by rw [show cat 1301 47 = 130147 by decide]; norm_num, by rw [show cat 47 1301 = 471301 by decide]; norm_num⟩
private theorem exists_1302 (hd : 1302 % 10 = 1 ∨ 1302 % 10 = 3 ∨ 1302 % 10 = 7 ∨ 1302 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1302 k).Prime ∧ (cat k 1302).Prime :=
  by omega
private theorem exists_1303 (hd : 1303 % 10 = 1 ∨ 1303 % 10 = 3 ∨ 1303 % 10 = 7 ∨ 1303 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1303 k).Prime ∧ (cat k 1303).Prime :=
  ⟨37, by norm_num, by rw [show cat 1303 37 = 130337 by decide]; norm_num, by rw [show cat 37 1303 = 371303 by decide]; norm_num⟩
private theorem exists_1304 (hd : 1304 % 10 = 1 ∨ 1304 % 10 = 3 ∨ 1304 % 10 = 7 ∨ 1304 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1304 k).Prime ∧ (cat k 1304).Prime :=
  by omega
private theorem exists_1305 (hd : 1305 % 10 = 1 ∨ 1305 % 10 = 3 ∨ 1305 % 10 = 7 ∨ 1305 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1305 k).Prime ∧ (cat k 1305).Prime :=
  by omega
private theorem exists_1306 (hd : 1306 % 10 = 1 ∨ 1306 % 10 = 3 ∨ 1306 % 10 = 7 ∨ 1306 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1306 k).Prime ∧ (cat k 1306).Prime :=
  by omega
private theorem exists_1307 (hd : 1307 % 10 = 1 ∨ 1307 % 10 = 3 ∨ 1307 % 10 = 7 ∨ 1307 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1307 k).Prime ∧ (cat k 1307).Prime :=
  ⟨161, by norm_num, by rw [show cat 1307 161 = 1307161 by decide]; norm_num, by rw [show cat 161 1307 = 1611307 by decide]; norm_num⟩
private theorem exists_1308 (hd : 1308 % 10 = 1 ∨ 1308 % 10 = 3 ∨ 1308 % 10 = 7 ∨ 1308 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1308 k).Prime ∧ (cat k 1308).Prime :=
  by omega
private theorem exists_1309 (hd : 1309 % 10 = 1 ∨ 1309 % 10 = 3 ∨ 1309 % 10 = 7 ∨ 1309 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1309 k).Prime ∧ (cat k 1309).Prime :=
  ⟨9, by norm_num, by rw [show cat 1309 9 = 13099 by decide]; norm_num, by rw [show cat 9 1309 = 91309 by decide]; norm_num⟩
private theorem exists_1310 (hd : 1310 % 10 = 1 ∨ 1310 % 10 = 3 ∨ 1310 % 10 = 7 ∨ 1310 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1310 k).Prime ∧ (cat k 1310).Prime :=
  by omega
private theorem exists_1311 (hd : 1311 % 10 = 1 ∨ 1311 % 10 = 3 ∨ 1311 % 10 = 7 ∨ 1311 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1311 k).Prime ∧ (cat k 1311).Prime :=
  ⟨13, by norm_num, by rw [show cat 1311 13 = 131113 by decide]; norm_num, by rw [show cat 13 1311 = 131311 by decide]; norm_num⟩
private theorem exists_1312 (hd : 1312 % 10 = 1 ∨ 1312 % 10 = 3 ∨ 1312 % 10 = 7 ∨ 1312 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1312 k).Prime ∧ (cat k 1312).Prime :=
  by omega
private theorem exists_1313 (hd : 1313 % 10 = 1 ∨ 1313 % 10 = 3 ∨ 1313 % 10 = 7 ∨ 1313 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1313 k).Prime ∧ (cat k 1313).Prime :=
  ⟨21, by norm_num, by rw [show cat 1313 21 = 131321 by decide]; norm_num, by rw [show cat 21 1313 = 211313 by decide]; norm_num⟩
private theorem exists_1314 (hd : 1314 % 10 = 1 ∨ 1314 % 10 = 3 ∨ 1314 % 10 = 7 ∨ 1314 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1314 k).Prime ∧ (cat k 1314).Prime :=
  by omega
private theorem exists_1315 (hd : 1315 % 10 = 1 ∨ 1315 % 10 = 3 ∨ 1315 % 10 = 7 ∨ 1315 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1315 k).Prime ∧ (cat k 1315).Prime :=
  by omega
private theorem exists_1316 (hd : 1316 % 10 = 1 ∨ 1316 % 10 = 3 ∨ 1316 % 10 = 7 ∨ 1316 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1316 k).Prime ∧ (cat k 1316).Prime :=
  by omega
private theorem exists_1317 (hd : 1317 % 10 = 1 ∨ 1317 % 10 = 3 ∨ 1317 % 10 = 7 ∨ 1317 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1317 k).Prime ∧ (cat k 1317).Prime :=
  ⟨1, by norm_num, by rw [show cat 1317 1 = 13171 by decide]; norm_num, by rw [show cat 1 1317 = 11317 by decide]; norm_num⟩
private theorem exists_1318 (hd : 1318 % 10 = 1 ∨ 1318 % 10 = 3 ∨ 1318 % 10 = 7 ∨ 1318 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1318 k).Prime ∧ (cat k 1318).Prime :=
  by omega
private theorem exists_1319 (hd : 1319 % 10 = 1 ∨ 1319 % 10 = 3 ∨ 1319 % 10 = 7 ∨ 1319 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1319 k).Prime ∧ (cat k 1319).Prime :=
  ⟨33, by norm_num, by rw [show cat 1319 33 = 131933 by decide]; norm_num, by rw [show cat 33 1319 = 331319 by decide]; norm_num⟩
private theorem exists_1320 (hd : 1320 % 10 = 1 ∨ 1320 % 10 = 3 ∨ 1320 % 10 = 7 ∨ 1320 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1320 k).Prime ∧ (cat k 1320).Prime :=
  by omega
private theorem exists_1321 (hd : 1321 % 10 = 1 ∨ 1321 % 10 = 3 ∨ 1321 % 10 = 7 ∨ 1321 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1321 k).Prime ∧ (cat k 1321).Prime :=
  ⟨13, by norm_num, by rw [show cat 1321 13 = 132113 by decide]; norm_num, by rw [show cat 13 1321 = 131321 by decide]; norm_num⟩
private theorem exists_1322 (hd : 1322 % 10 = 1 ∨ 1322 % 10 = 3 ∨ 1322 % 10 = 7 ∨ 1322 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1322 k).Prime ∧ (cat k 1322).Prime :=
  by omega
private theorem exists_1323 (hd : 1323 % 10 = 1 ∨ 1323 % 10 = 3 ∨ 1323 % 10 = 7 ∨ 1323 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1323 k).Prime ∧ (cat k 1323).Prime :=
  ⟨31, by norm_num, by rw [show cat 1323 31 = 132331 by decide]; norm_num, by rw [show cat 31 1323 = 311323 by decide]; norm_num⟩
private theorem exists_1324 (hd : 1324 % 10 = 1 ∨ 1324 % 10 = 3 ∨ 1324 % 10 = 7 ∨ 1324 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1324 k).Prime ∧ (cat k 1324).Prime :=
  by omega
private theorem exists_1325 (hd : 1325 % 10 = 1 ∨ 1325 % 10 = 3 ∨ 1325 % 10 = 7 ∨ 1325 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1325 k).Prime ∧ (cat k 1325).Prime :=
  by omega
private theorem exists_1326 (hd : 1326 % 10 = 1 ∨ 1326 % 10 = 3 ∨ 1326 % 10 = 7 ∨ 1326 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1326 k).Prime ∧ (cat k 1326).Prime :=
  by omega
private theorem exists_1327 (hd : 1327 % 10 = 1 ∨ 1327 % 10 = 3 ∨ 1327 % 10 = 7 ∨ 1327 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1327 k).Prime ∧ (cat k 1327).Prime :=
  ⟨49, by norm_num, by rw [show cat 1327 49 = 132749 by decide]; norm_num, by rw [show cat 49 1327 = 491327 by decide]; norm_num⟩
private theorem exists_1328 (hd : 1328 % 10 = 1 ∨ 1328 % 10 = 3 ∨ 1328 % 10 = 7 ∨ 1328 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1328 k).Prime ∧ (cat k 1328).Prime :=
  by omega
private theorem exists_1329 (hd : 1329 % 10 = 1 ∨ 1329 % 10 = 3 ∨ 1329 % 10 = 7 ∨ 1329 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1329 k).Prime ∧ (cat k 1329).Prime :=
  ⟨1, by norm_num, by rw [show cat 1329 1 = 13291 by decide]; norm_num, by rw [show cat 1 1329 = 11329 by decide]; norm_num⟩
private theorem exists_1330 (hd : 1330 % 10 = 1 ∨ 1330 % 10 = 3 ∨ 1330 % 10 = 7 ∨ 1330 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1330 k).Prime ∧ (cat k 1330).Prime :=
  by omega
private theorem exists_1331 (hd : 1331 % 10 = 1 ∨ 1331 % 10 = 3 ∨ 1331 % 10 = 7 ∨ 1331 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1331 k).Prime ∧ (cat k 1331).Prime :=
  ⟨53, by norm_num, by rw [show cat 1331 53 = 133153 by decide]; norm_num, by rw [show cat 53 1331 = 531331 by decide]; norm_num⟩
private theorem exists_1332 (hd : 1332 % 10 = 1 ∨ 1332 % 10 = 3 ∨ 1332 % 10 = 7 ∨ 1332 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1332 k).Prime ∧ (cat k 1332).Prime :=
  by omega
private theorem exists_1333 (hd : 1333 % 10 = 1 ∨ 1333 % 10 = 3 ∨ 1333 % 10 = 7 ∨ 1333 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1333 k).Prime ∧ (cat k 1333).Prime :=
  ⟨7, by norm_num, by rw [show cat 1333 7 = 13337 by decide]; norm_num, by rw [show cat 7 1333 = 71333 by decide]; norm_num⟩
private theorem exists_1334 (hd : 1334 % 10 = 1 ∨ 1334 % 10 = 3 ∨ 1334 % 10 = 7 ∨ 1334 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1334 k).Prime ∧ (cat k 1334).Prime :=
  by omega
private theorem exists_1335 (hd : 1335 % 10 = 1 ∨ 1335 % 10 = 3 ∨ 1335 % 10 = 7 ∨ 1335 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1335 k).Prime ∧ (cat k 1335).Prime :=
  by omega
private theorem exists_1336 (hd : 1336 % 10 = 1 ∨ 1336 % 10 = 3 ∨ 1336 % 10 = 7 ∨ 1336 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1336 k).Prime ∧ (cat k 1336).Prime :=
  by omega
private theorem exists_1337 (hd : 1337 % 10 = 1 ∨ 1337 % 10 = 3 ∨ 1337 % 10 = 7 ∨ 1337 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1337 k).Prime ∧ (cat k 1337).Prime :=
  ⟨11, by norm_num, by rw [show cat 1337 11 = 133711 by decide]; norm_num, by rw [show cat 11 1337 = 111337 by decide]; norm_num⟩
private theorem exists_1338 (hd : 1338 % 10 = 1 ∨ 1338 % 10 = 3 ∨ 1338 % 10 = 7 ∨ 1338 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1338 k).Prime ∧ (cat k 1338).Prime :=
  by omega
private theorem exists_1339 (hd : 1339 % 10 = 1 ∨ 1339 % 10 = 3 ∨ 1339 % 10 = 7 ∨ 1339 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1339 k).Prime ∧ (cat k 1339).Prime :=
  ⟨7, by norm_num, by rw [show cat 1339 7 = 13397 by decide]; norm_num, by rw [show cat 7 1339 = 71339 by decide]; norm_num⟩
private theorem exists_1340 (hd : 1340 % 10 = 1 ∨ 1340 % 10 = 3 ∨ 1340 % 10 = 7 ∨ 1340 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1340 k).Prime ∧ (cat k 1340).Prime :=
  by omega
private theorem exists_1341 (hd : 1341 % 10 = 1 ∨ 1341 % 10 = 3 ∨ 1341 % 10 = 7 ∨ 1341 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1341 k).Prime ∧ (cat k 1341).Prime :=
  ⟨7, by norm_num, by rw [show cat 1341 7 = 13417 by decide]; norm_num, by rw [show cat 7 1341 = 71341 by decide]; norm_num⟩
private theorem exists_1342 (hd : 1342 % 10 = 1 ∨ 1342 % 10 = 3 ∨ 1342 % 10 = 7 ∨ 1342 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1342 k).Prime ∧ (cat k 1342).Prime :=
  by omega
private theorem exists_1343 (hd : 1343 % 10 = 1 ∨ 1343 % 10 = 3 ∨ 1343 % 10 = 7 ∨ 1343 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1343 k).Prime ∧ (cat k 1343).Prime :=
  ⟨53, by norm_num, by rw [show cat 1343 53 = 134353 by decide]; norm_num, by rw [show cat 53 1343 = 531343 by decide]; norm_num⟩
private theorem exists_1344 (hd : 1344 % 10 = 1 ∨ 1344 % 10 = 3 ∨ 1344 % 10 = 7 ∨ 1344 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1344 k).Prime ∧ (cat k 1344).Prime :=
  by omega
private theorem exists_1345 (hd : 1345 % 10 = 1 ∨ 1345 % 10 = 3 ∨ 1345 % 10 = 7 ∨ 1345 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1345 k).Prime ∧ (cat k 1345).Prime :=
  by omega
private theorem exists_1346 (hd : 1346 % 10 = 1 ∨ 1346 % 10 = 3 ∨ 1346 % 10 = 7 ∨ 1346 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1346 k).Prime ∧ (cat k 1346).Prime :=
  by omega
private theorem exists_1347 (hd : 1347 % 10 = 1 ∨ 1347 % 10 = 3 ∨ 1347 % 10 = 7 ∨ 1347 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1347 k).Prime ∧ (cat k 1347).Prime :=
  ⟨7, by norm_num, by rw [show cat 1347 7 = 13477 by decide]; norm_num, by rw [show cat 7 1347 = 71347 by decide]; norm_num⟩
private theorem exists_1348 (hd : 1348 % 10 = 1 ∨ 1348 % 10 = 3 ∨ 1348 % 10 = 7 ∨ 1348 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1348 k).Prime ∧ (cat k 1348).Prime :=
  by omega
private theorem exists_1349 (hd : 1349 % 10 = 1 ∨ 1349 % 10 = 3 ∨ 1349 % 10 = 7 ∨ 1349 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1349 k).Prime ∧ (cat k 1349).Prime :=
  ⟨21, by norm_num, by rw [show cat 1349 21 = 134921 by decide]; norm_num, by rw [show cat 21 1349 = 211349 by decide]; norm_num⟩
private theorem exists_1350 (hd : 1350 % 10 = 1 ∨ 1350 % 10 = 3 ∨ 1350 % 10 = 7 ∨ 1350 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1350 k).Prime ∧ (cat k 1350).Prime :=
  by omega
private theorem exists_1351 (hd : 1351 % 10 = 1 ∨ 1351 % 10 = 3 ∨ 1351 % 10 = 7 ∨ 1351 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1351 k).Prime ∧ (cat k 1351).Prime :=
  ⟨51, by norm_num, by rw [show cat 1351 51 = 135151 by decide]; norm_num, by rw [show cat 51 1351 = 511351 by decide]; norm_num⟩
private theorem exists_1352 (hd : 1352 % 10 = 1 ∨ 1352 % 10 = 3 ∨ 1352 % 10 = 7 ∨ 1352 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1352 k).Prime ∧ (cat k 1352).Prime :=
  by omega
private theorem exists_1353 (hd : 1353 % 10 = 1 ∨ 1353 % 10 = 3 ∨ 1353 % 10 = 7 ∨ 1353 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1353 k).Prime ∧ (cat k 1353).Prime :=
  ⟨7, by norm_num, by rw [show cat 1353 7 = 13537 by decide]; norm_num, by rw [show cat 7 1353 = 71353 by decide]; norm_num⟩
private theorem exists_1354 (hd : 1354 % 10 = 1 ∨ 1354 % 10 = 3 ∨ 1354 % 10 = 7 ∨ 1354 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1354 k).Prime ∧ (cat k 1354).Prime :=
  by omega
private theorem exists_1355 (hd : 1355 % 10 = 1 ∨ 1355 % 10 = 3 ∨ 1355 % 10 = 7 ∨ 1355 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1355 k).Prime ∧ (cat k 1355).Prime :=
  by omega
private theorem exists_1356 (hd : 1356 % 10 = 1 ∨ 1356 % 10 = 3 ∨ 1356 % 10 = 7 ∨ 1356 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1356 k).Prime ∧ (cat k 1356).Prime :=
  by omega
private theorem exists_1357 (hd : 1357 % 10 = 1 ∨ 1357 % 10 = 3 ∨ 1357 % 10 = 7 ∨ 1357 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1357 k).Prime ∧ (cat k 1357).Prime :=
  ⟨27, by norm_num, by rw [show cat 1357 27 = 135727 by decide]; norm_num, by rw [show cat 27 1357 = 271357 by decide]; norm_num⟩
private theorem exists_1358 (hd : 1358 % 10 = 1 ∨ 1358 % 10 = 3 ∨ 1358 % 10 = 7 ∨ 1358 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1358 k).Prime ∧ (cat k 1358).Prime :=
  by omega
private theorem exists_1359 (hd : 1359 % 10 = 1 ∨ 1359 % 10 = 3 ∨ 1359 % 10 = 7 ∨ 1359 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1359 k).Prime ∧ (cat k 1359).Prime :=
  ⟨7, by norm_num, by rw [show cat 1359 7 = 13597 by decide]; norm_num, by rw [show cat 7 1359 = 71359 by decide]; norm_num⟩
private theorem exists_1360 (hd : 1360 % 10 = 1 ∨ 1360 % 10 = 3 ∨ 1360 % 10 = 7 ∨ 1360 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1360 k).Prime ∧ (cat k 1360).Prime :=
  by omega
private theorem exists_1361 (hd : 1361 % 10 = 1 ∨ 1361 % 10 = 3 ∨ 1361 % 10 = 7 ∨ 1361 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1361 k).Prime ∧ (cat k 1361).Prime :=
  ⟨63, by norm_num, by rw [show cat 1361 63 = 136163 by decide]; norm_num, by rw [show cat 63 1361 = 631361 by decide]; norm_num⟩
private theorem exists_1362 (hd : 1362 % 10 = 1 ∨ 1362 % 10 = 3 ∨ 1362 % 10 = 7 ∨ 1362 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1362 k).Prime ∧ (cat k 1362).Prime :=
  by omega
private theorem exists_1363 (hd : 1363 % 10 = 1 ∨ 1363 % 10 = 3 ∨ 1363 % 10 = 7 ∨ 1363 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1363 k).Prime ∧ (cat k 1363).Prime :=
  ⟨27, by norm_num, by rw [show cat 1363 27 = 136327 by decide]; norm_num, by rw [show cat 27 1363 = 271363 by decide]; norm_num⟩
private theorem exists_1364 (hd : 1364 % 10 = 1 ∨ 1364 % 10 = 3 ∨ 1364 % 10 = 7 ∨ 1364 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1364 k).Prime ∧ (cat k 1364).Prime :=
  by omega
private theorem exists_1365 (hd : 1365 % 10 = 1 ∨ 1365 % 10 = 3 ∨ 1365 % 10 = 7 ∨ 1365 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1365 k).Prime ∧ (cat k 1365).Prime :=
  by omega
private theorem exists_1366 (hd : 1366 % 10 = 1 ∨ 1366 % 10 = 3 ∨ 1366 % 10 = 7 ∨ 1366 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1366 k).Prime ∧ (cat k 1366).Prime :=
  by omega
private theorem exists_1367 (hd : 1367 % 10 = 1 ∨ 1367 % 10 = 3 ∨ 1367 % 10 = 7 ∨ 1367 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1367 k).Prime ∧ (cat k 1367).Prime :=
  ⟨9, by norm_num, by rw [show cat 1367 9 = 13679 by decide]; norm_num, by rw [show cat 9 1367 = 91367 by decide]; norm_num⟩
private theorem exists_1368 (hd : 1368 % 10 = 1 ∨ 1368 % 10 = 3 ∨ 1368 % 10 = 7 ∨ 1368 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1368 k).Prime ∧ (cat k 1368).Prime :=
  by omega
private theorem exists_1369 (hd : 1369 % 10 = 1 ∨ 1369 % 10 = 3 ∨ 1369 % 10 = 7 ∨ 1369 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1369 k).Prime ∧ (cat k 1369).Prime :=
  ⟨1, by norm_num, by rw [show cat 1369 1 = 13691 by decide]; norm_num, by rw [show cat 1 1369 = 11369 by decide]; norm_num⟩
private theorem exists_1370 (hd : 1370 % 10 = 1 ∨ 1370 % 10 = 3 ∨ 1370 % 10 = 7 ∨ 1370 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1370 k).Prime ∧ (cat k 1370).Prime :=
  by omega
private theorem exists_1371 (hd : 1371 % 10 = 1 ∨ 1371 % 10 = 3 ∨ 1371 % 10 = 7 ∨ 1371 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1371 k).Prime ∧ (cat k 1371).Prime :=
  ⟨31, by norm_num, by rw [show cat 1371 31 = 137131 by decide]; norm_num, by rw [show cat 31 1371 = 311371 by decide]; norm_num⟩
private theorem exists_1372 (hd : 1372 % 10 = 1 ∨ 1372 % 10 = 3 ∨ 1372 % 10 = 7 ∨ 1372 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1372 k).Prime ∧ (cat k 1372).Prime :=
  by omega
private theorem exists_1373 (hd : 1373 % 10 = 1 ∨ 1373 % 10 = 3 ∨ 1373 % 10 = 7 ∨ 1373 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1373 k).Prime ∧ (cat k 1373).Prime :=
  ⟨21, by norm_num, by rw [show cat 1373 21 = 137321 by decide]; norm_num, by rw [show cat 21 1373 = 211373 by decide]; norm_num⟩
private theorem exists_1374 (hd : 1374 % 10 = 1 ∨ 1374 % 10 = 3 ∨ 1374 % 10 = 7 ∨ 1374 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1374 k).Prime ∧ (cat k 1374).Prime :=
  by omega
private theorem exists_1375 (hd : 1375 % 10 = 1 ∨ 1375 % 10 = 3 ∨ 1375 % 10 = 7 ∨ 1375 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1375 k).Prime ∧ (cat k 1375).Prime :=
  by omega
private theorem exists_1376 (hd : 1376 % 10 = 1 ∨ 1376 % 10 = 3 ∨ 1376 % 10 = 7 ∨ 1376 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1376 k).Prime ∧ (cat k 1376).Prime :=
  by omega
private theorem exists_1377 (hd : 1377 % 10 = 1 ∨ 1377 % 10 = 3 ∨ 1377 % 10 = 7 ∨ 1377 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1377 k).Prime ∧ (cat k 1377).Prime :=
  ⟨43, by norm_num, by rw [show cat 1377 43 = 137743 by decide]; norm_num, by rw [show cat 43 1377 = 431377 by decide]; norm_num⟩
private theorem exists_1378 (hd : 1378 % 10 = 1 ∨ 1378 % 10 = 3 ∨ 1378 % 10 = 7 ∨ 1378 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1378 k).Prime ∧ (cat k 1378).Prime :=
  by omega
private theorem exists_1379 (hd : 1379 % 10 = 1 ∨ 1379 % 10 = 3 ∨ 1379 % 10 = 7 ∨ 1379 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1379 k).Prime ∧ (cat k 1379).Prime :=
  ⟨41, by norm_num, by rw [show cat 1379 41 = 137941 by decide]; norm_num, by rw [show cat 41 1379 = 411379 by decide]; norm_num⟩
private theorem exists_1380 (hd : 1380 % 10 = 1 ∨ 1380 % 10 = 3 ∨ 1380 % 10 = 7 ∨ 1380 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1380 k).Prime ∧ (cat k 1380).Prime :=
  by omega
private theorem exists_1381 (hd : 1381 % 10 = 1 ∨ 1381 % 10 = 3 ∨ 1381 % 10 = 7 ∨ 1381 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1381 k).Prime ∧ (cat k 1381).Prime :=
  ⟨13, by norm_num, by rw [show cat 1381 13 = 138113 by decide]; norm_num, by rw [show cat 13 1381 = 131381 by decide]; norm_num⟩
private theorem exists_1382 (hd : 1382 % 10 = 1 ∨ 1382 % 10 = 3 ∨ 1382 % 10 = 7 ∨ 1382 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1382 k).Prime ∧ (cat k 1382).Prime :=
  by omega
private theorem exists_1383 (hd : 1383 % 10 = 1 ∨ 1383 % 10 = 3 ∨ 1383 % 10 = 7 ∨ 1383 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1383 k).Prime ∧ (cat k 1383).Prime :=
  ⟨1, by norm_num, by rw [show cat 1383 1 = 13831 by decide]; norm_num, by rw [show cat 1 1383 = 11383 by decide]; norm_num⟩
private theorem exists_1384 (hd : 1384 % 10 = 1 ∨ 1384 % 10 = 3 ∨ 1384 % 10 = 7 ∨ 1384 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1384 k).Prime ∧ (cat k 1384).Prime :=
  by omega
private theorem exists_1385 (hd : 1385 % 10 = 1 ∨ 1385 % 10 = 3 ∨ 1385 % 10 = 7 ∨ 1385 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1385 k).Prime ∧ (cat k 1385).Prime :=
  by omega
private theorem exists_1386 (hd : 1386 % 10 = 1 ∨ 1386 % 10 = 3 ∨ 1386 % 10 = 7 ∨ 1386 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1386 k).Prime ∧ (cat k 1386).Prime :=
  by omega
private theorem exists_1387 (hd : 1387 % 10 = 1 ∨ 1387 % 10 = 3 ∨ 1387 % 10 = 7 ∨ 1387 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1387 k).Prime ∧ (cat k 1387).Prime :=
  ⟨3, by norm_num, by rw [show cat 1387 3 = 13873 by decide]; norm_num, by rw [show cat 3 1387 = 31387 by decide]; norm_num⟩
private theorem exists_1388 (hd : 1388 % 10 = 1 ∨ 1388 % 10 = 3 ∨ 1388 % 10 = 7 ∨ 1388 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1388 k).Prime ∧ (cat k 1388).Prime :=
  by omega
private theorem exists_1389 (hd : 1389 % 10 = 1 ∨ 1389 % 10 = 3 ∨ 1389 % 10 = 7 ∨ 1389 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1389 k).Prime ∧ (cat k 1389).Prime :=
  ⟨37, by norm_num, by rw [show cat 1389 37 = 138937 by decide]; norm_num, by rw [show cat 37 1389 = 371389 by decide]; norm_num⟩
private theorem exists_1390 (hd : 1390 % 10 = 1 ∨ 1390 % 10 = 3 ∨ 1390 % 10 = 7 ∨ 1390 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1390 k).Prime ∧ (cat k 1390).Prime :=
  by omega
private theorem exists_1391 (hd : 1391 % 10 = 1 ∨ 1391 % 10 = 3 ∨ 1391 % 10 = 7 ∨ 1391 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1391 k).Prime ∧ (cat k 1391).Prime :=
  ⟨3, by norm_num, by rw [show cat 1391 3 = 13913 by decide]; norm_num, by rw [show cat 3 1391 = 31391 by decide]; norm_num⟩
private theorem exists_1392 (hd : 1392 % 10 = 1 ∨ 1392 % 10 = 3 ∨ 1392 % 10 = 7 ∨ 1392 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1392 k).Prime ∧ (cat k 1392).Prime :=
  by omega
private theorem exists_1393 (hd : 1393 % 10 = 1 ∨ 1393 % 10 = 3 ∨ 1393 % 10 = 7 ∨ 1393 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1393 k).Prime ∧ (cat k 1393).Prime :=
  ⟨1, by norm_num, by rw [show cat 1393 1 = 13931 by decide]; norm_num, by rw [show cat 1 1393 = 11393 by decide]; norm_num⟩
private theorem exists_1394 (hd : 1394 % 10 = 1 ∨ 1394 % 10 = 3 ∨ 1394 % 10 = 7 ∨ 1394 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1394 k).Prime ∧ (cat k 1394).Prime :=
  by omega
private theorem exists_1395 (hd : 1395 % 10 = 1 ∨ 1395 % 10 = 3 ∨ 1395 % 10 = 7 ∨ 1395 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1395 k).Prime ∧ (cat k 1395).Prime :=
  by omega
private theorem exists_1396 (hd : 1396 % 10 = 1 ∨ 1396 % 10 = 3 ∨ 1396 % 10 = 7 ∨ 1396 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1396 k).Prime ∧ (cat k 1396).Prime :=
  by omega
private theorem exists_1397 (hd : 1397 % 10 = 1 ∨ 1397 % 10 = 3 ∨ 1397 % 10 = 7 ∨ 1397 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1397 k).Prime ∧ (cat k 1397).Prime :=
  ⟨39, by norm_num, by rw [show cat 1397 39 = 139739 by decide]; norm_num, by rw [show cat 39 1397 = 391397 by decide]; norm_num⟩
private theorem exists_1398 (hd : 1398 % 10 = 1 ∨ 1398 % 10 = 3 ∨ 1398 % 10 = 7 ∨ 1398 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1398 k).Prime ∧ (cat k 1398).Prime :=
  by omega
private theorem exists_1399 (hd : 1399 % 10 = 1 ∨ 1399 % 10 = 3 ∨ 1399 % 10 = 7 ∨ 1399 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1399 k).Prime ∧ (cat k 1399).Prime :=
  ⟨7, by norm_num, by rw [show cat 1399 7 = 13997 by decide]; norm_num, by rw [show cat 7 1399 = 71399 by decide]; norm_num⟩
private theorem exists_1400 (hd : 1400 % 10 = 1 ∨ 1400 % 10 = 3 ∨ 1400 % 10 = 7 ∨ 1400 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1400 k).Prime ∧ (cat k 1400).Prime :=
  by omega

private theorem block_1251_1275 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1275) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_1251 h1
  · exact exists_1252 h1
  · exact exists_1253 h1
  · exact exists_1254 h1
  · exact exists_1255 h1
  · exact exists_1256 h1
  · exact exists_1257 h1
  · exact exists_1258 h1
  · exact exists_1259 h1
  · exact exists_1260 h1
  · exact exists_1261 h1
  · exact exists_1262 h1
  · exact exists_1263 h1
  · exact exists_1264 h1
  · exact exists_1265 h1
  · exact exists_1266 h1
  · exact exists_1267 h1
  · exact exists_1268 h1
  · exact exists_1269 h1
  · exact exists_1270 h1
  · exact exists_1271 h1
  · exact exists_1272 h1
  · exact exists_1273 h1
  · exact exists_1274 h1
  · exact exists_1275 h1
private theorem block_1276_1300 (n : ℕ) (hlo : 1276 ≤ n) (hhi : n ≤ 1300) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_1276 h1
  · exact exists_1277 h1
  · exact exists_1278 h1
  · exact exists_1279 h1
  · exact exists_1280 h1
  · exact exists_1281 h1
  · exact exists_1282 h1
  · exact exists_1283 h1
  · exact exists_1284 h1
  · exact exists_1285 h1
  · exact exists_1286 h1
  · exact exists_1287 h1
  · exact exists_1288 h1
  · exact exists_1289 h1
  · exact exists_1290 h1
  · exact exists_1291 h1
  · exact exists_1292 h1
  · exact exists_1293 h1
  · exact exists_1294 h1
  · exact exists_1295 h1
  · exact exists_1296 h1
  · exact exists_1297 h1
  · exact exists_1298 h1
  · exact exists_1299 h1
  · exact exists_1300 h1
private theorem block_1301_1325 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1325) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_1301 h1
  · exact exists_1302 h1
  · exact exists_1303 h1
  · exact exists_1304 h1
  · exact exists_1305 h1
  · exact exists_1306 h1
  · exact exists_1307 h1
  · exact exists_1308 h1
  · exact exists_1309 h1
  · exact exists_1310 h1
  · exact exists_1311 h1
  · exact exists_1312 h1
  · exact exists_1313 h1
  · exact exists_1314 h1
  · exact exists_1315 h1
  · exact exists_1316 h1
  · exact exists_1317 h1
  · exact exists_1318 h1
  · exact exists_1319 h1
  · exact exists_1320 h1
  · exact exists_1321 h1
  · exact exists_1322 h1
  · exact exists_1323 h1
  · exact exists_1324 h1
  · exact exists_1325 h1
private theorem block_1326_1350 (n : ℕ) (hlo : 1326 ≤ n) (hhi : n ≤ 1350) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_1326 h1
  · exact exists_1327 h1
  · exact exists_1328 h1
  · exact exists_1329 h1
  · exact exists_1330 h1
  · exact exists_1331 h1
  · exact exists_1332 h1
  · exact exists_1333 h1
  · exact exists_1334 h1
  · exact exists_1335 h1
  · exact exists_1336 h1
  · exact exists_1337 h1
  · exact exists_1338 h1
  · exact exists_1339 h1
  · exact exists_1340 h1
  · exact exists_1341 h1
  · exact exists_1342 h1
  · exact exists_1343 h1
  · exact exists_1344 h1
  · exact exists_1345 h1
  · exact exists_1346 h1
  · exact exists_1347 h1
  · exact exists_1348 h1
  · exact exists_1349 h1
  · exact exists_1350 h1
private theorem block_1351_1375 (n : ℕ) (hlo : 1351 ≤ n) (hhi : n ≤ 1375) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_1351 h1
  · exact exists_1352 h1
  · exact exists_1353 h1
  · exact exists_1354 h1
  · exact exists_1355 h1
  · exact exists_1356 h1
  · exact exists_1357 h1
  · exact exists_1358 h1
  · exact exists_1359 h1
  · exact exists_1360 h1
  · exact exists_1361 h1
  · exact exists_1362 h1
  · exact exists_1363 h1
  · exact exists_1364 h1
  · exact exists_1365 h1
  · exact exists_1366 h1
  · exact exists_1367 h1
  · exact exists_1368 h1
  · exact exists_1369 h1
  · exact exists_1370 h1
  · exact exists_1371 h1
  · exact exists_1372 h1
  · exact exists_1373 h1
  · exact exists_1374 h1
  · exact exists_1375 h1
private theorem block_1376_1400 (n : ℕ) (hlo : 1376 ≤ n) (hhi : n ≤ 1400) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_1376 h1
  · exact exists_1377 h1
  · exact exists_1378 h1
  · exact exists_1379 h1
  · exact exists_1380 h1
  · exact exists_1381 h1
  · exact exists_1382 h1
  · exact exists_1383 h1
  · exact exists_1384 h1
  · exact exists_1385 h1
  · exact exists_1386 h1
  · exact exists_1387 h1
  · exact exists_1388 h1
  · exact exists_1389 h1
  · exact exists_1390 h1
  · exact exists_1391 h1
  · exact exists_1392 h1
  · exact exists_1393 h1
  · exact exists_1394 h1
  · exact exists_1395 h1
  · exact exists_1396 h1
  · exact exists_1397 h1
  · exact exists_1398 h1
  · exact exists_1399 h1
  · exact exists_1400 h1

private theorem of_range (n : ℕ) (hlo : 1251 ≤ n) (hN : n ≤ 1400) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  rcases Nat.lt_or_ge n 1276 with h1276 | h1276
  · exact block_1251_1275 n hlo (Nat.lt_succ_iff.mp h1276) h0 h1
  rcases Nat.lt_or_ge n 1301 with h1301 | h1301
  · exact block_1276_1300 n h1276 (Nat.lt_succ_iff.mp h1301) h0 h1
  rcases Nat.lt_or_ge n 1326 with h1326 | h1326
  · exact block_1301_1325 n h1301 (Nat.lt_succ_iff.mp h1326) h0 h1
  rcases Nat.lt_or_ge n 1351 with h1351 | h1351
  · exact block_1326_1350 n h1326 (Nat.lt_succ_iff.mp h1351) h0 h1
  rcases Nat.lt_or_ge n 1376 with h1376 | h1376
  · exact block_1351_1375 n h1351 (Nat.lt_succ_iff.mp h1376) h0 h1
  exact block_1376_1400 n h1376 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 1250 < n → n ≤ 1400 → 0 < n → n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9 → ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime

def H2 : Prop := ∀ n : ℕ, 1400 < n → 0 < n → n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9 → ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 1251 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a243374_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1400
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a243374_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
