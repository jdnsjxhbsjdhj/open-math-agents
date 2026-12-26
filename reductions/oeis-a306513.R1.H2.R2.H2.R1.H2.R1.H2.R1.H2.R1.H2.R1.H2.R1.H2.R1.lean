import OMAReductions.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306513.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1400 (cases in [1251, 1400]). -/

namespace OMA.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1251 (he : Even 1251) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1251 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1251 + 2 ∧ (p ≠ q ∨ (1251 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1252 (he : Even 1252) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1252 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1252 + 2 ∧ (p ≠ q ∨ (1252 + 1).Prime)) :=
  Or.inl ⟨3, 2503, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 (he : Even 1253) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1253 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1253 + 2 ∧ (p ≠ q ∨ (1253 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1254 (he : Even 1254) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1254 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1254 + 2 ∧ (p ≠ q ∨ (1254 + 1).Prime)) :=
  Or.inl ⟨7, 2503, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 (he : Even 1255) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1255 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1255 + 2 ∧ (p ≠ q ∨ (1255 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1256 (he : Even 1256) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1256 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1256 + 2 ∧ (p ≠ q ∨ (1256 + 1).Prime)) :=
  Or.inl ⟨11, 2503, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 (he : Even 1257) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1257 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1257 + 2 ∧ (p ≠ q ∨ (1257 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1258 (he : Even 1258) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1258 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1258 + 2 ∧ (p ≠ q ∨ (1258 + 1).Prime)) :=
  Or.inl ⟨41, 2477, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 (he : Even 1259) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1259 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1259 + 2 ∧ (p ≠ q ∨ (1259 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1260 (he : Even 1260) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1260 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1260 + 2 ∧ (p ≠ q ∨ (1260 + 1).Prime)) :=
  Or.inl ⟨19, 2503, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 (he : Even 1261) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1261 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1261 + 2 ∧ (p ≠ q ∨ (1261 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1262 (he : Even 1262) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1262 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1262 + 2 ∧ (p ≠ q ∨ (1262 + 1).Prime)) :=
  Or.inl ⟨5, 2521, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 (he : Even 1263) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1263 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1263 + 2 ∧ (p ≠ q ∨ (1263 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1264 (he : Even 1264) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1264 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1264 + 2 ∧ (p ≠ q ∨ (1264 + 1).Prime)) :=
  Or.inl ⟨53, 2477, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 (he : Even 1265) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1265 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1265 + 2 ∧ (p ≠ q ∨ (1265 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1266 (he : Even 1266) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1266 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1266 + 2 ∧ (p ≠ q ∨ (1266 + 1).Prime)) :=
  Or.inl ⟨3, 2531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 (he : Even 1267) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1267 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1267 + 2 ∧ (p ≠ q ∨ (1267 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1268 (he : Even 1268) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1268 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1268 + 2 ∧ (p ≠ q ∨ (1268 + 1).Prime)) :=
  Or.inl ⟨7, 2531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 (he : Even 1269) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1269 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1269 + 2 ∧ (p ≠ q ∨ (1269 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1270 (he : Even 1270) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1270 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1270 + 2 ∧ (p ≠ q ∨ (1270 + 1).Prime)) :=
  Or.inl ⟨3, 2539, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 (he : Even 1271) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1271 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1271 + 2 ∧ (p ≠ q ∨ (1271 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1272 (he : Even 1272) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1272 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1272 + 2 ∧ (p ≠ q ∨ (1272 + 1).Prime)) :=
  Or.inl ⟨3, 2543, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 (he : Even 1273) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1273 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1273 + 2 ∧ (p ≠ q ∨ (1273 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1274 (he : Even 1274) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1274 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1274 + 2 ∧ (p ≠ q ∨ (1274 + 1).Prime)) :=
  Or.inl ⟨7, 2543, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 (he : Even 1275) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1275 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1275 + 2 ∧ (p ≠ q ∨ (1275 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1276 (he : Even 1276) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1276 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1276 + 2 ∧ (p ≠ q ∨ (1276 + 1).Prime)) :=
  Or.inl ⟨3, 2551, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 (he : Even 1277) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1277 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1277 + 2 ∧ (p ≠ q ∨ (1277 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1278 (he : Even 1278) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1278 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1278 + 2 ∧ (p ≠ q ∨ (1278 + 1).Prime)) :=
  Or.inl ⟨7, 2551, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 (he : Even 1279) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1279 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1279 + 2 ∧ (p ≠ q ∨ (1279 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1280 (he : Even 1280) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1280 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1280 + 2 ∧ (p ≠ q ∨ (1280 + 1).Prime)) :=
  Or.inl ⟨5, 2557, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 (he : Even 1281) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1281 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1281 + 2 ∧ (p ≠ q ∨ (1281 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1282 (he : Even 1282) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1282 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1282 + 2 ∧ (p ≠ q ∨ (1282 + 1).Prime)) :=
  Or.inl ⟨17, 2549, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 (he : Even 1283) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1283 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1283 + 2 ∧ (p ≠ q ∨ (1283 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1284 (he : Even 1284) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1284 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1284 + 2 ∧ (p ≠ q ∨ (1284 + 1).Prime)) :=
  Or.inl ⟨13, 2557, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 (he : Even 1285) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1285 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1285 + 2 ∧ (p ≠ q ∨ (1285 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1286 (he : Even 1286) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1286 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1286 + 2 ∧ (p ≠ q ∨ (1286 + 1).Prime)) :=
  Or.inl ⟨17, 2557, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 (he : Even 1287) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1287 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1287 + 2 ∧ (p ≠ q ∨ (1287 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1288 (he : Even 1288) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1288 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1288 + 2 ∧ (p ≠ q ∨ (1288 + 1).Prime)) :=
  Or.inl ⟨29, 2549, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 (he : Even 1289) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1289 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1289 + 2 ∧ (p ≠ q ∨ (1289 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1290 (he : Even 1290) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1290 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1290 + 2 ∧ (p ≠ q ∨ (1290 + 1).Prime)) :=
  Or.inl ⟨3, 2579, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 (he : Even 1291) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1291 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1291 + 2 ∧ (p ≠ q ∨ (1291 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1292 (he : Even 1292) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1292 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1292 + 2 ∧ (p ≠ q ∨ (1292 + 1).Prime)) :=
  Or.inl ⟨7, 2579, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 (he : Even 1293) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1293 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1293 + 2 ∧ (p ≠ q ∨ (1293 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1294 (he : Even 1294) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1294 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1294 + 2 ∧ (p ≠ q ∨ (1294 + 1).Prime)) :=
  Or.inl ⟨11, 2579, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 (he : Even 1295) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1295 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1295 + 2 ∧ (p ≠ q ∨ (1295 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1296 (he : Even 1296) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1296 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1296 + 2 ∧ (p ≠ q ∨ (1296 + 1).Prime)) :=
  Or.inl ⟨3, 2591, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 (he : Even 1297) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1297 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1297 + 2 ∧ (p ≠ q ∨ (1297 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1298 (he : Even 1298) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1298 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1298 + 2 ∧ (p ≠ q ∨ (1298 + 1).Prime)) :=
  Or.inl ⟨5, 2593, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 (he : Even 1299) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1299 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1299 + 2 ∧ (p ≠ q ∨ (1299 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1300 (he : Even 1300) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1300 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1300 + 2 ∧ (p ≠ q ∨ (1300 + 1).Prime)) :=
  Or.inl ⟨11, 2591, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1301 (he : Even 1301) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1301 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1301 + 2 ∧ (p ≠ q ∨ (1301 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1302 (he : Even 1302) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1302 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1302 + 2 ∧ (p ≠ q ∨ (1302 + 1).Prime)) :=
  Or.inl ⟨13, 2593, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 (he : Even 1303) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1303 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1303 + 2 ∧ (p ≠ q ∨ (1303 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1304 (he : Even 1304) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1304 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1304 + 2 ∧ (p ≠ q ∨ (1304 + 1).Prime)) :=
  Or.inl ⟨17, 2593, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 (he : Even 1305) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1305 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1305 + 2 ∧ (p ≠ q ∨ (1305 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1306 (he : Even 1306) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1306 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1306 + 2 ∧ (p ≠ q ∨ (1306 + 1).Prime)) :=
  Or.inl ⟨5, 2609, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1307 (he : Even 1307) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1307 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1307 + 2 ∧ (p ≠ q ∨ (1307 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1308 (he : Even 1308) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1308 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1308 + 2 ∧ (p ≠ q ∨ (1308 + 1).Prime)) :=
  Or.inl ⟨61, 2557, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 (he : Even 1309) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1309 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1309 + 2 ∧ (p ≠ q ∨ (1309 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1310 (he : Even 1310) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1310 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1310 + 2 ∧ (p ≠ q ∨ (1310 + 1).Prime)) :=
  Or.inl ⟨5, 2617, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1311 (he : Even 1311) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1311 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1311 + 2 ∧ (p ≠ q ∨ (1311 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1312 (he : Even 1312) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1312 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1312 + 2 ∧ (p ≠ q ∨ (1312 + 1).Prime)) :=
  Or.inl ⟨5, 2621, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 (he : Even 1313) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1313 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1313 + 2 ∧ (p ≠ q ∨ (1313 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1314 (he : Even 1314) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1314 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1314 + 2 ∧ (p ≠ q ∨ (1314 + 1).Prime)) :=
  Or.inl ⟨13, 2617, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1315 (he : Even 1315) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1315 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1315 + 2 ∧ (p ≠ q ∨ (1315 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1316 (he : Even 1316) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1316 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1316 + 2 ∧ (p ≠ q ∨ (1316 + 1).Prime)) :=
  Or.inl ⟨13, 2621, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 (he : Even 1317) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1317 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1317 + 2 ∧ (p ≠ q ∨ (1317 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1318 (he : Even 1318) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1318 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1318 + 2 ∧ (p ≠ q ∨ (1318 + 1).Prime)) :=
  Or.inl ⟨5, 2633, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 (he : Even 1319) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1319 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1319 + 2 ∧ (p ≠ q ∨ (1319 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1320 (he : Even 1320) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1320 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1320 + 2 ∧ (p ≠ q ∨ (1320 + 1).Prime)) :=
  Or.inl ⟨103, 2539, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1321 (he : Even 1321) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1321 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1321 + 2 ∧ (p ≠ q ∨ (1321 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1322 (he : Even 1322) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1322 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1322 + 2 ∧ (p ≠ q ∨ (1322 + 1).Prime)) :=
  Or.inl ⟨13, 2633, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1323 (he : Even 1323) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1323 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1323 + 2 ∧ (p ≠ q ∨ (1323 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1324 (he : Even 1324) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1324 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1324 + 2 ∧ (p ≠ q ∨ (1324 + 1).Prime)) :=
  Or.inl ⟨3, 2647, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1325 (he : Even 1325) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1325 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1325 + 2 ∧ (p ≠ q ∨ (1325 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1326 (he : Even 1326) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1326 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1326 + 2 ∧ (p ≠ q ∨ (1326 + 1).Prime)) :=
  Or.inl ⟨7, 2647, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1327 (he : Even 1327) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1327 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1327 + 2 ∧ (p ≠ q ∨ (1327 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1328 (he : Even 1328) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1328 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1328 + 2 ∧ (p ≠ q ∨ (1328 + 1).Prime)) :=
  Or.inl ⟨11, 2647, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1329 (he : Even 1329) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1329 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1329 + 2 ∧ (p ≠ q ∨ (1329 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1330 (he : Even 1330) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1330 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1330 + 2 ∧ (p ≠ q ∨ (1330 + 1).Prime)) :=
  Or.inl ⟨3, 2659, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1331 (he : Even 1331) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1331 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1331 + 2 ∧ (p ≠ q ∨ (1331 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1332 (he : Even 1332) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1332 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1332 + 2 ∧ (p ≠ q ∨ (1332 + 1).Prime)) :=
  Or.inl ⟨3, 2663, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1333 (he : Even 1333) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1333 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1333 + 2 ∧ (p ≠ q ∨ (1333 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1334 (he : Even 1334) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1334 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1334 + 2 ∧ (p ≠ q ∨ (1334 + 1).Prime)) :=
  Or.inl ⟨7, 2663, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1335 (he : Even 1335) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1335 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1335 + 2 ∧ (p ≠ q ∨ (1335 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1336 (he : Even 1336) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1336 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1336 + 2 ∧ (p ≠ q ∨ (1336 + 1).Prime)) :=
  Or.inl ⟨3, 2671, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1337 (he : Even 1337) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1337 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1337 + 2 ∧ (p ≠ q ∨ (1337 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1338 (he : Even 1338) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1338 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1338 + 2 ∧ (p ≠ q ∨ (1338 + 1).Prime)) :=
  Or.inl ⟨7, 2671, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1339 (he : Even 1339) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1339 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1339 + 2 ∧ (p ≠ q ∨ (1339 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1340 (he : Even 1340) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1340 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1340 + 2 ∧ (p ≠ q ∨ (1340 + 1).Prime)) :=
  Or.inl ⟨5, 2677, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1341 (he : Even 1341) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1341 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1341 + 2 ∧ (p ≠ q ∨ (1341 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1342 (he : Even 1342) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1342 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1342 + 2 ∧ (p ≠ q ∨ (1342 + 1).Prime)) :=
  Or.inl ⟨3, 2683, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1343 (he : Even 1343) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1343 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1343 + 2 ∧ (p ≠ q ∨ (1343 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1344 (he : Even 1344) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1344 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1344 + 2 ∧ (p ≠ q ∨ (1344 + 1).Prime)) :=
  Or.inl ⟨3, 2687, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 (he : Even 1345) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1345 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1345 + 2 ∧ (p ≠ q ∨ (1345 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1346 (he : Even 1346) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1346 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1346 + 2 ∧ (p ≠ q ∨ (1346 + 1).Prime)) :=
  Or.inl ⟨5, 2689, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1347 (he : Even 1347) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1347 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1347 + 2 ∧ (p ≠ q ∨ (1347 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1348 (he : Even 1348) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1348 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1348 + 2 ∧ (p ≠ q ∨ (1348 + 1).Prime)) :=
  Or.inl ⟨5, 2693, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1349 (he : Even 1349) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1349 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1349 + 2 ∧ (p ≠ q ∨ (1349 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1350 (he : Even 1350) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1350 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1350 + 2 ∧ (p ≠ q ∨ (1350 + 1).Prime)) :=
  Or.inl ⟨3, 2699, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1351 (he : Even 1351) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1351 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1351 + 2 ∧ (p ≠ q ∨ (1351 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1352 (he : Even 1352) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1352 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1352 + 2 ∧ (p ≠ q ∨ (1352 + 1).Prime)) :=
  Or.inl ⟨7, 2699, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1353 (he : Even 1353) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1353 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1353 + 2 ∧ (p ≠ q ∨ (1353 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1354 (he : Even 1354) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1354 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1354 + 2 ∧ (p ≠ q ∨ (1354 + 1).Prime)) :=
  Or.inl ⟨3, 2707, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1355 (he : Even 1355) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1355 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1355 + 2 ∧ (p ≠ q ∨ (1355 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1356 (he : Even 1356) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1356 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1356 + 2 ∧ (p ≠ q ∨ (1356 + 1).Prime)) :=
  Or.inl ⟨3, 2711, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1357 (he : Even 1357) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1357 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1357 + 2 ∧ (p ≠ q ∨ (1357 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1358 (he : Even 1358) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1358 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1358 + 2 ∧ (p ≠ q ∨ (1358 + 1).Prime)) :=
  Or.inl ⟨5, 2713, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1359 (he : Even 1359) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1359 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1359 + 2 ∧ (p ≠ q ∨ (1359 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1360 (he : Even 1360) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1360 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1360 + 2 ∧ (p ≠ q ∨ (1360 + 1).Prime)) :=
  Or.inl ⟨3, 2719, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1361 (he : Even 1361) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1361 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1361 + 2 ∧ (p ≠ q ∨ (1361 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1362 (he : Even 1362) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1362 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1362 + 2 ∧ (p ≠ q ∨ (1362 + 1).Prime)) :=
  Or.inl ⟨7, 2719, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1363 (he : Even 1363) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1363 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1363 + 2 ∧ (p ≠ q ∨ (1363 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1364 (he : Even 1364) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1364 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1364 + 2 ∧ (p ≠ q ∨ (1364 + 1).Prime)) :=
  Or.inl ⟨11, 2719, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1365 (he : Even 1365) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1365 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1365 + 2 ∧ (p ≠ q ∨ (1365 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1366 (he : Even 1366) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1366 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1366 + 2 ∧ (p ≠ q ∨ (1366 + 1).Prime)) :=
  Or.inl ⟨3, 2731, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1367 (he : Even 1367) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1367 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1367 + 2 ∧ (p ≠ q ∨ (1367 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1368 (he : Even 1368) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1368 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1368 + 2 ∧ (p ≠ q ∨ (1368 + 1).Prime)) :=
  Or.inl ⟨7, 2731, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1369 (he : Even 1369) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1369 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1369 + 2 ∧ (p ≠ q ∨ (1369 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1370 (he : Even 1370) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1370 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1370 + 2 ∧ (p ≠ q ∨ (1370 + 1).Prime)) :=
  Or.inl ⟨11, 2731, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1371 (he : Even 1371) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1371 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1371 + 2 ∧ (p ≠ q ∨ (1371 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1372 (he : Even 1372) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1372 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1372 + 2 ∧ (p ≠ q ∨ (1372 + 1).Prime)) :=
  Or.inl ⟨5, 2741, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1373 (he : Even 1373) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1373 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1373 + 2 ∧ (p ≠ q ∨ (1373 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1374 (he : Even 1374) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1374 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1374 + 2 ∧ (p ≠ q ∨ (1374 + 1).Prime)) :=
  Or.inl ⟨19, 2731, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1375 (he : Even 1375) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1375 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1375 + 2 ∧ (p ≠ q ∨ (1375 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1376 (he : Even 1376) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1376 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1376 + 2 ∧ (p ≠ q ∨ (1376 + 1).Prime)) :=
  Or.inl ⟨5, 2749, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1377 (he : Even 1377) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1377 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1377 + 2 ∧ (p ≠ q ∨ (1377 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1378 (he : Even 1378) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1378 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1378 + 2 ∧ (p ≠ q ∨ (1378 + 1).Prime)) :=
  Or.inl ⟨5, 2753, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1379 (he : Even 1379) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1379 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1379 + 2 ∧ (p ≠ q ∨ (1379 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1380 (he : Even 1380) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1380 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1380 + 2 ∧ (p ≠ q ∨ (1380 + 1).Prime)) :=
  Or.inl ⟨13, 2749, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1381 (he : Even 1381) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1381 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1381 + 2 ∧ (p ≠ q ∨ (1381 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1382 (he : Even 1382) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1382 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1382 + 2 ∧ (p ≠ q ∨ (1382 + 1).Prime)) :=
  Or.inl ⟨13, 2753, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1383 (he : Even 1383) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1383 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1383 + 2 ∧ (p ≠ q ∨ (1383 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1384 (he : Even 1384) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1384 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1384 + 2 ∧ (p ≠ q ∨ (1384 + 1).Prime)) :=
  Or.inl ⟨3, 2767, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1385 (he : Even 1385) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1385 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1385 + 2 ∧ (p ≠ q ∨ (1385 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1386 (he : Even 1386) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1386 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1386 + 2 ∧ (p ≠ q ∨ (1386 + 1).Prime)) :=
  Or.inl ⟨7, 2767, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1387 (he : Even 1387) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1387 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1387 + 2 ∧ (p ≠ q ∨ (1387 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1388 (he : Even 1388) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1388 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1388 + 2 ∧ (p ≠ q ∨ (1388 + 1).Prime)) :=
  Or.inl ⟨11, 2767, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1389 (he : Even 1389) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1389 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1389 + 2 ∧ (p ≠ q ∨ (1389 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1390 (he : Even 1390) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1390 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1390 + 2 ∧ (p ≠ q ∨ (1390 + 1).Prime)) :=
  Or.inl ⟨5, 2777, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1391 (he : Even 1391) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1391 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1391 + 2 ∧ (p ≠ q ∨ (1391 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1392 (he : Even 1392) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1392 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1392 + 2 ∧ (p ≠ q ∨ (1392 + 1).Prime)) :=
  Or.inl ⟨19, 2767, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1393 (he : Even 1393) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1393 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1393 + 2 ∧ (p ≠ q ∨ (1393 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1394 (he : Even 1394) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1394 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1394 + 2 ∧ (p ≠ q ∨ (1394 + 1).Prime)) :=
  Or.inl ⟨13, 2777, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1395 (he : Even 1395) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1395 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1395 + 2 ∧ (p ≠ q ∨ (1395 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1396 (he : Even 1396) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1396 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1396 + 2 ∧ (p ≠ q ∨ (1396 + 1).Prime)) :=
  Or.inl ⟨3, 2791, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1397 (he : Even 1397) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1397 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1397 + 2 ∧ (p ≠ q ∨ (1397 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1398 (he : Even 1398) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1398 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1398 + 2 ∧ (p ≠ q ∨ (1398 + 1).Prime)) :=
  Or.inl ⟨7, 2791, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1399 (he : Even 1399) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1399 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1399 + 2 ∧ (p ≠ q ∨ (1399 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1400 (he : Even 1400) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1400 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1400 + 2 ∧ (p ≠ q ∨ (1400 + 1).Prime)) :=
  Or.inl ⟨5, 2797, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1251_1275 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1275) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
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
private theorem block_1276_1300 (n : ℕ) (hlo : 1276 ≤ n) (hhi : n ≤ 1300) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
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
private theorem block_1301_1325 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1325) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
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
private theorem block_1326_1350 (n : ℕ) (hlo : 1326 ≤ n) (hhi : n ≤ 1350) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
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
private theorem block_1351_1375 (n : ℕ) (hlo : 1351 ≤ n) (hhi : n ≤ 1375) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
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
private theorem block_1376_1400 (n : ℕ) (hlo : 1376 ≤ n) (hhi : n ≤ 1400) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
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
  · exact exists_1388 h0
  · exact exists_1389 h0
  · exact exists_1390 h0
  · exact exists_1391 h0
  · exact exists_1392 h0
  · exact exists_1393 h0
  · exact exists_1394 h0
  · exact exists_1395 h0
  · exact exists_1396 h0
  · exact exists_1397 h0
  · exact exists_1398 h0
  · exact exists_1399 h0
  · exact exists_1400 h0

private theorem of_range (n : ℕ) (hlo : 1251 ≤ n) (hN : n ≤ 1400) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  rcases Nat.lt_or_ge n 1276 with h1276 | h1276
  · exact block_1251_1275 n hlo (Nat.lt_succ_iff.mp h1276) h0
  rcases Nat.lt_or_ge n 1301 with h1301 | h1301
  · exact block_1276_1300 n h1276 (Nat.lt_succ_iff.mp h1301) h0
  rcases Nat.lt_or_ge n 1326 with h1326 | h1326
  · exact block_1301_1325 n h1301 (Nat.lt_succ_iff.mp h1326) h0
  rcases Nat.lt_or_ge n 1351 with h1351 | h1351
  · exact block_1326_1350 n h1326 (Nat.lt_succ_iff.mp h1351) h0
  rcases Nat.lt_or_ge n 1376 with h1376 | h1376
  · exact block_1351_1375 n h1351 (Nat.lt_succ_iff.mp h1376) h0
  exact block_1376_1400 n h1376 hN h0

def H1 : Prop := ∀ n : ℕ, 1250 < n → n ≤ 1400 → Even n → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime))

def H2 : Prop := ∀ n : ℕ, 1400 < n → Even n → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime))

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1251 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1400
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
