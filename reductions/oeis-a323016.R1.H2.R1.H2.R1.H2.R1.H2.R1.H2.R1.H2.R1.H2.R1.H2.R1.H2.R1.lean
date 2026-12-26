import OMAReductions.R_oeis_a323016_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a323016.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1420 (cases in [1271, 1420]). -/

namespace OMA.R_oeis_a323016_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1271 (_h4 : 4 ≤ 1271) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1271 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 23, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 (_h4 : 4 ≤ 1272) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1272 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 23, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 (_h4 : 4 ≤ 1273) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1273 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 29, 71, 157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 (_h4 : 4 ≤ 1274) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1274 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 29, 71, 157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 (_h4 : 4 ≤ 1275) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1275 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 23, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 (_h4 : 4 ≤ 1276) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1276 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 71, 79, 139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 (_h4 : 4 ≤ 1277) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1277 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 23, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 (_h4 : 4 ≤ 1278) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1278 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 19, 19, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 (_h4 : 4 ≤ 1279) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1279 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 109, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 (_h4 : 4 ≤ 1280) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1280 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 109, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 (_h4 : 4 ≤ 1281) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1281 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 53, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 (_h4 : 4 ≤ 1282) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1282 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 89, 151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 (_h4 : 4 ≤ 1283) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1283 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 89, 151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 (_h4 : 4 ≤ 1284) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1284 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 29, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 (_h4 : 4 ≤ 1285) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1285 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 29, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 (_h4 : 4 ≤ 1286) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1286 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 89, 151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 (_h4 : 4 ≤ 1287) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1287 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 53, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 (_h4 : 4 ≤ 1288) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1288 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 29, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 (_h4 : 4 ≤ 1289) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1289 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 31, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 (_h4 : 4 ≤ 1290) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1290 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 31, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 (_h4 : 4 ≤ 1291) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1291 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 29, 89, 149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 (_h4 : 4 ≤ 1292) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1292 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 17, 53, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 (_h4 : 4 ≤ 1293) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1293 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 31, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 (_h4 : 4 ≤ 1294) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1294 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 11, 31, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 (_h4 : 4 ≤ 1295) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1295 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 31, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 (_h4 : 4 ≤ 1296) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1296 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 67, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 (_h4 : 4 ≤ 1297) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1297 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 67, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 (_h4 : 4 ≤ 1298) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1298 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 19, 29, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 (_h4 : 4 ≤ 1299) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1299 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 19, 29, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 (_h4 : 4 ≤ 1300) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1300 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 67, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1301 (_h4 : 4 ≤ 1301) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1301 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 41, 101, 139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 (_h4 : 4 ≤ 1302) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1302 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 109, 139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 (_h4 : 4 ≤ 1303) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1303 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 109, 139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 (_h4 : 4 ≤ 1304) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1304 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 7, 109, 139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 (_h4 : 4 ≤ 1305) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1305 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 23, 29, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1306 (_h4 : 4 ≤ 1306) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1306 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 37, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1307 (_h4 : 4 ≤ 1307) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1307 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 37, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1308 (_h4 : 4 ≤ 1308) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1308 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 109, 139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 (_h4 : 4 ≤ 1309) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1309 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 59, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1310 (_h4 : 4 ≤ 1310) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1310 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 59, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1311 (_h4 : 4 ≤ 1311) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1311 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 7, 59, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1312 (_h4 : 4 ≤ 1312) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1312 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 37, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 (_h4 : 4 ≤ 1313) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1313 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 59, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1314 (_h4 : 4 ≤ 1314) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1314 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 11, 59, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1315 (_h4 : 4 ≤ 1315) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1315 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 59, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1316 (_h4 : 4 ≤ 1316) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1316 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 83, 157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 (_h4 : 4 ≤ 1317) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1317 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 83, 157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1318 (_h4 : 4 ≤ 1318) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1318 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 29, 29, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 (_h4 : 4 ≤ 1319) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1319 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 41, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 (_h4 : 4 ≤ 1320) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1320 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 41, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1321 (_h4 : 4 ≤ 1321) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1321 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 31, 89, 151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1322 (_h4 : 4 ≤ 1322) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1322 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 83, 157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1323 (_h4 : 4 ≤ 1323) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1323 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 41, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1324 (_h4 : 4 ≤ 1324) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1324 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 11, 41, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1325 (_h4 : 4 ≤ 1325) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1325 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 41, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1326 (_h4 : 4 ≤ 1326) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1326 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 43, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1327 (_h4 : 4 ≤ 1327) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1327 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 43, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1328 (_h4 : 4 ≤ 1328) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1328 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 31, 31, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1329 (_h4 : 4 ≤ 1329) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1329 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 31, 31, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1330 (_h4 : 4 ≤ 1330) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1330 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 43, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1331 (_h4 : 4 ≤ 1331) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1331 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 73, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1332 (_h4 : 4 ≤ 1332) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1332 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 73, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1333 (_h4 : 4 ≤ 1333) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1333 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 19, 41, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1334 (_h4 : 4 ≤ 1334) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1334 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 19, 41, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1335 (_h4 : 4 ≤ 1335) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1335 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 73, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1336 (_h4 : 4 ≤ 1336) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1336 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 29, 109, 139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1337 (_h4 : 4 ≤ 1337) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1337 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 73, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1338 (_h4 : 4 ≤ 1338) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1338 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 5, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1339 (_h4 : 4 ≤ 1339) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1339 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 7, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1340 (_h4 : 4 ≤ 1340) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1340 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 7, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1341 (_h4 : 4 ≤ 1341) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1341 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 47, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1342 (_h4 : 4 ≤ 1342) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1342 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 11, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1343 (_h4 : 4 ≤ 1343) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1343 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 11, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1344 (_h4 : 4 ≤ 1344) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1344 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 13, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 (_h4 : 4 ≤ 1345) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1345 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 13, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1346 (_h4 : 4 ≤ 1346) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1346 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 127, 127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1347 (_h4 : 4 ≤ 1347) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1347 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 127, 127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1348 (_h4 : 4 ≤ 1348) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1348 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 13, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1349 (_h4 : 4 ≤ 1349) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1349 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 17, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1350 (_h4 : 4 ≤ 1350) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1350 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 17, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1351 (_h4 : 4 ≤ 1351) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1351 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 67, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1352 (_h4 : 4 ≤ 1352) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1352 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 19, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1353 (_h4 : 4 ≤ 1353) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1353 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 19, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1354 (_h4 : 4 ≤ 1354) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1354 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 7, 19, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1355 (_h4 : 4 ≤ 1355) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1355 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 67, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1356 (_h4 : 4 ≤ 1356) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1356 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 19, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1357 (_h4 : 4 ≤ 1357) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1357 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 67, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1358 (_h4 : 4 ≤ 1358) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1358 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 19, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1359 (_h4 : 4 ≤ 1359) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1359 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 23, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1360 (_h4 : 4 ≤ 1360) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1360 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 23, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1361 (_h4 : 4 ≤ 1361) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1361 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 7, 23, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 (_h4 : 4 ≤ 1362) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1362 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 17, 67, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1363 (_h4 : 4 ≤ 1363) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1363 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 23, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1364 (_h4 : 4 ≤ 1364) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1364 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 11, 23, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1365 (_h4 : 4 ≤ 1365) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1365 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 23, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1366 (_h4 : 4 ≤ 1366) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1366 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 53, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1367 (_h4 : 4 ≤ 1367) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1367 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 53, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1368 (_h4 : 4 ≤ 1368) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1368 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 5, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1369 (_h4 : 4 ≤ 1369) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1369 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 7, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1370 (_h4 : 4 ≤ 1370) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1370 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 7, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1371 (_h4 : 4 ≤ 1371) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1371 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 41, 109, 139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1372 (_h4 : 4 ≤ 1372) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1372 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 11, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1373 (_h4 : 4 ≤ 1373) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1373 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 11, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1374 (_h4 : 4 ≤ 1374) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1374 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 13, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1375 (_h4 : 4 ≤ 1375) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1375 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 13, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1376 (_h4 : 4 ≤ 1376) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1376 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 11, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1377 (_h4 : 4 ≤ 1377) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1377 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 31, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1378 (_h4 : 4 ≤ 1378) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1378 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 31, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1379 (_h4 : 4 ≤ 1379) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1379 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 17, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1380 (_h4 : 4 ≤ 1380) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1380 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 17, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1381 (_h4 : 4 ≤ 1381) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1381 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 31, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1382 (_h4 : 4 ≤ 1382) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1382 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 19, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1383 (_h4 : 4 ≤ 1383) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1383 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 19, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1384 (_h4 : 4 ≤ 1384) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1384 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 7, 19, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1385 (_h4 : 4 ≤ 1385) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1385 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 17, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1386 (_h4 : 4 ≤ 1386) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1386 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 73, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1387 (_h4 : 4 ≤ 1387) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1387 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 73, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1388 (_h4 : 4 ≤ 1388) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1388 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 19, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1389 (_h4 : 4 ≤ 1389) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1389 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 23, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1390 (_h4 : 4 ≤ 1390) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1390 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 23, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1391 (_h4 : 4 ≤ 1391) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1391 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 19, 31, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1392 (_h4 : 4 ≤ 1392) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1392 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 73, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1393 (_h4 : 4 ≤ 1393) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1393 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 23, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1394 (_h4 : 4 ≤ 1394) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1394 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 37, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1395 (_h4 : 4 ≤ 1395) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1395 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 37, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1396 (_h4 : 4 ≤ 1396) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1396 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 83, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1397 (_h4 : 4 ≤ 1397) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1397 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 83, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1398 (_h4 : 4 ≤ 1398) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1398 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 37, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1399 (_h4 : 4 ≤ 1399) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1399 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 11, 37, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 (_h4 : 4 ≤ 1400) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1400 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 83, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1401 (_h4 : 4 ≤ 1401) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1401 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 59, 89, 149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1402 (_h4 : 4 ≤ 1402) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1402 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 29, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1403 (_h4 : 4 ≤ 1403) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1403 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 29, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1404 (_h4 : 4 ≤ 1404) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1404 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 61, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1405 (_h4 : 4 ≤ 1405) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1405 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 61, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1406 (_h4 : 4 ≤ 1406) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1406 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 29, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1407 (_h4 : 4 ≤ 1407) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1407 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 31, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1408 (_h4 : 4 ≤ 1408) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1408 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 31, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1409 (_h4 : 4 ≤ 1409) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1409 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 7, 31, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1410 (_h4 : 4 ≤ 1410) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1410 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 61, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1411 (_h4 : 4 ≤ 1411) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1411 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 31, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1412 (_h4 : 4 ≤ 1412) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1412 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 53, 67, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1413 (_h4 : 4 ≤ 1413) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1413 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 31, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1414 (_h4 : 4 ≤ 1414) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1414 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 43, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1415 (_h4 : 4 ≤ 1415) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1415 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 43, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1416 (_h4 : 4 ≤ 1416) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1416 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 19, 29, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1417 (_h4 : 4 ≤ 1417) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1417 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 23, 83, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1418 (_h4 : 4 ≤ 1418) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1418 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 43, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1419 (_h4 : 4 ≤ 1419) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1419 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 11, 43, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1420 (_h4 : 4 ≤ 1420) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 1420 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 43, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1271_1295 (n : ℕ) (hlo : 1271 ≤ n) (hhi : n ≤ 1295) (h0 : 4 ≤ n) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  interval_cases n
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
  · exact exists_1295 h0
private theorem block_1296_1320 (n : ℕ) (hlo : 1296 ≤ n) (hhi : n ≤ 1320) (h0 : 4 ≤ n) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  interval_cases n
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
  · exact exists_1320 h0
private theorem block_1321_1345 (n : ℕ) (hlo : 1321 ≤ n) (hhi : n ≤ 1345) (h0 : 4 ≤ n) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  interval_cases n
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
  · exact exists_1338 h0
  · exact exists_1339 h0
  · exact exists_1340 h0
  · exact exists_1341 h0
  · exact exists_1342 h0
  · exact exists_1343 h0
  · exact exists_1344 h0
  · exact exists_1345 h0
private theorem block_1346_1370 (n : ℕ) (hlo : 1346 ≤ n) (hhi : n ≤ 1370) (h0 : 4 ≤ n) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  interval_cases n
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
  · exact exists_1363 h0
  · exact exists_1364 h0
  · exact exists_1365 h0
  · exact exists_1366 h0
  · exact exists_1367 h0
  · exact exists_1368 h0
  · exact exists_1369 h0
  · exact exists_1370 h0
private theorem block_1371_1395 (n : ℕ) (hlo : 1371 ≤ n) (hhi : n ≤ 1395) (h0 : 4 ≤ n) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  interval_cases n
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
  · exact exists_1388 h0
  · exact exists_1389 h0
  · exact exists_1390 h0
  · exact exists_1391 h0
  · exact exists_1392 h0
  · exact exists_1393 h0
  · exact exists_1394 h0
  · exact exists_1395 h0
private theorem block_1396_1420 (n : ℕ) (hlo : 1396 ≤ n) (hhi : n ≤ 1420) (h0 : 4 ≤ n) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  interval_cases n
  · exact exists_1396 h0
  · exact exists_1397 h0
  · exact exists_1398 h0
  · exact exists_1399 h0
  · exact exists_1400 h0
  · exact exists_1401 h0
  · exact exists_1402 h0
  · exact exists_1403 h0
  · exact exists_1404 h0
  · exact exists_1405 h0
  · exact exists_1406 h0
  · exact exists_1407 h0
  · exact exists_1408 h0
  · exact exists_1409 h0
  · exact exists_1410 h0
  · exact exists_1411 h0
  · exact exists_1412 h0
  · exact exists_1413 h0
  · exact exists_1414 h0
  · exact exists_1415 h0
  · exact exists_1416 h0
  · exact exists_1417 h0
  · exact exists_1418 h0
  · exact exists_1419 h0
  · exact exists_1420 h0

private theorem of_range (n : ℕ) (hlo : 1271 ≤ n) (hN : n ≤ 1420) (h0 : 4 ≤ n) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  rcases Nat.lt_or_ge n 1296 with h1296 | h1296
  · exact block_1271_1295 n hlo (Nat.lt_succ_iff.mp h1296) h0
  rcases Nat.lt_or_ge n 1321 with h1321 | h1321
  · exact block_1296_1320 n h1296 (Nat.lt_succ_iff.mp h1321) h0
  rcases Nat.lt_or_ge n 1346 with h1346 | h1346
  · exact block_1321_1345 n h1321 (Nat.lt_succ_iff.mp h1346) h0
  rcases Nat.lt_or_ge n 1371 with h1371 | h1371
  · exact block_1346_1370 n h1346 (Nat.lt_succ_iff.mp h1371) h0
  rcases Nat.lt_or_ge n 1396 with h1396 | h1396
  · exact block_1371_1395 n h1371 (Nat.lt_succ_iff.mp h1396) h0
  exact block_1396_1420 n h1396 hN h0

def H1 : Prop := ∀ n : ℕ, 1270 < n → n ≤ 1420 → 4 ≤ n → ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2

def H2 : Prop := ∀ n : ℕ, 1420 < n → 4 ≤ n → ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1271 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a323016_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1420
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a323016_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
