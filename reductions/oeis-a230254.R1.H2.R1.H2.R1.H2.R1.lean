import OMAReductions.R_oeis_a230254_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230254.R1.H2.R1.H2.R1 at n = 1450 (cases in [1301, 1450]). -/

namespace OMA.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1301 : ∃ p q : ℕ, p + q = 1301 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1296, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 : ∃ p q : ℕ, p + q = 1302 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1300, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 : ∃ p q : ℕ, p + q = 1303 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1292, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 : ∃ p q : ℕ, p + q = 1304 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1297, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 : ∃ p q : ℕ, p + q = 1305 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1288, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1306 : ∃ p q : ℕ, p + q = 1306 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1299, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1307 : ∃ p q : ℕ, p + q = 1307 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1304, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1308 : ∃ p q : ℕ, p + q = 1308 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨71, 1237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 : ∃ p q : ℕ, p + q = 1309 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1302, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1310 : ∃ p q : ℕ, p + q = 1310 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1291, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1311 : ∃ p q : ℕ, p + q = 1311 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1308, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1312 : ∃ p q : ℕ, p + q = 1312 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨43, 1269, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 : ∃ p q : ℕ, p + q = 1313 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1310, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1314 : ∃ p q : ℕ, p + q = 1314 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1291, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1315 : ∃ p q : ℕ, p + q = 1315 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1310, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1316 : ∃ p q : ℕ, p + q = 1316 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1309, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 : ∃ p q : ℕ, p + q = 1317 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1300, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1318 : ∃ p q : ℕ, p + q = 1318 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1295, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 : ∃ p q : ℕ, p + q = 1319 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1316, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 : ∃ p q : ℕ, p + q = 1320 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 1273, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1321 : ∃ p q : ℕ, p + q = 1321 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1308, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1322 : ∃ p q : ℕ, p + q = 1322 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1315, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1323 : ∃ p q : ℕ, p + q = 1323 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1312, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1324 : ∃ p q : ℕ, p + q = 1324 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1325 : ∃ p q : ℕ, p + q = 1325 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1318, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1326 : ∃ p q : ℕ, p + q = 1326 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1324, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1327 : ∃ p q : ℕ, p + q = 1327 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1322, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1328 : ∃ p q : ℕ, p + q = 1328 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1305, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1329 : ∃ p q : ℕ, p + q = 1329 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨29, 1300, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1330 : ∃ p q : ℕ, p + q = 1330 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1328, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1331 : ∃ p q : ℕ, p + q = 1331 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1328, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1332 : ∃ p q : ℕ, p + q = 1332 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1329, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1333 : ∃ p q : ℕ, p + q = 1333 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1322, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1334 : ∃ p q : ℕ, p + q = 1334 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1332, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1335 : ∃ p q : ℕ, p + q = 1335 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1318, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1336 : ∃ p q : ℕ, p + q = 1336 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1325, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1337 : ∃ p q : ℕ, p + q = 1337 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨31, 1306, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1338 : ∃ p q : ℕ, p + q = 1338 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1335, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1339 : ∃ p q : ℕ, p + q = 1339 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1334, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1340 : ∃ p q : ℕ, p + q = 1340 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1333, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1341 : ∃ p q : ℕ, p + q = 1341 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1338, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1342 : ∃ p q : ℕ, p + q = 1342 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1340, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1343 : ∃ p q : ℕ, p + q = 1343 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1332, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1344 : ∃ p q : ℕ, p + q = 1344 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1341, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 : ∃ p q : ℕ, p + q = 1345 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1340, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1346 : ∃ p q : ℕ, p + q = 1346 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1344, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1347 : ∃ p q : ℕ, p + q = 1347 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1344, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1348 : ∃ p q : ℕ, p + q = 1348 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1329, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1349 : ∃ p q : ℕ, p + q = 1349 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1346, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1350 : ∃ p q : ℕ, p + q = 1350 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨239, 1111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1351 : ∃ p q : ℕ, p + q = 1351 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1334, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1352 : ∃ p q : ℕ, p + q = 1352 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1349, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1353 : ∃ p q : ℕ, p + q = 1353 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1342, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1354 : ∃ p q : ℕ, p + q = 1354 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1352, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1355 : ∃ p q : ℕ, p + q = 1355 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1350, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1356 : ∃ p q : ℕ, p + q = 1356 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1357 : ∃ p q : ℕ, p + q = 1357 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1352, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1358 : ∃ p q : ℕ, p + q = 1358 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1355, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1359 : ∃ p q : ℕ, p + q = 1359 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1356, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1360 : ∃ p q : ℕ, p + q = 1360 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1361 : ∃ p q : ℕ, p + q = 1361 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1354, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 : ∃ p q : ℕ, p + q = 1362 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1359, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1363 : ∃ p q : ℕ, p + q = 1363 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1344, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1364 : ∃ p q : ℕ, p + q = 1364 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1345, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1365 : ∃ p q : ℕ, p + q = 1365 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 1306, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1366 : ∃ p q : ℕ, p + q = 1366 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1359, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1367 : ∃ p q : ℕ, p + q = 1367 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1364, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1368 : ∃ p q : ℕ, p + q = 1368 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1365, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1369 : ∃ p q : ℕ, p + q = 1369 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1364, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1370 : ∃ p q : ℕ, p + q = 1370 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1368, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1371 : ∃ p q : ℕ, p + q = 1371 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1366, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1372 : ∃ p q : ℕ, p + q = 1372 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1361, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1373 : ∃ p q : ℕ, p + q = 1373 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1370, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1374 : ∃ p q : ℕ, p + q = 1374 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1363, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1375 : ∃ p q : ℕ, p + q = 1375 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1370, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1376 : ∃ p q : ℕ, p + q = 1376 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1369, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1377 : ∃ p q : ℕ, p + q = 1377 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1374, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1378 : ∃ p q : ℕ, p + q = 1378 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1359, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1379 : ∃ p q : ℕ, p + q = 1379 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1376, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1380 : ∃ p q : ℕ, p + q = 1380 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 1321, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1381 : ∃ p q : ℕ, p + q = 1381 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1376, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1382 : ∃ p q : ℕ, p + q = 1382 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1375, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1383 : ∃ p q : ℕ, p + q = 1383 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1372, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1384 : ∃ p q : ℕ, p + q = 1384 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1361, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1385 : ∃ p q : ℕ, p + q = 1385 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨29, 1356, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1386 : ∃ p q : ℕ, p + q = 1386 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1383, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1387 : ∃ p q : ℕ, p + q = 1387 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1380, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1388 : ∃ p q : ℕ, p + q = 1388 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1377, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1389 : ∃ p q : ℕ, p + q = 1389 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1384, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1390 : ∃ p q : ℕ, p + q = 1390 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1388, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1391 : ∃ p q : ℕ, p + q = 1391 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1388, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1392 : ∃ p q : ℕ, p + q = 1392 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1381, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1393 : ∃ p q : ℕ, p + q = 1393 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1382, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1394 : ∃ p q : ℕ, p + q = 1394 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1392, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1395 : ∃ p q : ℕ, p + q = 1395 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 1348, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1396 : ∃ p q : ℕ, p + q = 1396 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1397 : ∃ p q : ℕ, p + q = 1397 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1394, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1398 : ∃ p q : ℕ, p + q = 1398 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1395, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1399 : ∃ p q : ℕ, p + q = 1399 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1392, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 : ∃ p q : ℕ, p + q = 1400 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1393, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1401 : ∃ p q : ℕ, p + q = 1401 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1398, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1402 : ∃ p q : ℕ, p + q = 1402 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1395, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1403 : ∃ p q : ℕ, p + q = 1403 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1400, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1404 : ∃ p q : ℕ, p + q = 1404 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1401, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1405 : ∃ p q : ℕ, p + q = 1405 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1400, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1406 : ∃ p q : ℕ, p + q = 1406 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨103, 1303, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1407 : ∃ p q : ℕ, p + q = 1407 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1396, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1408 : ∃ p q : ℕ, p + q = 1408 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 1349, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1409 : ∃ p q : ℕ, p + q = 1409 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1398, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1410 : ∃ p q : ℕ, p + q = 1410 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1408, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1411 : ∃ p q : ℕ, p + q = 1411 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1406, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1412 : ∃ p q : ℕ, p + q = 1412 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1409, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1413 : ∃ p q : ℕ, p + q = 1413 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨41, 1372, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1414 : ∃ p q : ℕ, p + q = 1414 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1403, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1415 : ∃ p q : ℕ, p + q = 1415 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1410, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1416 : ∃ p q : ℕ, p + q = 1416 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1405, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1417 : ∃ p q : ℕ, p + q = 1417 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1410, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1418 : ∃ p q : ℕ, p + q = 1418 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1407, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1419 : ∃ p q : ℕ, p + q = 1419 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1416, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1420 : ∃ p q : ℕ, p + q = 1420 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1413, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1421 : ∃ p q : ℕ, p + q = 1421 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1418, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1422 : ∃ p q : ℕ, p + q = 1422 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1423 : ∃ p q : ℕ, p + q = 1423 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1410, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1424 : ∃ p q : ℕ, p + q = 1424 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1421, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1425 : ∃ p q : ℕ, p + q = 1425 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1426 : ∃ p q : ℕ, p + q = 1426 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1424, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1427 : ∃ p q : ℕ, p + q = 1427 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1408, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1428 : ∃ p q : ℕ, p + q = 1428 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1425, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1429 : ∃ p q : ℕ, p + q = 1429 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1424, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1430 : ∃ p q : ℕ, p + q = 1430 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1428, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1431 : ∃ p q : ℕ, p + q = 1431 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1428, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1432 : ∃ p q : ℕ, p + q = 1432 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1425, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1433 : ∃ p q : ℕ, p + q = 1433 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1430, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1434 : ∃ p q : ℕ, p + q = 1434 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1435 : ∃ p q : ℕ, p + q = 1435 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1418, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1436 : ∃ p q : ℕ, p + q = 1436 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1429, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1437 : ∃ p q : ℕ, p + q = 1437 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1432, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1438 : ∃ p q : ℕ, p + q = 1438 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1427, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1439 : ∃ p q : ℕ, p + q = 1439 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1422, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1440 : ∃ p q : ℕ, p + q = 1440 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨107, 1333, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1441 : ∃ p q : ℕ, p + q = 1441 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1434, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1442 : ∃ p q : ℕ, p + q = 1442 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1440, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1443 : ∃ p q : ℕ, p + q = 1443 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1444 : ∃ p q : ℕ, p + q = 1444 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1437, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1445 : ∃ p q : ℕ, p + q = 1445 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1428, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1446 : ∃ p q : ℕ, p + q = 1446 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1443, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1447 : ∃ p q : ℕ, p + q = 1447 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1442, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1448 : ∃ p q : ℕ, p + q = 1448 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1437, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1449 : ∃ p q : ℕ, p + q = 1449 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1438, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1450 : ∃ p q : ℕ, p + q = 1450 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨127, 1323, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1301_1325 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1325) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
  · exact exists_1301
  · exact exists_1302
  · exact exists_1303
  · exact exists_1304
  · exact exists_1305
  · exact exists_1306
  · exact exists_1307
  · exact exists_1308
  · exact exists_1309
  · exact exists_1310
  · exact exists_1311
  · exact exists_1312
  · exact exists_1313
  · exact exists_1314
  · exact exists_1315
  · exact exists_1316
  · exact exists_1317
  · exact exists_1318
  · exact exists_1319
  · exact exists_1320
  · exact exists_1321
  · exact exists_1322
  · exact exists_1323
  · exact exists_1324
  · exact exists_1325
private theorem block_1326_1350 (n : ℕ) (hlo : 1326 ≤ n) (hhi : n ≤ 1350) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
  · exact exists_1326
  · exact exists_1327
  · exact exists_1328
  · exact exists_1329
  · exact exists_1330
  · exact exists_1331
  · exact exists_1332
  · exact exists_1333
  · exact exists_1334
  · exact exists_1335
  · exact exists_1336
  · exact exists_1337
  · exact exists_1338
  · exact exists_1339
  · exact exists_1340
  · exact exists_1341
  · exact exists_1342
  · exact exists_1343
  · exact exists_1344
  · exact exists_1345
  · exact exists_1346
  · exact exists_1347
  · exact exists_1348
  · exact exists_1349
  · exact exists_1350
private theorem block_1351_1375 (n : ℕ) (hlo : 1351 ≤ n) (hhi : n ≤ 1375) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
  · exact exists_1351
  · exact exists_1352
  · exact exists_1353
  · exact exists_1354
  · exact exists_1355
  · exact exists_1356
  · exact exists_1357
  · exact exists_1358
  · exact exists_1359
  · exact exists_1360
  · exact exists_1361
  · exact exists_1362
  · exact exists_1363
  · exact exists_1364
  · exact exists_1365
  · exact exists_1366
  · exact exists_1367
  · exact exists_1368
  · exact exists_1369
  · exact exists_1370
  · exact exists_1371
  · exact exists_1372
  · exact exists_1373
  · exact exists_1374
  · exact exists_1375
private theorem block_1376_1400 (n : ℕ) (hlo : 1376 ≤ n) (hhi : n ≤ 1400) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
  · exact exists_1376
  · exact exists_1377
  · exact exists_1378
  · exact exists_1379
  · exact exists_1380
  · exact exists_1381
  · exact exists_1382
  · exact exists_1383
  · exact exists_1384
  · exact exists_1385
  · exact exists_1386
  · exact exists_1387
  · exact exists_1388
  · exact exists_1389
  · exact exists_1390
  · exact exists_1391
  · exact exists_1392
  · exact exists_1393
  · exact exists_1394
  · exact exists_1395
  · exact exists_1396
  · exact exists_1397
  · exact exists_1398
  · exact exists_1399
  · exact exists_1400
private theorem block_1401_1425 (n : ℕ) (hlo : 1401 ≤ n) (hhi : n ≤ 1425) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
  · exact exists_1401
  · exact exists_1402
  · exact exists_1403
  · exact exists_1404
  · exact exists_1405
  · exact exists_1406
  · exact exists_1407
  · exact exists_1408
  · exact exists_1409
  · exact exists_1410
  · exact exists_1411
  · exact exists_1412
  · exact exists_1413
  · exact exists_1414
  · exact exists_1415
  · exact exists_1416
  · exact exists_1417
  · exact exists_1418
  · exact exists_1419
  · exact exists_1420
  · exact exists_1421
  · exact exists_1422
  · exact exists_1423
  · exact exists_1424
  · exact exists_1425
private theorem block_1426_1450 (n : ℕ) (hlo : 1426 ≤ n) (hhi : n ≤ 1450) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
  · exact exists_1426
  · exact exists_1427
  · exact exists_1428
  · exact exists_1429
  · exact exists_1430
  · exact exists_1431
  · exact exists_1432
  · exact exists_1433
  · exact exists_1434
  · exact exists_1435
  · exact exists_1436
  · exact exists_1437
  · exact exists_1438
  · exact exists_1439
  · exact exists_1440
  · exact exists_1441
  · exact exists_1442
  · exact exists_1443
  · exact exists_1444
  · exact exists_1445
  · exact exists_1446
  · exact exists_1447
  · exact exists_1448
  · exact exists_1449
  · exact exists_1450

private theorem of_range (n : ℕ) (hlo : 1301 ≤ n) (hN : n ≤ 1450) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  rcases Nat.lt_or_ge n 1326 with h1326 | h1326
  · exact block_1301_1325 n hlo (Nat.lt_succ_iff.mp h1326)
  rcases Nat.lt_or_ge n 1351 with h1351 | h1351
  · exact block_1326_1350 n h1326 (Nat.lt_succ_iff.mp h1351)
  rcases Nat.lt_or_ge n 1376 with h1376 | h1376
  · exact block_1351_1375 n h1351 (Nat.lt_succ_iff.mp h1376)
  rcases Nat.lt_or_ge n 1401 with h1401 | h1401
  · exact block_1376_1400 n h1376 (Nat.lt_succ_iff.mp h1401)
  rcases Nat.lt_or_ge n 1426 with h1426 | h1426
  · exact block_1401_1425 n h1401 (Nat.lt_succ_iff.mp h1426)
  exact block_1426_1450 n h1426 hN

def H1 : Prop := ∀ n : ℕ, 1300 < n → n ≤ 1450 → ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1)

def H2 : Prop := ∀ n : ℕ, 1450 < n → ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1301 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a230254_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1450
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1
