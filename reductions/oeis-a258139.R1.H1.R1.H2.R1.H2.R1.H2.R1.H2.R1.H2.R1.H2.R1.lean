import OMAReductions.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a258139.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1450 (cases in [1301, 1450]). -/

namespace OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1301 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1301 + r :=
  ⟨0, 2, 1297, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1302 + r :=
  ⟨0, 5, 1277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1303 + r :=
  ⟨1, 5, 1279, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1304 + r :=
  ⟨0, 5, 1279, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1305 + r :=
  ⟨0, 2, 1301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1306 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1306 + r :=
  ⟨0, 3, 1297, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1307 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1307 + r :=
  ⟨0, 2, 1303, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1308 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1308 + r :=
  ⟨0, 5, 1283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1309 + r :=
  ⟨1, 3, 1301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1310 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1310 + r :=
  ⟨0, 3, 1301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1311 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1311 + r :=
  ⟨0, 2, 1307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1312 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1312 + r :=
  ⟨0, 3, 1303, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1313 + r :=
  ⟨1, 5, 1289, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1314 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1314 + r :=
  ⟨0, 5, 1289, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1315 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1315 + r :=
  ⟨1, 3, 1307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1316 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1316 + r :=
  ⟨0, 3, 1307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1317 + r :=
  ⟨3, 13, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1318 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1318 + r :=
  ⟨2, 13, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1319 + r :=
  ⟨1, 13, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1320 + r :=
  ⟨0, 13, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1321 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1321 + r :=
  ⟨1, 5, 1297, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1322 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1322 + r :=
  ⟨0, 5, 1297, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1323 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1323 + r :=
  ⟨0, 2, 1319, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1324 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1324 + r :=
  ⟨1, 2, 1321, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1325 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1325 + r :=
  ⟨0, 2, 1321, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1326 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1326 + r :=
  ⟨0, 5, 1301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1327 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1327 + r :=
  ⟨1, 3, 1319, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1328 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1328 + r :=
  ⟨0, 3, 1319, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1329 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1329 + r :=
  ⟨1, 3, 1321, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1330 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1330 + r :=
  ⟨0, 3, 1321, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1331 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1331 + r :=
  ⟨0, 2, 1327, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1332 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1332 + r :=
  ⟨0, 5, 1307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1333 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1333 + r :=
  ⟨1, 11, 1213, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1334 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1334 + r :=
  ⟨0, 11, 1213, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1335 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1335 + r :=
  ⟨1, 3, 1327, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1336 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1336 + r :=
  ⟨0, 3, 1327, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1337 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1337 + r :=
  ⟨1, 7, 1289, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1338 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1338 + r :=
  ⟨0, 7, 1289, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1339 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1339 + r :=
  ⟨1, 7, 1291, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1340 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1340 + r :=
  ⟨0, 7, 1291, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1341 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1341 + r :=
  ⟨3, 5, 1319, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1342 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1342 + r :=
  ⟨2, 5, 1319, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1343 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1343 + r :=
  ⟨1, 5, 1319, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1344 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1344 + r :=
  ⟨0, 5, 1319, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1345 + r :=
  ⟨1, 5, 1321, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1346 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1346 + r :=
  ⟨0, 5, 1321, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1347 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1347 + r :=
  ⟨3, 7, 1301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1348 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1348 + r :=
  ⟨2, 7, 1301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1349 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1349 + r :=
  ⟨1, 7, 1301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1350 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1350 + r :=
  ⟨0, 7, 1301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1351 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1351 + r :=
  ⟨1, 5, 1327, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1352 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1352 + r :=
  ⟨0, 5, 1327, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1353 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1353 + r :=
  ⟨3, 7, 1307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1354 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1354 + r :=
  ⟨2, 7, 1307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1355 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1355 + r :=
  ⟨1, 7, 1307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1356 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1356 + r :=
  ⟨0, 7, 1307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1357 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1357 + r :=
  ⟨1, 11, 1237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1358 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1358 + r :=
  ⟨0, 11, 1237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1359 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1359 + r :=
  ⟨3, 13, 1193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1360 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1360 + r :=
  ⟨2, 13, 1193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1361 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1361 + r :=
  ⟨1, 13, 1193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1362 + r :=
  ⟨0, 13, 1193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1363 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1363 + r :=
  ⟨1, 29, 523, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1364 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1364 + r :=
  ⟨0, 29, 523, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1365 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1365 + r :=
  ⟨0, 2, 1361, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1366 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1366 + r :=
  ⟨2, 7, 1319, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1367 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1367 + r :=
  ⟨1, 7, 1319, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1368 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1368 + r :=
  ⟨0, 7, 1319, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1369 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1369 + r :=
  ⟨1, 3, 1361, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1370 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1370 + r :=
  ⟨0, 3, 1361, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1371 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1371 + r :=
  ⟨0, 2, 1367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1372 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1372 + r :=
  ⟨0, 37, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1373 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1373 + r :=
  ⟨1, 19, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1374 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1374 + r :=
  ⟨0, 19, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1375 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1375 + r :=
  ⟨1, 3, 1367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1376 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1376 + r :=
  ⟨0, 3, 1367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1377 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1377 + r :=
  ⟨0, 2, 1373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1378 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1378 + r :=
  ⟨2, 11, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1379 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1379 + r :=
  ⟨1, 11, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1380 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1380 + r :=
  ⟨0, 11, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1381 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1381 + r :=
  ⟨1, 3, 1373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1382 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1382 + r :=
  ⟨0, 3, 1373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1383 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1383 + r :=
  ⟨2, 2, 1381, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1384 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1384 + r :=
  ⟨1, 2, 1381, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1385 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1385 + r :=
  ⟨0, 2, 1381, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1386 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1386 + r :=
  ⟨0, 5, 1361, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1387 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1387 + r :=
  ⟨1, 23, 859, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1388 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1388 + r :=
  ⟨0, 23, 859, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1389 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1389 + r :=
  ⟨1, 3, 1381, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1390 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1390 + r :=
  ⟨0, 3, 1381, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1391 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1391 + r :=
  ⟨1, 5, 1367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1392 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1392 + r :=
  ⟨0, 5, 1367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1393 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1393 + r :=
  ⟨1, 19, 1033, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1394 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1394 + r :=
  ⟨0, 19, 1033, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1395 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1395 + r :=
  ⟨3, 5, 1373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1396 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1396 + r :=
  ⟨2, 5, 1373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1397 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1397 + r :=
  ⟨1, 5, 1373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1398 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1398 + r :=
  ⟨0, 5, 1373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1399 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1399 + r :=
  ⟨1, 11, 1279, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1400 + r :=
  ⟨0, 11, 1279, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1401 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1401 + r :=
  ⟨2, 2, 1399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1402 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1402 + r :=
  ⟨1, 2, 1399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1403 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1403 + r :=
  ⟨0, 2, 1399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1404 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1404 + r :=
  ⟨0, 11, 1283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1405 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1405 + r :=
  ⟨1, 5, 1381, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1406 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1406 + r :=
  ⟨0, 5, 1381, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1407 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1407 + r :=
  ⟨1, 3, 1399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1408 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1408 + r :=
  ⟨0, 3, 1399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1409 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1409 + r :=
  ⟨1, 7, 1361, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1410 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1410 + r :=
  ⟨0, 7, 1361, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1411 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1411 + r :=
  ⟨1, 11, 1291, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1412 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1412 + r :=
  ⟨0, 11, 1291, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1413 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1413 + r :=
  ⟨0, 2, 1409, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1414 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1414 + r :=
  ⟨2, 7, 1367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1415 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1415 + r :=
  ⟨1, 7, 1367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1416 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1416 + r :=
  ⟨0, 7, 1367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1417 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1417 + r :=
  ⟨1, 3, 1409, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1418 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1418 + r :=
  ⟨0, 3, 1409, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1419 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1419 + r :=
  ⟨3, 7, 1373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1420 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1420 + r :=
  ⟨2, 7, 1373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1421 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1421 + r :=
  ⟨1, 7, 1373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1422 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1422 + r :=
  ⟨0, 7, 1373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1423 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1423 + r :=
  ⟨1, 5, 1399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1424 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1424 + r :=
  ⟨0, 5, 1399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1425 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1425 + r :=
  ⟨2, 2, 1423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1426 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1426 + r :=
  ⟨1, 2, 1423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1427 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1427 + r :=
  ⟨0, 2, 1423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1428 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1428 + r :=
  ⟨0, 11, 1307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1429 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1429 + r :=
  ⟨1, 7, 1381, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1430 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1430 + r :=
  ⟨0, 7, 1381, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1431 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1431 + r :=
  ⟨0, 2, 1427, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1432 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1432 + r :=
  ⟨0, 3, 1423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1433 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1433 + r :=
  ⟨0, 2, 1429, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1434 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1434 + r :=
  ⟨0, 5, 1409, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1435 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1435 + r :=
  ⟨1, 3, 1427, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1436 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1436 + r :=
  ⟨0, 3, 1427, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1437 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1437 + r :=
  ⟨0, 2, 1433, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1438 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1438 + r :=
  ⟨0, 3, 1429, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1439 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1439 + r :=
  ⟨1, 11, 1319, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1440 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1440 + r :=
  ⟨0, 11, 1319, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1441 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1441 + r :=
  ⟨1, 3, 1433, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1442 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1442 + r :=
  ⟨0, 3, 1433, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1443 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1443 + r :=
  ⟨0, 2, 1439, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1444 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1444 + r :=
  ⟨2, 13, 1277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1445 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1445 + r :=
  ⟨1, 13, 1277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1446 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1446 + r :=
  ⟨0, 13, 1277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1447 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1447 + r :=
  ⟨1, 3, 1439, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1448 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1448 + r :=
  ⟨0, 3, 1439, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1449 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1449 + r :=
  ⟨2, 2, 1447, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1450 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1450 + r :=
  ⟨1, 2, 1447, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1301_1325 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1325) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_1326_1350 (n : ℕ) (hlo : 1326 ≤ n) (hhi : n ≤ 1350) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_1351_1375 (n : ℕ) (hlo : 1351 ≤ n) (hhi : n ≤ 1375) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_1376_1400 (n : ℕ) (hlo : 1376 ≤ n) (hhi : n ≤ 1400) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_1401_1425 (n : ℕ) (hlo : 1401 ≤ n) (hhi : n ≤ 1425) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_1426_1450 (n : ℕ) (hlo : 1426 ≤ n) (hhi : n ≤ 1450) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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

private theorem of_range (n : ℕ) (hlo : 1301 ≤ n) (hN : n ≤ 1450) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  rcases Nat.lt_or_ge n 1326 with h1326 | h1326
  · exact block_1301_1325 n hlo (Nat.lt_succ_iff.mp h1326) h0
  rcases Nat.lt_or_ge n 1351 with h1351 | h1351
  · exact block_1326_1350 n h1326 (Nat.lt_succ_iff.mp h1351) h0
  rcases Nat.lt_or_ge n 1376 with h1376 | h1376
  · exact block_1351_1375 n h1351 (Nat.lt_succ_iff.mp h1376) h0
  rcases Nat.lt_or_ge n 1401 with h1401 | h1401
  · exact block_1376_1400 n h1376 (Nat.lt_succ_iff.mp h1401) h0
  rcases Nat.lt_or_ge n 1426 with h1426 | h1426
  · exact block_1401_1425 n h1401 (Nat.lt_succ_iff.mp h1426) h0
  exact block_1426_1450 n h1426 hN h0

def H1 : Prop := ∀ n : ℕ, 1300 < n → n ≤ 1450 → 0 < n → ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

def H2 : Prop := ∀ n : ℕ, 1450 < n → 0 < n → ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1301 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1450
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
