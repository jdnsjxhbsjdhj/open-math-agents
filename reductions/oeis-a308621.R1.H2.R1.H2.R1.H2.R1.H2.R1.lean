import OMAReductions.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a308621.R1.H2.R1.H2.R1.H2.R1 at n = 1470 (cases in [1321, 1470]). -/

namespace OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1321 : ∃ a b c d : ℕ, 1321 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 50, 0, 0, by norm_num⟩
private theorem exists_1322 : ∃ a b c d : ℕ, 1322 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 50, 1, 0, by norm_num⟩
private theorem exists_1323 : ∃ a b c d : ℕ, 1323 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 44, 3, 0, by norm_num⟩
private theorem exists_1324 : ∃ a b c d : ℕ, 1324 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 50, 2, 0, by norm_num⟩
private theorem exists_1325 : ∃ a b c d : ℕ, 1325 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 43, 0, 0, by norm_num⟩
private theorem exists_1326 : ∃ a b c d : ℕ, 1326 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 43, 1, 0, by norm_num⟩
private theorem exists_1327 : ∃ a b c d : ℕ, 1327 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 51, 0, 0, by norm_num⟩
private theorem exists_1328 : ∃ a b c d : ℕ, 1328 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 51, 0, 0, by norm_num⟩
private theorem exists_1329 : ∃ a b c d : ℕ, 1329 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 51, 1, 0, by norm_num⟩
private theorem exists_1330 : ∃ a b c d : ℕ, 1330 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 51, 0, 0, by norm_num⟩
private theorem exists_1331 : ∃ a b c d : ℕ, 1331 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 50, 0, 0, by norm_num⟩
private theorem exists_1332 : ∃ a b c d : ℕ, 1332 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 50, 1, 0, by norm_num⟩
private theorem exists_1333 : ∃ a b c d : ℕ, 1333 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 51, 0, 0, by norm_num⟩
private theorem exists_1334 : ∃ a b c d : ℕ, 1334 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨35, 37, 0, 0, by norm_num⟩
private theorem exists_1335 : ∃ a b c d : ℕ, 1335 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 46, 0, 0, by norm_num⟩
private theorem exists_1336 : ∃ a b c d : ℕ, 1336 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 45, 0, 0, by norm_num⟩
private theorem exists_1337 : ∃ a b c d : ℕ, 1337 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 51, 0, 0, by norm_num⟩
private theorem exists_1338 : ∃ a b c d : ℕ, 1338 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 51, 1, 0, by norm_num⟩
private theorem exists_1339 : ∃ a b c d : ℕ, 1339 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 47, 0, 0, by norm_num⟩
private theorem exists_1340 : ∃ a b c d : ℕ, 1340 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 47, 1, 0, by norm_num⟩
private theorem exists_1341 : ∃ a b c d : ℕ, 1341 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨35, 37, 3, 0, by norm_num⟩
private theorem exists_1342 : ∃ a b c d : ℕ, 1342 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 51, 0, 0, by norm_num⟩
private theorem exists_1343 : ∃ a b c d : ℕ, 1343 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 51, 1, 0, by norm_num⟩
private theorem exists_1344 : ∃ a b c d : ℕ, 1344 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 51, 3, 0, by norm_num⟩
private theorem exists_1345 : ∃ a b c d : ℕ, 1345 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 51, 2, 0, by norm_num⟩
private theorem exists_1346 : ∃ a b c d : ℕ, 1346 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 49, 0, 0, by norm_num⟩
private theorem exists_1347 : ∃ a b c d : ℕ, 1347 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 49, 1, 0, by norm_num⟩
private theorem exists_1348 : ∃ a b c d : ℕ, 1348 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 51, 0, 0, by norm_num⟩
private theorem exists_1349 : ∃ a b c d : ℕ, 1349 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 40, 0, 0, by norm_num⟩
private theorem exists_1350 : ∃ a b c d : ℕ, 1350 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 40, 1, 0, by norm_num⟩
private theorem exists_1351 : ∃ a b c d : ℕ, 1351 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 51, 2, 0, by norm_num⟩
private theorem exists_1352 : ∃ a b c d : ℕ, 1352 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 40, 2, 0, by norm_num⟩
private theorem exists_1353 : ∃ a b c d : ℕ, 1353 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 43, 0, 0, by norm_num⟩
private theorem exists_1354 : ∃ a b c d : ℕ, 1354 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 50, 0, 0, by norm_num⟩
private theorem exists_1355 : ∃ a b c d : ℕ, 1355 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 51, 0, 0, by norm_num⟩
private theorem exists_1356 : ∃ a b c d : ℕ, 1356 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 51, 1, 0, by norm_num⟩
private theorem exists_1357 : ∃ a b c d : ℕ, 1357 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 50, 2, 0, by norm_num⟩
private theorem exists_1358 : ∃ a b c d : ℕ, 1358 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 46, 0, 0, by norm_num⟩
private theorem exists_1359 : ∃ a b c d : ℕ, 1359 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 46, 1, 0, by norm_num⟩
private theorem exists_1360 : ∃ a b c d : ℕ, 1360 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 47, 0, 0, by norm_num⟩
private theorem exists_1361 : ∃ a b c d : ℕ, 1361 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 45, 0, 0, by norm_num⟩
private theorem exists_1362 : ∃ a b c d : ℕ, 1362 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 49, 0, 0, by norm_num⟩
private theorem exists_1363 : ∃ a b c d : ℕ, 1363 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 51, 0, 0, by norm_num⟩
private theorem exists_1364 : ∃ a b c d : ℕ, 1364 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 51, 1, 0, by norm_num⟩
private theorem exists_1365 : ∃ a b c d : ℕ, 1365 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 49, 2, 0, by norm_num⟩
private theorem exists_1366 : ∃ a b c d : ℕ, 1366 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 51, 2, 0, by norm_num⟩
private theorem exists_1367 : ∃ a b c d : ℕ, 1367 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 50, 0, 0, by norm_num⟩
private theorem exists_1368 : ∃ a b c d : ℕ, 1368 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 50, 1, 0, by norm_num⟩
private theorem exists_1369 : ∃ a b c d : ℕ, 1369 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 44, 0, 0, by norm_num⟩
private theorem exists_1370 : ∃ a b c d : ℕ, 1370 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨36, 37, 0, 0, by norm_num⟩
private theorem exists_1371 : ∃ a b c d : ℕ, 1371 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨36, 37, 1, 0, by norm_num⟩
private theorem exists_1372 : ∃ a b c d : ℕ, 1372 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 51, 0, 0, by norm_num⟩
private theorem exists_1373 : ∃ a b c d : ℕ, 1373 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 51, 1, 0, by norm_num⟩
private theorem exists_1374 : ∃ a b c d : ℕ, 1374 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 50, 3, 0, by norm_num⟩
private theorem exists_1375 : ∃ a b c d : ℕ, 1375 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 51, 2, 0, by norm_num⟩
private theorem exists_1376 : ∃ a b c d : ℕ, 1376 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨34, 39, 0, 0, by norm_num⟩
private theorem exists_1377 : ∃ a b c d : ℕ, 1377 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨34, 39, 1, 0, by norm_num⟩
private theorem exists_1378 : ∃ a b c d : ℕ, 1378 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 51, 4, 0, by norm_num⟩
private theorem exists_1379 : ∃ a b c d : ℕ, 1379 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 52, 0, 0, by norm_num⟩
private theorem exists_1380 : ∃ a b c d : ℕ, 1380 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 52, 0, 0, by norm_num⟩
private theorem exists_1381 : ∃ a b c d : ℕ, 1381 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 50, 0, 0, by norm_num⟩
private theorem exists_1382 : ∃ a b c d : ℕ, 1382 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 52, 0, 0, by norm_num⟩
private theorem exists_1383 : ∃ a b c d : ℕ, 1383 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 52, 1, 0, by norm_num⟩
private theorem exists_1384 : ∃ a b c d : ℕ, 1384 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 50, 2, 0, by norm_num⟩
private theorem exists_1385 : ∃ a b c d : ℕ, 1385 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 52, 0, 0, by norm_num⟩
private theorem exists_1386 : ∃ a b c d : ℕ, 1386 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 52, 1, 0, by norm_num⟩
private theorem exists_1387 : ∃ a b c d : ℕ, 1387 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 48, 0, 0, by norm_num⟩
private theorem exists_1388 : ∃ a b c d : ℕ, 1388 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 48, 1, 0, by norm_num⟩
private theorem exists_1389 : ∃ a b c d : ℕ, 1389 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 52, 0, 0, by norm_num⟩
private theorem exists_1390 : ∃ a b c d : ℕ, 1390 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 41, 0, 0, by norm_num⟩
private theorem exists_1391 : ∃ a b c d : ℕ, 1391 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 41, 1, 0, by norm_num⟩
private theorem exists_1392 : ∃ a b c d : ℕ, 1392 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 52, 2, 0, by norm_num⟩
private theorem exists_1393 : ∃ a b c d : ℕ, 1393 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 51, 0, 0, by norm_num⟩
private theorem exists_1394 : ∃ a b c d : ℕ, 1394 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 52, 0, 0, by norm_num⟩
private theorem exists_1395 : ∃ a b c d : ℕ, 1395 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 52, 1, 0, by norm_num⟩
private theorem exists_1396 : ∃ a b c d : ℕ, 1396 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 50, 0, 0, by norm_num⟩
private theorem exists_1397 : ∃ a b c d : ℕ, 1397 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 49, 0, 0, by norm_num⟩
private theorem exists_1398 : ∃ a b c d : ℕ, 1398 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 49, 1, 0, by norm_num⟩
private theorem exists_1399 : ∃ a b c d : ℕ, 1399 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 50, 2, 0, by norm_num⟩
private theorem exists_1400 : ∃ a b c d : ℕ, 1400 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 52, 0, 0, by norm_num⟩
private theorem exists_1401 : ∃ a b c d : ℕ, 1401 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 52, 1, 0, by norm_num⟩
private theorem exists_1402 : ∃ a b c d : ℕ, 1402 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 48, 4, 0, by norm_num⟩
private theorem exists_1403 : ∃ a b c d : ℕ, 1403 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 52, 2, 0, by norm_num⟩
private theorem exists_1404 : ∃ a b c d : ℕ, 1404 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 49, 3, 0, by norm_num⟩
private theorem exists_1405 : ∃ a b c d : ℕ, 1405 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 51, 0, 0, by norm_num⟩
private theorem exists_1406 : ∃ a b c d : ℕ, 1406 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 51, 1, 0, by norm_num⟩
private theorem exists_1407 : ∃ a b c d : ℕ, 1407 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 52, 0, 0, by norm_num⟩
private theorem exists_1408 : ∃ a b c d : ℕ, 1408 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 48, 0, 0, by norm_num⟩
private theorem exists_1409 : ∃ a b c d : ℕ, 1409 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 48, 1, 0, by norm_num⟩
private theorem exists_1410 : ∃ a b c d : ℕ, 1410 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 52, 2, 0, by norm_num⟩
private theorem exists_1411 : ∃ a b c d : ℕ, 1411 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨35, 39, 0, 0, by norm_num⟩
private theorem exists_1412 : ∃ a b c d : ℕ, 1412 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 50, 0, 0, by norm_num⟩
private theorem exists_1413 : ∃ a b c d : ℕ, 1413 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 50, 1, 0, by norm_num⟩
private theorem exists_1414 : ∃ a b c d : ℕ, 1414 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 45, 0, 0, by norm_num⟩
private theorem exists_1415 : ∃ a b c d : ℕ, 1415 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 52, 0, 0, by norm_num⟩
private theorem exists_1416 : ∃ a b c d : ℕ, 1416 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 49, 0, 0, by norm_num⟩
private theorem exists_1417 : ∃ a b c d : ℕ, 1417 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 49, 1, 0, by norm_num⟩
private theorem exists_1418 : ∃ a b c d : ℕ, 1418 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 51, 0, 0, by norm_num⟩
private theorem exists_1419 : ∃ a b c d : ℕ, 1419 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 51, 1, 0, by norm_num⟩
private theorem exists_1420 : ∃ a b c d : ℕ, 1420 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 51, 4, 0, by norm_num⟩
private theorem exists_1421 : ∃ a b c d : ℕ, 1421 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 51, 2, 0, by norm_num⟩
private theorem exists_1422 : ∃ a b c d : ℕ, 1422 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 52, 3, 0, by norm_num⟩
private theorem exists_1423 : ∃ a b c d : ℕ, 1423 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 41, 0, 0, by norm_num⟩
private theorem exists_1424 : ∃ a b c d : ℕ, 1424 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 52, 0, 0, by norm_num⟩
private theorem exists_1425 : ∃ a b c d : ℕ, 1425 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 52, 1, 0, by norm_num⟩
private theorem exists_1426 : ∃ a b c d : ℕ, 1426 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 44, 0, 0, by norm_num⟩
private theorem exists_1427 : ∃ a b c d : ℕ, 1427 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 44, 1, 0, by norm_num⟩
private theorem exists_1428 : ∃ a b c d : ℕ, 1428 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 49, 5, 0, by norm_num⟩
private theorem exists_1429 : ∃ a b c d : ℕ, 1429 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 50, 0, 0, by norm_num⟩
private theorem exists_1430 : ∃ a b c d : ℕ, 1430 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 48, 0, 0, by norm_num⟩
private theorem exists_1431 : ∃ a b c d : ℕ, 1431 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 48, 1, 0, by norm_num⟩
private theorem exists_1432 : ∃ a b c d : ℕ, 1432 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 53, 0, 0, by norm_num⟩
private theorem exists_1433 : ∃ a b c d : ℕ, 1433 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 53, 0, 0, by norm_num⟩
private theorem exists_1434 : ∃ a b c d : ℕ, 1434 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 52, 0, 0, by norm_num⟩
private theorem exists_1435 : ∃ a b c d : ℕ, 1435 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 53, 0, 0, by norm_num⟩
private theorem exists_1436 : ∃ a b c d : ℕ, 1436 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 49, 0, 0, by norm_num⟩
private theorem exists_1437 : ∃ a b c d : ℕ, 1437 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 49, 1, 0, by norm_num⟩
private theorem exists_1438 : ∃ a b c d : ℕ, 1438 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 53, 0, 0, by norm_num⟩
private theorem exists_1439 : ∃ a b c d : ℕ, 1439 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 53, 1, 0, by norm_num⟩
private theorem exists_1440 : ∃ a b c d : ℕ, 1440 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 53, 3, 0, by norm_num⟩
private theorem exists_1441 : ∃ a b c d : ℕ, 1441 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 53, 2, 0, by norm_num⟩
private theorem exists_1442 : ∃ a b c d : ℕ, 1442 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 53, 0, 0, by norm_num⟩
private theorem exists_1443 : ∃ a b c d : ℕ, 1443 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 43, 0, 0, by norm_num⟩
private theorem exists_1444 : ∃ a b c d : ℕ, 1444 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 43, 1, 0, by norm_num⟩
private theorem exists_1445 : ∃ a b c d : ℕ, 1445 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 52, 0, 0, by norm_num⟩
private theorem exists_1446 : ∃ a b c d : ℕ, 1446 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 52, 1, 0, by norm_num⟩
private theorem exists_1447 : ∃ a b c d : ℕ, 1447 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 53, 0, 0, by norm_num⟩
private theorem exists_1448 : ∃ a b c d : ℕ, 1448 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 53, 1, 0, by norm_num⟩
private theorem exists_1449 : ∃ a b c d : ℕ, 1449 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 53, 3, 0, by norm_num⟩
private theorem exists_1450 : ∃ a b c d : ℕ, 1450 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 53, 2, 0, by norm_num⟩
private theorem exists_1451 : ∃ a b c d : ℕ, 1451 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨35, 40, 0, 0, by norm_num⟩
private theorem exists_1452 : ∃ a b c d : ℕ, 1452 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨35, 40, 1, 0, by norm_num⟩
private theorem exists_1453 : ∃ a b c d : ℕ, 1453 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 53, 0, 0, by norm_num⟩
private theorem exists_1454 : ∃ a b c d : ℕ, 1454 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 47, 0, 0, by norm_num⟩
private theorem exists_1455 : ∃ a b c d : ℕ, 1455 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 47, 1, 0, by norm_num⟩
private theorem exists_1456 : ∃ a b c d : ℕ, 1456 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 44, 0, 0, by norm_num⟩
private theorem exists_1457 : ∃ a b c d : ℕ, 1457 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 52, 0, 0, by norm_num⟩
private theorem exists_1458 : ∃ a b c d : ℕ, 1458 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 52, 1, 0, by norm_num⟩
private theorem exists_1459 : ∃ a b c d : ℕ, 1459 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 44, 2, 0, by norm_num⟩
private theorem exists_1460 : ∃ a b c d : ℕ, 1460 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 53, 0, 0, by norm_num⟩
private theorem exists_1461 : ∃ a b c d : ℕ, 1461 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 53, 1, 0, by norm_num⟩
private theorem exists_1462 : ∃ a b c d : ℕ, 1462 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 53, 4, 0, by norm_num⟩
private theorem exists_1463 : ∃ a b c d : ℕ, 1463 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 51, 0, 0, by norm_num⟩
private theorem exists_1464 : ∃ a b c d : ℕ, 1464 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 51, 1, 0, by norm_num⟩
private theorem exists_1465 : ∃ a b c d : ℕ, 1465 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 42, 0, 0, by norm_num⟩
private theorem exists_1466 : ∃ a b c d : ℕ, 1466 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 50, 0, 0, by norm_num⟩
private theorem exists_1467 : ∃ a b c d : ℕ, 1467 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 50, 1, 0, by norm_num⟩
private theorem exists_1468 : ∃ a b c d : ℕ, 1468 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 53, 0, 0, by norm_num⟩
private theorem exists_1469 : ∃ a b c d : ℕ, 1469 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 53, 1, 0, by norm_num⟩
private theorem exists_1470 : ∃ a b c d : ℕ, 1470 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 52, 0, 0, by norm_num⟩

private theorem block_1321_1345 (n : ℕ) (hlo : 1321 ≤ n) (hhi : n ≤ 1345) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1321
  · exact exists_1322
  · exact exists_1323
  · exact exists_1324
  · exact exists_1325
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
private theorem block_1346_1370 (n : ℕ) (hlo : 1346 ≤ n) (hhi : n ≤ 1370) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1346
  · exact exists_1347
  · exact exists_1348
  · exact exists_1349
  · exact exists_1350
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
private theorem block_1371_1395 (n : ℕ) (hlo : 1371 ≤ n) (hhi : n ≤ 1395) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1371
  · exact exists_1372
  · exact exists_1373
  · exact exists_1374
  · exact exists_1375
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
private theorem block_1396_1420 (n : ℕ) (hlo : 1396 ≤ n) (hhi : n ≤ 1420) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1396
  · exact exists_1397
  · exact exists_1398
  · exact exists_1399
  · exact exists_1400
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
private theorem block_1421_1445 (n : ℕ) (hlo : 1421 ≤ n) (hhi : n ≤ 1445) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1421
  · exact exists_1422
  · exact exists_1423
  · exact exists_1424
  · exact exists_1425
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
private theorem block_1446_1470 (n : ℕ) (hlo : 1446 ≤ n) (hhi : n ≤ 1470) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1446
  · exact exists_1447
  · exact exists_1448
  · exact exists_1449
  · exact exists_1450
  · exact exists_1451
  · exact exists_1452
  · exact exists_1453
  · exact exists_1454
  · exact exists_1455
  · exact exists_1456
  · exact exists_1457
  · exact exists_1458
  · exact exists_1459
  · exact exists_1460
  · exact exists_1461
  · exact exists_1462
  · exact exists_1463
  · exact exists_1464
  · exact exists_1465
  · exact exists_1466
  · exact exists_1467
  · exact exists_1468
  · exact exists_1469
  · exact exists_1470

private theorem of_range (n : ℕ) (hlo : 1321 ≤ n) (hN : n ≤ 1470) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  rcases Nat.lt_or_ge n 1346 with h1346 | h1346
  · exact block_1321_1345 n hlo (Nat.lt_succ_iff.mp h1346)
  rcases Nat.lt_or_ge n 1371 with h1371 | h1371
  · exact block_1346_1370 n h1346 (Nat.lt_succ_iff.mp h1371)
  rcases Nat.lt_or_ge n 1396 with h1396 | h1396
  · exact block_1371_1395 n h1371 (Nat.lt_succ_iff.mp h1396)
  rcases Nat.lt_or_ge n 1421 with h1421 | h1421
  · exact block_1396_1420 n h1396 (Nat.lt_succ_iff.mp h1421)
  rcases Nat.lt_or_ge n 1446 with h1446 | h1446
  · exact block_1421_1445 n h1421 (Nat.lt_succ_iff.mp h1446)
  exact block_1446_1470 n h1446 hN

def H1 : Prop := ∀ n : ℕ, 1320 < n → n ≤ 1470 → ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d)

def H2 : Prop := ∀ n : ℕ, 1470 < n → ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1321 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1470
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1
