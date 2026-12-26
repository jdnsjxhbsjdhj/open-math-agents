import OMAReductions.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a171751.R1.H2.R2.H1.R1.H2.R1 at m = 1450 (cases in [1301, 1450]). -/

namespace OMA.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1_H2_R1

private theorem exists_1301 (hm : 1301 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1301 ∧ (1301 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 (hm : 1302 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1302 ∧ (1302 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1303 (hm : 1303 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1303 ∧ (1303 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 (hm : 1304 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1304 ∧ (1304 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1305 (hm : 1305 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1305 ∧ (1305 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1306 (hm : 1306 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1306 ∧ (1306 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1307 (hm : 1307 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1307 ∧ (1307 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1308 (hm : 1308 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1308 ∧ (1308 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1309 (hm : 1309 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1309 ∧ (1309 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1310 (hm : 1310 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1310 ∧ (1310 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1311 (hm : 1311 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1311 ∧ (1311 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1312 (hm : 1312 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1312 ∧ (1312 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1313 (hm : 1313 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1313 ∧ (1313 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1314 (hm : 1314 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1314 ∧ (1314 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1315 (hm : 1315 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1315 ∧ (1315 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1316 (hm : 1316 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1316 ∧ (1316 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1317 (hm : 1317 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1317 ∧ (1317 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1318 (hm : 1318 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1318 ∧ (1318 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1319 (hm : 1319 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1319 ∧ (1319 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 (hm : 1320 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1320 ∧ (1320 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1321 (hm : 1321 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1321 ∧ (1321 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1322 (hm : 1322 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1322 ∧ (1322 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1323 (hm : 1323 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1323 ∧ (1323 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1324 (hm : 1324 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1324 ∧ (1324 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1325 (hm : 1325 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1325 ∧ (1325 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1326 (hm : 1326 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1326 ∧ (1326 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1327 (hm : 1327 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1327 ∧ (1327 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1328 (hm : 1328 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1328 ∧ (1328 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1329 (hm : 1329 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1329 ∧ (1329 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1330 (hm : 1330 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1330 ∧ (1330 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1331 (hm : 1331 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1331 ∧ (1331 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1332 (hm : 1332 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1332 ∧ (1332 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1333 (hm : 1333 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1333 ∧ (1333 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1334 (hm : 1334 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1334 ∧ (1334 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1335 (hm : 1335 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1335 ∧ (1335 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1336 (hm : 1336 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1336 ∧ (1336 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1337 (hm : 1337 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1337 ∧ (1337 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1338 (hm : 1338 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1338 ∧ (1338 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1339 (hm : 1339 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1339 ∧ (1339 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1340 (hm : 1340 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1340 ∧ (1340 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1341 (hm : 1341 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1341 ∧ (1341 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1342 (hm : 1342 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1342 ∧ (1342 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1343 (hm : 1343 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1343 ∧ (1343 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1344 (hm : 1344 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1344 ∧ (1344 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1345 (hm : 1345 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1345 ∧ (1345 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1346 (hm : 1346 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1346 ∧ (1346 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1347 (hm : 1347 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1347 ∧ (1347 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1348 (hm : 1348 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1348 ∧ (1348 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1349 (hm : 1349 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1349 ∧ (1349 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1350 (hm : 1350 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1350 ∧ (1350 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1351 (hm : 1351 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1351 ∧ (1351 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1352 (hm : 1352 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1352 ∧ (1352 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1353 (hm : 1353 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1353 ∧ (1353 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1354 (hm : 1354 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1354 ∧ (1354 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1355 (hm : 1355 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1355 ∧ (1355 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1356 (hm : 1356 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1356 ∧ (1356 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1357 (hm : 1357 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1357 ∧ (1357 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1358 (hm : 1358 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1358 ∧ (1358 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1359 (hm : 1359 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1359 ∧ (1359 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1360 (hm : 1360 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1360 ∧ (1360 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1361 (hm : 1361 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1361 ∧ (1361 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 (hm : 1362 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1362 ∧ (1362 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1363 (hm : 1363 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1363 ∧ (1363 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1364 (hm : 1364 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1364 ∧ (1364 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1365 (hm : 1365 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1365 ∧ (1365 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1366 (hm : 1366 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1366 ∧ (1366 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1367 (hm : 1367 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1367 ∧ (1367 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1368 (hm : 1368 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1368 ∧ (1368 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1369 (hm : 1369 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1369 ∧ (1369 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1370 (hm : 1370 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1370 ∧ (1370 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1371 (hm : 1371 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1371 ∧ (1371 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1372 (hm : 1372 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1372 ∧ (1372 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1373 (hm : 1373 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1373 ∧ (1373 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1374 (hm : 1374 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1374 ∧ (1374 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1375 (hm : 1375 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1375 ∧ (1375 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1376 (hm : 1376 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1376 ∧ (1376 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1377 (hm : 1377 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1377 ∧ (1377 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1378 (hm : 1378 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1378 ∧ (1378 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1379 (hm : 1379 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1379 ∧ (1379 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1380 (hm : 1380 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1380 ∧ (1380 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1381 (hm : 1381 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1381 ∧ (1381 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1382 (hm : 1382 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1382 ∧ (1382 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1383 (hm : 1383 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1383 ∧ (1383 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1384 (hm : 1384 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1384 ∧ (1384 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1385 (hm : 1385 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1385 ∧ (1385 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1386 (hm : 1386 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1386 ∧ (1386 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1387 (hm : 1387 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1387 ∧ (1387 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1388 (hm : 1388 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1388 ∧ (1388 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1389 (hm : 1389 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1389 ∧ (1389 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1390 (hm : 1390 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1390 ∧ (1390 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1391 (hm : 1391 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1391 ∧ (1391 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1392 (hm : 1392 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1392 ∧ (1392 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1393 (hm : 1393 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1393 ∧ (1393 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1394 (hm : 1394 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1394 ∧ (1394 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1395 (hm : 1395 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1395 ∧ (1395 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1396 (hm : 1396 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1396 ∧ (1396 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1397 (hm : 1397 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1397 ∧ (1397 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1398 (hm : 1398 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1398 ∧ (1398 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1399 (hm : 1399 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1399 ∧ (1399 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 (hm : 1400 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1400 ∧ (1400 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1401 (hm : 1401 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1401 ∧ (1401 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1402 (hm : 1402 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1402 ∧ (1402 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1403 (hm : 1403 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1403 ∧ (1403 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1404 (hm : 1404 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1404 ∧ (1404 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1405 (hm : 1405 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1405 ∧ (1405 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1406 (hm : 1406 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1406 ∧ (1406 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1407 (hm : 1407 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1407 ∧ (1407 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1408 (hm : 1408 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1408 ∧ (1408 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1409 (hm : 1409 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1409 ∧ (1409 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1410 (hm : 1410 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1410 ∧ (1410 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1411 (hm : 1411 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1411 ∧ (1411 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1412 (hm : 1412 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1412 ∧ (1412 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1413 (hm : 1413 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1413 ∧ (1413 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1414 (hm : 1414 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1414 ∧ (1414 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1415 (hm : 1415 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1415 ∧ (1415 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1416 (hm : 1416 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1416 ∧ (1416 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1417 (hm : 1417 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1417 ∧ (1417 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1418 (hm : 1418 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1418 ∧ (1418 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1419 (hm : 1419 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1419 ∧ (1419 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1420 (hm : 1420 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1420 ∧ (1420 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1421 (hm : 1421 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1421 ∧ (1421 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1422 (hm : 1422 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1422 ∧ (1422 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1423 (hm : 1423 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1423 ∧ (1423 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1424 (hm : 1424 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1424 ∧ (1424 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1425 (hm : 1425 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1425 ∧ (1425 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1426 (hm : 1426 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1426 ∧ (1426 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1427 (hm : 1427 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1427 ∧ (1427 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1428 (hm : 1428 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1428 ∧ (1428 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1429 (hm : 1429 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1429 ∧ (1429 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1430 (hm : 1430 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1430 ∧ (1430 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1431 (hm : 1431 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1431 ∧ (1431 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1432 (hm : 1432 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1432 ∧ (1432 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1433 (hm : 1433 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1433 ∧ (1433 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1434 (hm : 1434 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1434 ∧ (1434 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1435 (hm : 1435 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1435 ∧ (1435 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1436 (hm : 1436 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1436 ∧ (1436 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1437 (hm : 1437 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1437 ∧ (1437 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1438 (hm : 1438 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1438 ∧ (1438 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1439 (hm : 1439 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1439 ∧ (1439 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1440 (hm : 1440 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1440 ∧ (1440 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1441 (hm : 1441 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1441 ∧ (1441 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1442 (hm : 1442 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1442 ∧ (1442 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1443 (hm : 1443 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1443 ∧ (1443 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1444 (hm : 1444 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1444 ∧ (1444 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1445 (hm : 1445 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1445 ∧ (1445 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1446 (hm : 1446 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1446 ∧ (1446 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1447 (hm : 1447 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1447 ∧ (1447 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1448 (hm : 1448 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1448 ∧ (1448 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1449 (hm : 1449 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1449 ∧ (1449 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1450 (hm : 1450 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1450 ∧ (1450 * k + 1).Prime :=
  absurd hm (by norm_num)

private theorem block_1301_1325 (m : ℕ) (hlo : 1301 ≤ m) (hhi : m ≤ 1325) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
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
private theorem block_1326_1350 (m : ℕ) (hlo : 1326 ≤ m) (hhi : m ≤ 1350) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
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
private theorem block_1351_1375 (m : ℕ) (hlo : 1351 ≤ m) (hhi : m ≤ 1375) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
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
private theorem block_1376_1400 (m : ℕ) (hlo : 1376 ≤ m) (hhi : m ≤ 1400) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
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
private theorem block_1401_1425 (m : ℕ) (hlo : 1401 ≤ m) (hhi : m ≤ 1425) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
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
  · exact exists_1421 h0
  · exact exists_1422 h0
  · exact exists_1423 h0
  · exact exists_1424 h0
  · exact exists_1425 h0
private theorem block_1426_1450 (m : ℕ) (hlo : 1426 ≤ m) (hhi : m ≤ 1450) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1426 h0
  · exact exists_1427 h0
  · exact exists_1428 h0
  · exact exists_1429 h0
  · exact exists_1430 h0
  · exact exists_1431 h0
  · exact exists_1432 h0
  · exact exists_1433 h0
  · exact exists_1434 h0
  · exact exists_1435 h0
  · exact exists_1436 h0
  · exact exists_1437 h0
  · exact exists_1438 h0
  · exact exists_1439 h0
  · exact exists_1440 h0
  · exact exists_1441 h0
  · exact exists_1442 h0
  · exact exists_1443 h0
  · exact exists_1444 h0
  · exact exists_1445 h0
  · exact exists_1446 h0
  · exact exists_1447 h0
  · exact exists_1448 h0
  · exact exists_1449 h0
  · exact exists_1450 h0

private theorem of_range (m : ℕ) (hlo : 1301 ≤ m) (hN : m ≤ 1450) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  rcases Nat.lt_or_ge m 1326 with h1326 | h1326
  · exact block_1301_1325 m hlo (Nat.lt_succ_iff.mp h1326) h0
  rcases Nat.lt_or_ge m 1351 with h1351 | h1351
  · exact block_1326_1350 m h1326 (Nat.lt_succ_iff.mp h1351) h0
  rcases Nat.lt_or_ge m 1376 with h1376 | h1376
  · exact block_1351_1375 m h1351 (Nat.lt_succ_iff.mp h1376) h0
  rcases Nat.lt_or_ge m 1401 with h1401 | h1401
  · exact block_1376_1400 m h1376 (Nat.lt_succ_iff.mp h1401) h0
  rcases Nat.lt_or_ge m 1426 with h1426 | h1426
  · exact block_1401_1425 m h1401 (Nat.lt_succ_iff.mp h1426) h0
  exact block_1426_1450 m h1426 hN h0

def H1 : Prop := ∀ m : ℕ, 1300 < m → m ≤ 1450 → m % 2 = 1 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime

def H2 : Prop := ∀ m : ℕ, 1450 < m → m % 2 = 1 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 1301 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 1450
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1_H2_R1
