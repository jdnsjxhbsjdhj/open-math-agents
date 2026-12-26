import OMAReductions.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a228428.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1500 (cases in [1351, 1500]). -/

namespace OMA.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a228428

private theorem exists_1351 (h1 : 1 < 1351) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1351 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1347, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1347 = 88841971 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1352 (h1 : 1 < 1352) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1352 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 1334, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 1334 = 87149071 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1353 (h1 : 1 < 1353) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1353 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1352, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1352 = 89502401 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1354 (h1 : 1 < 1354) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1354 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1347, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1347 = 88843429 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1355 (h1 : 1 < 1355) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1355 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1351, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1351 = 89370587 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1356 (h1 : 1 < 1356) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1356 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1342, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1342 = 88191661 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1357 (h1 : 1 < 1357) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1357 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 1349, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 1349 = 89108221 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1358 (h1 : 1 < 1358) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1358 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨39, 1319, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 39 + polygonal 100 1319 = 85256893 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1359 (h1 : 1 < 1359) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1359 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨25, 1334, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 25 + polygonal 100 1334 = 87163337 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1360 (h1 : 1 < 1360) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1360 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1357, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1357 = 90166159 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1361 (h1 : 1 < 1361) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1361 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1357, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1357 = 90166451 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1362 (h1 : 1 < 1362) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1362 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨46, 1316, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 46 + polygonal 100 1316 = 84898217 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1363 (h1 : 1 < 1363) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1363 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1359, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1359 = 90432523 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1364 (h1 : 1 < 1364) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1364 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1354, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1354 = 89771867 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1365 (h1 : 1 < 1365) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1365 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1361, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1361 = 90698987 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1366 (h1 : 1 < 1366) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1366 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 1355, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 1355 = 89905531 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1367 (h1 : 1 < 1367) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1367 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 1358, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 1358 = 90302353 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1368 (h1 : 1 < 1368) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1368 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1354, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1354 = 89776333 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1369 (h1 : 1 < 1369) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1369 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 1364, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 1364 = 91099807 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1370 (h1 : 1 < 1370) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1370 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1367, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1367 = 91500439 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1371 (h1 : 1 < 1371) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1371 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1370, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1370 = 91902341 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1372 (h1 : 1 < 1372) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1372 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1369, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1369 = 91768471 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1373 (h1 : 1 < 1373) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1373 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨21, 1352, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 21 + polygonal 100 1352 = 89522791 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1374 (h1 : 1 < 1374) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1374 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 1352, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 1352 = 89524829 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1375 (h1 : 1 < 1375) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1375 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1359, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1359 = 90443593 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1376 (h1 : 1 < 1376) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1376 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1369, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1369 = 91770221 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1377 (h1 : 1 < 1377) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1377 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1376, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1376 = 92709377 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1378 (h1 : 1 < 1378) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1378 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1368, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1368 = 91638487 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1379 (h1 : 1 < 1379) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1379 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 1370, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 1370 = 91905841 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1380 (h1 : 1 < 1380) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1380 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 1358, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 1358 = 90321281 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1381 (h1 : 1 < 1381) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1381 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 1376, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 1376 = 92710351 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1382 (h1 : 1 < 1382) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1382 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 1364, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 1364 = 91113691 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1383 (h1 : 1 < 1383) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1383 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 1375, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 1375 = 92577349 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1384 (h1 : 1 < 1384) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1384 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1382, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1382 = 93520039 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1385 (h1 : 1 < 1385) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1385 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 1376, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 1376 = 92712877 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1386 (h1 : 1 < 1386) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1386 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨31, 1355, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 31 + polygonal 100 1355 = 89945321 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1387 (h1 : 1 < 1387) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1387 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1383, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1383 = 93655963 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1388 (h1 : 1 < 1388) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1388 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 1369, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 1369 = 91784783 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1389 (h1 : 1 < 1389) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1389 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1373, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1373 = 92317073 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1390 (h1 : 1 < 1390) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1390 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1387, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1387 = 94198399 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1391 (h1 : 1 < 1391) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1391 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1387, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1387 = 94198691 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1392 (h1 : 1 < 1392) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1392 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨43, 1349, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 43 + polygonal 100 1349 = 89193131 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1393 (h1 : 1 < 1393) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1393 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1389, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1389 = 94470643 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1394 (h1 : 1 < 1394) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1394 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨15, 1379, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 15 + polygonal 100 1379 = 93124417 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1395 (h1 : 1 < 1395) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1395 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨92, 1303, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 92 + polygonal 100 1303 = 83536231 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1396 (h1 : 1 < 1396) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1396 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1389, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1389 = 94472101 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1397 (h1 : 1 < 1397) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1397 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 1388, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 1388 = 94337533 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1398 (h1 : 1 < 1398) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1398 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1388, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1388 = 94338407 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1399 (h1 : 1 < 1399) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1399 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1383, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1383 = 93667033 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1400 (h1 : 1 < 1400) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1400 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨27, 1373, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 27 + polygonal 100 1373 = 92339491 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1401 (h1 : 1 < 1401) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1401 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1400, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1400 = 95972801 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1402 (h1 : 1 < 1402) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1402 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 1391, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 1391 = 94747747 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1403 (h1 : 1 < 1403) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1403 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1402, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1402 = 96247301 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1404 (h1 : 1 < 1404) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1404 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1397, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1397 = 95563829 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1405 (h1 : 1 < 1405) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1405 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨17, 1388, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 17 + polygonal 100 1388 = 94347241 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1406 (h1 : 1 < 1406) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1406 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1403, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1403 = 96384991 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1407 (h1 : 1 < 1407) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1407 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨17, 1390, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 17 + polygonal 100 1390 = 94619389 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1408 (h1 : 1 < 1408) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1408 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 1390, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 1390 = 94621039 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1409 (h1 : 1 < 1409) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1409 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1408, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1408 = 97073153 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1410 (h1 : 1 < 1410) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1410 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 1388, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 1388 = 94356461 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1411 (h1 : 1 < 1411) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1411 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨13, 1398, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 13 + polygonal 100 1398 = 95706271 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1412 (h1 : 1 < 1412) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1412 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1409, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1409 = 97211431 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1413 (h1 : 1 < 1413) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1413 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 1405, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 1405 = 96662509 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1414 (h1 : 1 < 1414) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1414 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 1403, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 1403 = 96390043 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1415 (h1 : 1 < 1415) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1415 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1414, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1414 = 97902533 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1416 (h1 : 1 < 1416) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1416 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1414, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1414 = 97902631 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1417 (h1 : 1 < 1417) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1417 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1413, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1413 = 97764643 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1418 (h1 : 1 < 1418) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1418 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨15, 1403, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 15 + polygonal 100 1403 = 96394897 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1419 (h1 : 1 < 1419) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1419 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨20, 1399, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 20 + polygonal 100 1399 = 95854147 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1420 (h1 : 1 < 1420) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1420 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 1401, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 1401 = 96126607 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1421 (h1 : 1 < 1421) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1421 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 1409, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 1409 = 97217551 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1422 (h1 : 1 < 1422) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1422 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨67, 1355, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 67 + polygonal 100 1355 = 90114719 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1423 (h1 : 1 < 1423) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1423 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨45, 1378, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 45 + polygonal 100 1378 = 93075247 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1424 (h1 : 1 < 1424) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1424 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 1402, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 1402 = 96269729 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1425 (h1 : 1 < 1425) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1425 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨17, 1408, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 17 + polygonal 100 1408 = 97086361 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1426 (h1 : 1 < 1426) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1426 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1419, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1419 = 98598421 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1427 (h1 : 1 < 1427) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1427 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 1418, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 1418 = 98460913 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1428 (h1 : 1 < 1428) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1428 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨31, 1397, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 31 + polygonal 100 1397 = 95606921 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1429 (h1 : 1 < 1429) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1429 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1425, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1425 = 99432811 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1430 (h1 : 1 < 1430) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1430 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 1412, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 1412 = 97640539 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1431 (h1 : 1 < 1431) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1431 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1415, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1415 = 98052761 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1432 (h1 : 1 < 1432) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1432 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨23, 1409, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 23 + polygonal 100 1409 = 97235701 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1433 (h1 : 1 < 1433) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1433 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1432, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1432 = 100411841 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1434 (h1 : 1 < 1434) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1434 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1432, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1432 = 100411939 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1435 (h1 : 1 < 1435) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1435 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1431, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1431 = 100272187 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1436 (h1 : 1 < 1436) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1436 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1433, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1433 = 100552471 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1437 (h1 : 1 < 1437) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1437 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1421, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1421 = 98886257 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1438 (h1 : 1 < 1438) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1438 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1424, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1424 = 99301513 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1439 (h1 : 1 < 1439) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1439 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1438, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1438 = 101255333 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1440 (h1 : 1 < 1440) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1440 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1438, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1438 = 101255431 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1441 (h1 : 1 < 1441) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1441 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨20, 1421, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 20 + polygonal 100 1421 = 98893051 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1442 (h1 : 1 < 1442) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1442 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨27, 1415, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 27 + polygonal 100 1415 = 98075179 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1443 (h1 : 1 < 1443) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1443 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 1438, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 1438 = 101256307 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1444 (h1 : 1 < 1444) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1444 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨59, 1385, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 59 + polygonal 100 1385 = 94092571 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1445 (h1 : 1 < 1445) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1445 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨13, 1432, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 13 + polygonal 100 1432 = 100419419 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1446 (h1 : 1 < 1446) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1446 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1439, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1439 = 101398301 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1447 (h1 : 1 < 1447) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1447 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1446, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1446 = 102385477 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1448 (h1 : 1 < 1448) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1448 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1445, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1445 = 102244159 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1449 (h1 : 1 < 1449) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1449 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1445, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1445 = 102244451 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1450 (h1 : 1 < 1450) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1450 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1436, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1436 = 100982617 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1451 (h1 : 1 < 1451) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1451 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1447, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1447 = 102527771 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1452 (h1 : 1 < 1452) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1452 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1450, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1450 = 102952999 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1453 (h1 : 1 < 1453) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1453 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1452, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1452 = 103237201 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1454 (h1 : 1 < 1454) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1454 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1448, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1448 = 102670453 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1455 (h1 : 1 < 1455) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1455 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨29, 1426, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 29 + polygonal 100 1426 = 99611287 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1456 (h1 : 1 < 1456) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1456 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1454, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1454 = 103521991 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1457 (h1 : 1 < 1457) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1457 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨33, 1424, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 33 + polygonal 100 1424 = 99343921 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1458 (h1 : 1 < 1458) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1458 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1444, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1444 = 102111193 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1459 (h1 : 1 < 1459) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1459 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1455, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1455 = 103664971 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1460 (h1 : 1 < 1460) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1460 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1457, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1457 = 103949959 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1461 (h1 : 1 < 1461) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1461 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1460, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1460 = 104378321 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1462 (h1 : 1 < 1462) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1462 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1456, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1456 = 103808437 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1463 (h1 : 1 < 1463) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1463 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1447, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1447 = 102538841 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1464 (h1 : 1 < 1464) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1464 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨26, 1438, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 26 + polygonal 100 1438 = 101286883 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1465 (h1 : 1 < 1465) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1465 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1464, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1464 = 104951233 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1466 (h1 : 1 < 1466) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1466 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 1448, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 1448 = 102683851 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1467 (h1 : 1 < 1467) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1467 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1466, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1466 = 105238277 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1468 (h1 : 1 < 1468) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1468 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1465, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1465 = 105094999 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1469 (h1 : 1 < 1469) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1469 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1468, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1468 = 105525713 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1470 (h1 : 1 < 1470) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1470 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1468, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1468 = 105525811 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1471 (h1 : 1 < 1471) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1471 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 1459, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 1459 = 104241751 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1472 (h1 : 1 < 1472) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1472 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1466, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1466 = 105239737 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1473 (h1 : 1 < 1473) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1473 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨20, 1453, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 20 + polygonal 100 1453 = 103397947 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1474 (h1 : 1 < 1474) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1474 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1464, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1464 = 104955607 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1475 (h1 : 1 < 1475) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1475 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1474, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1474 = 106390373 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1476 (h1 : 1 < 1476) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1476 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨26, 1450, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 26 + polygonal 100 1450 = 102984451 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1477 (h1 : 1 < 1477) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1477 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1461, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1461 = 104533057 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1478 (h1 : 1 < 1478) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1478 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨15, 1463, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 15 + polygonal 100 1463 = 104818057 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1479 (h1 : 1 < 1479) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1479 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1478, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1478 = 106968773 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1480 (h1 : 1 < 1480) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1480 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1474, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1474 = 106391833 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1481 (h1 : 1 < 1481) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1481 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1480, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1480 = 107258561 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1482 (h1 : 1 < 1482) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1482 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1475, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1475 = 106536869 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1483 (h1 : 1 < 1483) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1483 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨13, 1470, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 13 + polygonal 100 1470 = 105821119 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1484 (h1 : 1 < 1484) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1484 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1474, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1474 = 106394747 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1485 (h1 : 1 < 1485) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1485 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨56, 1429, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 56 + polygonal 100 1429 = 100140853 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1486 (h1 : 1 < 1486) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1486 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1484, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1484 = 107839411 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1487 (h1 : 1 < 1487) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1487 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1486, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1486 = 108130277 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1488 (h1 : 1 < 1488) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1488 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1478, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1478 = 106973147 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1489 (h1 : 1 < 1489) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1489 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1485, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1485 = 107985331 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1490 (h1 : 1 < 1490) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1490 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1487, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1487 = 108276199 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1491 (h1 : 1 < 1491) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1491 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1475, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1475 = 106546481 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1492 (h1 : 1 < 1492) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1492 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 1481, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 1481 = 107408947 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1493 (h1 : 1 < 1493) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1493 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1492, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1492 = 109005521 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1494 (h1 : 1 < 1494) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1494 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1492, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1492 = 109005619 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1495 (h1 : 1 < 1495) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1495 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1494, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1494 = 109298053 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1496 (h1 : 1 < 1496) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1496 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1493, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1493 = 109152031 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1497 (h1 : 1 < 1497) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1497 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 1489, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 1489 = 108570181 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1498 (h1 : 1 < 1498) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1498 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1492, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1492 = 109006981 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1499 (h1 : 1 < 1499) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1499 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1495, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1495 = 109445051 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1500 (h1 : 1 < 1500) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1500 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1486, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1486 = 108139117 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num

private theorem block_1351_1375 (n : ℕ) (hlo : 1351 ≤ n) (hhi : n ≤ 1375) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
private theorem block_1376_1400 (n : ℕ) (hlo : 1376 ≤ n) (hhi : n ≤ 1400) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
private theorem block_1401_1425 (n : ℕ) (hlo : 1401 ≤ n) (hhi : n ≤ 1425) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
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
private theorem block_1426_1450 (n : ℕ) (hlo : 1426 ≤ n) (hhi : n ≤ 1450) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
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
private theorem block_1451_1475 (n : ℕ) (hlo : 1451 ≤ n) (hhi : n ≤ 1475) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_1451 h0
  · exact exists_1452 h0
  · exact exists_1453 h0
  · exact exists_1454 h0
  · exact exists_1455 h0
  · exact exists_1456 h0
  · exact exists_1457 h0
  · exact exists_1458 h0
  · exact exists_1459 h0
  · exact exists_1460 h0
  · exact exists_1461 h0
  · exact exists_1462 h0
  · exact exists_1463 h0
  · exact exists_1464 h0
  · exact exists_1465 h0
  · exact exists_1466 h0
  · exact exists_1467 h0
  · exact exists_1468 h0
  · exact exists_1469 h0
  · exact exists_1470 h0
  · exact exists_1471 h0
  · exact exists_1472 h0
  · exact exists_1473 h0
  · exact exists_1474 h0
  · exact exists_1475 h0
private theorem block_1476_1500 (n : ℕ) (hlo : 1476 ≤ n) (hhi : n ≤ 1500) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_1476 h0
  · exact exists_1477 h0
  · exact exists_1478 h0
  · exact exists_1479 h0
  · exact exists_1480 h0
  · exact exists_1481 h0
  · exact exists_1482 h0
  · exact exists_1483 h0
  · exact exists_1484 h0
  · exact exists_1485 h0
  · exact exists_1486 h0
  · exact exists_1487 h0
  · exact exists_1488 h0
  · exact exists_1489 h0
  · exact exists_1490 h0
  · exact exists_1491 h0
  · exact exists_1492 h0
  · exact exists_1493 h0
  · exact exists_1494 h0
  · exact exists_1495 h0
  · exact exists_1496 h0
  · exact exists_1497 h0
  · exact exists_1498 h0
  · exact exists_1499 h0
  · exact exists_1500 h0

private theorem of_range (n : ℕ) (hlo : 1351 ≤ n) (hN : n ≤ 1500) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  rcases Nat.lt_or_ge n 1376 with h1376 | h1376
  · exact block_1351_1375 n hlo (Nat.lt_succ_iff.mp h1376) h0
  rcases Nat.lt_or_ge n 1401 with h1401 | h1401
  · exact block_1376_1400 n h1376 (Nat.lt_succ_iff.mp h1401) h0
  rcases Nat.lt_or_ge n 1426 with h1426 | h1426
  · exact block_1401_1425 n h1401 (Nat.lt_succ_iff.mp h1426) h0
  rcases Nat.lt_or_ge n 1451 with h1451 | h1451
  · exact block_1426_1450 n h1426 (Nat.lt_succ_iff.mp h1451) h0
  rcases Nat.lt_or_ge n 1476 with h1476 | h1476
  · exact block_1451_1475 n h1451 (Nat.lt_succ_iff.mp h1476) h0
  exact block_1476_1500 n h1476 hN h0

def H1 : Prop := ∀ n : ℕ, 1350 < n → n ≤ 1500 → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime

def H2 : Prop := ∀ n : ℕ, 1500 < n → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1351 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1500
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
