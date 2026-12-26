import OMAReductions.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a271778.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1500 (cases in [1351, 1500]). -/

namespace OMA.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1351 (ho : 1351 % 2 = 1) :
    ∃ x y z w : ℕ, 1351 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 1, 29, 22, by norm_num, ⟨19, by norm_num⟩⟩
private theorem exists_1352 (ho : 1352 % 2 = 1) :
    ∃ x y z w : ℕ, 1352 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1353 (ho : 1353 % 2 = 1) :
    ∃ x y z w : ℕ, 1353 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 22, 23, 18, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_1354 (ho : 1354 % 2 = 1) :
    ∃ x y z w : ℕ, 1354 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1355 (ho : 1355 % 2 = 1) :
    ∃ x y z w : ℕ, 1355 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 3, 35, 11, by norm_num, ⟨72, by norm_num⟩⟩
private theorem exists_1356 (ho : 1356 % 2 = 1) :
    ∃ x y z w : ℕ, 1356 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1357 (ho : 1357 % 2 = 1) :
    ∃ x y z w : ℕ, 1357 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 2, 34, 14, by norm_num, ⟨65, by norm_num⟩⟩
private theorem exists_1358 (ho : 1358 % 2 = 1) :
    ∃ x y z w : ℕ, 1358 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1359 (ho : 1359 % 2 = 1) :
    ∃ x y z w : ℕ, 1359 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 15, 33, 3, by norm_num, ⟨78, by norm_num⟩⟩
private theorem exists_1360 (ho : 1360 % 2 = 1) :
    ∃ x y z w : ℕ, 1360 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1361 (ho : 1361 % 2 = 1) :
    ∃ x y z w : ℕ, 1361 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 6, 29, 22, by norm_num, ⟨21, by norm_num⟩⟩
private theorem exists_1362 (ho : 1362 % 2 = 1) :
    ∃ x y z w : ℕ, 1362 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1363 (ho : 1363 % 2 = 1) :
    ∃ x y z w : ℕ, 1363 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 11, 29, 20, by norm_num, ⟨37, by norm_num⟩⟩
private theorem exists_1364 (ho : 1364 % 2 = 1) :
    ∃ x y z w : ℕ, 1364 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1365 (ho : 1365 % 2 = 1) :
    ∃ x y z w : ℕ, 1365 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨24, 22, 7, 16, by norm_num, ⟨15, by norm_num⟩⟩
private theorem exists_1366 (ho : 1366 % 2 = 1) :
    ∃ x y z w : ℕ, 1366 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1367 (ho : 1367 % 2 = 1) :
    ∃ x y z w : ℕ, 1367 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 33, 14, 9, by norm_num, ⟨60, by norm_num⟩⟩
private theorem exists_1368 (ho : 1368 % 2 = 1) :
    ∃ x y z w : ℕ, 1368 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1369 (ho : 1369 % 2 = 1) :
    ∃ x y z w : ℕ, 1369 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 14, 34, 4, by norm_num, ⟨79, by norm_num⟩⟩
private theorem exists_1370 (ho : 1370 % 2 = 1) :
    ∃ x y z w : ℕ, 1370 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1371 (ho : 1371 % 2 = 1) :
    ∃ x y z w : ℕ, 1371 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 21, 29, 8, by norm_num, ⟨71, by norm_num⟩⟩
private theorem exists_1372 (ho : 1372 % 2 = 1) :
    ∃ x y z w : ℕ, 1372 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1373 (ho : 1373 % 2 = 1) :
    ∃ x y z w : ℕ, 1373 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 12, 35, 0, by norm_num, ⟨81, by norm_num⟩⟩
private theorem exists_1374 (ho : 1374 % 2 = 1) :
    ∃ x y z w : ℕ, 1374 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1375 (ho : 1375 % 2 = 1) :
    ∃ x y z w : ℕ, 1375 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 29, 13, 19, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_1376 (ho : 1376 % 2 = 1) :
    ∃ x y z w : ℕ, 1376 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1377 (ho : 1377 % 2 = 1) :
    ∃ x y z w : ℕ, 1377 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 18, 27, 18, by norm_num, ⟨45, by norm_num⟩⟩
private theorem exists_1378 (ho : 1378 % 2 = 1) :
    ∃ x y z w : ℕ, 1378 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1379 (ho : 1379 % 2 = 1) :
    ∃ x y z w : ℕ, 1379 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 1, 33, 17, by norm_num, ⟨56, by norm_num⟩⟩
private theorem exists_1380 (ho : 1380 % 2 = 1) :
    ∃ x y z w : ℕ, 1380 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1381 (ho : 1381 % 2 = 1) :
    ∃ x y z w : ℕ, 1381 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 28, 23, 8, by norm_num, ⟨67, by norm_num⟩⟩
private theorem exists_1382 (ho : 1382 % 2 = 1) :
    ∃ x y z w : ℕ, 1382 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1383 (ho : 1383 % 2 = 1) :
    ∃ x y z w : ℕ, 1383 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 3, 29, 23, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_1384 (ho : 1384 % 2 = 1) :
    ∃ x y z w : ℕ, 1384 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1385 (ho : 1385 % 2 = 1) :
    ∃ x y z w : ℕ, 1385 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 16, 33, 6, by norm_num, ⟨77, by norm_num⟩⟩
private theorem exists_1386 (ho : 1386 % 2 = 1) :
    ∃ x y z w : ℕ, 1386 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1387 (ho : 1387 % 2 = 1) :
    ∃ x y z w : ℕ, 1387 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 5, 31, 20, by norm_num, ⟨41, by norm_num⟩⟩
private theorem exists_1388 (ho : 1388 % 2 = 1) :
    ∃ x y z w : ℕ, 1388 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1389 (ho : 1389 % 2 = 1) :
    ∃ x y z w : ℕ, 1389 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 14, 32, 13, by norm_num, ⟨66, by norm_num⟩⟩
private theorem exists_1390 (ho : 1390 % 2 = 1) :
    ∃ x y z w : ℕ, 1390 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1391 (ho : 1391 % 2 = 1) :
    ∃ x y z w : ℕ, 1391 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 13, 27, 22, by norm_num, ⟨17, by norm_num⟩⟩
private theorem exists_1392 (ho : 1392 % 2 = 1) :
    ∃ x y z w : ℕ, 1392 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1393 (ho : 1393 % 2 = 1) :
    ∃ x y z w : ℕ, 1393 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 8, 29, 22, by norm_num, ⟨23, by norm_num⟩⟩
private theorem exists_1394 (ho : 1394 % 2 = 1) :
    ∃ x y z w : ℕ, 1394 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1395 (ho : 1395 % 2 = 1) :
    ∃ x y z w : ℕ, 1395 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 13, 28, 21, by norm_num, ⟨30, by norm_num⟩⟩
private theorem exists_1396 (ho : 1396 % 2 = 1) :
    ∃ x y z w : ℕ, 1396 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1397 (ho : 1397 % 2 = 1) :
    ∃ x y z w : ℕ, 1397 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 22, 30, 2, by norm_num, ⟨77, by norm_num⟩⟩
private theorem exists_1398 (ho : 1398 % 2 = 1) :
    ∃ x y z w : ℕ, 1398 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1399 (ho : 1399 % 2 = 1) :
    ∃ x y z w : ℕ, 1399 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 5, 37, 2, by norm_num, ⟨83, by norm_num⟩⟩
private theorem exists_1400 (ho : 1400 % 2 = 1) :
    ∃ x y z w : ℕ, 1400 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1401 (ho : 1401 % 2 = 1) :
    ∃ x y z w : ℕ, 1401 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 30, 10, 20, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_1402 (ho : 1402 % 2 = 1) :
    ∃ x y z w : ℕ, 1402 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1403 (ho : 1403 % 2 = 1) :
    ∃ x y z w : ℕ, 1403 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 31, 9, 19, by norm_num, ⟨20, by norm_num⟩⟩
private theorem exists_1404 (ho : 1404 % 2 = 1) :
    ∃ x y z w : ℕ, 1404 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1405 (ho : 1405 % 2 = 1) :
    ∃ x y z w : ℕ, 1405 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 10, 35, 8, by norm_num, ⟨77, by norm_num⟩⟩
private theorem exists_1406 (ho : 1406 % 2 = 1) :
    ∃ x y z w : ℕ, 1406 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1407 (ho : 1407 % 2 = 1) :
    ∃ x y z w : ℕ, 1407 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 1, 37, 6, by norm_num, ⟨81, by norm_num⟩⟩
private theorem exists_1408 (ho : 1408 % 2 = 1) :
    ∃ x y z w : ℕ, 1408 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1409 (ho : 1409 % 2 = 1) :
    ∃ x y z w : ℕ, 1409 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 14, 27, 22, by norm_num, ⟨19, by norm_num⟩⟩
private theorem exists_1410 (ho : 1410 % 2 = 1) :
    ∃ x y z w : ℕ, 1410 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1411 (ho : 1411 % 2 = 1) :
    ∃ x y z w : ℕ, 1411 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 29, 13, 20, by norm_num, ⟨13, by norm_num⟩⟩
private theorem exists_1412 (ho : 1412 % 2 = 1) :
    ∃ x y z w : ℕ, 1412 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1413 (ho : 1413 % 2 = 1) :
    ∃ x y z w : ℕ, 1413 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 34, 4, 15, by norm_num, ⟨42, by norm_num⟩⟩
private theorem exists_1414 (ho : 1414 % 2 = 1) :
    ∃ x y z w : ℕ, 1414 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1415 (ho : 1415 % 2 = 1) :
    ∃ x y z w : ℕ, 1415 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 3, 29, 23, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_1416 (ho : 1416 % 2 = 1) :
    ∃ x y z w : ℕ, 1416 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1417 (ho : 1417 % 2 = 1) :
    ∃ x y z w : ℕ, 1417 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 26, 22, 16, by norm_num, ⟨49, by norm_num⟩⟩
private theorem exists_1418 (ho : 1418 % 2 = 1) :
    ∃ x y z w : ℕ, 1418 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1419 (ho : 1419 % 2 = 1) :
    ∃ x y z w : ℕ, 1419 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 13, 29, 20, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_1420 (ho : 1420 % 2 = 1) :
    ∃ x y z w : ℕ, 1420 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1421 (ho : 1421 % 2 = 1) :
    ∃ x y z w : ℕ, 1421 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 22, 24, 19, by norm_num, ⟨38, by norm_num⟩⟩
private theorem exists_1422 (ho : 1422 % 2 = 1) :
    ∃ x y z w : ℕ, 1422 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1423 (ho : 1423 % 2 = 1) :
    ∃ x y z w : ℕ, 1423 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 5, 37, 5, by norm_num, ⟨82, by norm_num⟩⟩
private theorem exists_1424 (ho : 1424 % 2 = 1) :
    ∃ x y z w : ℕ, 1424 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1425 (ho : 1425 % 2 = 1) :
    ∃ x y z w : ℕ, 1425 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 10, 35, 10, by norm_num, ⟨75, by norm_num⟩⟩
private theorem exists_1426 (ho : 1426 % 2 = 1) :
    ∃ x y z w : ℕ, 1426 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1427 (ho : 1427 % 2 = 1) :
    ∃ x y z w : ℕ, 1427 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 27, 17, 20, by norm_num, ⟨21, by norm_num⟩⟩
private theorem exists_1428 (ho : 1428 % 2 = 1) :
    ∃ x y z w : ℕ, 1428 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1429 (ho : 1429 % 2 = 1) :
    ∃ x y z w : ℕ, 1429 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 32, 20, 2, by norm_num, ⟨71, by norm_num⟩⟩
private theorem exists_1430 (ho : 1430 % 2 = 1) :
    ∃ x y z w : ℕ, 1430 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1431 (ho : 1431 % 2 = 1) :
    ∃ x y z w : ℕ, 1431 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 21, 30, 9, by norm_num, ⟨72, by norm_num⟩⟩
private theorem exists_1432 (ho : 1432 % 2 = 1) :
    ∃ x y z w : ℕ, 1432 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1433 (ho : 1433 % 2 = 1) :
    ∃ x y z w : ℕ, 1433 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 18, 25, 22, by norm_num, ⟨15, by norm_num⟩⟩
private theorem exists_1434 (ho : 1434 % 2 = 1) :
    ∃ x y z w : ℕ, 1434 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1435 (ho : 1435 % 2 = 1) :
    ∃ x y z w : ℕ, 1435 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 37, 7, 4, by norm_num, ⟨65, by norm_num⟩⟩
private theorem exists_1436 (ho : 1436 % 2 = 1) :
    ∃ x y z w : ℕ, 1436 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1437 (ho : 1437 % 2 = 1) :
    ∃ x y z w : ℕ, 1437 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 30, 11, 20, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_1438 (ho : 1438 % 2 = 1) :
    ∃ x y z w : ℕ, 1438 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1439 (ho : 1439 % 2 = 1) :
    ∃ x y z w : ℕ, 1439 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 37, 6, 5, by norm_num, ⟨64, by norm_num⟩⟩
private theorem exists_1440 (ho : 1440 % 2 = 1) :
    ∃ x y z w : ℕ, 1440 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1441 (ho : 1441 % 2 = 1) :
    ∃ x y z w : ℕ, 1441 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 0, 36, 12, by norm_num, ⟨73, by norm_num⟩⟩
private theorem exists_1442 (ho : 1442 % 2 = 1) :
    ∃ x y z w : ℕ, 1442 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1443 (ho : 1443 % 2 = 1) :
    ∃ x y z w : ℕ, 1443 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 9, 31, 20, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_1444 (ho : 1444 % 2 = 1) :
    ∃ x y z w : ℕ, 1444 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1445 (ho : 1445 % 2 = 1) :
    ∃ x y z w : ℕ, 1445 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 34, 0, 17, by norm_num, ⟨34, by norm_num⟩⟩
private theorem exists_1446 (ho : 1446 % 2 = 1) :
    ∃ x y z w : ℕ, 1446 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1447 (ho : 1447 % 2 = 1) :
    ∃ x y z w : ℕ, 1447 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 35, 11, 10, by norm_num, ⟨59, by norm_num⟩⟩
private theorem exists_1448 (ho : 1448 % 2 = 1) :
    ∃ x y z w : ℕ, 1448 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1449 (ho : 1449 % 2 = 1) :
    ∃ x y z w : ℕ, 1449 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 28, 16, 20, by norm_num, ⟨21, by norm_num⟩⟩
private theorem exists_1450 (ho : 1450 % 2 = 1) :
    ∃ x y z w : ℕ, 1450 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1451 (ho : 1451 % 2 = 1) :
    ∃ x y z w : ℕ, 1451 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨12, 33, 7, 13, by norm_num, ⟨48, by norm_num⟩⟩
private theorem exists_1452 (ho : 1452 % 2 = 1) :
    ∃ x y z w : ℕ, 1452 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1453 (ho : 1453 % 2 = 1) :
    ∃ x y z w : ℕ, 1453 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 22, 22, 22, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_1454 (ho : 1454 % 2 = 1) :
    ∃ x y z w : ℕ, 1454 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1455 (ho : 1455 % 2 = 1) :
    ∃ x y z w : ℕ, 1455 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 3, 31, 22, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_1456 (ho : 1456 % 2 = 1) :
    ∃ x y z w : ℕ, 1456 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1457 (ho : 1457 % 2 = 1) :
    ∃ x y z w : ℕ, 1457 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 24, 22, 19, by norm_num, ⟨36, by norm_num⟩⟩
private theorem exists_1458 (ho : 1458 % 2 = 1) :
    ∃ x y z w : ℕ, 1458 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1459 (ho : 1459 % 2 = 1) :
    ∃ x y z w : ℕ, 1459 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 21, 24, 21, by norm_num, ⟨26, by norm_num⟩⟩
private theorem exists_1460 (ho : 1460 % 2 = 1) :
    ∃ x y z w : ℕ, 1460 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1461 (ho : 1461 % 2 = 1) :
    ∃ x y z w : ℕ, 1461 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 34, 16, 7, by norm_num, ⟨66, by norm_num⟩⟩
private theorem exists_1462 (ho : 1462 % 2 = 1) :
    ∃ x y z w : ℕ, 1462 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1463 (ho : 1463 % 2 = 1) :
    ∃ x y z w : ℕ, 1463 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 3, 35, 15, by norm_num, ⟨66, by norm_num⟩⟩
private theorem exists_1464 (ho : 1464 % 2 = 1) :
    ∃ x y z w : ℕ, 1464 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1465 (ho : 1465 % 2 = 1) :
    ∃ x y z w : ℕ, 1465 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 38, 2, 4, by norm_num, ⟨65, by norm_num⟩⟩
private theorem exists_1466 (ho : 1466 % 2 = 1) :
    ∃ x y z w : ℕ, 1466 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1467 (ho : 1467 % 2 = 1) :
    ∃ x y z w : ℕ, 1467 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 15, 29, 20, by norm_num, ⟨41, by norm_num⟩⟩
private theorem exists_1468 (ho : 1468 % 2 = 1) :
    ∃ x y z w : ℕ, 1468 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1469 (ho : 1469 % 2 = 1) :
    ∃ x y z w : ℕ, 1469 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨16, 14, 24, 21, by norm_num, ⟨14, by norm_num⟩⟩
private theorem exists_1470 (ho : 1470 % 2 = 1) :
    ∃ x y z w : ℕ, 1470 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1471 (ho : 1471 % 2 = 1) :
    ∃ x y z w : ℕ, 1471 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 1, 31, 22, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_1472 (ho : 1472 % 2 = 1) :
    ∃ x y z w : ℕ, 1472 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1473 (ho : 1473 % 2 = 1) :
    ∃ x y z w : ℕ, 1473 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 32, 11, 18, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_1474 (ho : 1474 % 2 = 1) :
    ∃ x y z w : ℕ, 1474 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1475 (ho : 1475 % 2 = 1) :
    ∃ x y z w : ℕ, 1475 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 21, 31, 8, by norm_num, ⟨75, by norm_num⟩⟩
private theorem exists_1476 (ho : 1476 % 2 = 1) :
    ∃ x y z w : ℕ, 1476 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1477 (ho : 1477 % 2 = 1) :
    ∃ x y z w : ℕ, 1477 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 32, 7, 20, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_1478 (ho : 1478 % 2 = 1) :
    ∃ x y z w : ℕ, 1478 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1479 (ho : 1479 % 2 = 1) :
    ∃ x y z w : ℕ, 1479 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 29, 25, 2, by norm_num, ⟨75, by norm_num⟩⟩
private theorem exists_1480 (ho : 1480 % 2 = 1) :
    ∃ x y z w : ℕ, 1480 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1481 (ho : 1481 % 2 = 1) :
    ∃ x y z w : ℕ, 1481 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨9, 10, 30, 20, by norm_num, ⟨41, by norm_num⟩⟩
private theorem exists_1482 (ho : 1482 % 2 = 1) :
    ∃ x y z w : ℕ, 1482 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1483 (ho : 1483 % 2 = 1) :
    ∃ x y z w : ℕ, 1483 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 13, 28, 23, by norm_num, ⟨14, by norm_num⟩⟩
private theorem exists_1484 (ho : 1484 % 2 = 1) :
    ∃ x y z w : ℕ, 1484 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1485 (ho : 1485 % 2 = 1) :
    ∃ x y z w : ℕ, 1485 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 24, 24, 18, by norm_num, ⟨45, by norm_num⟩⟩
private theorem exists_1486 (ho : 1486 % 2 = 1) :
    ∃ x y z w : ℕ, 1486 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1487 (ho : 1487 % 2 = 1) :
    ∃ x y z w : ℕ, 1487 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 19, 33, 6, by norm_num, ⟨79, by norm_num⟩⟩
private theorem exists_1488 (ho : 1488 % 2 = 1) :
    ∃ x y z w : ℕ, 1488 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1489 (ho : 1489 % 2 = 1) :
    ∃ x y z w : ℕ, 1489 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 36, 6, 11, by norm_num, ⟨56, by norm_num⟩⟩
private theorem exists_1490 (ho : 1490 % 2 = 1) :
    ∃ x y z w : ℕ, 1490 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1491 (ho : 1491 % 2 = 1) :
    ∃ x y z w : ℕ, 1491 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 1, 31, 23, by norm_num, ⟨24, by norm_num⟩⟩
private theorem exists_1492 (ho : 1492 % 2 = 1) :
    ∃ x y z w : ℕ, 1492 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1493 (ho : 1493 % 2 = 1) :
    ∃ x y z w : ℕ, 1493 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 38, 6, 2, by norm_num, ⟨67, by norm_num⟩⟩
private theorem exists_1494 (ho : 1494 % 2 = 1) :
    ∃ x y z w : ℕ, 1494 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1495 (ho : 1495 % 2 = 1) :
    ∃ x y z w : ℕ, 1495 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 13, 29, 22, by norm_num, ⟨29, by norm_num⟩⟩
private theorem exists_1496 (ho : 1496 % 2 = 1) :
    ∃ x y z w : ℕ, 1496 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1497 (ho : 1497 % 2 = 1) :
    ∃ x y z w : ℕ, 1497 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 22, 23, 22, by norm_num, ⟨15, by norm_num⟩⟩
private theorem exists_1498 (ho : 1498 % 2 = 1) :
    ∃ x y z w : ℕ, 1498 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1499 (ho : 1499 % 2 = 1) :
    ∃ x y z w : ℕ, 1499 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 7, 33, 19, by norm_num, ⟨52, by norm_num⟩⟩
private theorem exists_1500 (ho : 1500 % 2 = 1) :
    ∃ x y z w : ℕ, 1500 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)

private theorem block_1351_1375 (n : ℕ) (hlo : 1351 ≤ n) (hhi : n ≤ 1375) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_1376_1400 (n : ℕ) (hlo : 1376 ≤ n) (hhi : n ≤ 1400) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_1401_1425 (n : ℕ) (hlo : 1401 ≤ n) (hhi : n ≤ 1425) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_1426_1450 (n : ℕ) (hlo : 1426 ≤ n) (hhi : n ≤ 1450) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_1451_1475 (n : ℕ) (hlo : 1451 ≤ n) (hhi : n ≤ 1475) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_1476_1500 (n : ℕ) (hlo : 1476 ≤ n) (hhi : n ≤ 1500) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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

private theorem of_range (n : ℕ) (hlo : 1351 ≤ n) (hN : n ≤ 1500) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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

def H1 : Prop := ∀ n : ℕ, 1350 < n → n ≤ 1500 → n % 2 = 1 → ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ)

def H2 : Prop := ∀ n : ℕ, 1500 < n → n % 2 = 1 → ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1351 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1500
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
