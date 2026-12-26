import OMAReductions.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a249113.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1520 (cases in [1371, 1520]). -/

namespace OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1371 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1371 + k₁ * (k₁ + 1) / 2).Prime ∧ (1371 + k₂ * (k₂ + 1) / 2).Prime ∧ (1371 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1372 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1372 + k₁ * (k₁ + 1) / 2).Prime ∧ (1372 + k₂ * (k₂ + 1) / 2).Prime ∧ (1372 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1373 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1373 + k₁ * (k₁ + 1) / 2).Prime ∧ (1373 + k₂ * (k₂ + 1) / 2).Prime ∧ (1373 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1374 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1374 + k₁ * (k₁ + 1) / 2).Prime ∧ (1374 + k₂ * (k₂ + 1) / 2).Prime ∧ (1374 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 22, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1375 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1375 + k₁ * (k₁ + 1) / 2).Prime ∧ (1375 + k₂ * (k₂ + 1) / 2).Prime ∧ (1375 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 12, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1376 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1376 + k₁ * (k₁ + 1) / 2).Prime ∧ (1376 + k₂ * (k₂ + 1) / 2).Prime ∧ (1376 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨14, 21, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1377 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1377 + k₁ * (k₁ + 1) / 2).Prime ∧ (1377 + k₂ * (k₂ + 1) / 2).Prime ∧ (1377 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨19, 28, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1378 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1378 + k₁ * (k₁ + 1) / 2).Prime ∧ (1378 + k₂ * (k₂ + 1) / 2).Prime ∧ (1378 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1379 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1379 + k₁ * (k₁ + 1) / 2).Prime ∧ (1379 + k₂ * (k₂ + 1) / 2).Prime ∧ (1379 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨15, 32, 60, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1380 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1380 + k₁ * (k₁ + 1) / 2).Prime ∧ (1380 + k₂ * (k₂ + 1) / 2).Prime ∧ (1380 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1381 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1381 + k₁ * (k₁ + 1) / 2).Prime ∧ (1381 + k₂ * (k₂ + 1) / 2).Prime ∧ (1381 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1382 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1382 + k₁ * (k₁ + 1) / 2).Prime ∧ (1382 + k₂ * (k₂ + 1) / 2).Prime ∧ (1382 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 14, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1383 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1383 + k₁ * (k₁ + 1) / 2).Prime ∧ (1383 + k₂ * (k₂ + 1) / 2).Prime ∧ (1383 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨28, 31, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1384 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1384 + k₁ * (k₁ + 1) / 2).Prime ∧ (1384 + k₂ * (k₂ + 1) / 2).Prime ∧ (1384 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1385 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1385 + k₁ * (k₁ + 1) / 2).Prime ∧ (1385 + k₂ * (k₂ + 1) / 2).Prime ∧ (1385 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 32, 51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1386 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1386 + k₁ * (k₁ + 1) / 2).Prime ∧ (1386 + k₂ * (k₂ + 1) / 2).Prime ∧ (1386 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨37, 46, 82, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1387 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1387 + k₁ * (k₁ + 1) / 2).Prime ∧ (1387 + k₂ * (k₂ + 1) / 2).Prime ∧ (1387 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1388 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1388 + k₁ * (k₁ + 1) / 2).Prime ∧ (1388 + k₂ * (k₂ + 1) / 2).Prime ∧ (1388 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 9, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1389 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1389 + k₁ * (k₁ + 1) / 2).Prime ∧ (1389 + k₂ * (k₂ + 1) / 2).Prime ∧ (1389 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 19, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1390 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1390 + k₁ * (k₁ + 1) / 2).Prime ∧ (1390 + k₂ * (k₂ + 1) / 2).Prime ∧ (1390 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 17, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1391 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1391 + k₁ * (k₁ + 1) / 2).Prime ∧ (1391 + k₂ * (k₂ + 1) / 2).Prime ∧ (1391 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1392 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1392 + k₁ * (k₁ + 1) / 2).Prime ∧ (1392 + k₂ * (k₂ + 1) / 2).Prime ∧ (1392 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 13, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1393 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1393 + k₁ * (k₁ + 1) / 2).Prime ∧ (1393 + k₂ * (k₂ + 1) / 2).Prime ∧ (1393 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1394 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1394 + k₁ * (k₁ + 1) / 2).Prime ∧ (1394 + k₂ * (k₂ + 1) / 2).Prime ∧ (1394 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1395 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1395 + k₁ * (k₁ + 1) / 2).Prime ∧ (1395 + k₂ * (k₂ + 1) / 2).Prime ∧ (1395 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 16, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1396 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1396 + k₁ * (k₁ + 1) / 2).Prime ∧ (1396 + k₂ * (k₂ + 1) / 2).Prime ∧ (1396 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1397 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1397 + k₁ * (k₁ + 1) / 2).Prime ∧ (1397 + k₂ * (k₂ + 1) / 2).Prime ∧ (1397 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 20, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1398 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1398 + k₁ * (k₁ + 1) / 2).Prime ∧ (1398 + k₂ * (k₂ + 1) / 2).Prime ∧ (1398 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1399 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1399 + k₁ * (k₁ + 1) / 2).Prime ∧ (1399 + k₂ * (k₂ + 1) / 2).Prime ∧ (1399 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1400 + k₁ * (k₁ + 1) / 2).Prime ∧ (1400 + k₂ * (k₂ + 1) / 2).Prime ∧ (1400 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨17, 18, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1401 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1401 + k₁ * (k₁ + 1) / 2).Prime ∧ (1401 + k₂ * (k₂ + 1) / 2).Prime ∧ (1401 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 40, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1402 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1402 + k₁ * (k₁ + 1) / 2).Prime ∧ (1402 + k₂ * (k₂ + 1) / 2).Prime ∧ (1402 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 9, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1403 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1403 + k₁ * (k₁ + 1) / 2).Prime ∧ (1403 + k₂ * (k₂ + 1) / 2).Prime ∧ (1403 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1404 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1404 + k₁ * (k₁ + 1) / 2).Prime ∧ (1404 + k₂ * (k₂ + 1) / 2).Prime ∧ (1404 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 22, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1405 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1405 + k₁ * (k₁ + 1) / 2).Prime ∧ (1405 + k₂ * (k₂ + 1) / 2).Prime ∧ (1405 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1406 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1406 + k₁ * (k₁ + 1) / 2).Prime ∧ (1406 + k₂ * (k₂ + 1) / 2).Prime ∧ (1406 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1407 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1407 + k₁ * (k₁ + 1) / 2).Prime ∧ (1407 + k₂ * (k₂ + 1) / 2).Prime ∧ (1407 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 19, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1408 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1408 + k₁ * (k₁ + 1) / 2).Prime ∧ (1408 + k₂ * (k₂ + 1) / 2).Prime ∧ (1408 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1409 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1409 + k₁ * (k₁ + 1) / 2).Prime ∧ (1409 + k₂ * (k₂ + 1) / 2).Prime ∧ (1409 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 20, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1410 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1410 + k₁ * (k₁ + 1) / 2).Prime ∧ (1410 + k₂ * (k₂ + 1) / 2).Prime ∧ (1410 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨22, 37, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1411 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1411 + k₁ * (k₁ + 1) / 2).Prime ∧ (1411 + k₂ * (k₂ + 1) / 2).Prime ∧ (1411 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1412 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1412 + k₁ * (k₁ + 1) / 2).Prime ∧ (1412 + k₂ * (k₂ + 1) / 2).Prime ∧ (1412 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1413 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1413 + k₁ * (k₁ + 1) / 2).Prime ∧ (1413 + k₂ * (k₂ + 1) / 2).Prime ∧ (1413 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1414 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1414 + k₁ * (k₁ + 1) / 2).Prime ∧ (1414 + k₂ * (k₂ + 1) / 2).Prime ∧ (1414 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1415 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1415 + k₁ * (k₁ + 1) / 2).Prime ∧ (1415 + k₂ * (k₂ + 1) / 2).Prime ∧ (1415 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1416 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1416 + k₁ * (k₁ + 1) / 2).Prime ∧ (1416 + k₂ * (k₂ + 1) / 2).Prime ∧ (1416 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 22, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1417 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1417 + k₁ * (k₁ + 1) / 2).Prime ∧ (1417 + k₂ * (k₂ + 1) / 2).Prime ∧ (1417 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1418 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1418 + k₁ * (k₁ + 1) / 2).Prime ∧ (1418 + k₂ * (k₂ + 1) / 2).Prime ∧ (1418 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1419 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1419 + k₁ * (k₁ + 1) / 2).Prime ∧ (1419 + k₂ * (k₂ + 1) / 2).Prime ∧ (1419 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1420 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1420 + k₁ * (k₁ + 1) / 2).Prime ∧ (1420 + k₂ * (k₂ + 1) / 2).Prime ∧ (1420 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 13, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1421 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1421 + k₁ * (k₁ + 1) / 2).Prime ∧ (1421 + k₂ * (k₂ + 1) / 2).Prime ∧ (1421 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1422 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1422 + k₁ * (k₁ + 1) / 2).Prime ∧ (1422 + k₂ * (k₂ + 1) / 2).Prime ∧ (1422 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 25, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1423 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1423 + k₁ * (k₁ + 1) / 2).Prime ∧ (1423 + k₂ * (k₂ + 1) / 2).Prime ∧ (1423 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1424 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1424 + k₁ * (k₁ + 1) / 2).Prime ∧ (1424 + k₂ * (k₂ + 1) / 2).Prime ∧ (1424 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1425 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1425 + k₁ * (k₁ + 1) / 2).Prime ∧ (1425 + k₂ * (k₂ + 1) / 2).Prime ∧ (1425 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 28, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1426 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1426 + k₁ * (k₁ + 1) / 2).Prime ∧ (1426 + k₂ * (k₂ + 1) / 2).Prime ∧ (1426 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1427 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1427 + k₁ * (k₁ + 1) / 2).Prime ∧ (1427 + k₂ * (k₂ + 1) / 2).Prime ∧ (1427 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1428 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1428 + k₁ * (k₁ + 1) / 2).Prime ∧ (1428 + k₂ * (k₂ + 1) / 2).Prime ∧ (1428 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1429 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1429 + k₁ * (k₁ + 1) / 2).Prime ∧ (1429 + k₂ * (k₂ + 1) / 2).Prime ∧ (1429 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 15, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1430 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1430 + k₁ * (k₁ + 1) / 2).Prime ∧ (1430 + k₂ * (k₂ + 1) / 2).Prime ∧ (1430 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1431 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1431 + k₁ * (k₁ + 1) / 2).Prime ∧ (1431 + k₂ * (k₂ + 1) / 2).Prime ∧ (1431 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1432 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1432 + k₁ * (k₁ + 1) / 2).Prime ∧ (1432 + k₂ * (k₂ + 1) / 2).Prime ∧ (1432 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1433 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1433 + k₁ * (k₁ + 1) / 2).Prime ∧ (1433 + k₂ * (k₂ + 1) / 2).Prime ∧ (1433 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1434 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1434 + k₁ * (k₁ + 1) / 2).Prime ∧ (1434 + k₂ * (k₂ + 1) / 2).Prime ∧ (1434 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 25, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1435 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1435 + k₁ * (k₁ + 1) / 2).Prime ∧ (1435 + k₂ * (k₂ + 1) / 2).Prime ∧ (1435 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 16, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1436 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1436 + k₁ * (k₁ + 1) / 2).Prime ∧ (1436 + k₂ * (k₂ + 1) / 2).Prime ∧ (1436 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1437 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1437 + k₁ * (k₁ + 1) / 2).Prime ∧ (1437 + k₂ * (k₂ + 1) / 2).Prime ∧ (1437 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 19, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1438 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1438 + k₁ * (k₁ + 1) / 2).Prime ∧ (1438 + k₂ * (k₂ + 1) / 2).Prime ∧ (1438 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1439 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1439 + k₁ * (k₁ + 1) / 2).Prime ∧ (1439 + k₂ * (k₂ + 1) / 2).Prime ∧ (1439 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨15, 35, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1440 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1440 + k₁ * (k₁ + 1) / 2).Prime ∧ (1440 + k₂ * (k₂ + 1) / 2).Prime ∧ (1440 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 22, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1441 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1441 + k₁ * (k₁ + 1) / 2).Prime ∧ (1441 + k₂ * (k₂ + 1) / 2).Prime ∧ (1441 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1442 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1442 + k₁ * (k₁ + 1) / 2).Prime ∧ (1442 + k₂ * (k₂ + 1) / 2).Prime ∧ (1442 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 18, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1443 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1443 + k₁ * (k₁ + 1) / 2).Prime ∧ (1443 + k₂ * (k₂ + 1) / 2).Prime ∧ (1443 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1444 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1444 + k₁ * (k₁ + 1) / 2).Prime ∧ (1444 + k₂ * (k₂ + 1) / 2).Prime ∧ (1444 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1445 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1445 + k₁ * (k₁ + 1) / 2).Prime ∧ (1445 + k₂ * (k₂ + 1) / 2).Prime ∧ (1445 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1446 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1446 + k₁ * (k₁ + 1) / 2).Prime ∧ (1446 + k₂ * (k₂ + 1) / 2).Prime ∧ (1446 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 22, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1447 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1447 + k₁ * (k₁ + 1) / 2).Prime ∧ (1447 + k₂ * (k₂ + 1) / 2).Prime ∧ (1447 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1448 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1448 + k₁ * (k₁ + 1) / 2).Prime ∧ (1448 + k₂ * (k₂ + 1) / 2).Prime ∧ (1448 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1449 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1449 + k₁ * (k₁ + 1) / 2).Prime ∧ (1449 + k₂ * (k₂ + 1) / 2).Prime ∧ (1449 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 40, 64, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1450 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1450 + k₁ * (k₁ + 1) / 2).Prime ∧ (1450 + k₂ * (k₂ + 1) / 2).Prime ∧ (1450 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1451 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1451 + k₁ * (k₁ + 1) / 2).Prime ∧ (1451 + k₂ * (k₂ + 1) / 2).Prime ∧ (1451 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 15, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1452 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1452 + k₁ * (k₁ + 1) / 2).Prime ∧ (1452 + k₂ * (k₂ + 1) / 2).Prime ∧ (1452 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1453 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1453 + k₁ * (k₁ + 1) / 2).Prime ∧ (1453 + k₂ * (k₂ + 1) / 2).Prime ∧ (1453 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1454 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1454 + k₁ * (k₁ + 1) / 2).Prime ∧ (1454 + k₂ * (k₂ + 1) / 2).Prime ∧ (1454 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 14, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1455 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1455 + k₁ * (k₁ + 1) / 2).Prime ∧ (1455 + k₂ * (k₂ + 1) / 2).Prime ∧ (1455 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 28, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1456 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1456 + k₁ * (k₁ + 1) / 2).Prime ∧ (1456 + k₂ * (k₂ + 1) / 2).Prime ∧ (1456 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1457 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1457 + k₁ * (k₁ + 1) / 2).Prime ∧ (1457 + k₂ * (k₂ + 1) / 2).Prime ∧ (1457 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1458 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1458 + k₁ * (k₁ + 1) / 2).Prime ∧ (1458 + k₂ * (k₂ + 1) / 2).Prime ∧ (1458 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1459 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1459 + k₁ * (k₁ + 1) / 2).Prime ∧ (1459 + k₂ * (k₂ + 1) / 2).Prime ∧ (1459 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1460 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1460 + k₁ * (k₁ + 1) / 2).Prime ∧ (1460 + k₂ * (k₂ + 1) / 2).Prime ∧ (1460 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 17, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1461 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1461 + k₁ * (k₁ + 1) / 2).Prime ∧ (1461 + k₂ * (k₂ + 1) / 2).Prime ∧ (1461 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1462 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1462 + k₁ * (k₁ + 1) / 2).Prime ∧ (1462 + k₂ * (k₂ + 1) / 2).Prime ∧ (1462 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 13, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1463 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1463 + k₁ * (k₁ + 1) / 2).Prime ∧ (1463 + k₂ * (k₂ + 1) / 2).Prime ∧ (1463 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 15, 36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1464 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1464 + k₁ * (k₁ + 1) / 2).Prime ∧ (1464 + k₂ * (k₂ + 1) / 2).Prime ∧ (1464 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨25, 49, 85, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1465 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1465 + k₁ * (k₁ + 1) / 2).Prime ∧ (1465 + k₂ * (k₂ + 1) / 2).Prime ∧ (1465 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1466 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1466 + k₁ * (k₁ + 1) / 2).Prime ∧ (1466 + k₂ * (k₂ + 1) / 2).Prime ∧ (1466 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1467 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1467 + k₁ * (k₁ + 1) / 2).Prime ∧ (1467 + k₂ * (k₂ + 1) / 2).Prime ∧ (1467 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨19, 28, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1468 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1468 + k₁ * (k₁ + 1) / 2).Prime ∧ (1468 + k₂ * (k₂ + 1) / 2).Prime ∧ (1468 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1469 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1469 + k₁ * (k₁ + 1) / 2).Prime ∧ (1469 + k₂ * (k₂ + 1) / 2).Prime ∧ (1469 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨27, 32, 35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1470 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1470 + k₁ * (k₁ + 1) / 2).Prime ∧ (1470 + k₂ * (k₂ + 1) / 2).Prime ∧ (1470 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 22, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1471 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1471 + k₁ * (k₁ + 1) / 2).Prime ∧ (1471 + k₂ * (k₂ + 1) / 2).Prime ∧ (1471 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1472 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1472 + k₁ * (k₁ + 1) / 2).Prime ∧ (1472 + k₂ * (k₂ + 1) / 2).Prime ∧ (1472 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1473 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1473 + k₁ * (k₁ + 1) / 2).Prime ∧ (1473 + k₂ * (k₂ + 1) / 2).Prime ∧ (1473 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1474 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1474 + k₁ * (k₁ + 1) / 2).Prime ∧ (1474 + k₂ * (k₂ + 1) / 2).Prime ∧ (1474 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 14, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1475 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1475 + k₁ * (k₁ + 1) / 2).Prime ∧ (1475 + k₂ * (k₂ + 1) / 2).Prime ∧ (1475 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1476 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1476 + k₁ * (k₁ + 1) / 2).Prime ∧ (1476 + k₂ * (k₂ + 1) / 2).Prime ∧ (1476 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 13, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1477 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1477 + k₁ * (k₁ + 1) / 2).Prime ∧ (1477 + k₂ * (k₂ + 1) / 2).Prime ∧ (1477 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1478 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1478 + k₁ * (k₁ + 1) / 2).Prime ∧ (1478 + k₂ * (k₂ + 1) / 2).Prime ∧ (1478 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1479 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1479 + k₁ * (k₁ + 1) / 2).Prime ∧ (1479 + k₂ * (k₂ + 1) / 2).Prime ∧ (1479 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 19, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1480 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1480 + k₁ * (k₁ + 1) / 2).Prime ∧ (1480 + k₂ * (k₂ + 1) / 2).Prime ∧ (1480 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1481 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1481 + k₁ * (k₁ + 1) / 2).Prime ∧ (1481 + k₂ * (k₂ + 1) / 2).Prime ∧ (1481 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 12, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1482 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1482 + k₁ * (k₁ + 1) / 2).Prime ∧ (1482 + k₂ * (k₂ + 1) / 2).Prime ∧ (1482 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 49, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1483 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1483 + k₁ * (k₁ + 1) / 2).Prime ∧ (1483 + k₂ * (k₂ + 1) / 2).Prime ∧ (1483 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1484 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1484 + k₁ * (k₁ + 1) / 2).Prime ∧ (1484 + k₂ * (k₂ + 1) / 2).Prime ∧ (1484 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1485 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1485 + k₁ * (k₁ + 1) / 2).Prime ∧ (1485 + k₂ * (k₂ + 1) / 2).Prime ∧ (1485 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 103, 127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1486 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1486 + k₁ * (k₁ + 1) / 2).Prime ∧ (1486 + k₂ * (k₂ + 1) / 2).Prime ∧ (1486 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1487 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1487 + k₁ * (k₁ + 1) / 2).Prime ∧ (1487 + k₂ * (k₂ + 1) / 2).Prime ∧ (1487 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1488 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1488 + k₁ * (k₁ + 1) / 2).Prime ∧ (1488 + k₂ * (k₂ + 1) / 2).Prime ∧ (1488 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1489 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1489 + k₁ * (k₁ + 1) / 2).Prime ∧ (1489 + k₂ * (k₂ + 1) / 2).Prime ∧ (1489 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 12, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1490 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1490 + k₁ * (k₁ + 1) / 2).Prime ∧ (1490 + k₂ * (k₂ + 1) / 2).Prime ∧ (1490 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1491 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1491 + k₁ * (k₁ + 1) / 2).Prime ∧ (1491 + k₂ * (k₂ + 1) / 2).Prime ∧ (1491 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 31, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1492 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1492 + k₁ * (k₁ + 1) / 2).Prime ∧ (1492 + k₂ * (k₂ + 1) / 2).Prime ∧ (1492 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1493 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1493 + k₁ * (k₁ + 1) / 2).Prime ∧ (1493 + k₂ * (k₂ + 1) / 2).Prime ∧ (1493 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1494 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1494 + k₁ * (k₁ + 1) / 2).Prime ∧ (1494 + k₂ * (k₂ + 1) / 2).Prime ∧ (1494 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 22, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1495 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1495 + k₁ * (k₁ + 1) / 2).Prime ∧ (1495 + k₂ * (k₂ + 1) / 2).Prime ∧ (1495 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 8, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1496 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1496 + k₁ * (k₁ + 1) / 2).Prime ∧ (1496 + k₂ * (k₂ + 1) / 2).Prime ∧ (1496 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1497 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1497 + k₁ * (k₁ + 1) / 2).Prime ∧ (1497 + k₂ * (k₂ + 1) / 2).Prime ∧ (1497 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨31, 55, 76, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1498 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1498 + k₁ * (k₁ + 1) / 2).Prime ∧ (1498 + k₂ * (k₂ + 1) / 2).Prime ∧ (1498 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 9, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1499 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1499 + k₁ * (k₁ + 1) / 2).Prime ∧ (1499 + k₂ * (k₂ + 1) / 2).Prime ∧ (1499 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨15, 20, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1500 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1500 + k₁ * (k₁ + 1) / 2).Prime ∧ (1500 + k₂ * (k₂ + 1) / 2).Prime ∧ (1500 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨22, 37, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1501 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1501 + k₁ * (k₁ + 1) / 2).Prime ∧ (1501 + k₂ * (k₂ + 1) / 2).Prime ∧ (1501 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1502 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1502 + k₁ * (k₁ + 1) / 2).Prime ∧ (1502 + k₂ * (k₂ + 1) / 2).Prime ∧ (1502 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 14, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1503 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1503 + k₁ * (k₁ + 1) / 2).Prime ∧ (1503 + k₂ * (k₂ + 1) / 2).Prime ∧ (1503 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 19, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1504 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1504 + k₁ * (k₁ + 1) / 2).Prime ∧ (1504 + k₂ * (k₂ + 1) / 2).Prime ∧ (1504 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 10, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1505 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1505 + k₁ * (k₁ + 1) / 2).Prime ∧ (1505 + k₂ * (k₂ + 1) / 2).Prime ∧ (1505 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1506 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1506 + k₁ * (k₁ + 1) / 2).Prime ∧ (1506 + k₂ * (k₂ + 1) / 2).Prime ∧ (1506 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 22, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1507 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1507 + k₁ * (k₁ + 1) / 2).Prime ∧ (1507 + k₂ * (k₂ + 1) / 2).Prime ∧ (1507 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 15, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1508 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1508 + k₁ * (k₁ + 1) / 2).Prime ∧ (1508 + k₂ * (k₂ + 1) / 2).Prime ∧ (1508 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1509 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1509 + k₁ * (k₁ + 1) / 2).Prime ∧ (1509 + k₂ * (k₂ + 1) / 2).Prime ∧ (1509 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨19, 52, 55, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1510 + k₁ * (k₁ + 1) / 2).Prime ∧ (1510 + k₂ * (k₂ + 1) / 2).Prime ∧ (1510 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 6, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1511 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1511 + k₁ * (k₁ + 1) / 2).Prime ∧ (1511 + k₂ * (k₂ + 1) / 2).Prime ∧ (1511 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨20, 23, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1512 + k₁ * (k₁ + 1) / 2).Prime ∧ (1512 + k₂ * (k₂ + 1) / 2).Prime ∧ (1512 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 46, 85, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1513 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1513 + k₁ * (k₁ + 1) / 2).Prime ∧ (1513 + k₂ * (k₂ + 1) / 2).Prime ∧ (1513 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1514 + k₁ * (k₁ + 1) / 2).Prime ∧ (1514 + k₂ * (k₂ + 1) / 2).Prime ∧ (1514 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 14, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1515 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1515 + k₁ * (k₁ + 1) / 2).Prime ∧ (1515 + k₂ * (k₂ + 1) / 2).Prime ∧ (1515 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 31, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1516 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1516 + k₁ * (k₁ + 1) / 2).Prime ∧ (1516 + k₂ * (k₂ + 1) / 2).Prime ∧ (1516 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1517 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1517 + k₁ * (k₁ + 1) / 2).Prime ∧ (1517 + k₂ * (k₂ + 1) / 2).Prime ∧ (1517 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1518 + k₁ * (k₁ + 1) / 2).Prime ∧ (1518 + k₂ * (k₂ + 1) / 2).Prime ∧ (1518 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 34, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1519 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1519 + k₁ * (k₁ + 1) / 2).Prime ∧ (1519 + k₂ * (k₂ + 1) / 2).Prime ∧ (1519 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 19, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1520 + k₁ * (k₁ + 1) / 2).Prime ∧ (1520 + k₂ * (k₂ + 1) / 2).Prime ∧ (1520 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 26, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1371_1395 (n : ℕ) (hlo : 1371 ≤ n) (hhi : n ≤ 1395) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem block_1396_1420 (n : ℕ) (hlo : 1396 ≤ n) (hhi : n ≤ 1420) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem block_1421_1445 (n : ℕ) (hlo : 1421 ≤ n) (hhi : n ≤ 1445) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem block_1446_1470 (n : ℕ) (hlo : 1446 ≤ n) (hhi : n ≤ 1470) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem block_1471_1495 (n : ℕ) (hlo : 1471 ≤ n) (hhi : n ≤ 1495) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_1471
  · exact exists_1472
  · exact exists_1473
  · exact exists_1474
  · exact exists_1475
  · exact exists_1476
  · exact exists_1477
  · exact exists_1478
  · exact exists_1479
  · exact exists_1480
  · exact exists_1481
  · exact exists_1482
  · exact exists_1483
  · exact exists_1484
  · exact exists_1485
  · exact exists_1486
  · exact exists_1487
  · exact exists_1488
  · exact exists_1489
  · exact exists_1490
  · exact exists_1491
  · exact exists_1492
  · exact exists_1493
  · exact exists_1494
  · exact exists_1495
private theorem block_1496_1520 (n : ℕ) (hlo : 1496 ≤ n) (hhi : n ≤ 1520) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_1496
  · exact exists_1497
  · exact exists_1498
  · exact exists_1499
  · exact exists_1500
  · exact exists_1501
  · exact exists_1502
  · exact exists_1503
  · exact exists_1504
  · exact exists_1505
  · exact exists_1506
  · exact exists_1507
  · exact exists_1508
  · exact exists_1509
  · exact exists_1510
  · exact exists_1511
  · exact exists_1512
  · exact exists_1513
  · exact exists_1514
  · exact exists_1515
  · exact exists_1516
  · exact exists_1517
  · exact exists_1518
  · exact exists_1519
  · exact exists_1520

private theorem of_range (n : ℕ) (hlo : 1371 ≤ n) (hN : n ≤ 1520) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  rcases Nat.lt_or_ge n 1396 with h1396 | h1396
  · exact block_1371_1395 n hlo (Nat.lt_succ_iff.mp h1396) h0
  rcases Nat.lt_or_ge n 1421 with h1421 | h1421
  · exact block_1396_1420 n h1396 (Nat.lt_succ_iff.mp h1421) h0
  rcases Nat.lt_or_ge n 1446 with h1446 | h1446
  · exact block_1421_1445 n h1421 (Nat.lt_succ_iff.mp h1446) h0
  rcases Nat.lt_or_ge n 1471 with h1471 | h1471
  · exact block_1446_1470 n h1446 (Nat.lt_succ_iff.mp h1471) h0
  rcases Nat.lt_or_ge n 1496 with h1496 | h1496
  · exact block_1471_1495 n h1471 (Nat.lt_succ_iff.mp h1496) h0
  exact block_1496_1520 n h1496 hN h0

def H1 : Prop := ∀ n : ℕ, 1370 < n → n ≤ 1520 → 1 ≤ n → ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime

def H2 : Prop := ∀ n : ℕ, 1520 < n → 1 ≤ n → ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1371 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1520
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
