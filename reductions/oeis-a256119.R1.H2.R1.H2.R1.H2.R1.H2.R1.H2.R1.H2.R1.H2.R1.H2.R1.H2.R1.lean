import OMAReductions.R_oeis_a256119_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a256119.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1520 (cases in [1371, 1520]). -/

namespace OMA.R_oeis_a256119_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1371 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1371 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨181, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1372 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1372 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨7, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1373 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1373 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨97, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1374 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1374 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨347, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1375 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1375 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨499, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1376 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1376 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨11, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1377 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1377 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨101, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1378 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1378 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨13, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1379 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1379 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨103, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1380 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1380 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨353, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1381 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1381 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨191, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1382 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1382 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨17, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1383 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1383 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨107, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1384 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1384 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨19, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1385 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1385 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨109, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1386 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1386 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨359, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1387 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1387 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨197, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1388 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1388 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨23, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1389 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1389 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨113, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1390 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1390 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨283, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1391 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1391 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨719, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1392 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1392 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨587, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1393 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1393 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨443, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1394 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1394 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨29, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1395 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1395 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨953, Or.inr ⟨by norm_num, by decide⟩, -17, by norm_num⟩
private theorem exists_1396 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1396 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨31, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1397 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1397 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨521, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1398 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1398 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨593, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1399 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1399 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨449, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1400 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1400 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨293, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1401 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1401 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨211, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1402 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1402 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨37, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1403 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1403 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨127, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1404 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1404 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨599, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1405 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1405 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨733, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1406 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1406 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨41, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1407 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1407 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨131, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1408 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1408 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨43, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1409 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1409 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨967, Or.inr ⟨by norm_num, by decide⟩, -17, by norm_num⟩
private theorem exists_1410 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1410 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨383, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1411 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1411 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨461, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1412 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1412 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨47, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1413 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1413 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨137, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1414 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1414 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨307, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1415 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1415 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨139, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1416 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1416 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨389, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1417 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1417 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨227, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1418 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1418 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨53, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1419 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1419 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨229, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1420 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1420 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨313, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1421 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1421 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨811, Or.inr ⟨by norm_num, by decide⟩, -20, by norm_num⟩
private theorem exists_1422 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1422 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨617, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1423 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1423 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨233, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1424 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1424 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨59, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1425 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1425 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨149, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1426 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1426 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨61, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1427 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1427 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨151, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1428 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1428 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨401, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1429 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1429 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨239, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1430 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1430 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1129, Or.inr ⟨by norm_num, by decide⟩, -14, by norm_num⟩
private theorem exists_1431 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1431 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨241, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1432 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1432 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨67, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1433 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1433 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨157, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1434 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1434 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨883, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_1435 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1435 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1213, Or.inr ⟨by norm_num, by decide⟩, -12, by norm_num⟩
private theorem exists_1436 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1436 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨71, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1437 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1437 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨487, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1438 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1438 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨73, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1439 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1439 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨163, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1440 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1440 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1433, Or.inr ⟨by norm_num, by decide⟩, -2, by norm_num⟩
private theorem exists_1441 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1441 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨251, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1442 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1442 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨947, Or.inr ⟨by norm_num, by decide⟩, -18, by norm_num⟩
private theorem exists_1443 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1443 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨167, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1444 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1444 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨79, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1445 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1445 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨569, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1446 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1446 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨419, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1447 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1447 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨257, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1448 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1448 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨83, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1449 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1449 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨173, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1450 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1450 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1373, Or.inr ⟨by norm_num, by decide⟩, -7, by norm_num⟩
private theorem exists_1451 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1451 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1009, Or.inr ⟨by norm_num, by decide⟩, -17, by norm_num⟩
private theorem exists_1452 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1452 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨647, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1453 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1453 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨263, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1454 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1454 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨89, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1455 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1455 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨179, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1456 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1456 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨349, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1457 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1457 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨0, Or.inl rfl, -31, by norm_num⟩
private theorem exists_1458 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1458 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨431, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1459 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1459 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨269, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1460 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1460 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨3, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1461 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1461 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨271, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1462 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1462 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨5, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1463 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1463 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨587, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1464 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1464 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨7, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1465 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1465 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1439, Or.inr ⟨by norm_num, by decide⟩, -4, by norm_num⟩
private theorem exists_1466 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1466 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨101, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1467 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1467 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨191, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1468 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1468 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨11, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1469 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1469 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨193, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1470 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1470 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨13, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1471 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1471 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨281, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1472 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1472 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨107, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1473 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1473 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨197, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1474 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1474 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨17, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1475 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1475 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨199, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1476 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1476 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨19, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1477 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1477 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨601, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1478 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1478 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨113, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1479 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1479 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1087, Or.inr ⟨by norm_num, by decide⟩, -16, by norm_num⟩
private theorem exists_1480 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1480 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨23, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1481 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1481 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨809, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1482 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1482 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨677, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1483 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1483 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨293, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1484 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1484 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨457, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1485 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1485 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1093, Or.inr ⟨by norm_num, by decide⟩, -16, by norm_num⟩
private theorem exists_1486 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1486 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨29, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1487 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1487 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨211, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1488 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1488 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨31, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1489 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1489 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨613, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1490 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1490 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨383, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1491 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1491 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨541, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1492 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1492 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨127, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1493 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1493 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨617, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1494 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1494 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨37, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1495 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1495 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨619, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1496 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1496 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨131, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1497 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1497 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨307, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1498 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1498 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨41, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1499 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1499 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨223, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1500 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1500 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨43, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1501 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1501 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨311, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1502 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1502 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨137, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1503 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1503 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨227, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1504 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1504 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨47, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1505 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1505 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨229, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1506 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1506 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨479, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1507 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1507 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨317, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1508 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1508 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨401, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1509 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1509 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨233, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1510 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1510 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨53, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1511 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1511 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨839, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1512 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1512 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1511, Or.inr ⟨by norm_num, by decide⟩, 1, by norm_num⟩
private theorem exists_1513 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1513 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨563, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1514 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1514 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨149, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1515 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1515 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨239, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1516 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1516 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨59, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1517 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1517 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨241, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1518 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1518 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨61, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1519 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1519 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨569, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1520 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1520 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨0, Or.inl rfl, 32, by norm_num⟩

private theorem block_1371_1395 (n : ℕ) (hlo : 1371 ≤ n) (hhi : n ≤ 1395) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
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
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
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
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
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
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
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
private theorem block_1471_1495 (n : ℕ) (hlo : 1471 ≤ n) (hhi : n ≤ 1495) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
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
private theorem block_1496_1520 (n : ℕ) (hlo : 1496 ≤ n) (hhi : n ≤ 1520) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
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

private theorem of_range (n : ℕ) (hlo : 1371 ≤ n) (hN : n ≤ 1520) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  rcases Nat.lt_or_ge n 1396 with h1396 | h1396
  · exact block_1371_1395 n hlo (Nat.lt_succ_iff.mp h1396)
  rcases Nat.lt_or_ge n 1421 with h1421 | h1421
  · exact block_1396_1420 n h1396 (Nat.lt_succ_iff.mp h1421)
  rcases Nat.lt_or_ge n 1446 with h1446 | h1446
  · exact block_1421_1445 n h1421 (Nat.lt_succ_iff.mp h1446)
  rcases Nat.lt_or_ge n 1471 with h1471 | h1471
  · exact block_1446_1470 n h1446 (Nat.lt_succ_iff.mp h1471)
  rcases Nat.lt_or_ge n 1496 with h1496 | h1496
  · exact block_1471_1495 n h1471 (Nat.lt_succ_iff.mp h1496)
  exact block_1496_1520 n h1496 hN

def H1 : Prop := ∀ n : ℕ, 1370 < n → n ≤ 1520 → ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1)

def H2 : Prop := ∀ n : ℕ, 1520 < n → ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1371 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a256119_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1520
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a256119_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
