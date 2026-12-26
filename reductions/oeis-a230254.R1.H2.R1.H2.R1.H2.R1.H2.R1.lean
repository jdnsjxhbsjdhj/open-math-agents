import OMAReductions.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230254.R1.H2.R1.H2.R1.H2.R1 at n = 1600 (cases in [1451, 1600]). -/

namespace OMA.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1451 : ∃ p q : ℕ, p + q = 1451 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1448, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1452 : ∃ p q : ℕ, p + q = 1452 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1441, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1453 : ∃ p q : ℕ, p + q = 1453 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1434, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1454 : ∃ p q : ℕ, p + q = 1454 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1452, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1455 : ∃ p q : ℕ, p + q = 1455 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨29, 1426, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1456 : ∃ p q : ℕ, p + q = 1456 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 1397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1457 : ∃ p q : ℕ, p + q = 1457 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1454, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1458 : ∃ p q : ℕ, p + q = 1458 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨83, 1375, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1459 : ∃ p q : ℕ, p + q = 1459 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1454, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1460 : ∃ p q : ℕ, p + q = 1460 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1453, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1461 : ∃ p q : ℕ, p + q = 1461 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1458, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1462 : ∃ p q : ℕ, p + q = 1462 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1455, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1463 : ∃ p q : ℕ, p + q = 1463 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1452, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1464 : ∃ p q : ℕ, p + q = 1464 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1453, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1465 : ∃ p q : ℕ, p + q = 1465 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1448, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1466 : ∃ p q : ℕ, p + q = 1466 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1463, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1467 : ∃ p q : ℕ, p + q = 1467 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1456, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1468 : ∃ p q : ℕ, p + q = 1468 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1445, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1469 : ∃ p q : ℕ, p + q = 1469 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1462, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1470 : ∃ p q : ℕ, p + q = 1470 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1468, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1471 : ∃ p q : ℕ, p + q = 1471 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1464, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1472 : ∃ p q : ℕ, p + q = 1472 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1469, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1473 : ∃ p q : ℕ, p + q = 1473 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1450, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1474 : ∃ p q : ℕ, p + q = 1474 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1467, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1475 : ∃ p q : ℕ, p + q = 1475 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1456, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1476 : ∃ p q : ℕ, p + q = 1476 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 1429, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1477 : ∃ p q : ℕ, p + q = 1477 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1470, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1478 : ∃ p q : ℕ, p + q = 1478 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1467, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1479 : ∃ p q : ℕ, p + q = 1479 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1476, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1480 : ∃ p q : ℕ, p + q = 1480 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨79, 1401, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1481 : ∃ p q : ℕ, p + q = 1481 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1478, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1482 : ∃ p q : ℕ, p + q = 1482 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1480, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1483 : ∃ p q : ℕ, p + q = 1483 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨53, 1430, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1484 : ∃ p q : ℕ, p + q = 1484 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1481, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1485 : ∃ p q : ℕ, p + q = 1485 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1480, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1486 : ∃ p q : ℕ, p + q = 1486 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 1439, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1487 : ∃ p q : ℕ, p + q = 1487 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1484, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1488 : ∃ p q : ℕ, p + q = 1488 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1485, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1489 : ∃ p q : ℕ, p + q = 1489 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1476, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1490 : ∃ p q : ℕ, p + q = 1490 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨67, 1423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1491 : ∃ p q : ℕ, p + q = 1491 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1474, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1492 : ∃ p q : ℕ, p + q = 1492 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1481, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1493 : ∃ p q : ℕ, p + q = 1493 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1482, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1494 : ∃ p q : ℕ, p + q = 1494 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1492, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1495 : ∃ p q : ℕ, p + q = 1495 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1488, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1496 : ∃ p q : ℕ, p + q = 1496 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1477, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1497 : ∃ p q : ℕ, p + q = 1497 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨41, 1456, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1498 : ∃ p q : ℕ, p + q = 1498 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1487, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1499 : ∃ p q : ℕ, p + q = 1499 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1494, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1500 : ∃ p q : ℕ, p + q = 1500 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨107, 1393, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1501 : ∃ p q : ℕ, p + q = 1501 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1490, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1502 : ∃ p q : ℕ, p + q = 1502 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1500, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1503 : ∃ p q : ℕ, p + q = 1503 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1500, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1504 : ∃ p q : ℕ, p + q = 1504 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1485, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1505 : ∃ p q : ℕ, p + q = 1505 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨37, 1468, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1506 : ∃ p q : ℕ, p + q = 1506 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1495, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1507 : ∃ p q : ℕ, p + q = 1507 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1502, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1508 : ∃ p q : ℕ, p + q = 1508 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1505, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1509 : ∃ p q : ℕ, p + q = 1509 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1504, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 : ∃ p q : ℕ, p + q = 1510 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨79, 1431, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1511 : ∃ p q : ℕ, p + q = 1511 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1506, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 : ∃ p q : ℕ, p + q = 1512 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1509, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1513 : ∃ p q : ℕ, p + q = 1513 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1502, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 : ∃ p q : ℕ, p + q = 1514 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1512, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1515 : ∃ p q : ℕ, p + q = 1515 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨29, 1486, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1516 : ∃ p q : ℕ, p + q = 1516 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1509, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1517 : ∃ p q : ℕ, p + q = 1517 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1504, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 : ∃ p q : ℕ, p + q = 1518 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1507, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1519 : ∃ p q : ℕ, p + q = 1519 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1508, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 : ∃ p q : ℕ, p + q = 1520 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1513, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1521 : ∃ p q : ℕ, p + q = 1521 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1518, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1522 : ∃ p q : ℕ, p + q = 1522 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1520, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1523 : ∃ p q : ℕ, p + q = 1523 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1520, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 : ∃ p q : ℕ, p + q = 1524 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1501, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1525 : ∃ p q : ℕ, p + q = 1525 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1520, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1526 : ∃ p q : ℕ, p + q = 1526 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1524, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1527 : ∃ p q : ℕ, p + q = 1527 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1524, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1528 : ∃ p q : ℕ, p + q = 1528 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1517, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1529 : ∃ p q : ℕ, p + q = 1529 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1522, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1530 : ∃ p q : ℕ, p + q = 1530 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1528, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1531 : ∃ p q : ℕ, p + q = 1531 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1518, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 : ∃ p q : ℕ, p + q = 1532 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1525, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1533 : ∃ p q : ℕ, p + q = 1533 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1530, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1534 : ∃ p q : ℕ, p + q = 1534 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1535 : ∃ p q : ℕ, p + q = 1535 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1530, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1536 : ∃ p q : ℕ, p + q = 1536 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1533, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1537 : ∃ p q : ℕ, p + q = 1537 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1532, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1538 : ∃ p q : ℕ, p + q = 1538 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1515, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1539 : ∃ p q : ℕ, p + q = 1539 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1534, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1540 : ∃ p q : ℕ, p + q = 1540 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1533, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1541 : ∃ p q : ℕ, p + q = 1541 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1530, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1542 : ∃ p q : ℕ, p + q = 1542 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1540, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1543 : ∃ p q : ℕ, p + q = 1543 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1530, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1544 : ∃ p q : ℕ, p + q = 1544 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1541, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1545 : ∃ p q : ℕ, p + q = 1545 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1540, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1546 : ∃ p q : ℕ, p + q = 1546 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1527, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1547 : ∃ p q : ℕ, p + q = 1547 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1544, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1548 : ∃ p q : ℕ, p + q = 1548 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1525, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1549 : ∃ p q : ℕ, p + q = 1549 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1536, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1550 : ∃ p q : ℕ, p + q = 1550 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1543, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1551 : ∃ p q : ℕ, p + q = 1551 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1546, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1552 : ∃ p q : ℕ, p + q = 1552 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1533, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1553 : ∃ p q : ℕ, p + q = 1553 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1540, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1554 : ∃ p q : ℕ, p + q = 1554 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 1495, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1555 : ∃ p q : ℕ, p + q = 1555 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1550, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1556 : ∃ p q : ℕ, p + q = 1556 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1549, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1557 : ∃ p q : ℕ, p + q = 1557 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1554, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1558 : ∃ p q : ℕ, p + q = 1558 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1547, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1559 : ∃ p q : ℕ, p + q = 1559 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1554, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1560 : ∃ p q : ℕ, p + q = 1560 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 1513, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1561 : ∃ p q : ℕ, p + q = 1561 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1554, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1562 : ∃ p q : ℕ, p + q = 1562 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1560, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1563 : ∃ p q : ℕ, p + q = 1563 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1560, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1564 : ∃ p q : ℕ, p + q = 1564 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1557, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1565 : ∃ p q : ℕ, p + q = 1565 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1548, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1566 : ∃ p q : ℕ, p + q = 1566 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1564, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1567 : ∃ p q : ℕ, p + q = 1567 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1556, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1568 : ∃ p q : ℕ, p + q = 1568 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1557, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1569 : ∃ p q : ℕ, p + q = 1569 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1558, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1570 : ∃ p q : ℕ, p + q = 1570 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1551, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1571 : ∃ p q : ℕ, p + q = 1571 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1568, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1572 : ∃ p q : ℕ, p + q = 1572 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨71, 1501, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1573 : ∃ p q : ℕ, p + q = 1573 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1554, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1574 : ∃ p q : ℕ, p + q = 1574 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1567, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1575 : ∃ p q : ℕ, p + q = 1575 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 1516, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1576 : ∃ p q : ℕ, p + q = 1576 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1569, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1577 : ∃ p q : ℕ, p + q = 1577 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1566, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1578 : ∃ p q : ℕ, p + q = 1578 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1567, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1579 : ∃ p q : ℕ, p + q = 1579 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1574, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1580 : ∃ p q : ℕ, p + q = 1580 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 1533, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1581 : ∃ p q : ℕ, p + q = 1581 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1576, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1582 : ∃ p q : ℕ, p + q = 1582 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1580, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1583 : ∃ p q : ℕ, p + q = 1583 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1572, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1584 : ∃ p q : ℕ, p + q = 1584 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1581, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1585 : ∃ p q : ℕ, p + q = 1585 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1566, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1586 : ∃ p q : ℕ, p + q = 1586 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1584, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1587 : ∃ p q : ℕ, p + q = 1587 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1584, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1588 : ∃ p q : ℕ, p + q = 1588 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1577, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1589 : ∃ p q : ℕ, p + q = 1589 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1582, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1590 : ∃ p q : ℕ, p + q = 1590 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1588, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1591 : ∃ p q : ℕ, p + q = 1591 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1586, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1592 : ∃ p q : ℕ, p + q = 1592 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1573, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1593 : ∃ p q : ℕ, p + q = 1593 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1590, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1594 : ∃ p q : ℕ, p + q = 1594 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1592, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1595 : ∃ p q : ℕ, p + q = 1595 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1588, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1596 : ∃ p q : ℕ, p + q = 1596 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1593, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1597 : ∃ p q : ℕ, p + q = 1597 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1590, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1598 : ∃ p q : ℕ, p + q = 1598 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1595, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1599 : ∃ p q : ℕ, p + q = 1599 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1594, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1600 : ∃ p q : ℕ, p + q = 1600 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1593, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1451_1475 (n : ℕ) (hlo : 1451 ≤ n) (hhi : n ≤ 1475) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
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
  · exact exists_1471
  · exact exists_1472
  · exact exists_1473
  · exact exists_1474
  · exact exists_1475
private theorem block_1476_1500 (n : ℕ) (hlo : 1476 ≤ n) (hhi : n ≤ 1500) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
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
  · exact exists_1496
  · exact exists_1497
  · exact exists_1498
  · exact exists_1499
  · exact exists_1500
private theorem block_1501_1525 (n : ℕ) (hlo : 1501 ≤ n) (hhi : n ≤ 1525) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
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
  · exact exists_1521
  · exact exists_1522
  · exact exists_1523
  · exact exists_1524
  · exact exists_1525
private theorem block_1526_1550 (n : ℕ) (hlo : 1526 ≤ n) (hhi : n ≤ 1550) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
  · exact exists_1526
  · exact exists_1527
  · exact exists_1528
  · exact exists_1529
  · exact exists_1530
  · exact exists_1531
  · exact exists_1532
  · exact exists_1533
  · exact exists_1534
  · exact exists_1535
  · exact exists_1536
  · exact exists_1537
  · exact exists_1538
  · exact exists_1539
  · exact exists_1540
  · exact exists_1541
  · exact exists_1542
  · exact exists_1543
  · exact exists_1544
  · exact exists_1545
  · exact exists_1546
  · exact exists_1547
  · exact exists_1548
  · exact exists_1549
  · exact exists_1550
private theorem block_1551_1575 (n : ℕ) (hlo : 1551 ≤ n) (hhi : n ≤ 1575) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
  · exact exists_1551
  · exact exists_1552
  · exact exists_1553
  · exact exists_1554
  · exact exists_1555
  · exact exists_1556
  · exact exists_1557
  · exact exists_1558
  · exact exists_1559
  · exact exists_1560
  · exact exists_1561
  · exact exists_1562
  · exact exists_1563
  · exact exists_1564
  · exact exists_1565
  · exact exists_1566
  · exact exists_1567
  · exact exists_1568
  · exact exists_1569
  · exact exists_1570
  · exact exists_1571
  · exact exists_1572
  · exact exists_1573
  · exact exists_1574
  · exact exists_1575
private theorem block_1576_1600 (n : ℕ) (hlo : 1576 ≤ n) (hhi : n ≤ 1600) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  interval_cases n
  · exact exists_1576
  · exact exists_1577
  · exact exists_1578
  · exact exists_1579
  · exact exists_1580
  · exact exists_1581
  · exact exists_1582
  · exact exists_1583
  · exact exists_1584
  · exact exists_1585
  · exact exists_1586
  · exact exists_1587
  · exact exists_1588
  · exact exists_1589
  · exact exists_1590
  · exact exists_1591
  · exact exists_1592
  · exact exists_1593
  · exact exists_1594
  · exact exists_1595
  · exact exists_1596
  · exact exists_1597
  · exact exists_1598
  · exact exists_1599
  · exact exists_1600

private theorem of_range (n : ℕ) (hlo : 1451 ≤ n) (hN : n ≤ 1600) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
  rcases Nat.lt_or_ge n 1476 with h1476 | h1476
  · exact block_1451_1475 n hlo (Nat.lt_succ_iff.mp h1476)
  rcases Nat.lt_or_ge n 1501 with h1501 | h1501
  · exact block_1476_1500 n h1476 (Nat.lt_succ_iff.mp h1501)
  rcases Nat.lt_or_ge n 1526 with h1526 | h1526
  · exact block_1501_1525 n h1501 (Nat.lt_succ_iff.mp h1526)
  rcases Nat.lt_or_ge n 1551 with h1551 | h1551
  · exact block_1526_1550 n h1526 (Nat.lt_succ_iff.mp h1551)
  rcases Nat.lt_or_ge n 1576 with h1576 | h1576
  · exact block_1551_1575 n h1551 (Nat.lt_succ_iff.mp h1576)
  exact block_1576_1600 n h1576 hN

def H1 : Prop := ∀ n : ℕ, 1450 < n → n ≤ 1600 → ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1)

def H2 : Prop := ∀ n : ℕ, 1600 < n → ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1451 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1600
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1_H2_R1
