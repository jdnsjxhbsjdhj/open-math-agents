import OMAReductions.R_oeis_a144590_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a144590.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at p = 1600 (cases in [1451, 1600]). -/

namespace OMA.R_oeis_a144590_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1451 (hp : Nat.Prime 1451) (h1 : ¬ (1451 - 2).Prime) (h2 : ¬ (1451 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1451 :=
  ⟨1439, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1452 (hp : Nat.Prime 1452) (h1 : ¬ (1452 - 2).Prime) (h2 : ¬ (1452 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1452 :=
  by exact absurd hp (by norm_num)
private theorem exists_1453 (hp : Nat.Prime 1453) (h1 : ¬ (1453 - 2).Prime) (h2 : ¬ (1453 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1453 :=
  by exact absurd (by norm_num : Nat.Prime 1451) h1
private theorem exists_1454 (hp : Nat.Prime 1454) (h1 : ¬ (1454 - 2).Prime) (h2 : ¬ (1454 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1454 :=
  by exact absurd hp (by norm_num)
private theorem exists_1455 (hp : Nat.Prime 1455) (h1 : ¬ (1455 - 2).Prime) (h2 : ¬ (1455 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1455 :=
  by exact absurd hp (by norm_num)
private theorem exists_1456 (hp : Nat.Prime 1456) (h1 : ¬ (1456 - 2).Prime) (h2 : ¬ (1456 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1456 :=
  by exact absurd hp (by norm_num)
private theorem exists_1457 (hp : Nat.Prime 1457) (h1 : ¬ (1457 - 2).Prime) (h2 : ¬ (1457 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1457 :=
  by exact absurd hp (by norm_num)
private theorem exists_1458 (hp : Nat.Prime 1458) (h1 : ¬ (1458 - 2).Prime) (h2 : ¬ (1458 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1458 :=
  by exact absurd hp (by norm_num)
private theorem exists_1459 (hp : Nat.Prime 1459) (h1 : ¬ (1459 - 2).Prime) (h2 : ¬ (1459 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1459 :=
  by exact absurd (by norm_num : Nat.Prime 1453) h2
private theorem exists_1460 (hp : Nat.Prime 1460) (h1 : ¬ (1460 - 2).Prime) (h2 : ¬ (1460 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1460 :=
  by exact absurd hp (by norm_num)
private theorem exists_1461 (hp : Nat.Prime 1461) (h1 : ¬ (1461 - 2).Prime) (h2 : ¬ (1461 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1461 :=
  by exact absurd hp (by norm_num)
private theorem exists_1462 (hp : Nat.Prime 1462) (h1 : ¬ (1462 - 2).Prime) (h2 : ¬ (1462 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1462 :=
  by exact absurd hp (by norm_num)
private theorem exists_1463 (hp : Nat.Prime 1463) (h1 : ¬ (1463 - 2).Prime) (h2 : ¬ (1463 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1463 :=
  by exact absurd hp (by norm_num)
private theorem exists_1464 (hp : Nat.Prime 1464) (h1 : ¬ (1464 - 2).Prime) (h2 : ¬ (1464 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1464 :=
  by exact absurd hp (by norm_num)
private theorem exists_1465 (hp : Nat.Prime 1465) (h1 : ¬ (1465 - 2).Prime) (h2 : ¬ (1465 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1465 :=
  by exact absurd hp (by norm_num)
private theorem exists_1466 (hp : Nat.Prime 1466) (h1 : ¬ (1466 - 2).Prime) (h2 : ¬ (1466 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1466 :=
  by exact absurd hp (by norm_num)
private theorem exists_1467 (hp : Nat.Prime 1467) (h1 : ¬ (1467 - 2).Prime) (h2 : ¬ (1467 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1467 :=
  by exact absurd hp (by norm_num)
private theorem exists_1468 (hp : Nat.Prime 1468) (h1 : ¬ (1468 - 2).Prime) (h2 : ¬ (1468 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1468 :=
  by exact absurd hp (by norm_num)
private theorem exists_1469 (hp : Nat.Prime 1469) (h1 : ¬ (1469 - 2).Prime) (h2 : ¬ (1469 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1469 :=
  by exact absurd hp (by norm_num)
private theorem exists_1470 (hp : Nat.Prime 1470) (h1 : ¬ (1470 - 2).Prime) (h2 : ¬ (1470 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1470 :=
  by exact absurd hp (by norm_num)
private theorem exists_1471 (hp : Nat.Prime 1471) (h1 : ¬ (1471 - 2).Prime) (h2 : ¬ (1471 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1471 :=
  ⟨1459, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1472 (hp : Nat.Prime 1472) (h1 : ¬ (1472 - 2).Prime) (h2 : ¬ (1472 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1472 :=
  by exact absurd hp (by norm_num)
private theorem exists_1473 (hp : Nat.Prime 1473) (h1 : ¬ (1473 - 2).Prime) (h2 : ¬ (1473 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1473 :=
  by exact absurd hp (by norm_num)
private theorem exists_1474 (hp : Nat.Prime 1474) (h1 : ¬ (1474 - 2).Prime) (h2 : ¬ (1474 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1474 :=
  by exact absurd hp (by norm_num)
private theorem exists_1475 (hp : Nat.Prime 1475) (h1 : ¬ (1475 - 2).Prime) (h2 : ¬ (1475 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1475 :=
  by exact absurd hp (by norm_num)
private theorem exists_1476 (hp : Nat.Prime 1476) (h1 : ¬ (1476 - 2).Prime) (h2 : ¬ (1476 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1476 :=
  by exact absurd hp (by norm_num)
private theorem exists_1477 (hp : Nat.Prime 1477) (h1 : ¬ (1477 - 2).Prime) (h2 : ¬ (1477 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1477 :=
  by exact absurd hp (by norm_num)
private theorem exists_1478 (hp : Nat.Prime 1478) (h1 : ¬ (1478 - 2).Prime) (h2 : ¬ (1478 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1478 :=
  by exact absurd hp (by norm_num)
private theorem exists_1479 (hp : Nat.Prime 1479) (h1 : ¬ (1479 - 2).Prime) (h2 : ¬ (1479 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1479 :=
  by exact absurd hp (by norm_num)
private theorem exists_1480 (hp : Nat.Prime 1480) (h1 : ¬ (1480 - 2).Prime) (h2 : ¬ (1480 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1480 :=
  by exact absurd hp (by norm_num)
private theorem exists_1481 (hp : Nat.Prime 1481) (h1 : ¬ (1481 - 2).Prime) (h2 : ¬ (1481 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1481 :=
  ⟨1451, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1482 (hp : Nat.Prime 1482) (h1 : ¬ (1482 - 2).Prime) (h2 : ¬ (1482 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1482 :=
  by exact absurd hp (by norm_num)
private theorem exists_1483 (hp : Nat.Prime 1483) (h1 : ¬ (1483 - 2).Prime) (h2 : ¬ (1483 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1483 :=
  by exact absurd (by norm_num : Nat.Prime 1481) h1
private theorem exists_1484 (hp : Nat.Prime 1484) (h1 : ¬ (1484 - 2).Prime) (h2 : ¬ (1484 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1484 :=
  by exact absurd hp (by norm_num)
private theorem exists_1485 (hp : Nat.Prime 1485) (h1 : ¬ (1485 - 2).Prime) (h2 : ¬ (1485 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1485 :=
  by exact absurd hp (by norm_num)
private theorem exists_1486 (hp : Nat.Prime 1486) (h1 : ¬ (1486 - 2).Prime) (h2 : ¬ (1486 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1486 :=
  by exact absurd hp (by norm_num)
private theorem exists_1487 (hp : Nat.Prime 1487) (h1 : ¬ (1487 - 2).Prime) (h2 : ¬ (1487 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1487 :=
  by exact absurd (by norm_num : Nat.Prime 1481) h2
private theorem exists_1488 (hp : Nat.Prime 1488) (h1 : ¬ (1488 - 2).Prime) (h2 : ¬ (1488 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1488 :=
  by exact absurd hp (by norm_num)
private theorem exists_1489 (hp : Nat.Prime 1489) (h1 : ¬ (1489 - 2).Prime) (h2 : ¬ (1489 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1489 :=
  by exact absurd (by norm_num : Nat.Prime 1487) h1
private theorem exists_1490 (hp : Nat.Prime 1490) (h1 : ¬ (1490 - 2).Prime) (h2 : ¬ (1490 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1490 :=
  by exact absurd hp (by norm_num)
private theorem exists_1491 (hp : Nat.Prime 1491) (h1 : ¬ (1491 - 2).Prime) (h2 : ¬ (1491 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1491 :=
  by exact absurd hp (by norm_num)
private theorem exists_1492 (hp : Nat.Prime 1492) (h1 : ¬ (1492 - 2).Prime) (h2 : ¬ (1492 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1492 :=
  by exact absurd hp (by norm_num)
private theorem exists_1493 (hp : Nat.Prime 1493) (h1 : ¬ (1493 - 2).Prime) (h2 : ¬ (1493 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1493 :=
  by exact absurd (by norm_num : Nat.Prime 1487) h2
private theorem exists_1494 (hp : Nat.Prime 1494) (h1 : ¬ (1494 - 2).Prime) (h2 : ¬ (1494 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1494 :=
  by exact absurd hp (by norm_num)
private theorem exists_1495 (hp : Nat.Prime 1495) (h1 : ¬ (1495 - 2).Prime) (h2 : ¬ (1495 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1495 :=
  by exact absurd hp (by norm_num)
private theorem exists_1496 (hp : Nat.Prime 1496) (h1 : ¬ (1496 - 2).Prime) (h2 : ¬ (1496 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1496 :=
  by exact absurd hp (by norm_num)
private theorem exists_1497 (hp : Nat.Prime 1497) (h1 : ¬ (1497 - 2).Prime) (h2 : ¬ (1497 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1497 :=
  by exact absurd hp (by norm_num)
private theorem exists_1498 (hp : Nat.Prime 1498) (h1 : ¬ (1498 - 2).Prime) (h2 : ¬ (1498 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1498 :=
  by exact absurd hp (by norm_num)
private theorem exists_1499 (hp : Nat.Prime 1499) (h1 : ¬ (1499 - 2).Prime) (h2 : ¬ (1499 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1499 :=
  by exact absurd (by norm_num : Nat.Prime 1493) h2
private theorem exists_1500 (hp : Nat.Prime 1500) (h1 : ¬ (1500 - 2).Prime) (h2 : ¬ (1500 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1500 :=
  by exact absurd hp (by norm_num)
private theorem exists_1501 (hp : Nat.Prime 1501) (h1 : ¬ (1501 - 2).Prime) (h2 : ¬ (1501 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1501 :=
  by exact absurd hp (by norm_num)
private theorem exists_1502 (hp : Nat.Prime 1502) (h1 : ¬ (1502 - 2).Prime) (h2 : ¬ (1502 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1502 :=
  by exact absurd hp (by norm_num)
private theorem exists_1503 (hp : Nat.Prime 1503) (h1 : ¬ (1503 - 2).Prime) (h2 : ¬ (1503 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1503 :=
  by exact absurd hp (by norm_num)
private theorem exists_1504 (hp : Nat.Prime 1504) (h1 : ¬ (1504 - 2).Prime) (h2 : ¬ (1504 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1504 :=
  by exact absurd hp (by norm_num)
private theorem exists_1505 (hp : Nat.Prime 1505) (h1 : ¬ (1505 - 2).Prime) (h2 : ¬ (1505 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1505 :=
  by exact absurd hp (by norm_num)
private theorem exists_1506 (hp : Nat.Prime 1506) (h1 : ¬ (1506 - 2).Prime) (h2 : ¬ (1506 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1506 :=
  by exact absurd hp (by norm_num)
private theorem exists_1507 (hp : Nat.Prime 1507) (h1 : ¬ (1507 - 2).Prime) (h2 : ¬ (1507 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1507 :=
  by exact absurd hp (by norm_num)
private theorem exists_1508 (hp : Nat.Prime 1508) (h1 : ¬ (1508 - 2).Prime) (h2 : ¬ (1508 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1508 :=
  by exact absurd hp (by norm_num)
private theorem exists_1509 (hp : Nat.Prime 1509) (h1 : ¬ (1509 - 2).Prime) (h2 : ¬ (1509 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1509 :=
  by exact absurd hp (by norm_num)
private theorem exists_1510 (hp : Nat.Prime 1510) (h1 : ¬ (1510 - 2).Prime) (h2 : ¬ (1510 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1510 :=
  by exact absurd hp (by norm_num)
private theorem exists_1511 (hp : Nat.Prime 1511) (h1 : ¬ (1511 - 2).Prime) (h2 : ¬ (1511 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1511 :=
  ⟨1499, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 (hp : Nat.Prime 1512) (h1 : ¬ (1512 - 2).Prime) (h2 : ¬ (1512 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1512 :=
  by exact absurd hp (by norm_num)
private theorem exists_1513 (hp : Nat.Prime 1513) (h1 : ¬ (1513 - 2).Prime) (h2 : ¬ (1513 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1513 :=
  by exact absurd hp (by norm_num)
private theorem exists_1514 (hp : Nat.Prime 1514) (h1 : ¬ (1514 - 2).Prime) (h2 : ¬ (1514 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1514 :=
  by exact absurd hp (by norm_num)
private theorem exists_1515 (hp : Nat.Prime 1515) (h1 : ¬ (1515 - 2).Prime) (h2 : ¬ (1515 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1515 :=
  by exact absurd hp (by norm_num)
private theorem exists_1516 (hp : Nat.Prime 1516) (h1 : ¬ (1516 - 2).Prime) (h2 : ¬ (1516 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1516 :=
  by exact absurd hp (by norm_num)
private theorem exists_1517 (hp : Nat.Prime 1517) (h1 : ¬ (1517 - 2).Prime) (h2 : ¬ (1517 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1517 :=
  by exact absurd hp (by norm_num)
private theorem exists_1518 (hp : Nat.Prime 1518) (h1 : ¬ (1518 - 2).Prime) (h2 : ¬ (1518 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1518 :=
  by exact absurd hp (by norm_num)
private theorem exists_1519 (hp : Nat.Prime 1519) (h1 : ¬ (1519 - 2).Prime) (h2 : ¬ (1519 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1519 :=
  by exact absurd hp (by norm_num)
private theorem exists_1520 (hp : Nat.Prime 1520) (h1 : ¬ (1520 - 2).Prime) (h2 : ¬ (1520 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1520 :=
  by exact absurd hp (by norm_num)
private theorem exists_1521 (hp : Nat.Prime 1521) (h1 : ¬ (1521 - 2).Prime) (h2 : ¬ (1521 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1521 :=
  by exact absurd hp (by norm_num)
private theorem exists_1522 (hp : Nat.Prime 1522) (h1 : ¬ (1522 - 2).Prime) (h2 : ¬ (1522 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1522 :=
  by exact absurd hp (by norm_num)
private theorem exists_1523 (hp : Nat.Prime 1523) (h1 : ¬ (1523 - 2).Prime) (h2 : ¬ (1523 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1523 :=
  ⟨1511, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 (hp : Nat.Prime 1524) (h1 : ¬ (1524 - 2).Prime) (h2 : ¬ (1524 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1524 :=
  by exact absurd hp (by norm_num)
private theorem exists_1525 (hp : Nat.Prime 1525) (h1 : ¬ (1525 - 2).Prime) (h2 : ¬ (1525 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1525 :=
  by exact absurd hp (by norm_num)
private theorem exists_1526 (hp : Nat.Prime 1526) (h1 : ¬ (1526 - 2).Prime) (h2 : ¬ (1526 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1526 :=
  by exact absurd hp (by norm_num)
private theorem exists_1527 (hp : Nat.Prime 1527) (h1 : ¬ (1527 - 2).Prime) (h2 : ¬ (1527 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1527 :=
  by exact absurd hp (by norm_num)
private theorem exists_1528 (hp : Nat.Prime 1528) (h1 : ¬ (1528 - 2).Prime) (h2 : ¬ (1528 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1528 :=
  by exact absurd hp (by norm_num)
private theorem exists_1529 (hp : Nat.Prime 1529) (h1 : ¬ (1529 - 2).Prime) (h2 : ¬ (1529 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1529 :=
  by exact absurd hp (by norm_num)
private theorem exists_1530 (hp : Nat.Prime 1530) (h1 : ¬ (1530 - 2).Prime) (h2 : ¬ (1530 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1530 :=
  by exact absurd hp (by norm_num)
private theorem exists_1531 (hp : Nat.Prime 1531) (h1 : ¬ (1531 - 2).Prime) (h2 : ¬ (1531 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1531 :=
  ⟨1511, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 (hp : Nat.Prime 1532) (h1 : ¬ (1532 - 2).Prime) (h2 : ¬ (1532 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1532 :=
  by exact absurd hp (by norm_num)
private theorem exists_1533 (hp : Nat.Prime 1533) (h1 : ¬ (1533 - 2).Prime) (h2 : ¬ (1533 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1533 :=
  by exact absurd hp (by norm_num)
private theorem exists_1534 (hp : Nat.Prime 1534) (h1 : ¬ (1534 - 2).Prime) (h2 : ¬ (1534 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1534 :=
  by exact absurd hp (by norm_num)
private theorem exists_1535 (hp : Nat.Prime 1535) (h1 : ¬ (1535 - 2).Prime) (h2 : ¬ (1535 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1535 :=
  by exact absurd hp (by norm_num)
private theorem exists_1536 (hp : Nat.Prime 1536) (h1 : ¬ (1536 - 2).Prime) (h2 : ¬ (1536 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1536 :=
  by exact absurd hp (by norm_num)
private theorem exists_1537 (hp : Nat.Prime 1537) (h1 : ¬ (1537 - 2).Prime) (h2 : ¬ (1537 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1537 :=
  by exact absurd hp (by norm_num)
private theorem exists_1538 (hp : Nat.Prime 1538) (h1 : ¬ (1538 - 2).Prime) (h2 : ¬ (1538 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1538 :=
  by exact absurd hp (by norm_num)
private theorem exists_1539 (hp : Nat.Prime 1539) (h1 : ¬ (1539 - 2).Prime) (h2 : ¬ (1539 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1539 :=
  by exact absurd hp (by norm_num)
private theorem exists_1540 (hp : Nat.Prime 1540) (h1 : ¬ (1540 - 2).Prime) (h2 : ¬ (1540 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1540 :=
  by exact absurd hp (by norm_num)
private theorem exists_1541 (hp : Nat.Prime 1541) (h1 : ¬ (1541 - 2).Prime) (h2 : ¬ (1541 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1541 :=
  by exact absurd hp (by norm_num)
private theorem exists_1542 (hp : Nat.Prime 1542) (h1 : ¬ (1542 - 2).Prime) (h2 : ¬ (1542 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1542 :=
  by exact absurd hp (by norm_num)
private theorem exists_1543 (hp : Nat.Prime 1543) (h1 : ¬ (1543 - 2).Prime) (h2 : ¬ (1543 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1543 :=
  ⟨1531, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1544 (hp : Nat.Prime 1544) (h1 : ¬ (1544 - 2).Prime) (h2 : ¬ (1544 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1544 :=
  by exact absurd hp (by norm_num)
private theorem exists_1545 (hp : Nat.Prime 1545) (h1 : ¬ (1545 - 2).Prime) (h2 : ¬ (1545 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1545 :=
  by exact absurd hp (by norm_num)
private theorem exists_1546 (hp : Nat.Prime 1546) (h1 : ¬ (1546 - 2).Prime) (h2 : ¬ (1546 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1546 :=
  by exact absurd hp (by norm_num)
private theorem exists_1547 (hp : Nat.Prime 1547) (h1 : ¬ (1547 - 2).Prime) (h2 : ¬ (1547 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1547 :=
  by exact absurd hp (by norm_num)
private theorem exists_1548 (hp : Nat.Prime 1548) (h1 : ¬ (1548 - 2).Prime) (h2 : ¬ (1548 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1548 :=
  by exact absurd hp (by norm_num)
private theorem exists_1549 (hp : Nat.Prime 1549) (h1 : ¬ (1549 - 2).Prime) (h2 : ¬ (1549 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1549 :=
  by exact absurd (by norm_num : Nat.Prime 1543) h2
private theorem exists_1550 (hp : Nat.Prime 1550) (h1 : ¬ (1550 - 2).Prime) (h2 : ¬ (1550 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1550 :=
  by exact absurd hp (by norm_num)
private theorem exists_1551 (hp : Nat.Prime 1551) (h1 : ¬ (1551 - 2).Prime) (h2 : ¬ (1551 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1551 :=
  by exact absurd hp (by norm_num)
private theorem exists_1552 (hp : Nat.Prime 1552) (h1 : ¬ (1552 - 2).Prime) (h2 : ¬ (1552 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1552 :=
  by exact absurd hp (by norm_num)
private theorem exists_1553 (hp : Nat.Prime 1553) (h1 : ¬ (1553 - 2).Prime) (h2 : ¬ (1553 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1553 :=
  ⟨1523, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1554 (hp : Nat.Prime 1554) (h1 : ¬ (1554 - 2).Prime) (h2 : ¬ (1554 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1554 :=
  by exact absurd hp (by norm_num)
private theorem exists_1555 (hp : Nat.Prime 1555) (h1 : ¬ (1555 - 2).Prime) (h2 : ¬ (1555 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1555 :=
  by exact absurd hp (by norm_num)
private theorem exists_1556 (hp : Nat.Prime 1556) (h1 : ¬ (1556 - 2).Prime) (h2 : ¬ (1556 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1556 :=
  by exact absurd hp (by norm_num)
private theorem exists_1557 (hp : Nat.Prime 1557) (h1 : ¬ (1557 - 2).Prime) (h2 : ¬ (1557 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1557 :=
  by exact absurd hp (by norm_num)
private theorem exists_1558 (hp : Nat.Prime 1558) (h1 : ¬ (1558 - 2).Prime) (h2 : ¬ (1558 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1558 :=
  by exact absurd hp (by norm_num)
private theorem exists_1559 (hp : Nat.Prime 1559) (h1 : ¬ (1559 - 2).Prime) (h2 : ¬ (1559 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1559 :=
  by exact absurd (by norm_num : Nat.Prime 1553) h2
private theorem exists_1560 (hp : Nat.Prime 1560) (h1 : ¬ (1560 - 2).Prime) (h2 : ¬ (1560 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1560 :=
  by exact absurd hp (by norm_num)
private theorem exists_1561 (hp : Nat.Prime 1561) (h1 : ¬ (1561 - 2).Prime) (h2 : ¬ (1561 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1561 :=
  by exact absurd hp (by norm_num)
private theorem exists_1562 (hp : Nat.Prime 1562) (h1 : ¬ (1562 - 2).Prime) (h2 : ¬ (1562 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1562 :=
  by exact absurd hp (by norm_num)
private theorem exists_1563 (hp : Nat.Prime 1563) (h1 : ¬ (1563 - 2).Prime) (h2 : ¬ (1563 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1563 :=
  by exact absurd hp (by norm_num)
private theorem exists_1564 (hp : Nat.Prime 1564) (h1 : ¬ (1564 - 2).Prime) (h2 : ¬ (1564 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1564 :=
  by exact absurd hp (by norm_num)
private theorem exists_1565 (hp : Nat.Prime 1565) (h1 : ¬ (1565 - 2).Prime) (h2 : ¬ (1565 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1565 :=
  by exact absurd hp (by norm_num)
private theorem exists_1566 (hp : Nat.Prime 1566) (h1 : ¬ (1566 - 2).Prime) (h2 : ¬ (1566 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1566 :=
  by exact absurd hp (by norm_num)
private theorem exists_1567 (hp : Nat.Prime 1567) (h1 : ¬ (1567 - 2).Prime) (h2 : ¬ (1567 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1567 :=
  ⟨1511, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1568 (hp : Nat.Prime 1568) (h1 : ¬ (1568 - 2).Prime) (h2 : ¬ (1568 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1568 :=
  by exact absurd hp (by norm_num)
private theorem exists_1569 (hp : Nat.Prime 1569) (h1 : ¬ (1569 - 2).Prime) (h2 : ¬ (1569 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1569 :=
  by exact absurd hp (by norm_num)
private theorem exists_1570 (hp : Nat.Prime 1570) (h1 : ¬ (1570 - 2).Prime) (h2 : ¬ (1570 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1570 :=
  by exact absurd hp (by norm_num)
private theorem exists_1571 (hp : Nat.Prime 1571) (h1 : ¬ (1571 - 2).Prime) (h2 : ¬ (1571 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1571 :=
  ⟨1559, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1572 (hp : Nat.Prime 1572) (h1 : ¬ (1572 - 2).Prime) (h2 : ¬ (1572 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1572 :=
  by exact absurd hp (by norm_num)
private theorem exists_1573 (hp : Nat.Prime 1573) (h1 : ¬ (1573 - 2).Prime) (h2 : ¬ (1573 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1573 :=
  by exact absurd hp (by norm_num)
private theorem exists_1574 (hp : Nat.Prime 1574) (h1 : ¬ (1574 - 2).Prime) (h2 : ¬ (1574 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1574 :=
  by exact absurd hp (by norm_num)
private theorem exists_1575 (hp : Nat.Prime 1575) (h1 : ¬ (1575 - 2).Prime) (h2 : ¬ (1575 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1575 :=
  by exact absurd hp (by norm_num)
private theorem exists_1576 (hp : Nat.Prime 1576) (h1 : ¬ (1576 - 2).Prime) (h2 : ¬ (1576 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1576 :=
  by exact absurd hp (by norm_num)
private theorem exists_1577 (hp : Nat.Prime 1577) (h1 : ¬ (1577 - 2).Prime) (h2 : ¬ (1577 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1577 :=
  by exact absurd hp (by norm_num)
private theorem exists_1578 (hp : Nat.Prime 1578) (h1 : ¬ (1578 - 2).Prime) (h2 : ¬ (1578 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1578 :=
  by exact absurd hp (by norm_num)
private theorem exists_1579 (hp : Nat.Prime 1579) (h1 : ¬ (1579 - 2).Prime) (h2 : ¬ (1579 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1579 :=
  ⟨1567, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1580 (hp : Nat.Prime 1580) (h1 : ¬ (1580 - 2).Prime) (h2 : ¬ (1580 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1580 :=
  by exact absurd hp (by norm_num)
private theorem exists_1581 (hp : Nat.Prime 1581) (h1 : ¬ (1581 - 2).Prime) (h2 : ¬ (1581 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1581 :=
  by exact absurd hp (by norm_num)
private theorem exists_1582 (hp : Nat.Prime 1582) (h1 : ¬ (1582 - 2).Prime) (h2 : ¬ (1582 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1582 :=
  by exact absurd hp (by norm_num)
private theorem exists_1583 (hp : Nat.Prime 1583) (h1 : ¬ (1583 - 2).Prime) (h2 : ¬ (1583 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1583 :=
  ⟨1571, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1584 (hp : Nat.Prime 1584) (h1 : ¬ (1584 - 2).Prime) (h2 : ¬ (1584 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1584 :=
  by exact absurd hp (by norm_num)
private theorem exists_1585 (hp : Nat.Prime 1585) (h1 : ¬ (1585 - 2).Prime) (h2 : ¬ (1585 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1585 :=
  by exact absurd hp (by norm_num)
private theorem exists_1586 (hp : Nat.Prime 1586) (h1 : ¬ (1586 - 2).Prime) (h2 : ¬ (1586 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1586 :=
  by exact absurd hp (by norm_num)
private theorem exists_1587 (hp : Nat.Prime 1587) (h1 : ¬ (1587 - 2).Prime) (h2 : ¬ (1587 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1587 :=
  by exact absurd hp (by norm_num)
private theorem exists_1588 (hp : Nat.Prime 1588) (h1 : ¬ (1588 - 2).Prime) (h2 : ¬ (1588 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1588 :=
  by exact absurd hp (by norm_num)
private theorem exists_1589 (hp : Nat.Prime 1589) (h1 : ¬ (1589 - 2).Prime) (h2 : ¬ (1589 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1589 :=
  by exact absurd hp (by norm_num)
private theorem exists_1590 (hp : Nat.Prime 1590) (h1 : ¬ (1590 - 2).Prime) (h2 : ¬ (1590 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1590 :=
  by exact absurd hp (by norm_num)
private theorem exists_1591 (hp : Nat.Prime 1591) (h1 : ¬ (1591 - 2).Prime) (h2 : ¬ (1591 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1591 :=
  by exact absurd hp (by norm_num)
private theorem exists_1592 (hp : Nat.Prime 1592) (h1 : ¬ (1592 - 2).Prime) (h2 : ¬ (1592 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1592 :=
  by exact absurd hp (by norm_num)
private theorem exists_1593 (hp : Nat.Prime 1593) (h1 : ¬ (1593 - 2).Prime) (h2 : ¬ (1593 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1593 :=
  by exact absurd hp (by norm_num)
private theorem exists_1594 (hp : Nat.Prime 1594) (h1 : ¬ (1594 - 2).Prime) (h2 : ¬ (1594 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1594 :=
  by exact absurd hp (by norm_num)
private theorem exists_1595 (hp : Nat.Prime 1595) (h1 : ¬ (1595 - 2).Prime) (h2 : ¬ (1595 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1595 :=
  by exact absurd hp (by norm_num)
private theorem exists_1596 (hp : Nat.Prime 1596) (h1 : ¬ (1596 - 2).Prime) (h2 : ¬ (1596 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1596 :=
  by exact absurd hp (by norm_num)
private theorem exists_1597 (hp : Nat.Prime 1597) (h1 : ¬ (1597 - 2).Prime) (h2 : ¬ (1597 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1597 :=
  ⟨1567, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1598 (hp : Nat.Prime 1598) (h1 : ¬ (1598 - 2).Prime) (h2 : ¬ (1598 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1598 :=
  by exact absurd hp (by norm_num)
private theorem exists_1599 (hp : Nat.Prime 1599) (h1 : ¬ (1599 - 2).Prime) (h2 : ¬ (1599 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1599 :=
  by exact absurd hp (by norm_num)
private theorem exists_1600 (hp : Nat.Prime 1600) (h1 : ¬ (1600 - 2).Prime) (h2 : ¬ (1600 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1600 :=
  by exact absurd hp (by norm_num)

private theorem block_1451_1475 (p : ℕ) (hlo : 1451 ≤ p) (hhi : p ≤ 1475) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1451 h0 h1 h2
  · exact exists_1452 h0 h1 h2
  · exact exists_1453 h0 h1 h2
  · exact exists_1454 h0 h1 h2
  · exact exists_1455 h0 h1 h2
  · exact exists_1456 h0 h1 h2
  · exact exists_1457 h0 h1 h2
  · exact exists_1458 h0 h1 h2
  · exact exists_1459 h0 h1 h2
  · exact exists_1460 h0 h1 h2
  · exact exists_1461 h0 h1 h2
  · exact exists_1462 h0 h1 h2
  · exact exists_1463 h0 h1 h2
  · exact exists_1464 h0 h1 h2
  · exact exists_1465 h0 h1 h2
  · exact exists_1466 h0 h1 h2
  · exact exists_1467 h0 h1 h2
  · exact exists_1468 h0 h1 h2
  · exact exists_1469 h0 h1 h2
  · exact exists_1470 h0 h1 h2
  · exact exists_1471 h0 h1 h2
  · exact exists_1472 h0 h1 h2
  · exact exists_1473 h0 h1 h2
  · exact exists_1474 h0 h1 h2
  · exact exists_1475 h0 h1 h2
private theorem block_1476_1500 (p : ℕ) (hlo : 1476 ≤ p) (hhi : p ≤ 1500) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1476 h0 h1 h2
  · exact exists_1477 h0 h1 h2
  · exact exists_1478 h0 h1 h2
  · exact exists_1479 h0 h1 h2
  · exact exists_1480 h0 h1 h2
  · exact exists_1481 h0 h1 h2
  · exact exists_1482 h0 h1 h2
  · exact exists_1483 h0 h1 h2
  · exact exists_1484 h0 h1 h2
  · exact exists_1485 h0 h1 h2
  · exact exists_1486 h0 h1 h2
  · exact exists_1487 h0 h1 h2
  · exact exists_1488 h0 h1 h2
  · exact exists_1489 h0 h1 h2
  · exact exists_1490 h0 h1 h2
  · exact exists_1491 h0 h1 h2
  · exact exists_1492 h0 h1 h2
  · exact exists_1493 h0 h1 h2
  · exact exists_1494 h0 h1 h2
  · exact exists_1495 h0 h1 h2
  · exact exists_1496 h0 h1 h2
  · exact exists_1497 h0 h1 h2
  · exact exists_1498 h0 h1 h2
  · exact exists_1499 h0 h1 h2
  · exact exists_1500 h0 h1 h2
private theorem block_1501_1525 (p : ℕ) (hlo : 1501 ≤ p) (hhi : p ≤ 1525) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1501 h0 h1 h2
  · exact exists_1502 h0 h1 h2
  · exact exists_1503 h0 h1 h2
  · exact exists_1504 h0 h1 h2
  · exact exists_1505 h0 h1 h2
  · exact exists_1506 h0 h1 h2
  · exact exists_1507 h0 h1 h2
  · exact exists_1508 h0 h1 h2
  · exact exists_1509 h0 h1 h2
  · exact exists_1510 h0 h1 h2
  · exact exists_1511 h0 h1 h2
  · exact exists_1512 h0 h1 h2
  · exact exists_1513 h0 h1 h2
  · exact exists_1514 h0 h1 h2
  · exact exists_1515 h0 h1 h2
  · exact exists_1516 h0 h1 h2
  · exact exists_1517 h0 h1 h2
  · exact exists_1518 h0 h1 h2
  · exact exists_1519 h0 h1 h2
  · exact exists_1520 h0 h1 h2
  · exact exists_1521 h0 h1 h2
  · exact exists_1522 h0 h1 h2
  · exact exists_1523 h0 h1 h2
  · exact exists_1524 h0 h1 h2
  · exact exists_1525 h0 h1 h2
private theorem block_1526_1550 (p : ℕ) (hlo : 1526 ≤ p) (hhi : p ≤ 1550) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1526 h0 h1 h2
  · exact exists_1527 h0 h1 h2
  · exact exists_1528 h0 h1 h2
  · exact exists_1529 h0 h1 h2
  · exact exists_1530 h0 h1 h2
  · exact exists_1531 h0 h1 h2
  · exact exists_1532 h0 h1 h2
  · exact exists_1533 h0 h1 h2
  · exact exists_1534 h0 h1 h2
  · exact exists_1535 h0 h1 h2
  · exact exists_1536 h0 h1 h2
  · exact exists_1537 h0 h1 h2
  · exact exists_1538 h0 h1 h2
  · exact exists_1539 h0 h1 h2
  · exact exists_1540 h0 h1 h2
  · exact exists_1541 h0 h1 h2
  · exact exists_1542 h0 h1 h2
  · exact exists_1543 h0 h1 h2
  · exact exists_1544 h0 h1 h2
  · exact exists_1545 h0 h1 h2
  · exact exists_1546 h0 h1 h2
  · exact exists_1547 h0 h1 h2
  · exact exists_1548 h0 h1 h2
  · exact exists_1549 h0 h1 h2
  · exact exists_1550 h0 h1 h2
private theorem block_1551_1575 (p : ℕ) (hlo : 1551 ≤ p) (hhi : p ≤ 1575) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1551 h0 h1 h2
  · exact exists_1552 h0 h1 h2
  · exact exists_1553 h0 h1 h2
  · exact exists_1554 h0 h1 h2
  · exact exists_1555 h0 h1 h2
  · exact exists_1556 h0 h1 h2
  · exact exists_1557 h0 h1 h2
  · exact exists_1558 h0 h1 h2
  · exact exists_1559 h0 h1 h2
  · exact exists_1560 h0 h1 h2
  · exact exists_1561 h0 h1 h2
  · exact exists_1562 h0 h1 h2
  · exact exists_1563 h0 h1 h2
  · exact exists_1564 h0 h1 h2
  · exact exists_1565 h0 h1 h2
  · exact exists_1566 h0 h1 h2
  · exact exists_1567 h0 h1 h2
  · exact exists_1568 h0 h1 h2
  · exact exists_1569 h0 h1 h2
  · exact exists_1570 h0 h1 h2
  · exact exists_1571 h0 h1 h2
  · exact exists_1572 h0 h1 h2
  · exact exists_1573 h0 h1 h2
  · exact exists_1574 h0 h1 h2
  · exact exists_1575 h0 h1 h2
private theorem block_1576_1600 (p : ℕ) (hlo : 1576 ≤ p) (hhi : p ≤ 1600) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1576 h0 h1 h2
  · exact exists_1577 h0 h1 h2
  · exact exists_1578 h0 h1 h2
  · exact exists_1579 h0 h1 h2
  · exact exists_1580 h0 h1 h2
  · exact exists_1581 h0 h1 h2
  · exact exists_1582 h0 h1 h2
  · exact exists_1583 h0 h1 h2
  · exact exists_1584 h0 h1 h2
  · exact exists_1585 h0 h1 h2
  · exact exists_1586 h0 h1 h2
  · exact exists_1587 h0 h1 h2
  · exact exists_1588 h0 h1 h2
  · exact exists_1589 h0 h1 h2
  · exact exists_1590 h0 h1 h2
  · exact exists_1591 h0 h1 h2
  · exact exists_1592 h0 h1 h2
  · exact exists_1593 h0 h1 h2
  · exact exists_1594 h0 h1 h2
  · exact exists_1595 h0 h1 h2
  · exact exists_1596 h0 h1 h2
  · exact exists_1597 h0 h1 h2
  · exact exists_1598 h0 h1 h2
  · exact exists_1599 h0 h1 h2
  · exact exists_1600 h0 h1 h2

private theorem of_range (p : ℕ) (hlo : 1451 ≤ p) (hN : p ≤ 1600) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  rcases Nat.lt_or_ge p 1476 with h1476 | h1476
  · exact block_1451_1475 p hlo (Nat.lt_succ_iff.mp h1476) h0 h1 h2
  rcases Nat.lt_or_ge p 1501 with h1501 | h1501
  · exact block_1476_1500 p h1476 (Nat.lt_succ_iff.mp h1501) h0 h1 h2
  rcases Nat.lt_or_ge p 1526 with h1526 | h1526
  · exact block_1501_1525 p h1501 (Nat.lt_succ_iff.mp h1526) h0 h1 h2
  rcases Nat.lt_or_ge p 1551 with h1551 | h1551
  · exact block_1526_1550 p h1526 (Nat.lt_succ_iff.mp h1551) h0 h1 h2
  rcases Nat.lt_or_ge p 1576 with h1576 | h1576
  · exact block_1551_1575 p h1551 (Nat.lt_succ_iff.mp h1576) h0 h1 h2
  exact block_1576_1600 p h1576 hN h0 h1 h2

def H1 : Prop := ∀ p : ℕ, 1450 < p → p ≤ 1600 → p.Prime → ¬ (p - 2).Prime → ¬ (p - 6).Prime → ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p

def H2 : Prop := ∀ p : ℕ, 1600 < p → p.Prime → ¬ (p - 2).Prime → ¬ (p - 6).Prime → ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p

theorem H1_holds : H1 := by
  intro p hlo hhi h0 h1 h2
  have hl : 1451 ≤ p := by omega
  exact of_range p hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a144590_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo a0 a1 a2
  by_cases hle : p ≤ 1600
  · exact h1 p hlo hle a0 a1 a2
  · exact h2 p (by omega) a0 a1 a2

end OMA.R_oeis_a144590_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
