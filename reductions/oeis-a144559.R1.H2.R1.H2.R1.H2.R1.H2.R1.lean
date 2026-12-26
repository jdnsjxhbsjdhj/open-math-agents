import OMAReductions.R_oeis_a144559_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a144559.R1.H2.R1.H2.R1.H2.R1 at n = 1604 (cases in [1455, 1604]). -/

namespace OMA.R_oeis_a144559_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1455 (_h4 : 4 < 1455) (_hlo : 1004 < 1455) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1455 := by
  refine ⟨1453, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1456 (_h4 : 4 < 1456) (_hlo : 1004 < 1456) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1456 := by
  refine ⟨1453, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1457 (_h4 : 4 < 1457) (_hlo : 1004 < 1457) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1457 := by
  refine ⟨1453, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1458 (_h4 : 4 < 1458) (_hlo : 1004 < 1458) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1458 := by
  refine ⟨1423, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1459 (_h4 : 4 < 1459) (_hlo : 1004 < 1459) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1459 := by
  refine ⟨1453, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1460 (_h4 : 4 < 1460) (_hlo : 1004 < 1460) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1460 := by
  refine ⟨1451, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1461 (_h4 : 4 < 1461) (_hlo : 1004 < 1461) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1461 := by
  refine ⟨1459, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1462 (_h4 : 4 < 1462) (_hlo : 1004 < 1462) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1462 := by
  refine ⟨1459, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1463 (_h4 : 4 < 1463) (_hlo : 1004 < 1463) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1463 := by
  refine ⟨1459, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1464 (_h4 : 4 < 1464) (_hlo : 1004 < 1464) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1464 := by
  refine ⟨1429, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1465 (_h4 : 4 < 1465) (_hlo : 1004 < 1465) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1465 := by
  refine ⟨1459, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1466 (_h4 : 4 < 1466) (_hlo : 1004 < 1466) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1466 := by
  refine ⟨1321, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1467 (_h4 : 4 < 1467) (_hlo : 1004 < 1467) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1467 := by
  refine ⟨1453, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1468 (_h4 : 4 < 1468) (_hlo : 1004 < 1468) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1468 := by
  refine ⟨1459, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1469 (_h4 : 4 < 1469) (_hlo : 1004 < 1469) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1469 := by
  refine ⟨1447, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1470 (_h4 : 4 < 1470) (_hlo : 1004 < 1470) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1470 := by
  refine ⟨859, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1471 (_h4 : 4 < 1471) (_hlo : 1004 < 1471) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1471 := by
  refine ⟨1381, 1, 11, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 11 = 89 by decide]
  decide
private theorem exists_1472 (_h4 : 4 < 1472) (_hlo : 1004 < 1472) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1472 := by
  refine ⟨1327, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1473 (_h4 : 4 < 1473) (_hlo : 1004 < 1473) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1473 := by
  refine ⟨1471, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1474 (_h4 : 4 < 1474) (_hlo : 1004 < 1474) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1474 := by
  refine ⟨1471, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1475 (_h4 : 4 < 1475) (_hlo : 1004 < 1475) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1475 := by
  refine ⟨1471, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1476 (_h4 : 4 < 1476) (_hlo : 1004 < 1476) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1476 := by
  refine ⟨1471, 4, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1477 (_h4 : 4 < 1477) (_hlo : 1004 < 1477) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1477 := by
  refine ⟨1471, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1478 (_h4 : 4 < 1478) (_hlo : 1004 < 1478) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1478 := by
  refine ⟨1471, 5, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 5 = 5 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1479 (_h4 : 4 < 1479) (_hlo : 1004 < 1479) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1479 := by
  refine ⟨1423, 1, 10, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 10 = 55 by decide]
  decide
private theorem exists_1480 (_h4 : 4 < 1480) (_hlo : 1004 < 1480) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1480 := by
  refine ⟨1471, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1481 (_h4 : 4 < 1481) (_hlo : 1004 < 1481) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1481 := by
  refine ⟨1459, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1482 (_h4 : 4 < 1482) (_hlo : 1004 < 1482) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1482 := by
  refine ⟨1447, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1483 (_h4 : 4 < 1483) (_hlo : 1004 < 1483) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1483 := by
  refine ⟨1481, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1484 (_h4 : 4 < 1484) (_hlo : 1004 < 1484) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1484 := by
  refine ⟨1481, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1485 (_h4 : 4 < 1485) (_hlo : 1004 < 1485) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1485 := by
  refine ⟨1483, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1486 (_h4 : 4 < 1486) (_hlo : 1004 < 1486) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1486 := by
  refine ⟨1483, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1487 (_h4 : 4 < 1487) (_hlo : 1004 < 1487) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1487 := by
  refine ⟨1483, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1488 (_h4 : 4 < 1488) (_hlo : 1004 < 1488) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1488 := by
  refine ⟨1453, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1489 (_h4 : 4 < 1489) (_hlo : 1004 < 1489) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1489 := by
  refine ⟨1487, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1490 (_h4 : 4 < 1490) (_hlo : 1004 < 1490) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1490 := by
  refine ⟨1487, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1491 (_h4 : 4 < 1491) (_hlo : 1004 < 1491) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1491 := by
  refine ⟨1489, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1492 (_h4 : 4 < 1492) (_hlo : 1004 < 1492) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1492 := by
  refine ⟨1489, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1493 (_h4 : 4 < 1493) (_hlo : 1004 < 1493) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1493 := by
  refine ⟨1489, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1494 (_h4 : 4 < 1494) (_hlo : 1004 < 1494) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1494 := by
  refine ⟨1459, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1495 (_h4 : 4 < 1495) (_hlo : 1004 < 1495) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1495 := by
  refine ⟨1493, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1496 (_h4 : 4 < 1496) (_hlo : 1004 < 1496) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1496 := by
  refine ⟨1493, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1497 (_h4 : 4 < 1497) (_hlo : 1004 < 1497) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1497 := by
  refine ⟨1493, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1498 (_h4 : 4 < 1498) (_hlo : 1004 < 1498) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1498 := by
  refine ⟨1489, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1499 (_h4 : 4 < 1499) (_hlo : 1004 < 1499) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1499 := by
  refine ⟨1493, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1500 (_h4 : 4 < 1500) (_hlo : 1004 < 1500) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1500 := by
  refine ⟨1489, 4, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1501 (_h4 : 4 < 1501) (_hlo : 1004 < 1501) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1501 := by
  refine ⟨1499, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1502 (_h4 : 4 < 1502) (_hlo : 1004 < 1502) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1502 := by
  refine ⟨1499, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1503 (_h4 : 4 < 1503) (_hlo : 1004 < 1503) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1503 := by
  refine ⟨1499, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1504 (_h4 : 4 < 1504) (_hlo : 1004 < 1504) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1504 := by
  refine ⟨1499, 4, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1505 (_h4 : 4 < 1505) (_hlo : 1004 < 1505) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1505 := by
  refine ⟨1499, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1506 (_h4 : 4 < 1506) (_hlo : 1004 < 1506) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1506 := by
  refine ⟨1471, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1507 (_h4 : 4 < 1507) (_hlo : 1004 < 1507) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1507 := by
  refine ⟨1493, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1508 (_h4 : 4 < 1508) (_hlo : 1004 < 1508) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1508 := by
  refine ⟨1499, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1509 (_h4 : 4 < 1509) (_hlo : 1004 < 1509) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1509 := by
  refine ⟨1487, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1510 (_h4 : 4 < 1510) (_hlo : 1004 < 1510) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1510 := by
  refine ⟨1499, 4, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1511 (_h4 : 4 < 1511) (_hlo : 1004 < 1511) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1511 := by
  refine ⟨1489, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1512 (_h4 : 4 < 1512) (_hlo : 1004 < 1512) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1512 := by
  refine ⟨1367, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1513 (_h4 : 4 < 1513) (_hlo : 1004 < 1513) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1513 := by
  refine ⟨1511, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1514 (_h4 : 4 < 1514) (_hlo : 1004 < 1514) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1514 := by
  refine ⟨1511, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1515 (_h4 : 4 < 1515) (_hlo : 1004 < 1515) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1515 := by
  refine ⟨1511, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1516 (_h4 : 4 < 1516) (_hlo : 1004 < 1516) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1516 := by
  refine ⟨1481, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1517 (_h4 : 4 < 1517) (_hlo : 1004 < 1517) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1517 := by
  refine ⟨1511, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1518 (_h4 : 4 < 1518) (_hlo : 1004 < 1518) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1518 := by
  refine ⟨1483, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1519 (_h4 : 4 < 1519) (_hlo : 1004 < 1519) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1519 := by
  refine ⟨1429, 1, 11, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 11 = 89 by decide]
  decide
private theorem exists_1520 (_h4 : 4 < 1520) (_hlo : 1004 < 1520) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1520 := by
  refine ⟨1511, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1521 (_h4 : 4 < 1521) (_hlo : 1004 < 1521) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1521 := by
  refine ⟨1499, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1522 (_h4 : 4 < 1522) (_hlo : 1004 < 1522) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1522 := by
  refine ⟨1487, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1523 (_h4 : 4 < 1523) (_hlo : 1004 < 1523) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1523 := by
  refine ⟨1433, 1, 11, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 11 = 89 by decide]
  decide
private theorem exists_1524 (_h4 : 4 < 1524) (_hlo : 1004 < 1524) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1524 := by
  refine ⟨1489, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1525 (_h4 : 4 < 1525) (_hlo : 1004 < 1525) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1525 := by
  refine ⟨1523, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1526 (_h4 : 4 < 1526) (_hlo : 1004 < 1526) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1526 := by
  refine ⟨1523, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1527 (_h4 : 4 < 1527) (_hlo : 1004 < 1527) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1527 := by
  refine ⟨1523, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1528 (_h4 : 4 < 1528) (_hlo : 1004 < 1528) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1528 := by
  refine ⟨1493, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1529 (_h4 : 4 < 1529) (_hlo : 1004 < 1529) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1529 := by
  refine ⟨1523, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1530 (_h4 : 4 < 1530) (_hlo : 1004 < 1530) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1530 := by
  refine ⟨919, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1531 (_h4 : 4 < 1531) (_hlo : 1004 < 1531) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1531 := by
  refine ⟨1297, 1, 13, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 13 = 233 by decide]
  decide
private theorem exists_1532 (_h4 : 4 < 1532) (_hlo : 1004 < 1532) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1532 := by
  refine ⟨1523, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1533 (_h4 : 4 < 1533) (_hlo : 1004 < 1533) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1533 := by
  refine ⟨1531, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1534 (_h4 : 4 < 1534) (_hlo : 1004 < 1534) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1534 := by
  refine ⟨1531, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1535 (_h4 : 4 < 1535) (_hlo : 1004 < 1535) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1535 := by
  refine ⟨1531, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1536 (_h4 : 4 < 1536) (_hlo : 1004 < 1536) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1536 := by
  refine ⟨1531, 4, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1537 (_h4 : 4 < 1537) (_hlo : 1004 < 1537) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1537 := by
  refine ⟨1531, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1538 (_h4 : 4 < 1538) (_hlo : 1004 < 1538) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1538 := by
  refine ⟨1531, 5, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 5 = 5 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1539 (_h4 : 4 < 1539) (_hlo : 1004 < 1539) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1539 := by
  refine ⟨1483, 1, 10, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 10 = 55 by decide]
  decide
private theorem exists_1540 (_h4 : 4 < 1540) (_hlo : 1004 < 1540) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1540 := by
  refine ⟨1531, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1541 (_h4 : 4 < 1541) (_hlo : 1004 < 1541) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1541 := by
  refine ⟨1451, 1, 11, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 11 = 89 by decide]
  decide
private theorem exists_1542 (_h4 : 4 < 1542) (_hlo : 1004 < 1542) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1542 := by
  refine ⟨1531, 4, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1543 (_h4 : 4 < 1543) (_hlo : 1004 < 1543) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1543 := by
  refine ⟨1487, 1, 10, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 10 = 55 by decide]
  decide
private theorem exists_1544 (_h4 : 4 < 1544) (_hlo : 1004 < 1544) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1544 := by
  refine ⟨1399, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1545 (_h4 : 4 < 1545) (_hlo : 1004 < 1545) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1545 := by
  refine ⟨1543, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1546 (_h4 : 4 < 1546) (_hlo : 1004 < 1546) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1546 := by
  refine ⟨1543, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1547 (_h4 : 4 < 1547) (_hlo : 1004 < 1547) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1547 := by
  refine ⟨1543, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1548 (_h4 : 4 < 1548) (_hlo : 1004 < 1548) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1548 := by
  refine ⟨937, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1549 (_h4 : 4 < 1549) (_hlo : 1004 < 1549) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1549 := by
  refine ⟨1543, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1550 (_h4 : 4 < 1550) (_hlo : 1004 < 1550) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1550 := by
  refine ⟨937, 4, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1551 (_h4 : 4 < 1551) (_hlo : 1004 < 1551) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1551 := by
  refine ⟨1549, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1552 (_h4 : 4 < 1552) (_hlo : 1004 < 1552) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1552 := by
  refine ⟨1549, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1553 (_h4 : 4 < 1553) (_hlo : 1004 < 1553) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1553 := by
  refine ⟨1549, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1554 (_h4 : 4 < 1554) (_hlo : 1004 < 1554) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1554 := by
  refine ⟨1409, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1555 (_h4 : 4 < 1555) (_hlo : 1004 < 1555) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1555 := by
  refine ⟨1553, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1556 (_h4 : 4 < 1556) (_hlo : 1004 < 1556) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1556 := by
  refine ⟨1553, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1557 (_h4 : 4 < 1557) (_hlo : 1004 < 1557) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1557 := by
  refine ⟨1553, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1558 (_h4 : 4 < 1558) (_hlo : 1004 < 1558) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1558 := by
  refine ⟨1549, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1559 (_h4 : 4 < 1559) (_hlo : 1004 < 1559) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1559 := by
  refine ⟨1553, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1560 (_h4 : 4 < 1560) (_hlo : 1004 < 1560) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1560 := by
  refine ⟨1549, 4, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1561 (_h4 : 4 < 1561) (_hlo : 1004 < 1561) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1561 := by
  refine ⟨1559, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1562 (_h4 : 4 < 1562) (_hlo : 1004 < 1562) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1562 := by
  refine ⟨1559, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1563 (_h4 : 4 < 1563) (_hlo : 1004 < 1563) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1563 := by
  refine ⟨1559, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1564 (_h4 : 4 < 1564) (_hlo : 1004 < 1564) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1564 := by
  refine ⟨953, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1565 (_h4 : 4 < 1565) (_hlo : 1004 < 1565) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1565 := by
  refine ⟨1559, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1566 (_h4 : 4 < 1566) (_hlo : 1004 < 1566) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1566 := by
  refine ⟨1531, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1567 (_h4 : 4 < 1567) (_hlo : 1004 < 1567) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1567 := by
  refine ⟨1553, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1568 (_h4 : 4 < 1568) (_hlo : 1004 < 1568) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1568 := by
  refine ⟨1559, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1569 (_h4 : 4 < 1569) (_hlo : 1004 < 1569) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1569 := by
  refine ⟨1567, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1570 (_h4 : 4 < 1570) (_hlo : 1004 < 1570) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1570 := by
  refine ⟨1567, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1571 (_h4 : 4 < 1571) (_hlo : 1004 < 1571) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1571 := by
  refine ⟨1567, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1572 (_h4 : 4 < 1572) (_hlo : 1004 < 1572) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1572 := by
  refine ⟨1427, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1573 (_h4 : 4 < 1573) (_hlo : 1004 < 1573) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1573 := by
  refine ⟨1571, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1574 (_h4 : 4 < 1574) (_hlo : 1004 < 1574) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1574 := by
  refine ⟨1571, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1575 (_h4 : 4 < 1575) (_hlo : 1004 < 1575) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1575 := by
  refine ⟨1571, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1576 (_h4 : 4 < 1576) (_hlo : 1004 < 1576) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1576 := by
  refine ⟨1567, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1577 (_h4 : 4 < 1577) (_hlo : 1004 < 1577) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1577 := by
  refine ⟨1571, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1578 (_h4 : 4 < 1578) (_hlo : 1004 < 1578) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1578 := by
  refine ⟨1543, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1579 (_h4 : 4 < 1579) (_hlo : 1004 < 1579) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1579 := by
  refine ⟨1523, 1, 10, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 10 = 55 by decide]
  decide
private theorem exists_1580 (_h4 : 4 < 1580) (_hlo : 1004 < 1580) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1580 := by
  refine ⟨1571, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1581 (_h4 : 4 < 1581) (_hlo : 1004 < 1581) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1581 := by
  refine ⟨1579, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1582 (_h4 : 4 < 1582) (_hlo : 1004 < 1582) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1582 := by
  refine ⟨1579, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1583 (_h4 : 4 < 1583) (_hlo : 1004 < 1583) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1583 := by
  refine ⟨1579, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1584 (_h4 : 4 < 1584) (_hlo : 1004 < 1584) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1584 := by
  refine ⟨1549, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1585 (_h4 : 4 < 1585) (_hlo : 1004 < 1585) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1585 := by
  refine ⟨1583, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1586 (_h4 : 4 < 1586) (_hlo : 1004 < 1586) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1586 := by
  refine ⟨1583, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1587 (_h4 : 4 < 1587) (_hlo : 1004 < 1587) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1587 := by
  refine ⟨1583, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1588 (_h4 : 4 < 1588) (_hlo : 1004 < 1588) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1588 := by
  refine ⟨1579, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1589 (_h4 : 4 < 1589) (_hlo : 1004 < 1589) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1589 := by
  refine ⟨1583, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1590 (_h4 : 4 < 1590) (_hlo : 1004 < 1590) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1590 := by
  refine ⟨1579, 4, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1591 (_h4 : 4 < 1591) (_hlo : 1004 < 1591) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1591 := by
  refine ⟨1213, 1, 14, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 14 = 377 by decide]
  decide
private theorem exists_1592 (_h4 : 4 < 1592) (_hlo : 1004 < 1592) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1592 := by
  refine ⟨1583, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1593 (_h4 : 4 < 1593) (_hlo : 1004 < 1593) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1593 := by
  refine ⟨1579, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1594 (_h4 : 4 < 1594) (_hlo : 1004 < 1594) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1594 := by
  refine ⟨1559, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1595 (_h4 : 4 < 1595) (_hlo : 1004 < 1595) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1595 := by
  refine ⟨1361, 1, 13, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 13 = 233 by decide]
  decide
private theorem exists_1596 (_h4 : 4 < 1596) (_hlo : 1004 < 1596) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1596 := by
  refine ⟨1451, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1597 (_h4 : 4 < 1597) (_hlo : 1004 < 1597) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1597 := by
  refine ⟨1583, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1598 (_h4 : 4 < 1598) (_hlo : 1004 < 1598) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1598 := by
  refine ⟨1453, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1599 (_h4 : 4 < 1599) (_hlo : 1004 < 1599) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1599 := by
  refine ⟨1597, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1600 (_h4 : 4 < 1600) (_hlo : 1004 < 1600) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1600 := by
  refine ⟨1597, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1601 (_h4 : 4 < 1601) (_hlo : 1004 < 1601) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1601 := by
  refine ⟨1597, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1602 (_h4 : 4 < 1602) (_hlo : 1004 < 1602) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1602 := by
  refine ⟨1567, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1603 (_h4 : 4 < 1603) (_hlo : 1004 < 1603) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1603 := by
  refine ⟨1601, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1604 (_h4 : 4 < 1604) (_hlo : 1004 < 1604) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1604 := by
  refine ⟨1601, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide

private theorem block_1455_1479 (n : ℕ) (hlo : 1455 ≤ n) (hhi : n ≤ 1479) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1455 h0 h1
  · exact exists_1456 h0 h1
  · exact exists_1457 h0 h1
  · exact exists_1458 h0 h1
  · exact exists_1459 h0 h1
  · exact exists_1460 h0 h1
  · exact exists_1461 h0 h1
  · exact exists_1462 h0 h1
  · exact exists_1463 h0 h1
  · exact exists_1464 h0 h1
  · exact exists_1465 h0 h1
  · exact exists_1466 h0 h1
  · exact exists_1467 h0 h1
  · exact exists_1468 h0 h1
  · exact exists_1469 h0 h1
  · exact exists_1470 h0 h1
  · exact exists_1471 h0 h1
  · exact exists_1472 h0 h1
  · exact exists_1473 h0 h1
  · exact exists_1474 h0 h1
  · exact exists_1475 h0 h1
  · exact exists_1476 h0 h1
  · exact exists_1477 h0 h1
  · exact exists_1478 h0 h1
  · exact exists_1479 h0 h1
private theorem block_1480_1504 (n : ℕ) (hlo : 1480 ≤ n) (hhi : n ≤ 1504) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1480 h0 h1
  · exact exists_1481 h0 h1
  · exact exists_1482 h0 h1
  · exact exists_1483 h0 h1
  · exact exists_1484 h0 h1
  · exact exists_1485 h0 h1
  · exact exists_1486 h0 h1
  · exact exists_1487 h0 h1
  · exact exists_1488 h0 h1
  · exact exists_1489 h0 h1
  · exact exists_1490 h0 h1
  · exact exists_1491 h0 h1
  · exact exists_1492 h0 h1
  · exact exists_1493 h0 h1
  · exact exists_1494 h0 h1
  · exact exists_1495 h0 h1
  · exact exists_1496 h0 h1
  · exact exists_1497 h0 h1
  · exact exists_1498 h0 h1
  · exact exists_1499 h0 h1
  · exact exists_1500 h0 h1
  · exact exists_1501 h0 h1
  · exact exists_1502 h0 h1
  · exact exists_1503 h0 h1
  · exact exists_1504 h0 h1
private theorem block_1505_1529 (n : ℕ) (hlo : 1505 ≤ n) (hhi : n ≤ 1529) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1505 h0 h1
  · exact exists_1506 h0 h1
  · exact exists_1507 h0 h1
  · exact exists_1508 h0 h1
  · exact exists_1509 h0 h1
  · exact exists_1510 h0 h1
  · exact exists_1511 h0 h1
  · exact exists_1512 h0 h1
  · exact exists_1513 h0 h1
  · exact exists_1514 h0 h1
  · exact exists_1515 h0 h1
  · exact exists_1516 h0 h1
  · exact exists_1517 h0 h1
  · exact exists_1518 h0 h1
  · exact exists_1519 h0 h1
  · exact exists_1520 h0 h1
  · exact exists_1521 h0 h1
  · exact exists_1522 h0 h1
  · exact exists_1523 h0 h1
  · exact exists_1524 h0 h1
  · exact exists_1525 h0 h1
  · exact exists_1526 h0 h1
  · exact exists_1527 h0 h1
  · exact exists_1528 h0 h1
  · exact exists_1529 h0 h1
private theorem block_1530_1554 (n : ℕ) (hlo : 1530 ≤ n) (hhi : n ≤ 1554) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1530 h0 h1
  · exact exists_1531 h0 h1
  · exact exists_1532 h0 h1
  · exact exists_1533 h0 h1
  · exact exists_1534 h0 h1
  · exact exists_1535 h0 h1
  · exact exists_1536 h0 h1
  · exact exists_1537 h0 h1
  · exact exists_1538 h0 h1
  · exact exists_1539 h0 h1
  · exact exists_1540 h0 h1
  · exact exists_1541 h0 h1
  · exact exists_1542 h0 h1
  · exact exists_1543 h0 h1
  · exact exists_1544 h0 h1
  · exact exists_1545 h0 h1
  · exact exists_1546 h0 h1
  · exact exists_1547 h0 h1
  · exact exists_1548 h0 h1
  · exact exists_1549 h0 h1
  · exact exists_1550 h0 h1
  · exact exists_1551 h0 h1
  · exact exists_1552 h0 h1
  · exact exists_1553 h0 h1
  · exact exists_1554 h0 h1
private theorem block_1555_1579 (n : ℕ) (hlo : 1555 ≤ n) (hhi : n ≤ 1579) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1555 h0 h1
  · exact exists_1556 h0 h1
  · exact exists_1557 h0 h1
  · exact exists_1558 h0 h1
  · exact exists_1559 h0 h1
  · exact exists_1560 h0 h1
  · exact exists_1561 h0 h1
  · exact exists_1562 h0 h1
  · exact exists_1563 h0 h1
  · exact exists_1564 h0 h1
  · exact exists_1565 h0 h1
  · exact exists_1566 h0 h1
  · exact exists_1567 h0 h1
  · exact exists_1568 h0 h1
  · exact exists_1569 h0 h1
  · exact exists_1570 h0 h1
  · exact exists_1571 h0 h1
  · exact exists_1572 h0 h1
  · exact exists_1573 h0 h1
  · exact exists_1574 h0 h1
  · exact exists_1575 h0 h1
  · exact exists_1576 h0 h1
  · exact exists_1577 h0 h1
  · exact exists_1578 h0 h1
  · exact exists_1579 h0 h1
private theorem block_1580_1604 (n : ℕ) (hlo : 1580 ≤ n) (hhi : n ≤ 1604) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1580 h0 h1
  · exact exists_1581 h0 h1
  · exact exists_1582 h0 h1
  · exact exists_1583 h0 h1
  · exact exists_1584 h0 h1
  · exact exists_1585 h0 h1
  · exact exists_1586 h0 h1
  · exact exists_1587 h0 h1
  · exact exists_1588 h0 h1
  · exact exists_1589 h0 h1
  · exact exists_1590 h0 h1
  · exact exists_1591 h0 h1
  · exact exists_1592 h0 h1
  · exact exists_1593 h0 h1
  · exact exists_1594 h0 h1
  · exact exists_1595 h0 h1
  · exact exists_1596 h0 h1
  · exact exists_1597 h0 h1
  · exact exists_1598 h0 h1
  · exact exists_1599 h0 h1
  · exact exists_1600 h0 h1
  · exact exists_1601 h0 h1
  · exact exists_1602 h0 h1
  · exact exists_1603 h0 h1
  · exact exists_1604 h0 h1

private theorem of_range (n : ℕ) (hlo : 1455 ≤ n) (hN : n ≤ 1604) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  rcases Nat.lt_or_ge n 1480 with h1480 | h1480
  · exact block_1455_1479 n hlo (Nat.lt_succ_iff.mp h1480) h0 h1
  rcases Nat.lt_or_ge n 1505 with h1505 | h1505
  · exact block_1480_1504 n h1480 (Nat.lt_succ_iff.mp h1505) h0 h1
  rcases Nat.lt_or_ge n 1530 with h1530 | h1530
  · exact block_1505_1529 n h1505 (Nat.lt_succ_iff.mp h1530) h0 h1
  rcases Nat.lt_or_ge n 1555 with h1555 | h1555
  · exact block_1530_1554 n h1530 (Nat.lt_succ_iff.mp h1555) h0 h1
  rcases Nat.lt_or_ge n 1580 with h1580 | h1580
  · exact block_1555_1579 n h1555 (Nat.lt_succ_iff.mp h1580) h0 h1
  exact block_1580_1604 n h1580 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 1454 < n → n ≤ 1604 → 4 < n → 1004 < n → ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n

def H2 : Prop := ∀ n : ℕ, 1604 < n → 4 < n → 1004 < n → ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 1455 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a144559_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1604
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a144559_R1_H2_R1_H2_R1_H2_R1_H2_R1
