import OMAReductions.R_oeis_a343897_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a343897.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1600 (cases in [1451, 1600]). -/

namespace OMA.R_oeis_a343897_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1451 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1451 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨25, 1231, 170, by decide, by decide, by decide, by decide, ⟨920740, by decide⟩⟩
private theorem exists_1452 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1452 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨30, 348, 1044, by decide, by decide, by decide, by decide, ⟨1593144, by decide⟩⟩
private theorem exists_1453 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1453 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨21, 1407, 4, by decide, by decide, by decide, by decide, ⟨120708, by decide⟩⟩
private theorem exists_1454 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1454 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨1, 132, 1320, by decide, by decide, by decide, by decide, ⟨759528, by decide⟩⟩
private theorem exists_1455 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1455 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 30, 1395, by decide, by decide, by decide, by decide, ⟨214425, by decide⟩⟩
private theorem exists_1456 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1456 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨22, 4, 1408, by decide, by decide, by decide, by decide, ⟨168608, by decide⟩⟩
private theorem exists_1457 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1457 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 929, 512, by decide, by decide, by decide, by decide, ⟨2073632, by decide⟩⟩
private theorem exists_1458 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1458 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 642, 786, by decide, by decide, by decide, by decide, ⟨2200806, by decide⟩⟩
private theorem exists_1459 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1459 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 49, 1404, by decide, by decide, by decide, by decide, ⟨300732, by decide⟩⟩
private theorem exists_1460 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1460 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 1417, 13, by decide, by decide, by decide, by decide, ⟨116948, by decide⟩⟩
private theorem exists_1461 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1461 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨1, 1378, 81, by decide, by decide, by decide, by decide, ⟨486563, by decide⟩⟩
private theorem exists_1462 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1462 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨35, 875, 517, by decide, by decide, by decide, by decide, ⟨1978060, by decide⟩⟩
private theorem exists_1463 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1463 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨10, 3, 1440, by decide, by decide, by decide, by decide, ⟨79800, by decide⟩⟩
private theorem exists_1464 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1464 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨12, 96, 1344, by decide, by decide, by decide, by decide, ⟨569088, by decide⟩⟩
private theorem exists_1465 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1465 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨10, 805, 640, by decide, by decide, by decide, by decide, ⟨2246200, by decide⟩⟩
private theorem exists_1466 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1466 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 190, 1254, by decide, by decide, by decide, by decide, ⟨1041238, by decide⟩⟩
private theorem exists_1467 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1467 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨21, 294, 1131, by decide, by decide, by decide, by decide, ⟨1455237, by decide⟩⟩
private theorem exists_1468 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1468 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨13, 1339, 103, by decide, by decide, by decide, by decide, ⟨605228, by decide⟩⟩
private theorem exists_1469 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1469 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨12, 1432, 13, by decide, by decide, by decide, by decide, ⟨106348, by decide⟩⟩
private theorem exists_1470 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1470 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 1072, 382, by decide, by decide, by decide, by decide, ⟨1785392, by decide⟩⟩
private theorem exists_1471 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1471 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨45, 26, 1355, by decide, by decide, by decide, by decide, ⟨362525, by decide⟩⟩
private theorem exists_1472 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1472 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨35, 1379, 23, by decide, by decide, by decide, by decide, ⟨237496, by decide⟩⟩
private theorem exists_1473 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1473 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 1448, 17, by decide, by decide, by decide, by decide, ⟨109772, by decide⟩⟩
private theorem exists_1474 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1474 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨10, 14, 1440, by decide, by decide, by decide, by decide, ⟨117200, by decide⟩⟩
private theorem exists_1475 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1475 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨25, 25, 1400, by decide, by decide, by decide, by decide, ⟨242500, by decide⟩⟩
private theorem exists_1476 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1476 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 40, 1424, by decide, by decide, by decide, by decide, ⟨252512, by decide⟩⟩
private theorem exists_1477 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1477 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨18, 393, 1048, by decide, by decide, by decide, by decide, ⟨1798368, by decide⟩⟩
private theorem exists_1478 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1478 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨24, 1014, 416, by decide, by decide, by decide, by decide, ⟨1842048, by decide⟩⟩
private theorem exists_1479 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1479 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨25, 1069, 360, by decide, by decide, by decide, by decide, ⟨1681580, by decide⟩⟩
private theorem exists_1480 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1480 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 1385, 77, by decide, by decide, by decide, by decide, ⟨467536, by decide⟩⟩
private theorem exists_1481 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1481 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 1407, 56, by decide, by decide, by decide, by decide, ⟨347172, by decide⟩⟩
private theorem exists_1482 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1482 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨19, 1235, 209, by decide, by decide, by decide, by decide, ⟨1129208, by decide⟩⟩
private theorem exists_1483 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1483 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨32, 1344, 75, by decide, by decide, by decide, by decide, ⟨472032, by decide⟩⟩
private theorem exists_1484 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1484 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 7, 1463, by decide, by decide, by decide, by decide, ⟨70952, by decide⟩⟩
private theorem exists_1485 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1485 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 539, 924, by decide, by decide, by decide, by decide, ⟨2171708, by decide⟩⟩
private theorem exists_1486 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1486 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨23, 1417, 23, by decide, by decide, by decide, by decide, ⟨192832, by decide⟩⟩
private theorem exists_1487 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1487 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨13, 5, 1456, by decide, by decide, by decide, by decide, ⟨106756, by decide⟩⟩
private theorem exists_1488 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1488 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨24, 600, 840, by decide, by decide, by decide, by decide, ⟨2200320, by decide⟩⟩
private theorem exists_1489 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1489 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨10, 125, 1344, by decide, by decide, by decide, by decide, ⟨735880, by decide⟩⟩
private theorem exists_1490 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1490 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨45, 130, 1270, by decide, by decide, by decide, by decide, ⟨783050, by decide⟩⟩
private theorem exists_1491 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1491 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 125, 1360, by decide, by decide, by decide, by decide, ⟨741340, by decide⟩⟩
private theorem exists_1492 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1492 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨22, 1430, 18, by decide, by decide, by decide, by decide, ⟨168608, by decide⟩⟩
private theorem exists_1493 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1493 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨13, 871, 596, by decide, by decide, by decide, by decide, ⟨2263612, by decide⟩⟩
private theorem exists_1494 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1494 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨1, 596, 896, by decide, by decide, by decide, by decide, ⟨2327728, by decide⟩⟩
private theorem exists_1495 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1495 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 105, 1380, by decide, by decide, by decide, by decide, ⟨632700, by decide⟩⟩
private theorem exists_1496 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1496 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨20, 1300, 156, by decide, by decide, by decide, by decide, ⟨890240, by decide⟩⟩
private theorem exists_1497 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1497 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 253, 1222, by decide, by decide, by decide, by decide, ⟨1349612, by decide⟩⟩
private theorem exists_1498 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1498 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 1442, 28, by decide, by decide, by decide, by decide, ⟨193648, by decide⟩⟩
private theorem exists_1499 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1499 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨25, 49, 1400, by decide, by decide, by decide, by decide, ⟨353500, by decide⟩⟩
private theorem exists_1500 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1500 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨24, 48, 1404, by decide, by decide, by decide, by decide, ⟨345312, by decide⟩⟩
private theorem exists_1501 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1501 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 957, 522, by decide, by decide, by decide, by decide, ⟨2178132, by decide⟩⟩
private theorem exists_1502 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1502 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 966, 522, by decide, by decide, by decide, by decide, ⟨2198238, by decide⟩⟩
private theorem exists_1503 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1503 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 981, 504, by decide, by decide, by decide, by decide, ⟨2155572, by decide⟩⟩
private theorem exists_1504 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1504 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨39, 1127, 299, by decide, by decide, by decide, by decide, ⟨1480648, by decide⟩⟩
private theorem exists_1505 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1505 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 1490, 5, by decide, by decide, by decide, by decide, ⟨44075, by decide⟩⟩
private theorem exists_1506 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1506 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨18, 60, 1410, by decide, by decide, by decide, by decide, ⟨393300, by decide⟩⟩
private theorem exists_1507 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1507 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 568, 923, by decide, by decide, by decide, by decide, ⟨2285632, by decide⟩⟩
private theorem exists_1508 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1508 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨52, 1196, 208, by decide, by decide, by decide, by decide, ⟨1114048, by decide⟩⟩
private theorem exists_1509 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1509 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 87, 1392, by decide, by decide, by decide, by decide, ⟨539748, by decide⟩⟩
private theorem exists_1510 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1510 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨25, 1415, 45, by decide, by decide, by decide, by decide, ⟨311600, by decide⟩⟩
private theorem exists_1511 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1511 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 974, 531, by decide, by decide, by decide, by decide, ⟨2254443, by decide⟩⟩
private theorem exists_1512 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1512 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 88, 1408, by decide, by decide, by decide, by decide, ⟨543488, by decide⟩⟩
private theorem exists_1513 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1513 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨17, 51, 1428, by decide, by decide, by decide, by decide, ⟨343332, by decide⟩⟩
private theorem exists_1514 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1514 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨27, 438, 1022, by decide, by decide, by decide, by decide, ⟨1957422, by decide⟩⟩
private theorem exists_1515 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1515 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 1002, 501, by decide, by decide, by decide, by decide, ⟨2188368, by decide⟩⟩
private theorem exists_1516 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1516 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨10, 44, 1452, by decide, by decide, by decide, by decide, ⟨289256, by decide⟩⟩
private theorem exists_1517 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1517 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨25, 207, 1260, by decide, by decide, by decide, by decide, ⟨1149660, by decide⟩⟩
private theorem exists_1518 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1518 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨27, 42, 1422, by decide, by decide, by decide, by decide, ⟨332478, by decide⟩⟩
private theorem exists_1519 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1519 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨25, 149, 1320, by decide, by decide, by decide, by decide, ⟨875660, by decide⟩⟩
private theorem exists_1520 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1520 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨12, 88, 1408, by decide, by decide, by decide, by decide, ⟨547712, by decide⟩⟩
private theorem exists_1521 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1521 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 750, 765, by decide, by decide, by decide, by decide, ⟨2500965, by decide⟩⟩
private theorem exists_1522 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1522 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 94, 1410, by decide, by decide, by decide, by decide, ⟨581766, by decide⟩⟩
private theorem exists_1523 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1523 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 46, 1449, by decide, by decide, by decide, by decide, ⟨310408, by decide⟩⟩
private theorem exists_1524 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1524 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 120, 1392, by decide, by decide, by decide, by decide, ⟨729504, by decide⟩⟩
private theorem exists_1525 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1525 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨23, 7, 1472, by decide, by decide, by decide, by decide, ⟨187772, by decide⟩⟩
private theorem exists_1526 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1526 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 522, 986, by decide, by decide, by decide, by decide, ⟨2244078, by decide⟩⟩
private theorem exists_1527 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1527 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨53, 1378, 43, by decide, by decide, by decide, by decide, ⟨390133, by decide⟩⟩
private theorem exists_1528 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1528 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨36, 1412, 44, by decide, by decide, by decide, by decide, ⟨338752, by decide⟩⟩
private theorem exists_1529 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1529 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 77, 1430, by decide, by decide, by decide, by decide, ⟨487388, by decide⟩⟩
private theorem exists_1530 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1530 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 132, 1386, by decide, by decide, by decide, by decide, ⟨798732, by decide⟩⟩
private theorem exists_1531 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1531 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 25, 1476, by decide, by decide, by decide, by decide, ⟨200220, by decide⟩⟩
private theorem exists_1532 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1532 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 28, 1496, by decide, by decide, by decide, by decide, ⟨185408, by decide⟩⟩
private theorem exists_1533 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1533 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 728, 797, by decide, by decide, by decide, by decide, ⟨2529188, by decide⟩⟩
private theorem exists_1534 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1534 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 668, 858, by decide, by decide, by decide, by decide, ⟨2498368, by decide⟩⟩
private theorem exists_1535 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1535 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨22, 715, 776, by decide, by decide, by decide, by decide, ⟨2421056, by decide⟩⟩
private theorem exists_1536 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1536 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨38, 358, 1102, by decide, by decide, by decide, by decide, ⟨1735232, by decide⟩⟩
private theorem exists_1537 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1537 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨53, 1219, 212, by decide, by decide, by decide, by decide, ⟨1157308, by decide⟩⟩
private theorem exists_1538 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1538 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 80, 1442, by decide, by decide, by decide, by decide, ⟨506672, by decide⟩⟩
private theorem exists_1539 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1539 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨27, 429, 1056, by decide, by decide, by decide, by decide, ⟨1981188, by decide⟩⟩
private theorem exists_1540 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1540 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨1, 769, 769, by decide, by decide, by decide, by decide, ⟨2577688, by decide⟩⟩
private theorem exists_1541 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1541 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨55, 210, 1221, by decide, by decide, by decide, by decide, ⟨1175625, by decide⟩⟩
private theorem exists_1542 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1542 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 1494, 36, by decide, by decide, by decide, by decide, ⟨237168, by decide⟩⟩
private theorem exists_1543 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1543 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 1253, 280, by decide, by decide, by decide, by decide, ⟨1529500, by decide⟩⟩
private theorem exists_1544 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1544 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨31, 490, 992, by decide, by decide, by decide, by decide, ⟨2126104, by decide⟩⟩
private theorem exists_1545 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1545 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 1393, 138, by decide, by decide, by decide, by decide, ⟨838852, by decide⟩⟩
private theorem exists_1546 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1546 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨18, 278, 1232, by decide, by decide, by decide, by decide, ⟨1497808, by decide⟩⟩
private theorem exists_1547 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1547 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 1365, 164, by decide, by decide, by decide, by decide, ⟨977052, by decide⟩⟩
private theorem exists_1548 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1548 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨17, 425, 1089, by decide, by decide, by decide, by decide, ⟨2020076, by decide⟩⟩
private theorem exists_1549 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1549 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨27, 103, 1392, by decide, by decide, by decide, by decide, ⟨657012, by decide⟩⟩
private theorem exists_1550 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1550 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 390, 1142, by decide, by decide, by decide, by decide, ⟨1942206, by decide⟩⟩
private theorem exists_1551 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1551 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 309, 1236, by decide, by decide, by decide, by decide, ⟨1664892, by decide⟩⟩
private theorem exists_1552 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1552 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨16, 32, 1488, by decide, by decide, by decide, by decide, ⟨243968, by decide⟩⟩
private theorem exists_1553 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1553 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨34, 924, 561, by decide, by decide, by decide, by decide, ⟨2265318, by decide⟩⟩
private theorem exists_1554 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1554 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨2, 446, 1104, by decide, by decide, by decide, by decide, ⟨2146288, by decide⟩⟩
private theorem exists_1555 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1555 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨30, 46, 1449, by decide, by decide, by decide, by decide, ⟨373152, by decide⟩⟩
private theorem exists_1556 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1556 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨28, 716, 784, by decide, by decide, by decide, by decide, ⟨2451008, by decide⟩⟩
private theorem exists_1557 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1557 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨18, 9, 1512, by decide, by decide, by decide, by decide, ⟨158112, by decide⟩⟩
private theorem exists_1558 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1558 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 23, 1517, by decide, by decide, by decide, by decide, ⟨168928, by decide⟩⟩
private theorem exists_1559 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1559 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨67, 169, 1256, by decide, by decide, by decide, by decide, ⟨1031252, by decide⟩⟩
private theorem exists_1560 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1560 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 824, 720, by decide, by decide, by decide, by decide, ⟨2586368, by decide⟩⟩
private theorem exists_1561 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1561 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 1287, 252, by decide, by decide, by decide, by decide, ⟨1414908, by decide⟩⟩
private theorem exists_1562 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1562 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨2, 164, 1394, by decide, by decide, by decide, by decide, ⟨996628, by decide⟩⟩
private theorem exists_1563 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1563 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨1, 1253, 308, by decide, by decide, by decide, by decide, ⟨1682212, by decide⟩⟩
private theorem exists_1564 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1564 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 37, 1517, by decide, by decide, by decide, by decide, ⟨248048, by decide⟩⟩
private theorem exists_1565 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1565 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨57, 1014, 437, by decide, by decide, by decide, by decide, ⟨1949913, by decide⟩⟩
private theorem exists_1566 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1566 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨2, 2, 1560, by decide, by decide, by decide, by decide, ⟨21616, by decide⟩⟩
private theorem exists_1567 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1567 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 475, 1064, by decide, by decide, by decide, by decide, ⟨2204608, by decide⟩⟩
private theorem exists_1568 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1568 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨18, 60, 1472, by decide, by decide, by decide, by decide, ⟨410592, by decide⟩⟩
private theorem exists_1569 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1569 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 846, 705, by decide, by decide, by decide, by decide, ⟨2600181, by decide⟩⟩
private theorem exists_1570 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1570 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨27, 1494, 22, by decide, by decide, by decide, by decide, ⟨215802, by decide⟩⟩
private theorem exists_1571 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1571 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨38, 70, 1425, by decide, by decide, by decide, by decide, ⟨523640, by decide⟩⟩
private theorem exists_1572 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1572 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨22, 1484, 44, by decide, by decide, by decide, by decide, ⟨313192, by decide⟩⟩
private theorem exists_1573 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1573 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 719, 840, by decide, by decide, by decide, by decide, ⟨2632868, by decide⟩⟩
private theorem exists_1574 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1574 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 600, 944, by decide, by decide, by decide, by decide, ⟨2470320, by decide⟩⟩
private theorem exists_1575 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1575 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨1, 1079, 494, by decide, by decide, by decide, by decide, ⟨2323412, by decide⟩⟩
private theorem exists_1576 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1576 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨52, 104, 1368, by decide, by decide, by decide, by decide, ⟨729248, by decide⟩⟩
private theorem exists_1577 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1577 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨34, 4, 1505, by decide, by decide, by decide, by decide, ⟨276806, by decide⟩⟩
private theorem exists_1578 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1578 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨21, 1470, 66, by decide, by decide, by decide, by decide, ⟨440622, by decide⟩⟩
private theorem exists_1579 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1579 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 1367, 200, by decide, by decide, by decide, by decide, ⟨1192192, by decide⟩⟩
private theorem exists_1580 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1580 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨10, 1380, 180, by decide, by decide, by decide, by decide, ⟨1084200, by decide⟩⟩
private theorem exists_1581 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1581 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨25, 1391, 140, by decide, by decide, by decide, by decide, ⟨860380, by decide⟩⟩
private theorem exists_1582 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1582 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 1500, 72, by decide, by decide, by decide, by decide, ⟨471720, by decide⟩⟩
private theorem exists_1583 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1583 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨13, 1206, 351, by decide, by decide, by decide, by decide, ⟨1846377, by decide⟩⟩
private theorem exists_1584 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1584 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨24, 1448, 88, by decide, by decide, by decide, by decide, ⟨572672, by decide⟩⟩
private theorem exists_1585 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1585 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 939, 616, by decide, by decide, by decide, by decide, ⟨2522412, by decide⟩⟩
private theorem exists_1586 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1586 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨13, 104, 1456, by decide, by decide, by decide, by decide, ⟨667888, by decide⟩⟩
private theorem exists_1587 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1587 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨51, 25, 1460, by decide, by decide, by decide, by decide, ⟨431420, by decide⟩⟩
private theorem exists_1588 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1588 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 196, 1376, by decide, by decide, by decide, by decide, ⟨1177088, by decide⟩⟩
private theorem exists_1589 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1589 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨55, 187, 1292, by decide, by decide, by decide, by decide, ⟨1121252, by decide⟩⟩
private theorem exists_1590 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1590 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨24, 1446, 96, by decide, by decide, by decide, by decide, ⟨620928, by decide⟩⟩
private theorem exists_1591 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1591 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨43, 301, 1204, by decide, by decide, by decide, by decide, ⟨1604932, by decide⟩⟩
private theorem exists_1592 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1592 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨24, 1112, 432, by decide, by decide, by decide, by decide, ⟨2097408, by decide⟩⟩
private theorem exists_1593 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1593 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨10, 1133, 440, by decide, by decide, by decide, by decide, ⟨2173600, by decide⟩⟩
private theorem exists_1594 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1594 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨35, 28, 1496, by decide, by decide, by decide, by decide, ⟨335944, by decide⟩⟩
private theorem exists_1595 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1595 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 1265, 308, by decide, by decide, by decide, by decide, ⟨1699324, by decide⟩⟩
private theorem exists_1596 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1596 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 53, 1537, by decide, by decide, by decide, by decide, ⟨355948, by decide⟩⟩
private theorem exists_1597 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1597 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 1443, 148, by decide, by decide, by decide, by decide, ⟨931068, by decide⟩⟩
private theorem exists_1598 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1598 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 472, 1118, by decide, by decide, by decide, by decide, ⟨2300312, by decide⟩⟩
private theorem exists_1599 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1599 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨12, 980, 595, by decide, by decide, by decide, by decide, ⟨2542400, by decide⟩⟩
private theorem exists_1600 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1600 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨75, 725, 725, by decide, by decide, by decide, by decide, ⟨2320000, by decide⟩⟩

private theorem block_1451_1475 (n : ℕ) (hlo : 1451 ≤ n) (hhi : n ≤ 1475) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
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
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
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
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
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
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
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
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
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
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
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
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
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

def H1 : Prop := ∀ n : ℕ, 1450 < n → n ≤ 1600 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2)

def H2 : Prop := ∀ n : ℕ, 1600 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1451 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a343897_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1600
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a343897_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
