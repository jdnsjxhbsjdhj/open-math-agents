import OMAReductions.R_oeis_a353313_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a353313.R1.H3.R1.H2.R1.H2.R1 at n = 1556 (cases in [1407, 1556]). -/

namespace OMA.R_oeis_a353313_R1_H3_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_1407 (hr : 1407 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1407 ∧ step^[p] (step^[t] 1407) = step^[t] 1407 :=
  absurd hr (by decide)
private theorem exists_1408 (hr : 1408 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1408 ∧ step^[p] (step^[t] 1408) = step^[t] 1408 :=
  absurd hr (by decide)
private theorem exists_1409 (hr : 1409 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1409 ∧ step^[p] (step^[t] 1409) = step^[t] 1409 :=
  absurd hr (by decide)
private theorem exists_1410 (hr : 1410 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1410 ∧ step^[p] (step^[t] 1410) = step^[t] 1410 :=
  absurd hr (by decide)
private theorem exists_1411 (hr : 1411 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1411 ∧ step^[p] (step^[t] 1411) = step^[t] 1411 :=
  absurd hr (by decide)
private theorem exists_1412 (hr : 1412 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1412 ∧ step^[p] (step^[t] 1412) = step^[t] 1412 :=
  absurd hr (by decide)
private theorem exists_1413 (hr : 1413 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1413 ∧ step^[p] (step^[t] 1413) = step^[t] 1413 :=
  absurd hr (by decide)
private theorem exists_1414 (hr : 1414 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1414 ∧ step^[p] (step^[t] 1414) = step^[t] 1414 :=
  absurd hr (by decide)
private theorem exists_1415 (hr : 1415 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1415 ∧ step^[p] (step^[t] 1415) = step^[t] 1415 :=
  absurd hr (by decide)
private theorem exists_1416 (hr : 1416 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1416 ∧ step^[p] (step^[t] 1416) = step^[t] 1416 :=
  absurd hr (by decide)
private theorem exists_1417 (hr : 1417 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1417 ∧ step^[p] (step^[t] 1417) = step^[t] 1417 :=
  absurd hr (by decide)
private theorem exists_1418 (hr : 1418 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1418 ∧ step^[p] (step^[t] 1418) = step^[t] 1418 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1418 = 968) (by decide : step^[15] 968 = 16558)) (step_trans (by decide : step^[15] 16558 = 281810) (by decide : step^[15] 281810 = 191800))) (step_trans (step_trans (by decide : step^[15] 191800 = 652709) (by decide : step^[15] 652709 = 444235)) (step_trans (by decide : step^[15] 444235 = 302419) (by decide : step^[15] 302419 = 25728044)))) (step_trans (step_trans (step_trans (by decide : step^[15] 25728044 = 437751950) (by decide : step^[15] 437751950 = 59585325)) (step_trans (by decide : step^[15] 59585325 = 40552809) (by decide : step^[15] 40552809 = 5520034))) (step_trans (step_trans (by decide : step^[15] 5520034 = 93921200) (by decide : step^[15] 93921200 = 12784269)) (step_trans (by decide : step^[15] 12784269 = 13923) (by decide : step^[15] 13923 = 1934))))) (step_trans (by decide : step^[15] 1934 = 58) (by decide : step^[6] 58 = 60))) (by decide : step^[3] 60 = 60)
private theorem exists_1419 (hr : 1419 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1419 ∧ step^[p] (step^[t] 1419) = step^[t] 1419 :=
  absurd hr (by decide)
private theorem exists_1420 (hr : 1420 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1420 ∧ step^[p] (step^[t] 1420) = step^[t] 1420 :=
  absurd hr (by decide)
private theorem exists_1421 (hr : 1421 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1421 ∧ step^[p] (step^[t] 1421) = step^[t] 1421 :=
  absurd hr (by decide)
private theorem exists_1422 (hr : 1422 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1422 ∧ step^[p] (step^[t] 1422) = step^[t] 1422 :=
  absurd hr (by decide)
private theorem exists_1423 (hr : 1423 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1423 ∧ step^[p] (step^[t] 1423) = step^[t] 1423 :=
  absurd hr (by decide)
private theorem exists_1424 (hr : 1424 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1424 ∧ step^[p] (step^[t] 1424) = step^[t] 1424 :=
  absurd hr (by decide)
private theorem exists_1425 (hr : 1425 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1425 ∧ step^[p] (step^[t] 1425) = step^[t] 1425 :=
  absurd hr (by decide)
private theorem exists_1426 (hr : 1426 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1426 ∧ step^[p] (step^[t] 1426) = step^[t] 1426 :=
  absurd hr (by decide)
private theorem exists_1427 (hr : 1427 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1427 ∧ step^[p] (step^[t] 1427) = step^[t] 1427 :=
  absurd hr (by decide)
private theorem exists_1428 (hr : 1428 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1428 ∧ step^[p] (step^[t] 1428) = step^[t] 1428 :=
  absurd hr (by decide)
private theorem exists_1429 (hr : 1429 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1429 ∧ step^[p] (step^[t] 1429) = step^[t] 1429 :=
  absurd hr (by decide)
private theorem exists_1430 (hr : 1430 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1430 ∧ step^[p] (step^[t] 1430) = step^[t] 1430 :=
  absurd hr (by decide)
private theorem exists_1431 (hr : 1431 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1431 ∧ step^[p] (step^[t] 1431) = step^[t] 1431 :=
  absurd hr (by decide)
private theorem exists_1432 (hr : 1432 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1432 ∧ step^[p] (step^[t] 1432) = step^[t] 1432 :=
  absurd hr (by decide)
private theorem exists_1433 (hr : 1433 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1433 ∧ step^[p] (step^[t] 1433) = step^[t] 1433 :=
  absurd hr (by decide)
private theorem exists_1434 (hr : 1434 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1434 ∧ step^[p] (step^[t] 1434) = step^[t] 1434 :=
  absurd hr (by decide)
private theorem exists_1435 (hr : 1435 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1435 ∧ step^[p] (step^[t] 1435) = step^[t] 1435 :=
  absurd hr (by decide)
private theorem exists_1436 (hr : 1436 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1436 ∧ step^[p] (step^[t] 1436) = step^[t] 1436 :=
  absurd hr (by decide)
private theorem exists_1437 (hr : 1437 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1437 ∧ step^[p] (step^[t] 1437) = step^[t] 1437 :=
  absurd hr (by decide)
private theorem exists_1438 (hr : 1438 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1438 ∧ step^[p] (step^[t] 1438) = step^[t] 1438 :=
  absurd hr (by decide)
private theorem exists_1439 (hr : 1439 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1439 ∧ step^[p] (step^[t] 1439) = step^[t] 1439 :=
  absurd hr (by decide)
private theorem exists_1440 (hr : 1440 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1440 ∧ step^[p] (step^[t] 1440) = step^[t] 1440 :=
  absurd hr (by decide)
private theorem exists_1441 (hr : 1441 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1441 ∧ step^[p] (step^[t] 1441) = step^[t] 1441 :=
  absurd hr (by decide)
private theorem exists_1442 (hr : 1442 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1442 ∧ step^[p] (step^[t] 1442) = step^[t] 1442 :=
  absurd hr (by decide)
private theorem exists_1443 (hr : 1443 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1443 ∧ step^[p] (step^[t] 1443) = step^[t] 1443 :=
  absurd hr (by decide)
private theorem exists_1444 (hr : 1444 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1444 ∧ step^[p] (step^[t] 1444) = step^[t] 1444 :=
  absurd hr (by decide)
private theorem exists_1445 (hr : 1445 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1445 ∧ step^[p] (step^[t] 1445) = step^[t] 1445 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1445 = 999) (by decide : step^[15] 999 = 35)) (by decide : step^[1] 35 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_1446 (hr : 1446 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1446 ∧ step^[p] (step^[t] 1446) = step^[t] 1446 :=
  absurd hr (by decide)
private theorem exists_1447 (hr : 1447 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1447 ∧ step^[p] (step^[t] 1447) = step^[t] 1447 :=
  absurd hr (by decide)
private theorem exists_1448 (hr : 1448 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1448 ∧ step^[p] (step^[t] 1448) = step^[t] 1448 :=
  absurd hr (by decide)
private theorem exists_1449 (hr : 1449 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1449 ∧ step^[p] (step^[t] 1449) = step^[t] 1449 :=
  absurd hr (by decide)
private theorem exists_1450 (hr : 1450 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1450 ∧ step^[p] (step^[t] 1450) = step^[t] 1450 :=
  absurd hr (by decide)
private theorem exists_1451 (hr : 1451 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1451 ∧ step^[p] (step^[t] 1451) = step^[t] 1451 :=
  absurd hr (by decide)
private theorem exists_1452 (hr : 1452 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1452 ∧ step^[p] (step^[t] 1452) = step^[t] 1452 :=
  absurd hr (by decide)
private theorem exists_1453 (hr : 1453 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1453 ∧ step^[p] (step^[t] 1453) = step^[t] 1453 :=
  absurd hr (by decide)
private theorem exists_1454 (hr : 1454 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1454 ∧ step^[p] (step^[t] 1454) = step^[t] 1454 :=
  absurd hr (by decide)
private theorem exists_1455 (hr : 1455 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1455 ∧ step^[p] (step^[t] 1455) = step^[t] 1455 :=
  absurd hr (by decide)
private theorem exists_1456 (hr : 1456 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1456 ∧ step^[p] (step^[t] 1456) = step^[t] 1456 :=
  absurd hr (by decide)
private theorem exists_1457 (hr : 1457 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1457 ∧ step^[p] (step^[t] 1457) = step^[t] 1457 :=
  absurd hr (by decide)
private theorem exists_1458 (hr : 1458 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1458 ∧ step^[p] (step^[t] 1458) = step^[t] 1458 :=
  absurd hr (by decide)
private theorem exists_1459 (hr : 1459 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1459 ∧ step^[p] (step^[t] 1459) = step^[t] 1459 :=
  absurd hr (by decide)
private theorem exists_1460 (hr : 1460 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1460 ∧ step^[p] (step^[t] 1460) = step^[t] 1460 :=
  absurd hr (by decide)
private theorem exists_1461 (hr : 1461 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1461 ∧ step^[p] (step^[t] 1461) = step^[t] 1461 :=
  absurd hr (by decide)
private theorem exists_1462 (hr : 1462 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1462 ∧ step^[p] (step^[t] 1462) = step^[t] 1462 :=
  absurd hr (by decide)
private theorem exists_1463 (hr : 1463 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1463 ∧ step^[p] (step^[t] 1463) = step^[t] 1463 :=
  absurd hr (by decide)
private theorem exists_1464 (hr : 1464 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1464 ∧ step^[p] (step^[t] 1464) = step^[t] 1464 :=
  absurd hr (by decide)
private theorem exists_1465 (hr : 1465 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1465 ∧ step^[p] (step^[t] 1465) = step^[t] 1465 :=
  absurd hr (by decide)
private theorem exists_1466 (hr : 1466 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1466 ∧ step^[p] (step^[t] 1466) = step^[t] 1466 :=
  absurd hr (by decide)
private theorem exists_1467 (hr : 1467 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1467 ∧ step^[p] (step^[t] 1467) = step^[t] 1467 :=
  absurd hr (by decide)
private theorem exists_1468 (hr : 1468 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1468 ∧ step^[p] (step^[t] 1468) = step^[t] 1468 :=
  absurd hr (by decide)
private theorem exists_1469 (hr : 1469 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1469 ∧ step^[p] (step^[t] 1469) = step^[t] 1469 :=
  absurd hr (by decide)
private theorem exists_1470 (hr : 1470 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1470 ∧ step^[p] (step^[t] 1470) = step^[t] 1470 :=
  absurd hr (by decide)
private theorem exists_1471 (hr : 1471 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1471 ∧ step^[p] (step^[t] 1471) = step^[t] 1471 :=
  absurd hr (by decide)
private theorem exists_1472 (hr : 1472 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1472 ∧ step^[p] (step^[t] 1472) = step^[t] 1472 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1472 = 5025) (by decide : step^[15] 5025 = 694)) (step_trans (by decide : step^[15] 694 = 103) (by decide : step^[8] 103 = 60))) (by decide : step^[3] 60 = 60)
private theorem exists_1473 (hr : 1473 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1473 ∧ step^[p] (step^[t] 1473) = step^[t] 1473 :=
  absurd hr (by decide)
private theorem exists_1474 (hr : 1474 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1474 ∧ step^[p] (step^[t] 1474) = step^[t] 1474 :=
  absurd hr (by decide)
private theorem exists_1475 (hr : 1475 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1475 ∧ step^[p] (step^[t] 1475) = step^[t] 1475 :=
  absurd hr (by decide)
private theorem exists_1476 (hr : 1476 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1476 ∧ step^[p] (step^[t] 1476) = step^[t] 1476 :=
  absurd hr (by decide)
private theorem exists_1477 (hr : 1477 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1477 ∧ step^[p] (step^[t] 1477) = step^[t] 1477 :=
  absurd hr (by decide)
private theorem exists_1478 (hr : 1478 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1478 ∧ step^[p] (step^[t] 1478) = step^[t] 1478 :=
  absurd hr (by decide)
private theorem exists_1479 (hr : 1479 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1479 ∧ step^[p] (step^[t] 1479) = step^[t] 1479 :=
  absurd hr (by decide)
private theorem exists_1480 (hr : 1480 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1480 ∧ step^[p] (step^[t] 1480) = step^[t] 1480 :=
  absurd hr (by decide)
private theorem exists_1481 (hr : 1481 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1481 ∧ step^[p] (step^[t] 1481) = step^[t] 1481 :=
  absurd hr (by decide)
private theorem exists_1482 (hr : 1482 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1482 ∧ step^[p] (step^[t] 1482) = step^[t] 1482 :=
  absurd hr (by decide)
private theorem exists_1483 (hr : 1483 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1483 ∧ step^[p] (step^[t] 1483) = step^[t] 1483 :=
  absurd hr (by decide)
private theorem exists_1484 (hr : 1484 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1484 ∧ step^[p] (step^[t] 1484) = step^[t] 1484 :=
  absurd hr (by decide)
private theorem exists_1485 (hr : 1485 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1485 ∧ step^[p] (step^[t] 1485) = step^[t] 1485 :=
  absurd hr (by decide)
private theorem exists_1486 (hr : 1486 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1486 ∧ step^[p] (step^[t] 1486) = step^[t] 1486 :=
  absurd hr (by decide)
private theorem exists_1487 (hr : 1487 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1487 ∧ step^[p] (step^[t] 1487) = step^[t] 1487 :=
  absurd hr (by decide)
private theorem exists_1488 (hr : 1488 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1488 ∧ step^[p] (step^[t] 1488) = step^[t] 1488 :=
  absurd hr (by decide)
private theorem exists_1489 (hr : 1489 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1489 ∧ step^[p] (step^[t] 1489) = step^[t] 1489 :=
  absurd hr (by decide)
private theorem exists_1490 (hr : 1490 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1490 ∧ step^[p] (step^[t] 1490) = step^[t] 1490 :=
  absurd hr (by decide)
private theorem exists_1491 (hr : 1491 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1491 ∧ step^[p] (step^[t] 1491) = step^[t] 1491 :=
  absurd hr (by decide)
private theorem exists_1492 (hr : 1492 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1492 ∧ step^[p] (step^[t] 1492) = step^[t] 1492 :=
  absurd hr (by decide)
private theorem exists_1493 (hr : 1493 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1493 ∧ step^[p] (step^[t] 1493) = step^[t] 1493 :=
  absurd hr (by decide)
private theorem exists_1494 (hr : 1494 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1494 ∧ step^[p] (step^[t] 1494) = step^[t] 1494 :=
  absurd hr (by decide)
private theorem exists_1495 (hr : 1495 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1495 ∧ step^[p] (step^[t] 1495) = step^[t] 1495 :=
  absurd hr (by decide)
private theorem exists_1496 (hr : 1496 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1496 ∧ step^[p] (step^[t] 1496) = step^[t] 1496 :=
  absurd hr (by decide)
private theorem exists_1497 (hr : 1497 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1497 ∧ step^[p] (step^[t] 1497) = step^[t] 1497 :=
  absurd hr (by decide)
private theorem exists_1498 (hr : 1498 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1498 ∧ step^[p] (step^[t] 1498) = step^[t] 1498 :=
  absurd hr (by decide)
private theorem exists_1499 (hr : 1499 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1499 ∧ step^[p] (step^[t] 1499) = step^[t] 1499 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1499 = 127784) (by decide : step^[15] 127784 = 434895)) (step_trans (by decide : step^[15] 434895 = 1479960) (by decide : step^[15] 1479960 = 1007270))) (step_trans (step_trans (by decide : step^[15] 1007270 = 27422) (by decide : step^[15] 27422 = 466700)) (step_trans (by decide : step^[15] 466700 = 39703775) (by decide : step^[15] 39703775 = 3377715684)))) (step_trans (step_trans (step_trans (by decide : step^[15] 3377715684 = 18390535) (by decide : step^[15] 18390535 = 2503260)) (step_trans (by decide : step^[15] 2503260 = 8518575) (by decide : step^[15] 8518575 = 5797605))) (step_trans (step_trans (by decide : step^[15] 5797605 = 3945765) (by decide : step^[15] 3945765 = 860)) (step_trans (by decide : step^[15] 860 = 598) (by decide : step^[15] 598 = 20))))) (by decide : step^[2] 20 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_1500 (hr : 1500 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1500 ∧ step^[p] (step^[t] 1500) = step^[t] 1500 :=
  absurd hr (by decide)
private theorem exists_1501 (hr : 1501 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1501 ∧ step^[p] (step^[t] 1501) = step^[t] 1501 :=
  absurd hr (by decide)
private theorem exists_1502 (hr : 1502 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1502 ∧ step^[p] (step^[t] 1502) = step^[t] 1502 :=
  absurd hr (by decide)
private theorem exists_1503 (hr : 1503 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1503 ∧ step^[p] (step^[t] 1503) = step^[t] 1503 :=
  absurd hr (by decide)
private theorem exists_1504 (hr : 1504 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1504 ∧ step^[p] (step^[t] 1504) = step^[t] 1504 :=
  absurd hr (by decide)
private theorem exists_1505 (hr : 1505 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1505 ∧ step^[p] (step^[t] 1505) = step^[t] 1505 :=
  absurd hr (by decide)
private theorem exists_1506 (hr : 1506 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1506 ∧ step^[p] (step^[t] 1506) = step^[t] 1506 :=
  absurd hr (by decide)
private theorem exists_1507 (hr : 1507 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1507 ∧ step^[p] (step^[t] 1507) = step^[t] 1507 :=
  absurd hr (by decide)
private theorem exists_1508 (hr : 1508 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1508 ∧ step^[p] (step^[t] 1508) = step^[t] 1508 :=
  absurd hr (by decide)
private theorem exists_1509 (hr : 1509 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1509 ∧ step^[p] (step^[t] 1509) = step^[t] 1509 :=
  absurd hr (by decide)
private theorem exists_1510 (hr : 1510 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1510 ∧ step^[p] (step^[t] 1510) = step^[t] 1510 :=
  absurd hr (by decide)
private theorem exists_1511 (hr : 1511 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1511 ∧ step^[p] (step^[t] 1511) = step^[t] 1511 :=
  absurd hr (by decide)
private theorem exists_1512 (hr : 1512 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1512 ∧ step^[p] (step^[t] 1512) = step^[t] 1512 :=
  absurd hr (by decide)
private theorem exists_1513 (hr : 1513 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1513 ∧ step^[p] (step^[t] 1513) = step^[t] 1513 :=
  absurd hr (by decide)
private theorem exists_1514 (hr : 1514 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1514 ∧ step^[p] (step^[t] 1514) = step^[t] 1514 :=
  absurd hr (by decide)
private theorem exists_1515 (hr : 1515 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1515 ∧ step^[p] (step^[t] 1515) = step^[t] 1515 :=
  absurd hr (by decide)
private theorem exists_1516 (hr : 1516 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1516 ∧ step^[p] (step^[t] 1516) = step^[t] 1516 :=
  absurd hr (by decide)
private theorem exists_1517 (hr : 1517 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1517 ∧ step^[p] (step^[t] 1517) = step^[t] 1517 :=
  absurd hr (by decide)
private theorem exists_1518 (hr : 1518 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1518 ∧ step^[p] (step^[t] 1518) = step^[t] 1518 :=
  absurd hr (by decide)
private theorem exists_1519 (hr : 1519 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1519 ∧ step^[p] (step^[t] 1519) = step^[t] 1519 :=
  absurd hr (by decide)
private theorem exists_1520 (hr : 1520 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1520 ∧ step^[p] (step^[t] 1520) = step^[t] 1520 :=
  absurd hr (by decide)
private theorem exists_1521 (hr : 1521 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1521 ∧ step^[p] (step^[t] 1521) = step^[t] 1521 :=
  absurd hr (by decide)
private theorem exists_1522 (hr : 1522 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1522 ∧ step^[p] (step^[t] 1522) = step^[t] 1522 :=
  absurd hr (by decide)
private theorem exists_1523 (hr : 1523 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1523 ∧ step^[p] (step^[t] 1523) = step^[t] 1523 :=
  absurd hr (by decide)
private theorem exists_1524 (hr : 1524 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1524 ∧ step^[p] (step^[t] 1524) = step^[t] 1524 :=
  absurd hr (by decide)
private theorem exists_1525 (hr : 1525 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1525 ∧ step^[p] (step^[t] 1525) = step^[t] 1525 :=
  absurd hr (by decide)
private theorem exists_1526 (hr : 1526 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1526 ∧ step^[p] (step^[t] 1526) = step^[t] 1526 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1526 = 650560) (by decide : step^[15] 650560 = 442784)) (step_trans (by decide : step^[15] 442784 = 7533840) (by decide : step^[15] 7533840 = 128185320))) (step_trans (step_trans (by decide : step^[15] 128185320 = 17448169) (by decide : step^[15] 17448169 = 3800)) (step_trans (by decide : step^[15] 3800 = 12951) (by decide : step^[15] 12951 = 1794)))) (step_trans (by decide : step^[15] 1794 = 11) (by decide : step^[3] 11 = 60))) (by decide : step^[3] 60 = 60)
private theorem exists_1527 (hr : 1527 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1527 ∧ step^[p] (step^[t] 1527) = step^[t] 1527 :=
  absurd hr (by decide)
private theorem exists_1528 (hr : 1528 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1528 ∧ step^[p] (step^[t] 1528) = step^[t] 1528 :=
  absurd hr (by decide)
private theorem exists_1529 (hr : 1529 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1529 ∧ step^[p] (step^[t] 1529) = step^[t] 1529 :=
  absurd hr (by decide)
private theorem exists_1530 (hr : 1530 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1530 ∧ step^[p] (step^[t] 1530) = step^[t] 1530 :=
  absurd hr (by decide)
private theorem exists_1531 (hr : 1531 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1531 ∧ step^[p] (step^[t] 1531) = step^[t] 1531 :=
  absurd hr (by decide)
private theorem exists_1532 (hr : 1532 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1532 ∧ step^[p] (step^[t] 1532) = step^[t] 1532 :=
  absurd hr (by decide)
private theorem exists_1533 (hr : 1533 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1533 ∧ step^[p] (step^[t] 1533) = step^[t] 1533 :=
  absurd hr (by decide)
private theorem exists_1534 (hr : 1534 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1534 ∧ step^[p] (step^[t] 1534) = step^[t] 1534 :=
  absurd hr (by decide)
private theorem exists_1535 (hr : 1535 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1535 ∧ step^[p] (step^[t] 1535) = step^[t] 1535 :=
  absurd hr (by decide)
private theorem exists_1536 (hr : 1536 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1536 ∧ step^[p] (step^[t] 1536) = step^[t] 1536 :=
  absurd hr (by decide)
private theorem exists_1537 (hr : 1537 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1537 ∧ step^[p] (step^[t] 1537) = step^[t] 1537 :=
  absurd hr (by decide)
private theorem exists_1538 (hr : 1538 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1538 ∧ step^[p] (step^[t] 1538) = step^[t] 1538 :=
  absurd hr (by decide)
private theorem exists_1539 (hr : 1539 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1539 ∧ step^[p] (step^[t] 1539) = step^[t] 1539 :=
  absurd hr (by decide)
private theorem exists_1540 (hr : 1540 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1540 ∧ step^[p] (step^[t] 1540) = step^[t] 1540 :=
  absurd hr (by decide)
private theorem exists_1541 (hr : 1541 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1541 ∧ step^[p] (step^[t] 1541) = step^[t] 1541 :=
  absurd hr (by decide)
private theorem exists_1542 (hr : 1542 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1542 ∧ step^[p] (step^[t] 1542) = step^[t] 1542 :=
  absurd hr (by decide)
private theorem exists_1543 (hr : 1543 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1543 ∧ step^[p] (step^[t] 1543) = step^[t] 1543 :=
  absurd hr (by decide)
private theorem exists_1544 (hr : 1544 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1544 ∧ step^[p] (step^[t] 1544) = step^[t] 1544 :=
  absurd hr (by decide)
private theorem exists_1545 (hr : 1545 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1545 ∧ step^[p] (step^[t] 1545) = step^[t] 1545 :=
  absurd hr (by decide)
private theorem exists_1546 (hr : 1546 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1546 ∧ step^[p] (step^[t] 1546) = step^[t] 1546 :=
  absurd hr (by decide)
private theorem exists_1547 (hr : 1547 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1547 ∧ step^[p] (step^[t] 1547) = step^[t] 1547 :=
  absurd hr (by decide)
private theorem exists_1548 (hr : 1548 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1548 ∧ step^[p] (step^[t] 1548) = step^[t] 1548 :=
  absurd hr (by decide)
private theorem exists_1549 (hr : 1549 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1549 ∧ step^[p] (step^[t] 1549) = step^[t] 1549 :=
  absurd hr (by decide)
private theorem exists_1550 (hr : 1550 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1550 ∧ step^[p] (step^[t] 1550) = step^[t] 1550 :=
  absurd hr (by decide)
private theorem exists_1551 (hr : 1551 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1551 ∧ step^[p] (step^[t] 1551) = step^[t] 1551 :=
  absurd hr (by decide)
private theorem exists_1552 (hr : 1552 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1552 ∧ step^[p] (step^[t] 1552) = step^[t] 1552 :=
  absurd hr (by decide)
private theorem exists_1553 (hr : 1553 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1553 ∧ step^[p] (step^[t] 1553) = step^[t] 1553 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1553 = 1075) (by decide : step^[15] 1075 = 33)) (by decide : step^[4] 33 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_1554 (hr : 1554 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1554 ∧ step^[p] (step^[t] 1554) = step^[t] 1554 :=
  absurd hr (by decide)
private theorem exists_1555 (hr : 1555 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1555 ∧ step^[p] (step^[t] 1555) = step^[t] 1555 :=
  absurd hr (by decide)
private theorem exists_1556 (hr : 1556 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1556 ∧ step^[p] (step^[t] 1556) = step^[t] 1556 :=
  absurd hr (by decide)

private theorem block_1407_1431 (n : ℕ) (hlo : 1407 ≤ n) (hhi : n ≤ 1431) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1426 h0
  · exact exists_1427 h0
  · exact exists_1428 h0
  · exact exists_1429 h0
  · exact exists_1430 h0
  · exact exists_1431 h0
private theorem block_1432_1456 (n : ℕ) (hlo : 1432 ≤ n) (hhi : n ≤ 1456) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1451 h0
  · exact exists_1452 h0
  · exact exists_1453 h0
  · exact exists_1454 h0
  · exact exists_1455 h0
  · exact exists_1456 h0
private theorem block_1457_1481 (n : ℕ) (hlo : 1457 ≤ n) (hhi : n ≤ 1481) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1476 h0
  · exact exists_1477 h0
  · exact exists_1478 h0
  · exact exists_1479 h0
  · exact exists_1480 h0
  · exact exists_1481 h0
private theorem block_1482_1506 (n : ℕ) (hlo : 1482 ≤ n) (hhi : n ≤ 1506) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1501 h0
  · exact exists_1502 h0
  · exact exists_1503 h0
  · exact exists_1504 h0
  · exact exists_1505 h0
  · exact exists_1506 h0
private theorem block_1507_1531 (n : ℕ) (hlo : 1507 ≤ n) (hhi : n ≤ 1531) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1507 h0
  · exact exists_1508 h0
  · exact exists_1509 h0
  · exact exists_1510 h0
  · exact exists_1511 h0
  · exact exists_1512 h0
  · exact exists_1513 h0
  · exact exists_1514 h0
  · exact exists_1515 h0
  · exact exists_1516 h0
  · exact exists_1517 h0
  · exact exists_1518 h0
  · exact exists_1519 h0
  · exact exists_1520 h0
  · exact exists_1521 h0
  · exact exists_1522 h0
  · exact exists_1523 h0
  · exact exists_1524 h0
  · exact exists_1525 h0
  · exact exists_1526 h0
  · exact exists_1527 h0
  · exact exists_1528 h0
  · exact exists_1529 h0
  · exact exists_1530 h0
  · exact exists_1531 h0
private theorem block_1532_1556 (n : ℕ) (hlo : 1532 ≤ n) (hhi : n ≤ 1556) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1532 h0
  · exact exists_1533 h0
  · exact exists_1534 h0
  · exact exists_1535 h0
  · exact exists_1536 h0
  · exact exists_1537 h0
  · exact exists_1538 h0
  · exact exists_1539 h0
  · exact exists_1540 h0
  · exact exists_1541 h0
  · exact exists_1542 h0
  · exact exists_1543 h0
  · exact exists_1544 h0
  · exact exists_1545 h0
  · exact exists_1546 h0
  · exact exists_1547 h0
  · exact exists_1548 h0
  · exact exists_1549 h0
  · exact exists_1550 h0
  · exact exists_1551 h0
  · exact exists_1552 h0
  · exact exists_1553 h0
  · exact exists_1554 h0
  · exact exists_1555 h0
  · exact exists_1556 h0

private theorem of_range (n : ℕ) (hlo : 1407 ≤ n) (hN : n ≤ 1556) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  rcases Nat.lt_or_ge n 1432 with h1432 | h1432
  · exact block_1407_1431 n hlo (Nat.lt_succ_iff.mp h1432) h0
  rcases Nat.lt_or_ge n 1457 with h1457 | h1457
  · exact block_1432_1456 n h1432 (Nat.lt_succ_iff.mp h1457) h0
  rcases Nat.lt_or_ge n 1482 with h1482 | h1482
  · exact block_1457_1481 n h1457 (Nat.lt_succ_iff.mp h1482) h0
  rcases Nat.lt_or_ge n 1507 with h1507 | h1507
  · exact block_1482_1506 n h1482 (Nat.lt_succ_iff.mp h1507) h0
  rcases Nat.lt_or_ge n 1532 with h1532 | h1532
  · exact block_1507_1531 n h1507 (Nat.lt_succ_iff.mp h1532) h0
  exact block_1532_1556 n h1532 hN h0

def H1 : Prop := ∀ n : ℕ, 1406 < n → n ≤ 1556 → n % 27 = 14 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop := ∀ n : ℕ, 1556 < n → n % 27 = 14 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1407 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1556
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a353313_R1_H3_R1_H2_R1_H2_R1_H2_R1
