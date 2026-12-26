import OMAReductions.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R1.H2.R1.H2.R1.H2.R1 at n = 1600 (cases in [1451, 1600]). -/

namespace OMA.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_1451 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1451) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2902 = 64) (by decide : step^[15] 64 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1452 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1452) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2904 = 32) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1453 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1453) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2906 = 130) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1454 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1454) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2908 = 778) (by decide : step^[15] 778 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1455 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1455) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2910 = 129) (by decide : step^[15] 129 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1456 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1456) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2912 = 130) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1457 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1457) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2914 = 5) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1458 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1458) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2916 = 3118) (by decide : step^[15] 3118 = 278)) (by decide : step^[15] 278 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_1459 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1459) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2918 = 22) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1460 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1460) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2920 = 780) (by decide : step^[15] 780 = 69)) (by decide : step^[15] 69 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_1461 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1461) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2922 = 131) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_1462 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1462) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2924 = 3130) (by decide : step^[15] 3130 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1463 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1463) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2926 = 521) (by decide : step^[15] 521 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1464 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1464) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2928 = 3128) (by decide : step^[15] 3128 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1465 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1465) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2930 = 5) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1466 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1466) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2932 = 9398) (by decide : step^[15] 9398 = 5019)) (by decide : step^[15] 5019 = 893)) (by decide : step^[15] 893 = 477)) (by decide : step^[15] 477 = 42)) (by decide : step^[2] 42 = 2))⟩
private theorem exists_1467 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1467) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2934 = 1570) (by decide : step^[15] 1570 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1468 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1468) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2936 = 131) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_1469 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1469) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2938 = 262) (by decide : step^[15] 262 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1470 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1470) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2940 = 65) (by decide : step^[15] 65 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1471 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1471) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2942 = 6287) (by decide : step^[15] 6287 = 3357)) (by decide : step^[15] 3357 = 149)) (by decide : step^[15] 149 = 161)) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1472 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1472) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2944 = 790) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1473 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1473) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2946 = 131) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_1474 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1474) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2948 = 37798) (by decide : step^[15] 37798 = 1682)) (by decide : step^[15] 1682 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_1475 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1475) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2950 = 3158) (by decide : step^[15] 3158 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1476 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1476) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2952 = 3158) (by decide : step^[15] 3158 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1477 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1477) = 2 :=
  ⟨11, by decide⟩
private theorem exists_1478 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1478) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2956 = 6317) (by decide : step^[15] 6317 = 3374)) (by decide : step^[15] 3374 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_1479 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1479) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2958 = 1582) (by decide : step^[15] 1582 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_1480 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1480) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2960 = 791) (by decide : step^[15] 791 = 20302)) (by decide : step^[15] 20302 = 10841)) (by decide : step^[15] 10841 = 11582)) (by decide : step^[15] 11582 = 24740)) (by decide : step^[15] 24740 = 26422)) (by decide : step^[15] 26422 = 2351)) (by decide : step^[15] 2351 = 104)) (by decide : step^[15] 104 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_1481 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1481) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2962 = 5) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1482 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1482) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2964 = 6334) (by decide : step^[15] 6334 = 13534)) (by decide : step^[15] 13534 = 7227)) (by decide : step^[15] 7227 = 15442)) (by decide : step^[15] 15442 = 16493)) (by decide : step^[15] 16493 = 17614)) (by decide : step^[15] 17614 = 1567)) (by decide : step^[15] 1567 = 1674)) (by decide : step^[15] 1674 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_1483 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1483) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2966 = 398) (by decide : step^[15] 398 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1484 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1484) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2968 = 398) (by decide : step^[15] 398 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1485 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1485) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2970 = 134) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1486 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1486) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2972 = 794) (by decide : step^[15] 794 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1487 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1487) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2974 = 6358) (by decide : step^[15] 6358 = 1698)) (by decide : step^[15] 1698 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1488 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1488) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2976 = 33) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1489 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1489) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2978 = 134) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1490 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1490) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2980 = 6370) (by decide : step^[15] 6370 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1491 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1491) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2982 = 3190) (by decide : step^[15] 3190 = 854)) (by decide : step^[15] 854 = 458)) (by decide : step^[15] 458 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1492 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1492) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2984 = 3190) (by decide : step^[15] 3190 = 854)) (by decide : step^[15] 854 = 458)) (by decide : step^[15] 458 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1493 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1493) = 2 :=
  ⟨12, by decide⟩
private theorem exists_1494 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1494) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2988 = 66) (by decide : step^[15] 66 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1495 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1495) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2990 = 266) (by decide : step^[15] 266 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1496 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1496) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2992 = 1598) (by decide : step^[15] 1598 = 3418)) (by decide : step^[15] 3418 = 1834)) (by decide : step^[15] 1834 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1497 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1497) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2994 = 134) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1498 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1498) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2996 = 3202) (by decide : step^[15] 3202 = 862)) (by decide : step^[15] 862 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_1499 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1499) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2998 = 134) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1500 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1500) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3000 = 134) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1501 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1501) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3002 = 538) (by decide : step^[15] 538 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1502 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1502) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3004 = 3209) (by decide : step^[15] 3209 = 6857)) (by decide : step^[15] 6857 = 1222)) (by decide : step^[15] 1222 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1503 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1503) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3006 = 12850) (by decide : step^[15] 12850 = 47)) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1504 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1504) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3008 = 9646) (by decide : step^[15] 9646 = 429)) (by decide : step^[15] 429 = 2758)) (by decide : step^[15] 2758 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1505 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1505) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3010 = 1610) (by decide : step^[11] 1610 = 2))⟩
private theorem exists_1506 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1506) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3012 = 804) (by decide : step^[15] 804 = 860)) (by decide : step^[15] 860 = 230)) (by decide : step^[15] 230 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1507 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1507) = 2 :=
  ⟨12, by decide⟩
private theorem exists_1508 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1508) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3016 = 806) (by decide : step^[11] 806 = 2))⟩
private theorem exists_1509 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1509) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3018 = 3238) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1510 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1510) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3020 = 269) (by decide : step^[15] 269 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1511 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1511) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3022 = 3230) (by decide : step^[15] 3230 = 575)) (by decide : step^[15] 575 = 14762)) (by decide : step^[15] 14762 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1512 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1512) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3024 = 1618) (by decide : step^[15] 1618 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1513 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1513) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3026 = 1617) (by decide : step^[15] 1617 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1514 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1514) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3028 = 77638) (by decide : step^[15] 77638 = 13822)) (by decide : step^[15] 13822 = 59048)) (by decide : step^[15] 59048 = 126116)) (by decide : step^[15] 126116 = 33669)) (by decide : step^[15] 33669 = 17978)) (by decide : step^[15] 17978 = 800)) (by decide : step^[15] 800 = 215)) (by decide : step^[15] 215 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_1515 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1515) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3030 = 3239) (by decide : step^[15] 3239 = 6920)) (by decide : step^[15] 6920 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1516 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1516) = 2 :=
  ⟨11, by decide⟩
private theorem exists_1517 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1517) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3034 = 814) (by decide : step^[15] 814 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_1518 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1518) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3036 = 406) (by decide : step^[15] 406 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_1519 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1519) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3038 = 3246) (by decide : step^[15] 3246 = 72)) (by decide : step^[15] 72 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_1520 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1520) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3040 = 814) (by decide : step^[15] 814 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_1521 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1521) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3042 = 68) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1522 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1522) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3044 = 1626) (by decide : step^[15] 1626 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_1523 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1523) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3046 = 5) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1524 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1524) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3048 = 5) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1525 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1525) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3050 = 274) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1526 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1526) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3052 = 68) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1527 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1527) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3054 = 3266) (by decide : step^[15] 3266 = 36)) (by decide : step^[15] 36 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_1528 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1528) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3056 = 1632) (by decide : step^[15] 1632 = 110)) (by decide : step^[15] 110 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_1529 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1529) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3058 = 818) (by decide : step^[15] 818 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_1530 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1530) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3060 = 39230) (by decide : step^[15] 39230 = 83789)) (by decide : step^[15] 83789 = 1073726)) (by decide : step^[15] 1073726 = 573302)) (by decide : step^[15] 573302 = 25510)) (by decide : step^[15] 25510 = 2270)) (by decide : step^[15] 2270 = 2426)) (by decide : step^[15] 2426 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_1531 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1531) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3062 = 3274) (by decide : step^[15] 3274 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_1532 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1532) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3064 = 136) (by decide : step^[15] 136 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1533 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1533) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3066 = 546) (by decide : step^[15] 546 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1534 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1534) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3068 = 819) (by decide : step^[15] 819 = 1751)) (by decide : step^[15] 1751 = 1871)) (by decide : step^[15] 1871 = 47978)) (by decide : step^[15] 47978 = 178)) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1535 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1535) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3070 = 13121) (by decide : step^[15] 13121 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_1536 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1536) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3072 = 410) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1537 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1537) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3074 = 411) (by decide : step^[15] 411 = 1762)) (by decide : step^[15] 1762 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_1538 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1538) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3076 = 1643) (by decide : step^[15] 1643 = 878)) (by decide : step^[15] 878 = 78)) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1539 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1539) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3078 = 70) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1540 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1540) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3080 = 70) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1541 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1541) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3082 = 70) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1542 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1542) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3084 = 68) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1543 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1543) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3086 = 137) (by decide : step^[15] 137 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1544 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1544) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3088 = 137) (by decide : step^[15] 137 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1545 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1545) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3090 = 1654) (by decide : step^[15] 1654 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_1546 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1546) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3092 = 1651) (by decide : step^[15] 1651 = 10586)) (by decide : step^[15] 10586 = 19)) (by decide : step^[15] 19 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1547 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1547) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3094 = 11) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1548 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1548) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3096 = 1655) (by decide : step^[15] 1655 = 84886)) (by decide : step^[15] 84886 = 22666)) (by decide : step^[15] 22666 = 506)) (by decide : step^[15] 506 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1549 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1549) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3098 = 142) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1550 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1550) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3100 = 70) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1551 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1551) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3102 = 276) (by decide : step^[15] 276 = 3554)) (by decide : step^[15] 3554 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1552 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1552) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3104 = 830) (by decide : step^[15] 830 = 888)) (by decide : step^[15] 888 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_1553 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1553) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3106 = 142) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1554 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1554) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3108 = 6641) (by decide : step^[15] 6641 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1555 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1555) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3110 = 138) (by decide : step^[7] 138 = 2))⟩
private theorem exists_1556 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1556) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3112 = 138) (by decide : step^[7] 138 = 2))⟩
private theorem exists_1557 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1557) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3114 = 142) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1558 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1558) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3116 = 69) (by decide : step^[15] 69 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_1559 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1559) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3118 = 278) (by decide : step^[15] 278 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_1560 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1560) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3120 = 3334) (by decide : step^[15] 3334 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1561 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1561) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3122 = 278) (by decide : step^[15] 278 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_1562 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1562) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3124 = 3338) (by decide : step^[15] 3338 = 898)) (by decide : step^[15] 898 = 970)) (by decide : step^[15] 970 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_1563 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1563) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3126 = 6682) (by decide : step^[15] 6682 = 149)) (by decide : step^[15] 149 = 161)) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1564 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1564) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3128 = 142) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1565 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1565) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3130 = 142) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1566 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1566) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3132 = 20078) (by decide : step^[15] 20078 = 3574)) (by decide : step^[15] 3574 = 1910)) (by decide : step^[15] 1910 = 170)) (by decide : step^[3] 170 = 2))⟩
private theorem exists_1567 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1567) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3134 = 1674) (by decide : step^[15] 1674 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_1568 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1568) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3136 = 838) (by decide : step^[15] 838 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_1569 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1569) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3138 = 70) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1570 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1570) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3140 = 3354) (by decide : step^[15] 3354 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_1571 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1571) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3142 = 23) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1572 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1572) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3144 = 1680) (by decide : step^[15] 1680 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_1573 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1573) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3146 = 140) (by decide : step^[15] 140 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_1574 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1574) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3148 = 1682) (by decide : step^[15] 1682 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_1575 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1575) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3150 = 140) (by decide : step^[15] 140 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_1576 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1576) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3152 = 842) (by decide : step^[15] 842 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_1577 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1577) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3154 = 3371) (by decide : step^[15] 3371 = 1802)) (by decide : step^[15] 1802 = 1942)) (by decide : step^[15] 1942 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1578 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1578) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3156 = 80918) (by decide : step^[15] 80918 = 1800)) (by decide : step^[15] 1800 = 161)) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1579 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1579) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3158 = 142) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1580 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1580) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3160 = 845) (by decide : step^[15] 845 = 903)) (by decide : step^[15] 903 = 161)) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1581 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1581) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3162 = 141) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_1582 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1582) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3164 = 3382) (by decide : step^[15] 3382 = 3614)) (by decide : step^[15] 3614 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1583 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1583) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3166 = 3383) (by decide : step^[15] 3383 = 43366)) (by decide : step^[15] 43366 = 3860)) (by decide : step^[15] 3860 = 98962)) (by decide : step^[15] 98962 = 4403)) (by decide : step^[15] 4403 = 9406)) (by decide : step^[15] 9406 = 418)) (by decide : step^[15] 418 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_1584 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1584) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3168 = 423) (by decide : step^[15] 423 = 454)) (by decide : step^[6] 454 = 2))⟩
private theorem exists_1585 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1585) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3170 = 141) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_1586 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1586) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3172 = 141) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_1587 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1587) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3174 = 566) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_1588 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1588) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3176 = 1697) (by decide : step^[15] 1697 = 75)) (by decide : step^[7] 75 = 2))⟩
private theorem exists_1589 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1589) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3178 = 6) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1590 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1590) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3180 = 6802) (by decide : step^[15] 6802 = 7270)) (by decide : step^[15] 7270 = 1295)) (by decide : step^[15] 1295 = 57)) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_1591 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1591) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3182 = 13606) (by decide : step^[15] 13606 = 1211)) (by decide : step^[15] 1211 = 5182)) (by decide : step^[15] 5182 = 230)) (by decide : step^[15] 230 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1592 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1592) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3184 = 81646) (by decide : step^[15] 81646 = 605)) (by decide : step^[15] 605 = 1295)) (by decide : step^[15] 1295 = 57)) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_1593 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1593) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3186 = 35) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1594 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1594) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3188 = 3406) (by decide : step^[15] 3406 = 151)) (by decide : step^[15] 151 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1595 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1595) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3190 = 854) (by decide : step^[15] 854 = 458)) (by decide : step^[15] 458 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1596 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1596) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3192 = 71) (by decide : step^[15] 71 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1597 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1597) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3194 = 286) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1598 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1598) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3196 = 1707) (by decide : step^[15] 1707 = 456)) (by decide : step^[15] 456 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1599 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1599) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3198 = 569) (by decide : step^[15] 569 = 305)) (by decide : step^[15] 305 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1600 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1600) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3200 = 71) (by decide : step^[15] 71 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩

private theorem block_1451_1475 (n : ℕ) (hlo : 1451 ≤ n) (hhi : n ≤ 1475) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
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
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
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
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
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
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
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
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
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
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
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
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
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

def H1 : Prop := ∀ n : ℕ, 1450 < n → n ≤ 1600 → ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2

def H2 : Prop := ∀ n : ℕ, 1600 < n → ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1451 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1600
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1_H2_R1
