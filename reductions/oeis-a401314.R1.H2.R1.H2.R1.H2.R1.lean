import OMAReductions.R_oeis_a401314_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R1.H2.R1.H2.R1 at n = 1450 (cases in [1301, 1450]). -/

namespace OMA.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_1301 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1301) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2602 = 10) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1302 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1302) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2604 = 58) (by decide : step^[11] 58 = 2))⟩
private theorem exists_1303 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1303) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2606 = 466) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1304 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1304) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2608 = 1394) (by decide : step^[15] 1394 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1305 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1305) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2610 = 2794) (by decide : step^[15] 2794 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1306 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1306) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2612 = 1395) (by decide : step^[15] 1395 = 35782)) (by decide : step^[15] 35782 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1307 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1307) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2614 = 5588) (by decide : step^[15] 5588 = 5968)) (by decide : step^[15] 5968 = 1594)) (by decide : step^[15] 1594 = 71)) (by decide : step^[15] 71 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1308 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1308) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2616 = 10) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1309 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1309) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2618 = 2806) (by decide : step^[15] 2806 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1310 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1310) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2620 = 16798) (by decide : step^[15] 16798 = 35882)) (by decide : step^[15] 35882 = 66)) (by decide : step^[15] 66 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1311 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1311) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2622 = 233) (by decide : step^[15] 233 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1312 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1312) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2624 = 8414) (by decide : step^[15] 8414 = 8987)) (by decide : step^[15] 8987 = 38393)) (by decide : step^[15] 38393 = 41002)) (by decide : step^[15] 41002 = 458)) (by decide : step^[15] 458 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1313 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1313) = 2 :=
  ⟨15, by decide⟩
private theorem exists_1314 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1314) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2628 = 67390) (by decide : step^[15] 67390 = 71966)) (by decide : step^[15] 71966 = 6404)) (by decide : step^[15] 6404 = 286)) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1315 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1315) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2630 = 118) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1316 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1316) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2632 = 58) (by decide : step^[11] 58 = 2))⟩
private theorem exists_1317 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1317) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2634 = 118) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1318 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1318) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2636 = 706) (by decide : step^[15] 706 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1319 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1319) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2638 = 117) (by decide : step^[15] 117 = 31)) (by decide : step^[15] 31 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1320 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1320) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2640 = 1410) (by decide : step^[15] 1410 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_1321 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1321) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2642 = 5650) (by decide : step^[15] 5650 = 1509)) (by decide : step^[15] 1509 = 1618)) (by decide : step^[15] 1618 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1322 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1322) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2644 = 5649) (by decide : step^[15] 5649 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1323 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1323) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2646 = 118) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1324 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1324) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2648 = 708) (by decide : step^[15] 708 = 189)) (by decide : step^[15] 189 = 1222)) (by decide : step^[15] 1222 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1325 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1325) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2650 = 10) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1326 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1326) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2652 = 2834) (by decide : step^[15] 2834 = 758)) (by decide : step^[15] 758 = 203)) (by decide : step^[15] 203 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_1327 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1327) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2654 = 1418) (by decide : step^[15] 1418 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_1328 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1328) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2656 = 710) (by decide : step^[15] 710 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_1329 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1329) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2658 = 59) (by decide : step^[15] 59 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1330 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1330) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2660 = 59) (by decide : step^[15] 59 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1331 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1331) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2662 = 238) (by decide : step^[15] 238 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1332 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1332) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2664 = 118) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1333 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1333) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2666 = 242) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_1334 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1334) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2668 = 238) (by decide : step^[15] 238 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1335 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1335) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2670 = 5710) (by decide : step^[15] 5710 = 12202)) (by decide : step^[15] 12202 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1336 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1336) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2672 = 34262) (by decide : step^[15] 34262 = 1524)) (by decide : step^[15] 1524 = 39094)) (by decide : step^[15] 39094 = 41750)) (by decide : step^[15] 41750 = 44590)) (by decide : step^[15] 44590 = 7937)) (by decide : step^[15] 7937 = 178)) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1337 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1337) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2674 = 1430) (by decide : step^[15] 1430 = 2))⟩
private theorem exists_1338 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1338) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2676 = 1430) (by decide : step^[15] 1430 = 2))⟩
private theorem exists_1339 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1339) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2678 = 10) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1340 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1340) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2680 = 1438) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1341 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1341) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2682 = 239) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1342 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1342) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2684 = 119) (by decide : step^[15] 119 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1343 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1343) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2686 = 11482) (by decide : step^[15] 11482 = 1022)) (by decide : step^[15] 1022 = 4373)) (by decide : step^[15] 4373 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_1344 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1344) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2688 = 1438) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1345 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1345) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2690 = 60) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1346 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1346) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2692 = 8630) (by decide : step^[15] 8630 = 4610)) (by decide : step^[15] 4610 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1347 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1347) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2694 = 722) (by decide : step^[15] 722 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1348 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1348) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2696 = 722) (by decide : step^[15] 722 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1349 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1349) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2698 = 242) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_1350 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1350) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2700 = 2885) (by decide : step^[15] 2885 = 128)) (by decide : step^[15] 128 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1351 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1351) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2702 = 2888) (by decide : step^[15] 2888 = 1546)) (by decide : step^[15] 1546 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1352 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1352) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2704 = 60) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1353 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1353) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2706 = 120) (by decide : step^[11] 120 = 2))⟩
private theorem exists_1354 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1354) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2708 = 5786) (by decide : step^[15] 5786 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1355 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1355) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2710 = 242) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_1356 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1356) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2712 = 725) (by decide : step^[15] 725 = 194)) (by decide : step^[15] 194 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1357 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1357) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2714 = 485) (by decide : step^[15] 485 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1358 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1358) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2716 = 17414) (by decide : step^[15] 17414 = 194)) (by decide : step^[15] 194 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1359 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1359) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2718 = 2906) (by decide : step^[15] 2906 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1360 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1360) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2720 = 2914) (by decide : step^[15] 2914 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1361 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1361) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2722 = 5830) (by decide : step^[15] 5830 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1362 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1362) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2724 = 1455) (by decide : step^[15] 1455 = 129)) (by decide : step^[15] 129 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1363 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1363) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2726 = 11662) (by decide : step^[15] 11662 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1364 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1364) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2728 = 5831) (by decide : step^[15] 5831 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1365 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1365) = 2 :=
  ⟨5, by decide⟩
private theorem exists_1366 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1366) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2732 = 365) (by decide : step^[15] 365 = 782)) (by decide : step^[15] 782 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1367 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1367) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2734 = 30) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1368 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1368) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2736 = 1462) (by decide : step^[15] 1462 = 3130)) (by decide : step^[15] 3130 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1369 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1369) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2738 = 30) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1370 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1370) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2740 = 122) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1371 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1371) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2742 = 1466) (by decide : step^[15] 1466 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_1372 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1372) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2744 = 15) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1373 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1373) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2746 = 62) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1374 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1374) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2748 = 35234) (by decide : step^[15] 35234 = 18818)) (by decide : step^[15] 18818 = 209)) (by decide : step^[15] 209 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_1375 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1375) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2750 = 490) (by decide : step^[13] 490 = 2))⟩
private theorem exists_1376 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1376) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2752 = 735) (by decide : step^[15] 735 = 37726)) (by decide : step^[15] 37726 = 20146)) (by decide : step^[15] 20146 = 898)) (by decide : step^[15] 898 = 970)) (by decide : step^[15] 970 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_1377 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1377) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2754 = 1474) (by decide : step^[15] 1474 = 789)) (by decide : step^[15] 789 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1378 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1378) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2756 = 1472) (by decide : step^[15] 1472 = 393)) (by decide : step^[15] 393 = 422)) (by decide : step^[15] 422 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_1379 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1379) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2758 = 62) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1380 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1380) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2760 = 62) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1381 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1381) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2762 = 62) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1382 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1382) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2764 = 1478) (by decide : step^[11] 1478 = 2))⟩
private theorem exists_1383 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1383) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2766 = 5912) (by decide : step^[15] 5912 = 6317)) (by decide : step^[15] 6317 = 3374)) (by decide : step^[15] 3374 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_1384 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1384) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2768 = 370) (by decide : step^[15] 370 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1385 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1385) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2770 = 123) (by decide : step^[15] 123 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1386 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1386) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2772 = 2961) (by decide : step^[15] 2961 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1387 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1387) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2774 = 123) (by decide : step^[15] 123 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1388 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1388) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2776 = 62) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1389 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1389) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2778 = 62) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1390 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1390) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2780 = 62) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1391 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1391) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2782 = 2974) (by decide : step^[15] 2974 = 6358)) (by decide : step^[15] 6358 = 1698)) (by decide : step^[15] 1698 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1392 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1392) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2784 = 62) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1393 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1393) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2786 = 34) (by decide : step^[6] 34 = 2))⟩
private theorem exists_1394 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1394) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2788 = 746) (by decide : step^[11] 746 = 2))⟩
private theorem exists_1395 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1395) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2790 = 250) (by decide : step^[15] 250 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1396 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1396) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2792 = 250) (by decide : step^[15] 250 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1397 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1397) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2794 = 5) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1398 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1398) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2796 = 1498) (by decide : step^[15] 1498 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1399 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1399) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2798 = 249) (by decide : step^[15] 249 = 538)) (by decide : step^[15] 538 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1400 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1400) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2800 = 124) (by decide : step^[15] 124 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1401 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1401) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2802 = 2996) (by decide : step^[15] 2996 = 3202)) (by decide : step^[15] 3202 = 862)) (by decide : step^[15] 862 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_1402 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1402) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2804 = 35950) (by decide : step^[15] 35950 = 153574)) (by decide : step^[15] 153574 = 6833)) (by decide : step^[15] 6833 = 152)) (by decide : step^[15] 152 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1403 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1403) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2806 = 62) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1404 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1404) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2808 = 125) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1405 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1405) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2810 = 502) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1406 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1406) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2812 = 1502) (by decide : step^[15] 1502 = 3212)) (by decide : step^[15] 3212 = 286)) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1407 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1407) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2814 = 6014) (by decide : step^[15] 6014 = 12848)) (by decide : step^[15] 12848 = 6862)) (by decide : step^[15] 6862 = 14660)) (by decide : step^[15] 14660 = 15656)) (by decide : step^[15] 15656 = 16721)) (by decide : step^[15] 16721 = 2976)) (by decide : step^[15] 2976 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1408 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1408) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2816 = 752) (by decide : step^[15] 752 = 402)) (by decide : step^[10] 402 = 2))⟩
private theorem exists_1409 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1409) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2818 = 1510) (by decide : step^[15] 1510 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1410 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1410) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2820 = 753) (by decide : step^[11] 753 = 2))⟩
private theorem exists_1411 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1411) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2822 = 5) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1412 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1412) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2824 = 5) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1413 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1413) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2826 = 31) (by decide : step^[15] 31 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1414 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1414) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2828 = 6046) (by decide : step^[15] 6046 = 1076)) (by decide : step^[15] 1076 = 2302)) (by decide : step^[15] 2302 = 4920)) (by decide : step^[15] 4920 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_1415 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1415) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2830 = 5) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1416 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1416) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2832 = 378) (by decide : step^[15] 378 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1417 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1417) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2834 = 758) (by decide : step^[15] 758 = 203)) (by decide : step^[15] 203 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_1418 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1418) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2836 = 72718) (by decide : step^[15] 72718 = 38830)) (by decide : step^[15] 38830 = 82942)) (by decide : step^[15] 82942 = 354293)) (by decide : step^[15] 354293 = 4540090)) (by decide : step^[15] 4540090 = 202010)) (by decide : step^[15] 202010 = 35962)) (by decide : step^[15] 35962 = 3202)) (by decide : step^[15] 3202 = 862)) (by decide : step^[15] 862 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_1419 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1419) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2838 = 126) (by decide : step^[15] 126 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1420 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1420) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2840 = 1518) (by decide : step^[15] 1518 = 814)) (by decide : step^[15] 814 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_1421 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1421) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2842 = 5) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1422 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1422) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2844 = 31) (by decide : step^[15] 31 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1423 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1423) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2846 = 63) (by decide : step^[15] 63 = 136)) (by decide : step^[15] 136 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1424 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1424) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2848 = 382) (by decide : step^[15] 382 = 410)) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1425 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1425) = 2 :=
  ⟨15, by decide⟩
private theorem exists_1426 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1426) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2852 = 3047) (by decide : step^[15] 3047 = 542)) (by decide : step^[15] 542 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_1427 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1427) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2854 = 10) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1428 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1428) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2856 = 1526) (by decide : step^[15] 1526 = 816)) (by decide : step^[15] 816 = 110)) (by decide : step^[15] 110 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_1429 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1429) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2858 = 5) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1430 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1430) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2860 = 3058) (by decide : step^[15] 3058 = 818)) (by decide : step^[15] 818 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_1431 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1431) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2862 = 10) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1432 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1432) = 2 :=
  ⟨15, by decide⟩
private theorem exists_1433 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1433) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2866 = 10) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1434 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1434) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2868 = 6128) (by decide : step^[15] 6128 = 78550)) (by decide : step^[15] 78550 = 1747)) (by decide : step^[15] 1747 = 933)) (by decide : step^[15] 933 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1435 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1435) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2870 = 255) (by decide : step^[15] 255 = 26242)) (by decide : step^[15] 26242 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_1436 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1436) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2872 = 5) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1437 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1437) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2874 = 6154) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1438 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1438) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2876 = 1536) (by decide : step^[15] 1536 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1439 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1439) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2878 = 3075) (by decide : step^[15] 3075 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1440 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1440) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2880 = 36934) (by decide : step^[15] 36934 = 1646)) (by decide : step^[15] 1646 = 293)) (by decide : step^[15] 293 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1441 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1441) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2882 = 386) (by decide : step^[15] 386 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1442 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1442) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2884 = 1540) (by decide : step^[15] 1540 = 1646)) (by decide : step^[15] 1646 = 293)) (by decide : step^[15] 293 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1443 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1443) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2886 = 130) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1444 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1444) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2888 = 1546) (by decide : step^[15] 1546 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1445 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1445) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2890 = 130) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1446 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1446) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2892 = 1545) (by decide : step^[15] 1545 = 1654)) (by decide : step^[15] 1654 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_1447 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1447) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2894 = 3094) (by decide : step^[15] 3094 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1448 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1448) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2896 = 1547) (by decide : step^[15] 1547 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1449 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1449) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2898 = 3098) (by decide : step^[15] 3098 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1450 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1450) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2900 = 148714) (by decide : step^[15] 148714 = 551)) (by decide : step^[15] 551 = 98)) (by decide : step^[15] 98 = 2))⟩

private theorem block_1301_1325 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1325) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1301
  · exact exists_1302
  · exact exists_1303
  · exact exists_1304
  · exact exists_1305
  · exact exists_1306
  · exact exists_1307
  · exact exists_1308
  · exact exists_1309
  · exact exists_1310
  · exact exists_1311
  · exact exists_1312
  · exact exists_1313
  · exact exists_1314
  · exact exists_1315
  · exact exists_1316
  · exact exists_1317
  · exact exists_1318
  · exact exists_1319
  · exact exists_1320
  · exact exists_1321
  · exact exists_1322
  · exact exists_1323
  · exact exists_1324
  · exact exists_1325
private theorem block_1326_1350 (n : ℕ) (hlo : 1326 ≤ n) (hhi : n ≤ 1350) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1326
  · exact exists_1327
  · exact exists_1328
  · exact exists_1329
  · exact exists_1330
  · exact exists_1331
  · exact exists_1332
  · exact exists_1333
  · exact exists_1334
  · exact exists_1335
  · exact exists_1336
  · exact exists_1337
  · exact exists_1338
  · exact exists_1339
  · exact exists_1340
  · exact exists_1341
  · exact exists_1342
  · exact exists_1343
  · exact exists_1344
  · exact exists_1345
  · exact exists_1346
  · exact exists_1347
  · exact exists_1348
  · exact exists_1349
  · exact exists_1350
private theorem block_1351_1375 (n : ℕ) (hlo : 1351 ≤ n) (hhi : n ≤ 1375) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1351
  · exact exists_1352
  · exact exists_1353
  · exact exists_1354
  · exact exists_1355
  · exact exists_1356
  · exact exists_1357
  · exact exists_1358
  · exact exists_1359
  · exact exists_1360
  · exact exists_1361
  · exact exists_1362
  · exact exists_1363
  · exact exists_1364
  · exact exists_1365
  · exact exists_1366
  · exact exists_1367
  · exact exists_1368
  · exact exists_1369
  · exact exists_1370
  · exact exists_1371
  · exact exists_1372
  · exact exists_1373
  · exact exists_1374
  · exact exists_1375
private theorem block_1376_1400 (n : ℕ) (hlo : 1376 ≤ n) (hhi : n ≤ 1400) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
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
  · exact exists_1396
  · exact exists_1397
  · exact exists_1398
  · exact exists_1399
  · exact exists_1400
private theorem block_1401_1425 (n : ℕ) (hlo : 1401 ≤ n) (hhi : n ≤ 1425) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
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
  · exact exists_1421
  · exact exists_1422
  · exact exists_1423
  · exact exists_1424
  · exact exists_1425
private theorem block_1426_1450 (n : ℕ) (hlo : 1426 ≤ n) (hhi : n ≤ 1450) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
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
  · exact exists_1446
  · exact exists_1447
  · exact exists_1448
  · exact exists_1449
  · exact exists_1450

private theorem of_range (n : ℕ) (hlo : 1301 ≤ n) (hN : n ≤ 1450) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  rcases Nat.lt_or_ge n 1326 with h1326 | h1326
  · exact block_1301_1325 n hlo (Nat.lt_succ_iff.mp h1326)
  rcases Nat.lt_or_ge n 1351 with h1351 | h1351
  · exact block_1326_1350 n h1326 (Nat.lt_succ_iff.mp h1351)
  rcases Nat.lt_or_ge n 1376 with h1376 | h1376
  · exact block_1351_1375 n h1351 (Nat.lt_succ_iff.mp h1376)
  rcases Nat.lt_or_ge n 1401 with h1401 | h1401
  · exact block_1376_1400 n h1376 (Nat.lt_succ_iff.mp h1401)
  rcases Nat.lt_or_ge n 1426 with h1426 | h1426
  · exact block_1401_1425 n h1401 (Nat.lt_succ_iff.mp h1426)
  exact block_1426_1450 n h1426 hN

def H1 : Prop := ∀ n : ℕ, 1300 < n → n ≤ 1450 → ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2

def H2 : Prop := ∀ n : ℕ, 1450 < n → ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1301 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1450
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1
