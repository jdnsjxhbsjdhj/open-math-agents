import OMAReductions.R_oeis_a401314_R2_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R2.H2.R1.H1.R1.H2.R1.H2.R1 at i = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a401314_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_451 :
    ∃ t : ℕ, step^[t] (2 * (27 * 451 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 24380 = 26036) (by decide : step^[15] 26036 = 13902)) (by decide : step^[15] 13902 = 29698)) (by decide : step^[15] 29698 = 3965)) (by decide : step^[15] 3965 = 4235)) (by decide : step^[15] 4235 = 4526)) (by decide : step^[15] 4526 = 201)) (by decide : step^[10] 201 = 2))⟩
private theorem exists_452 :
    ∃ t : ℕ, step^[t] (2 * (27 * 452 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 24434 = 22) (by decide : step^[8] 22 = 2))⟩
private theorem exists_453 :
    ∃ t : ℕ, step^[t] (2 * (27 * 453 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 24488 = 52306) (by decide : step^[15] 52306 = 55859)) (by decide : step^[15] 55859 = 1431634)) (by decide : step^[15] 1431634 = 764402)) (by decide : step^[15] 764402 = 17006)) (by decide : step^[15] 17006 = 1513)) (by decide : step^[15] 1513 = 1617)) (by decide : step^[15] 1617 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_454 :
    ∃ t : ℕ, step^[t] (2 * (27 * 454 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 24542 = 26210) (by decide : step^[15] 26210 = 48)) (by decide : step^[15] 48 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_455 :
    ∃ t : ℕ, step^[t] (2 * (27 * 455 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 24596 = 315202) (by decide : step^[15] 315202 = 3506)) (by decide : step^[15] 3506 = 78)) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_456 :
    ∃ t : ℕ, step^[t] (2 * (27 * 456 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 24650 = 1097) (by decide : step^[15] 1097 = 195)) (by decide : step^[15] 195 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_457 :
    ∃ t : ℕ, step^[t] (2 * (27 * 457 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 24704 = 6596) (by decide : step^[15] 6596 = 3522)) (by decide : step^[15] 3522 = 3766)) (by decide : step^[15] 3766 = 2012)) (by decide : step^[15] 2012 = 1078)) (by decide : step^[15] 1078 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_458 :
    ∃ t : ℕ, step^[t] (2 * (27 * 458 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 24758 = 26441) (by decide : step^[15] 26441 = 4706)) (by decide : step^[15] 4706 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_459 :
    ∃ t : ℕ, step^[t] (2 * (27 * 459 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 24812 = 3314) (by decide : step^[15] 3314 = 147)) (by decide : step^[15] 147 = 158)) (by decide : step^[15] 158 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_460 :
    ∃ t : ℕ, step^[t] (2 * (27 * 460 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 24866 = 26566) (by decide : step^[15] 26566 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_461 :
    ∃ t : ℕ, step^[t] (2 * (27 * 461 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 24920 = 3327) (by decide : step^[15] 3327 = 341170)) (by decide : step^[15] 341170 = 15180)) (by decide : step^[15] 15180 = 8106)) (by decide : step^[15] 8106 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_462 :
    ∃ t : ℕ, step^[t] (2 * (27 * 462 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 24974 = 26674) (by decide : step^[15] 26674 = 14246)) (by decide : step^[15] 14246 = 15218)) (by decide : step^[15] 15218 = 170)) (by decide : step^[3] 170 = 2))⟩
private theorem exists_463 :
    ∃ t : ℕ, step^[t] (2 * (27 * 463 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 25028 = 160370) (by decide : step^[15] 160370 = 85630)) (by decide : step^[15] 85630 = 15240)) (by decide : step^[15] 15240 = 1356)) (by decide : step^[15] 1356 = 725)) (by decide : step^[15] 725 = 194)) (by decide : step^[15] 194 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_464 :
    ∃ t : ℕ, step^[t] (2 * (27 * 464 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 25082 = 2232) (by decide : step^[15] 2232 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_465 :
    ∃ t : ℕ, step^[t] (2 * (27 * 465 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 25136 = 1118) (by decide : step^[15] 1118 = 1196)) (by decide : step^[15] 1196 = 320)) (by decide : step^[15] 320 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_466 :
    ∃ t : ℕ, step^[t] (2 * (27 * 466 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 25190 = 1121) (by decide : step^[15] 1121 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_467 :
    ∃ t : ℕ, step^[t] (2 * (27 * 467 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 25244 = 13479) (by decide : step^[15] 13479 = 28790)) (by decide : step^[15] 28790 = 640)) (by decide : step^[15] 640 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_468 :
    ∃ t : ℕ, step^[t] (2 * (27 * 468 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 25298 = 1126) (by decide : step^[15] 1126 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_469 :
    ∃ t : ℕ, step^[t] (2 * (27 * 469 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 25352 = 564) (by decide : step^[15] 564 = 302)) (by decide : step^[8] 302 = 2))⟩
private theorem exists_470 :
    ∃ t : ℕ, step^[t] (2 * (27 * 470 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 25406 = 27132) (by decide : step^[15] 27132 = 14487)) (by decide : step^[15] 14487 = 92830)) (by decide : step^[15] 92830 = 99134)) (by decide : step^[15] 99134 = 105864)) (by decide : step^[15] 105864 = 4710)) (by decide : step^[15] 4710 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_471 :
    ∃ t : ℕ, step^[t] (2 * (27 * 471 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 25460 = 163138) (by decide : step^[15] 163138 = 3629)) (by decide : step^[15] 3629 = 3876)) (by decide : step^[15] 3876 = 2070)) (by decide : step^[15] 2070 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_472 :
    ∃ t : ℕ, step^[t] (2 * (27 * 472 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 25514 = 47) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_473 :
    ∃ t : ℕ, step^[t] (2 * (27 * 473 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 25568 = 1138) (by decide : step^[15] 1138 = 305)) (by decide : step^[15] 305 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_474 :
    ∃ t : ℕ, step^[t] (2 * (27 * 474 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 25622 = 1140) (by decide : step^[15] 1140 = 609)) (by decide : step^[15] 609 = 13)) (by decide : step^[15] 13 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_475 :
    ∃ t : ℕ, step^[t] (2 * (27 * 475 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 25676 = 6855) (by decide : step^[15] 6855 = 3662)) (by decide : step^[15] 3662 = 3914)) (by decide : step^[15] 3914 = 174)) (by decide : step^[15] 174 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_476 :
    ∃ t : ℕ, step^[t] (2 * (27 * 476 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 25730 = 574) (by decide : step^[15] 574 = 25)) (by decide : step^[15] 25 = 2))⟩
private theorem exists_477 :
    ∃ t : ℕ, step^[t] (2 * (27 * 477 + 13)) = 2 :=
  ⟨_, (by decide : step^[12] 25784 = 2)⟩
private theorem exists_478 :
    ∃ t : ℕ, step^[t] (2 * (27 * 478 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 25838 = 2302) (by decide : step^[15] 2302 = 4920)) (by decide : step^[15] 4920 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_479 :
    ∃ t : ℕ, step^[t] (2 * (27 * 479 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 25892 = 13826) (by decide : step^[15] 13826 = 154)) (by decide : step^[14] 154 = 2))⟩
private theorem exists_480 :
    ∃ t : ℕ, step^[t] (2 * (27 * 480 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 25946 = 144) (by decide : step^[15] 144 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_481 :
    ∃ t : ℕ, step^[t] (2 * (27 * 481 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 26000 = 578) (by decide : step^[15] 578 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_482 :
    ∃ t : ℕ, step^[t] (2 * (27 * 482 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 26054 = 24) (by decide : step^[14] 24 = 2))⟩
private theorem exists_483 :
    ∃ t : ℕ, step^[t] (2 * (27 * 483 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 26108 = 334582) (by decide : step^[15] 334582 = 7443)) (by decide : step^[15] 7443 = 662)) (by decide : step^[15] 662 = 2))⟩
private theorem exists_484 :
    ∃ t : ℕ, step^[t] (2 * (27 * 484 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 26162 = 2328) (by decide : step^[15] 2328 = 1246)) (by decide : step^[15] 1246 = 666)) (by decide : step^[15] 666 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_485 :
    ∃ t : ℕ, step^[t] (2 * (27 * 485 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 26216 = 27998) (by decide : step^[15] 27998 = 29902)) (by decide : step^[15] 29902 = 31934)) (by decide : step^[15] 31934 = 2842)) (by decide : step^[15] 2842 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_486 :
    ∃ t : ℕ, step^[t] (2 * (27 * 486 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 26270 = 2338) (by decide : step^[15] 2338 = 104)) (by decide : step^[15] 104 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_487 :
    ∃ t : ℕ, step^[t] (2 * (27 * 487 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 26324 = 2342) (by decide : step^[15] 2342 = 418)) (by decide : step^[15] 418 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_488 :
    ∃ t : ℕ, step^[t] (2 * (27 * 488 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 26378 = 28186) (by decide : step^[15] 28186 = 2510)) (by decide : step^[15] 2510 = 1341)) (by decide : step^[15] 1341 = 718)) (by decide : step^[15] 718 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_489 :
    ∃ t : ℕ, step^[t] (2 * (27 * 489 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 26432 = 169370) (by decide : step^[15] 169370 = 3770)) (by decide : step^[15] 3770 = 168)) (by decide : step^[15] 168 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_490 :
    ∃ t : ℕ, step^[t] (2 * (27 * 490 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 26486 = 2357) (by decide : step^[15] 2357 = 1259)) (by decide : step^[15] 1259 = 1346)) (by decide : step^[15] 1346 = 180)) (by decide : step^[15] 180 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_491 :
    ∃ t : ℕ, step^[t] (2 * (27 * 491 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 26540 = 14174) (by decide : step^[15] 14174 = 315)) (by decide : step^[15] 315 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_492 :
    ∃ t : ℕ, step^[t] (2 * (27 * 492 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 26594 = 1184) (by decide : step^[15] 1184 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_493 :
    ∃ t : ℕ, step^[t] (2 * (27 * 493 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 26648 = 7115) (by decide : step^[15] 7115 = 634)) (by decide : step^[15] 634 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_494 :
    ∃ t : ℕ, step^[t] (2 * (27 * 494 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 26702 = 7130) (by decide : step^[15] 7130 = 3814)) (by decide : step^[15] 3814 = 170)) (by decide : step^[3] 170 = 2))⟩
private theorem exists_495 :
    ∃ t : ℕ, step^[t] (2 * (27 * 495 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 26756 = 7143) (by decide : step^[15] 7143 = 1271)) (by decide : step^[15] 1271 = 32602)) (by decide : step^[15] 32602 = 17414)) (by decide : step^[15] 17414 = 194)) (by decide : step^[15] 194 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_496 :
    ∃ t : ℕ, step^[t] (2 * (27 * 496 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 26810 = 99) (by decide : step^[15] 99 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_497 :
    ∃ t : ℕ, step^[t] (2 * (27 * 497 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 26864 = 28690) (by decide : step^[15] 28690 = 15322)) (by decide : step^[15] 15322 = 4094)) (by decide : step^[15] 4094 = 17495)) (by decide : step^[15] 17495 = 37367)) (by decide : step^[15] 37367 = 79808)) (by decide : step^[15] 79808 = 10653)) (by decide : step^[15] 10653 = 5690)) (by decide : step^[15] 5690 = 63)) (by decide : step^[15] 63 = 136)) (by decide : step^[15] 136 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_498 :
    ∃ t : ℕ, step^[t] (2 * (27 * 498 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 26918 = 199) (by decide : step^[15] 199 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_499 :
    ∃ t : ℕ, step^[t] (2 * (27 * 499 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 26972 = 7202) (by decide : step^[15] 7202 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_500 :
    ∃ t : ℕ, step^[t] (2 * (27 * 500 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 27026 = 602) (by decide : step^[8] 602 = 2))⟩
private theorem exists_501 :
    ∃ t : ℕ, step^[t] (2 * (27 * 501 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 27080 = 3615) (by decide : step^[15] 3615 = 3861)) (by decide : step^[15] 3861 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_502 :
    ∃ t : ℕ, step^[t] (2 * (27 * 502 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 27134 = 115910) (by decide : step^[15] 115910 = 2579)) (by decide : step^[15] 2579 = 1378)) (by decide : step^[15] 1378 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_503 :
    ∃ t : ℕ, step^[t] (2 * (27 * 503 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 27188 = 14517) (by decide : step^[15] 14517 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_504 :
    ∃ t : ℕ, step^[t] (2 * (27 * 504 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 27242 = 4858) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_505 :
    ∃ t : ℕ, step^[t] (2 * (27 * 505 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 27296 = 29158) (by decide : step^[15] 29158 = 1297)) (by decide : step^[15] 1297 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_506 :
    ∃ t : ℕ, step^[t] (2 * (27 * 506 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 27350 = 14606) (by decide : step^[15] 14606 = 7802)) (by decide : step^[15] 7802 = 1390)) (by decide : step^[15] 1390 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_507 :
    ∃ t : ℕ, step^[t] (2 * (27 * 507 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 27404 = 58534) (by decide : step^[15] 58534 = 10418)) (by decide : step^[15] 10418 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_508 :
    ∃ t : ℕ, step^[t] (2 * (27 * 508 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 27458 = 305) (by decide : step^[15] 305 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_509 :
    ∃ t : ℕ, step^[t] (2 * (27 * 509 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 27512 = 612) (by decide : step^[15] 612 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_510 :
    ∃ t : ℕ, step^[t] (2 * (27 * 510 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 27566 = 2453) (by decide : step^[15] 2453 = 54)) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_511 :
    ∃ t : ℕ, step^[t] (2 * (27 * 511 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 27620 = 14748) (by decide : step^[15] 14748 = 47254)) (by decide : step^[15] 47254 = 4210)) (by decide : step^[15] 4210 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_512 :
    ∃ t : ℕ, step^[t] (2 * (27 * 512 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 27674 = 51) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_513 :
    ∃ t : ℕ, step^[t] (2 * (27 * 513 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 27728 = 14806) (by decide : step^[15] 14806 = 7907)) (by decide : step^[15] 7907 = 2111)) (by decide : step^[15] 2111 = 4510)) (by decide : step^[15] 4510 = 9638)) (by decide : step^[15] 9638 = 71)) (by decide : step^[15] 71 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_514 :
    ∃ t : ℕ, step^[t] (2 * (27 * 514 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 27782 = 618) (by decide : step^[15] 618 = 2))⟩
private theorem exists_515 :
    ∃ t : ℕ, step^[t] (2 * (27 * 515 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 27836 = 713446) (by decide : step^[15] 713446 = 63490)) (by decide : step^[15] 63490 = 16954)) (by decide : step^[15] 16954 = 9058)) (by decide : step^[15] 9058 = 404)) (by decide : step^[15] 404 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_516 :
    ∃ t : ℕ, step^[t] (2 * (27 * 516 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 27890 = 14894) (by decide : step^[15] 14894 = 110)) (by decide : step^[15] 110 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_517 :
    ∃ t : ℕ, step^[t] (2 * (27 * 517 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 27944 = 29843) (by decide : step^[15] 29843 = 31870)) (by decide : step^[15] 31870 = 5672)) (by decide : step^[15] 5672 = 252)) (by decide : step^[15] 252 = 814)) (by decide : step^[15] 814 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_518 :
    ∃ t : ℕ, step^[t] (2 * (27 * 518 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 27998 = 29902) (by decide : step^[15] 29902 = 31934)) (by decide : step^[15] 31934 = 2842)) (by decide : step^[15] 2842 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_519 :
    ∃ t : ℕ, step^[t] (2 * (27 * 519 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 28052 = 29957) (by decide : step^[15] 29957 = 31994)) (by decide : step^[15] 31994 = 2847)) (by decide : step^[15] 2847 = 12166)) (by decide : step^[15] 12166 = 541)) (by decide : step^[15] 541 = 290)) (by decide : step^[15] 290 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_520 :
    ∃ t : ℕ, step^[t] (2 * (27 * 520 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 28106 = 314) (by decide : step^[15] 314 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_521 :
    ∃ t : ℕ, step^[t] (2 * (27 * 521 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 28160 = 3759) (by decide : step^[15] 3759 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_522 :
    ∃ t : ℕ, step^[t] (2 * (27 * 522 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 28214 = 60263) (by decide : step^[15] 60263 = 257417)) (by decide : step^[15] 257417 = 22907)) (by decide : step^[15] 22907 = 509)) (by decide : step^[15] 509 = 272)) (by decide : step^[15] 272 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_523 :
    ∃ t : ℕ, step^[t] (2 * (27 * 523 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 28268 = 1258) (by decide : step^[15] 1258 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_524 :
    ∃ t : ℕ, step^[t] (2 * (27 * 524 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 28322 = 1260) (by decide : step^[15] 1260 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_525 :
    ∃ t : ℕ, step^[t] (2 * (27 * 525 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 28376 = 158) (by decide : step^[15] 158 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_526 :
    ∃ t : ℕ, step^[t] (2 * (27 * 526 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 28430 = 1265) (by decide : step^[15] 1265 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_527 :
    ∃ t : ℕ, step^[t] (2 * (27 * 527 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 28484 = 365026) (by decide : step^[15] 365026 = 8122)) (by decide : step^[15] 8122 = 362)) (by decide : step^[10] 362 = 2))⟩
private theorem exists_528 :
    ∃ t : ℕ, step^[t] (2 * (27 * 528 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 28538 = 30482) (by decide : step^[15] 30482 = 16277)) (by decide : step^[15] 16277 = 17386)) (by decide : step^[15] 17386 = 774)) (by decide : step^[15] 774 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_529 :
    ∃ t : ℕ, step^[t] (2 * (27 * 529 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 28592 = 7633) (by decide : step^[15] 7633 = 682)) (by decide : step^[4] 682 = 2))⟩
private theorem exists_530 :
    ∃ t : ℕ, step^[t] (2 * (27 * 530 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 28646 = 30598) (by decide : step^[15] 30598 = 2723)) (by decide : step^[15] 2723 = 34910)) (by decide : step^[15] 34910 = 37282)) (by decide : step^[15] 37282 = 829)) (by decide : step^[15] 829 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_531 :
    ∃ t : ℕ, step^[t] (2 * (27 * 531 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 28700 = 3831) (by decide : step^[15] 3831 = 49106)) (by decide : step^[15] 49106 = 52442)) (by decide : step^[15] 52442 = 4667)) (by decide : step^[15] 4667 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_532 :
    ∃ t : ℕ, step^[t] (2 * (27 * 532 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 28754 = 15354) (by decide : step^[15] 15354 = 2733)) (by decide : step^[15] 2733 = 121)) (by decide : step^[15] 121 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_533 :
    ∃ t : ℕ, step^[t] (2 * (27 * 533 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 28808 = 2564) (by decide : step^[15] 2564 = 1370)) (by decide : step^[15] 1370 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_534 :
    ∃ t : ℕ, step^[t] (2 * (27 * 534 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 28862 = 2568) (by decide : step^[15] 2568 = 114)) (by decide : step^[15] 114 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_535 :
    ∃ t : ℕ, step^[t] (2 * (27 * 535 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 28916 = 1286) (by decide : step^[15] 1286 = 2))⟩
private theorem exists_536 :
    ∃ t : ℕ, step^[t] (2 * (27 * 536 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 28970 = 645) (by decide : step^[15] 645 = 346)) (by decide : step^[15] 346 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_537 :
    ∃ t : ℕ, step^[t] (2 * (27 * 537 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 29024 = 1294) (by decide : step^[15] 1294 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_538 :
    ∃ t : ℕ, step^[t] (2 * (27 * 538 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 29078 = 7766) (by decide : step^[15] 7766 = 346)) (by decide : step^[15] 346 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_539 :
    ∃ t : ℕ, step^[t] (2 * (27 * 539 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 29132 = 3890) (by decide : step^[15] 3890 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_540 :
    ∃ t : ℕ, step^[t] (2 * (27 * 540 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 29186 = 162) (by decide : step^[14] 162 = 2))⟩
private theorem exists_541 :
    ∃ t : ℕ, step^[t] (2 * (27 * 541 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 29240 = 13) (by decide : step^[15] 13 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_542 :
    ∃ t : ℕ, step^[t] (2 * (27 * 542 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 29294 = 31286) (by decide : step^[15] 31286 = 66824)) (by decide : step^[15] 66824 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_543 :
    ∃ t : ℕ, step^[t] (2 * (27 * 543 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 29348 = 31342) (by decide : step^[15] 31342 = 66946)) (by decide : step^[15] 66946 = 746)) (by decide : step^[11] 746 = 2))⟩
private theorem exists_544 :
    ∃ t : ℕ, step^[t] (2 * (27 * 544 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 29402 = 1308) (by decide : step^[15] 1308 = 4198)) (by decide : step^[15] 4198 = 374)) (by decide : step^[15] 374 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_545 :
    ∃ t : ℕ, step^[t] (2 * (27 * 545 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 29456 = 15730) (by decide : step^[15] 15730 = 4202)) (by decide : step^[15] 4202 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_546 :
    ∃ t : ℕ, step^[t] (2 * (27 * 546 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 29510 = 2627) (by decide : step^[15] 2627 = 2807)) (by decide : step^[15] 2807 = 2998)) (by decide : step^[15] 2998 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_547 :
    ∃ t : ℕ, step^[t] (2 * (27 * 547 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 29564 = 658) (by decide : step^[15] 658 = 29)) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_548 :
    ∃ t : ℕ, step^[t] (2 * (27 * 548 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 29618 = 27) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_549 :
    ∃ t : ℕ, step^[t] (2 * (27 * 549 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 29672 = 1320) (by decide : step^[15] 1320 = 1412)) (by decide : step^[15] 1412 = 9058)) (by decide : step^[15] 9058 = 404)) (by decide : step^[15] 404 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_550 :
    ∃ t : ℕ, step^[t] (2 * (27 * 550 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 29726 = 5291) (by decide : step^[15] 5291 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_551 :
    ∃ t : ℕ, step^[t] (2 * (27 * 551 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 29780 = 763262) (by decide : step^[15] 763262 = 815067)) (by decide : step^[15] 815067 = 1740778)) (by decide : step^[15] 1740778 = 309824)) (by decide : step^[15] 309824 = 82713)) (by decide : step^[15] 82713 = 14721)) (by decide : step^[15] 14721 = 327)) (by decide : step^[15] 327 = 701)) (by decide : step^[15] 701 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_552 :
    ∃ t : ℕ, step^[t] (2 * (27 * 552 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 29834 = 1330) (by decide : step^[15] 1330 = 59)) (by decide : step^[15] 59 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_553 :
    ∃ t : ℕ, step^[t] (2 * (27 * 553 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 29888 = 332) (by decide : step^[15] 332 = 358)) (by decide : step^[15] 358 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_554 :
    ∃ t : ℕ, step^[t] (2 * (27 * 554 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 29942 = 3998) (by decide : step^[15] 3998 = 29)) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_555 :
    ∃ t : ℕ, step^[t] (2 * (27 * 555 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 29996 = 16017) (by decide : step^[15] 16017 = 1426)) (by decide : step^[15] 1426 = 2))⟩
private theorem exists_556 :
    ∃ t : ℕ, step^[t] (2 * (27 * 556 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30050 = 167) (by decide : step^[15] 167 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_557 :
    ∃ t : ℕ, step^[t] (2 * (27 * 557 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30104 = 16078) (by decide : step^[15] 16078 = 34343)) (by decide : step^[15] 34343 = 3056)) (by decide : step^[15] 3056 = 1632)) (by decide : step^[15] 1632 = 110)) (by decide : step^[15] 110 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_558 :
    ∃ t : ℕ, step^[t] (2 * (27 * 558 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30158 = 32207) (by decide : step^[15] 32207 = 34394)) (by decide : step^[15] 34394 = 766)) (by decide : step^[15] 766 = 136)) (by decide : step^[15] 136 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_559 :
    ∃ t : ℕ, step^[t] (2 * (27 * 559 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30212 = 32264) (by decide : step^[15] 32264 = 718)) (by decide : step^[15] 718 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_560 :
    ∃ t : ℕ, step^[t] (2 * (27 * 560 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30266 = 674) (by decide : step^[15] 674 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_561 :
    ∃ t : ℕ, step^[t] (2 * (27 * 561 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30320 = 32379) (by decide : step^[15] 32379 = 720)) (by decide : step^[15] 720 = 96)) (by decide : step^[15] 96 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_562 :
    ∃ t : ℕ, step^[t] (2 * (27 * 562 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30374 = 5406) (by decide : step^[15] 5406 = 11554)) (by decide : step^[15] 11554 = 257)) (by decide : step^[15] 257 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_563 :
    ∃ t : ℕ, step^[t] (2 * (27 * 563 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30428 = 8126) (by decide : step^[15] 8126 = 1446)) (by decide : step^[15] 1446 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_564 :
    ∃ t : ℕ, step^[t] (2 * (27 * 564 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30482 = 16277) (by decide : step^[15] 16277 = 17386)) (by decide : step^[15] 17386 = 774)) (by decide : step^[15] 774 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_565 :
    ∃ t : ℕ, step^[t] (2 * (27 * 565 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30536 = 32614) (by decide : step^[15] 32614 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_566 :
    ∃ t : ℕ, step^[t] (2 * (27 * 566 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30590 = 65336) (by decide : step^[15] 65336 = 1454)) (by decide : step^[15] 1454 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_567 :
    ∃ t : ℕ, step^[t] (2 * (27 * 567 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30644 = 8181) (by decide : step^[15] 8181 = 104854)) (by decide : step^[15] 104854 = 4666)) (by decide : step^[15] 4666 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_568 :
    ∃ t : ℕ, step^[t] (2 * (27 * 568 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30698 = 2733) (by decide : step^[15] 2733 = 121)) (by decide : step^[15] 121 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_569 :
    ∃ t : ℕ, step^[t] (2 * (27 * 569 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 30752 = 4106) (by decide : step^[15] 4106 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_570 :
    ∃ t : ℕ, step^[t] (2 * (27 * 570 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30806 = 171) (by decide : step^[15] 171 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_571 :
    ∃ t : ℕ, step^[t] (2 * (27 * 571 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30860 = 65914) (by decide : step^[15] 65914 = 35198)) (by decide : step^[15] 35198 = 75178)) (by decide : step^[15] 75178 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_572 :
    ∃ t : ℕ, step^[t] (2 * (27 * 572 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30914 = 16510) (by decide : step^[15] 16510 = 35266)) (by decide : step^[15] 35266 = 37664)) (by decide : step^[15] 37664 = 5028)) (by decide : step^[15] 5028 = 447)) (by decide : step^[15] 447 = 1913)) (by decide : step^[15] 1913 = 4090)) (by decide : step^[15] 4090 = 17494)) (by decide : step^[15] 17494 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_573 :
    ∃ t : ℕ, step^[t] (2 * (27 * 573 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30968 = 689) (by decide : step^[15] 689 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_574 :
    ∃ t : ℕ, step^[t] (2 * (27 * 574 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 31022 = 57) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_575 :
    ∃ t : ℕ, step^[t] (2 * (27 * 575 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 31076 = 33190) (by decide : step^[15] 33190 = 2954)) (by decide : step^[11] 2954 = 2))⟩
private theorem exists_576 :
    ∃ t : ℕ, step^[t] (2 * (27 * 576 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 31130 = 9) (by decide : step^[12] 9 = 2))⟩
private theorem exists_577 :
    ∃ t : ℕ, step^[t] (2 * (27 * 577 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 31184 = 8326) (by decide : step^[15] 8326 = 742)) (by decide : step^[15] 742 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_578 :
    ∃ t : ℕ, step^[t] (2 * (27 * 578 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 31238 = 33370) (by decide : step^[15] 33370 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_579 :
    ∃ t : ℕ, step^[t] (2 * (27 * 579 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 31292 = 200506) (by decide : step^[15] 200506 = 17843)) (by decide : step^[15] 17843 = 914650)) (by decide : step^[15] 914650 = 976738)) (by decide : step^[15] 976738 = 905)) (by decide : step^[15] 905 = 968)) (by decide : step^[15] 968 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_580 :
    ∃ t : ℕ, step^[t] (2 * (27 * 580 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 31346 = 16739) (by decide : step^[15] 16739 = 4469)) (by decide : step^[15] 4469 = 4774)) (by decide : step^[15] 4774 = 20410)) (by decide : step^[15] 20410 = 1817)) (by decide : step^[15] 1817 = 7774)) (by decide : step^[15] 7774 = 346)) (by decide : step^[15] 346 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_581 :
    ∃ t : ℕ, step^[t] (2 * (27 * 581 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 31400 = 67067) (by decide : step^[15] 67067 = 143242)) (by decide : step^[15] 143242 = 3190)) (by decide : step^[15] 3190 = 854)) (by decide : step^[15] 854 = 458)) (by decide : step^[15] 458 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_582 :
    ∃ t : ℕ, step^[t] (2 * (27 * 582 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 31454 = 1399) (by decide : step^[15] 1399 = 35882)) (by decide : step^[15] 35882 = 66)) (by decide : step^[15] 66 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_583 :
    ∃ t : ℕ, step^[t] (2 * (27 * 583 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 31508 = 807550) (by decide : step^[15] 807550 = 3449446)) (by decide : step^[15] 3449446 = 153482)) (by decide : step^[15] 153482 = 286)) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_584 :
    ∃ t : ℕ, step^[t] (2 * (27 * 584 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 31562 = 702) (by decide : step^[15] 702 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_585 :
    ∃ t : ℕ, step^[t] (2 * (27 * 585 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 31616 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_586 :
    ∃ t : ℕ, step^[t] (2 * (27 * 586 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 31670 = 1409) (by decide : step^[15] 1409 = 1510)) (by decide : step^[15] 1510 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_587 :
    ∃ t : ℕ, step^[t] (2 * (27 * 587 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 31724 = 1412) (by decide : step^[15] 1412 = 9058)) (by decide : step^[15] 9058 = 404)) (by decide : step^[15] 404 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_588 :
    ∃ t : ℕ, step^[t] (2 * (27 * 588 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 31778 = 118) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_589 :
    ∃ t : ℕ, step^[t] (2 * (27 * 589 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 31832 = 4250) (by decide : step^[15] 4250 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_590 :
    ∃ t : ℕ, step^[t] (2 * (27 * 590 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 31886 = 34054) (by decide : step^[15] 34054 = 31)) (by decide : step^[15] 31 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_591 :
    ∃ t : ℕ, step^[t] (2 * (27 * 591 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 31940 = 34109) (by decide : step^[15] 34109 = 18214)) (by decide : step^[15] 18214 = 405)) (by decide : step^[15] 405 = 54)) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_592 :
    ∃ t : ℕ, step^[t] (2 * (27 * 592 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 31994 = 2847) (by decide : step^[15] 2847 = 12166)) (by decide : step^[15] 12166 = 541)) (by decide : step^[15] 541 = 290)) (by decide : step^[15] 290 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_593 :
    ∃ t : ℕ, step^[t] (2 * (27 * 593 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 32048 = 8556) (by decide : step^[15] 8556 = 382)) (by decide : step^[15] 382 = 410)) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_594 :
    ∃ t : ℕ, step^[t] (2 * (27 * 594 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 32102 = 1430) (by decide : step^[15] 1430 = 2))⟩
private theorem exists_595 :
    ∃ t : ℕ, step^[t] (2 * (27 * 595 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 32156 = 103022) (by decide : step^[15] 103022 = 110018)) (by decide : step^[15] 110018 = 117490)) (by decide : step^[15] 117490 = 125468)) (by decide : step^[15] 125468 = 66994)) (by decide : step^[15] 66994 = 248)) (by decide : step^[12] 248 = 2))⟩
private theorem exists_596 :
    ∃ t : ℕ, step^[t] (2 * (27 * 596 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 32210 = 716) (by decide : step^[15] 716 = 2))⟩
private theorem exists_597 :
    ∃ t : ℕ, step^[t] (2 * (27 * 597 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 32264 = 718) (by decide : step^[15] 718 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_598 :
    ∃ t : ℕ, step^[t] (2 * (27 * 598 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 32318 = 34514) (by decide : step^[15] 34514 = 36862)) (by decide : step^[15] 36862 = 157463)) (by decide : step^[15] 157463 = 4035634)) (by decide : step^[15] 4035634 = 179564)) (by decide : step^[15] 179564 = 15982)) (by decide : step^[15] 15982 = 1422)) (by decide : step^[15] 1422 = 382)) (by decide : step^[15] 382 = 410)) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_599 :
    ∃ t : ℕ, step^[t] (2 * (27 * 599 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 32372 = 17285) (by decide : step^[15] 17285 = 9230)) (by decide : step^[15] 9230 = 9862)) (by decide : step^[15] 9862 = 219)) (by decide : step^[15] 219 = 19)) (by decide : step^[15] 19 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_600 :
    ∃ t : ℕ, step^[t] (2 * (27 * 600 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 32426 = 242) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩

private theorem block_451_475 (i : ℕ) (hlo : 451 ≤ i) (hhi : i ≤ 475) :
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
  interval_cases i
  · exact exists_451
  · exact exists_452
  · exact exists_453
  · exact exists_454
  · exact exists_455
  · exact exists_456
  · exact exists_457
  · exact exists_458
  · exact exists_459
  · exact exists_460
  · exact exists_461
  · exact exists_462
  · exact exists_463
  · exact exists_464
  · exact exists_465
  · exact exists_466
  · exact exists_467
  · exact exists_468
  · exact exists_469
  · exact exists_470
  · exact exists_471
  · exact exists_472
  · exact exists_473
  · exact exists_474
  · exact exists_475
private theorem block_476_500 (i : ℕ) (hlo : 476 ≤ i) (hhi : i ≤ 500) :
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
  interval_cases i
  · exact exists_476
  · exact exists_477
  · exact exists_478
  · exact exists_479
  · exact exists_480
  · exact exists_481
  · exact exists_482
  · exact exists_483
  · exact exists_484
  · exact exists_485
  · exact exists_486
  · exact exists_487
  · exact exists_488
  · exact exists_489
  · exact exists_490
  · exact exists_491
  · exact exists_492
  · exact exists_493
  · exact exists_494
  · exact exists_495
  · exact exists_496
  · exact exists_497
  · exact exists_498
  · exact exists_499
  · exact exists_500
private theorem block_501_525 (i : ℕ) (hlo : 501 ≤ i) (hhi : i ≤ 525) :
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
  interval_cases i
  · exact exists_501
  · exact exists_502
  · exact exists_503
  · exact exists_504
  · exact exists_505
  · exact exists_506
  · exact exists_507
  · exact exists_508
  · exact exists_509
  · exact exists_510
  · exact exists_511
  · exact exists_512
  · exact exists_513
  · exact exists_514
  · exact exists_515
  · exact exists_516
  · exact exists_517
  · exact exists_518
  · exact exists_519
  · exact exists_520
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
  · exact exists_525
private theorem block_526_550 (i : ℕ) (hlo : 526 ≤ i) (hhi : i ≤ 550) :
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
  interval_cases i
  · exact exists_526
  · exact exists_527
  · exact exists_528
  · exact exists_529
  · exact exists_530
  · exact exists_531
  · exact exists_532
  · exact exists_533
  · exact exists_534
  · exact exists_535
  · exact exists_536
  · exact exists_537
  · exact exists_538
  · exact exists_539
  · exact exists_540
  · exact exists_541
  · exact exists_542
  · exact exists_543
  · exact exists_544
  · exact exists_545
  · exact exists_546
  · exact exists_547
  · exact exists_548
  · exact exists_549
  · exact exists_550
private theorem block_551_575 (i : ℕ) (hlo : 551 ≤ i) (hhi : i ≤ 575) :
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
  interval_cases i
  · exact exists_551
  · exact exists_552
  · exact exists_553
  · exact exists_554
  · exact exists_555
  · exact exists_556
  · exact exists_557
  · exact exists_558
  · exact exists_559
  · exact exists_560
  · exact exists_561
  · exact exists_562
  · exact exists_563
  · exact exists_564
  · exact exists_565
  · exact exists_566
  · exact exists_567
  · exact exists_568
  · exact exists_569
  · exact exists_570
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
private theorem block_576_600 (i : ℕ) (hlo : 576 ≤ i) (hhi : i ≤ 600) :
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
  interval_cases i
  · exact exists_576
  · exact exists_577
  · exact exists_578
  · exact exists_579
  · exact exists_580
  · exact exists_581
  · exact exists_582
  · exact exists_583
  · exact exists_584
  · exact exists_585
  · exact exists_586
  · exact exists_587
  · exact exists_588
  · exact exists_589
  · exact exists_590
  · exact exists_591
  · exact exists_592
  · exact exists_593
  · exact exists_594
  · exact exists_595
  · exact exists_596
  · exact exists_597
  · exact exists_598
  · exact exists_599
  · exact exists_600

private theorem of_range (i : ℕ) (hlo : 451 ≤ i) (hN : i ≤ 600) :
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
  rcases Nat.lt_or_ge i 476 with h476 | h476
  · exact block_451_475 i hlo (Nat.lt_succ_iff.mp h476)
  rcases Nat.lt_or_ge i 501 with h501 | h501
  · exact block_476_500 i h476 (Nat.lt_succ_iff.mp h501)
  rcases Nat.lt_or_ge i 526 with h526 | h526
  · exact block_501_525 i h501 (Nat.lt_succ_iff.mp h526)
  rcases Nat.lt_or_ge i 551 with h551 | h551
  · exact block_526_550 i h526 (Nat.lt_succ_iff.mp h551)
  rcases Nat.lt_or_ge i 576 with h576 | h576
  · exact block_551_575 i h551 (Nat.lt_succ_iff.mp h576)
  exact block_576_600 i h576 hN

def H1 : Prop := ∀ i : ℕ, 450 < i → i ≤ 600 → ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2

def H2 : Prop := ∀ i : ℕ, 600 < i → ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2

theorem H1_holds : H1 := by
  intro i hlo hhi
  have hl : 451 ≤ i := by omega
  exact of_range i hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 i hlo
  by_cases hle : i ≤ 600
  · exact h1 i hlo hle
  · exact h2 i (by omega)

end OMA.R_oeis_a401314_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
