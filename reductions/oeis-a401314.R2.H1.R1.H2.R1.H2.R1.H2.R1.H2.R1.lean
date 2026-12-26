import OMAReductions.R_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R2.H1.R1.H2.R1.H2.R1.H2.R1 at i = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_451 :
    ∃ t : ℕ, step^[t] (2 * (54 * 451 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 48742 = 90) (by decide : step^[9] 90 = 2))⟩
private theorem exists_452 :
    ∃ t : ℕ, step^[t] (2 * (54 * 452 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 48850 = 26086) (by decide : step^[15] 26086 = 55726)) (by decide : step^[15] 55726 = 29758)) (by decide : step^[15] 29758 = 15890)) (by decide : step^[15] 15890 = 8486)) (by decide : step^[15] 8486 = 1511)) (by decide : step^[15] 1511 = 3230)) (by decide : step^[15] 3230 = 575)) (by decide : step^[15] 575 = 14762)) (by decide : step^[15] 14762 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_453 :
    ∃ t : ℕ, step^[t] (2 * (54 * 453 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 48958 = 104566) (by decide : step^[15] 104566 = 111670)) (by decide : step^[15] 111670 = 9937)) (by decide : step^[15] 9937 = 10618)) (by decide : step^[15] 10618 = 5674)) (by decide : step^[15] 5674 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_454 :
    ∃ t : ℕ, step^[t] (2 * (54 * 454 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 49066 = 8746) (by decide : step^[15] 8746 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_455 :
    ∃ t : ℕ, step^[t] (2 * (54 * 455 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 49174 = 1094) (by decide : step^[15] 1094 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_456 :
    ∃ t : ℕ, step^[t] (2 * (54 * 456 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 49282 = 13162) (by decide : step^[15] 13162 = 1174)) (by decide : step^[15] 1174 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_457 :
    ∃ t : ℕ, step^[t] (2 * (54 * 457 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 49390 = 2198) (by decide : step^[15] 2198 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_458 :
    ∃ t : ℕ, step^[t] (2 * (54 * 458 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 49498 = 1102) (by decide : step^[15] 1102 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_459 :
    ∃ t : ℕ, step^[t] (2 * (54 * 459 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 49606 = 94) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_460 :
    ∃ t : ℕ, step^[t] (2 * (54 * 460 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 49714 = 4424) (by decide : step^[15] 4424 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_461 :
    ∃ t : ℕ, step^[t] (2 * (54 * 461 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 49822 = 106414) (by decide : step^[15] 106414 = 113642)) (by decide : step^[15] 113642 = 20230)) (by decide : step^[15] 20230 = 450)) (by decide : step^[15] 450 = 485)) (by decide : step^[15] 485 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_462 :
    ∃ t : ℕ, step^[t] (2 * (54 * 462 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 49930 = 2222) (by decide : step^[15] 2222 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_463 :
    ∃ t : ℕ, step^[t] (2 * (54 * 463 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 50038 = 2226) (by decide : step^[15] 2226 = 598)) (by decide : step^[15] 598 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_464 :
    ∃ t : ℕ, step^[t] (2 * (54 * 464 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 50146 = 94) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_465 :
    ∃ t : ℕ, step^[t] (2 * (54 * 465 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 50254 = 4472) (by decide : step^[15] 4472 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_466 :
    ∃ t : ℕ, step^[t] (2 * (54 * 466 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 50362 = 15) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_467 :
    ∃ t : ℕ, step^[t] (2 * (54 * 467 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 50470 = 2246) (by decide : step^[15] 2246 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_468 :
    ∃ t : ℕ, step^[t] (2 * (54 * 468 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 50578 = 1125) (by decide : step^[15] 1125 = 602)) (by decide : step^[8] 602 = 2))⟩
private theorem exists_469 :
    ∃ t : ℕ, step^[t] (2 * (54 * 469 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 50686 = 216512) (by decide : step^[15] 216512 = 1387258)) (by decide : step^[15] 1387258 = 10287)) (by decide : step^[15] 10287 = 10986)) (by decide : step^[15] 10986 = 20)) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_470 :
    ∃ t : ℕ, step^[t] (2 * (54 * 470 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 50794 = 377) (by decide : step^[15] 377 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_471 :
    ∃ t : ℕ, step^[t] (2 * (54 * 471 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 50902 = 2266) (by decide : step^[15] 2266 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_472 :
    ∃ t : ℕ, step^[t] (2 * (54 * 472 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 51010 = 567) (by decide : step^[15] 567 = 606)) (by decide : step^[15] 606 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_473 :
    ∃ t : ℕ, step^[t] (2 * (54 * 473 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 51118 = 109186) (by decide : step^[15] 109186 = 4859)) (by decide : step^[15] 4859 = 5190)) (by decide : step^[15] 5190 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_474 :
    ∃ t : ℕ, step^[t] (2 * (54 * 474 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 51226 = 1140) (by decide : step^[15] 1140 = 609)) (by decide : step^[15] 609 = 13)) (by decide : step^[15] 13 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_475 :
    ∃ t : ℕ, step^[t] (2 * (54 * 475 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 51334 = 4570) (by decide : step^[15] 4570 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_476 :
    ∃ t : ℕ, step^[t] (2 * (54 * 476 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 51442 = 13734) (by decide : step^[15] 13734 = 2446)) (by decide : step^[15] 2446 = 54)) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_477 :
    ∃ t : ℕ, step^[t] (2 * (54 * 477 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 51550 = 4587) (by decide : step^[15] 4587 = 9800)) (by decide : step^[15] 9800 = 5234)) (by decide : step^[15] 5234 = 699)) (by decide : step^[15] 699 = 1498)) (by decide : step^[15] 1498 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_478 :
    ∃ t : ℕ, step^[t] (2 * (54 * 478 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 51658 = 1149) (by decide : step^[15] 1149 = 29482)) (by decide : step^[15] 29482 = 27)) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_479 :
    ∃ t : ℕ, step^[t] (2 * (54 * 479 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 51766 = 110564) (by decide : step^[15] 110564 = 118070)) (by decide : step^[15] 118070 = 126086)) (by decide : step^[15] 126086 = 2805)) (by decide : step^[15] 2805 = 71926)) (by decide : step^[15] 71926 = 3200)) (by decide : step^[15] 3200 = 71)) (by decide : step^[15] 71 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_480 :
    ∃ t : ℕ, step^[t] (2 * (54 * 480 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 51874 = 110806) (by decide : step^[15] 110806 = 59165)) (by decide : step^[15] 59165 = 7898)) (by decide : step^[15] 7898 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_481 :
    ∃ t : ℕ, step^[t] (2 * (54 * 481 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 51982 = 96) (by decide : step^[15] 96 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_482 :
    ∃ t : ℕ, step^[t] (2 * (54 * 482 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 52090 = 2318) (by decide : step^[15] 2318 = 2482)) (by decide : step^[15] 2482 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_483 :
    ∃ t : ℕ, step^[t] (2 * (54 * 483 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 52198 = 1161) (by decide : step^[15] 1161 = 2483)) (by decide : step^[15] 2483 = 127330)) (by decide : step^[15] 127330 = 1416)) (by decide : step^[15] 1416 = 31)) (by decide : step^[15] 31 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_484 :
    ∃ t : ℕ, step^[t] (2 * (54 * 484 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 52306 = 55859) (by decide : step^[15] 55859 = 1431634)) (by decide : step^[15] 1431634 = 764402)) (by decide : step^[15] 764402 = 17006)) (by decide : step^[15] 17006 = 1513)) (by decide : step^[15] 1513 = 1617)) (by decide : step^[15] 1617 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_485 :
    ∃ t : ℕ, step^[t] (2 * (54 * 485 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 52414 = 4664) (by decide : step^[15] 4664 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_486 :
    ∃ t : ℕ, step^[t] (2 * (54 * 486 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 52522 = 4678) (by decide : step^[15] 4678 = 418)) (by decide : step^[15] 418 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_487 :
    ∃ t : ℕ, step^[t] (2 * (54 * 487 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 52630 = 28106) (by decide : step^[15] 28106 = 314)) (by decide : step^[15] 314 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_488 :
    ∃ t : ℕ, step^[t] (2 * (54 * 488 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 52738 = 1174) (by decide : step^[15] 1174 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_489 :
    ∃ t : ℕ, step^[t] (2 * (54 * 489 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 52846 = 9406) (by decide : step^[15] 9406 = 418)) (by decide : step^[15] 418 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_490 :
    ∃ t : ℕ, step^[t] (2 * (54 * 490 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 52954 = 4714) (by decide : step^[15] 4714 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_491 :
    ∃ t : ℕ, step^[t] (2 * (54 * 491 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 53062 = 393) (by decide : step^[15] 393 = 422)) (by decide : step^[15] 422 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_492 :
    ∃ t : ℕ, step^[t] (2 * (54 * 492 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 53170 = 197) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_493 :
    ∃ t : ℕ, step^[t] (2 * (54 * 493 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 53278 = 4742) (by decide : step^[15] 4742 = 5074)) (by decide : step^[15] 5074 = 5422)) (by decide : step^[15] 5422 = 970)) (by decide : step^[15] 970 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_494 :
    ∃ t : ℕ, step^[t] (2 * (54 * 494 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 53386 = 8) (by decide : step^[5] 8 = 2))⟩
private theorem exists_495 :
    ∃ t : ℕ, step^[t] (2 * (54 * 495 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 53494 = 57130) (by decide : step^[15] 57130 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_496 :
    ∃ t : ℕ, step^[t] (2 * (54 * 496 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 53602 = 596) (by decide : step^[15] 596 = 1275)) (by decide : step^[15] 1275 = 2726)) (by decide : step^[15] 2726 = 11662)) (by decide : step^[15] 11662 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_497 :
    ∃ t : ℕ, step^[t] (2 * (54 * 497 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 53710 = 57358) (by decide : step^[15] 57358 = 2552)) (by decide : step^[15] 2552 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_498 :
    ∃ t : ℕ, step^[t] (2 * (54 * 498 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 53818 = 1197) (by decide : step^[15] 1197 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_499 :
    ∃ t : ℕ, step^[t] (2 * (54 * 499 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 53926 = 230362) (by decide : step^[15] 230362 = 10250)) (by decide : step^[15] 10250 = 114)) (by decide : step^[15] 114 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_500 :
    ∃ t : ℕ, step^[t] (2 * (54 * 500 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 54034 = 57706) (by decide : step^[15] 57706 = 1286)) (by decide : step^[15] 1286 = 2))⟩
private theorem exists_501 :
    ∃ t : ℕ, step^[t] (2 * (54 * 501 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 54142 = 115637) (by decide : step^[15] 115637 = 2572)) (by decide : step^[15] 2572 = 1374)) (by decide : step^[15] 1374 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_502 :
    ∃ t : ℕ, step^[t] (2 * (54 * 502 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 54250 = 4829) (by decide : step^[15] 4829 = 2579)) (by decide : step^[15] 2579 = 1378)) (by decide : step^[15] 1378 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_503 :
    ∃ t : ℕ, step^[t] (2 * (54 * 503 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 54358 = 1210) (by decide : step^[9] 1210 = 2))⟩
private theorem exists_504 :
    ∃ t : ℕ, step^[t] (2 * (54 * 504 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 54466 = 29086) (by decide : step^[15] 29086 = 62126)) (by decide : step^[15] 62126 = 1382)) (by decide : step^[15] 1382 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_505 :
    ∃ t : ℕ, step^[t] (2 * (54 * 505 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 54574 = 9718) (by decide : step^[15] 9718 = 5190)) (by decide : step^[15] 5190 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_506 :
    ∃ t : ℕ, step^[t] (2 * (54 * 506 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 54682 = 101) (by decide : step^[15] 101 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_507 :
    ∃ t : ℕ, step^[t] (2 * (54 * 507 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 54790 = 2438) (by decide : step^[15] 2438 = 54)) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_508 :
    ∃ t : ℕ, step^[t] (2 * (54 * 508 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 54898 = 14657) (by decide : step^[15] 14657 = 13)) (by decide : step^[15] 13 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_509 :
    ∃ t : ℕ, step^[t] (2 * (54 * 509 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 55006 = 58742) (by decide : step^[15] 58742 = 62734)) (by decide : step^[15] 62734 = 698)) (by decide : step^[15] 698 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_510 :
    ∃ t : ℕ, step^[t] (2 * (54 * 510 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 55114 = 29434) (by decide : step^[15] 29434 = 1310)) (by decide : step^[15] 1310 = 2806)) (by decide : step^[15] 2806 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_511 :
    ∃ t : ℕ, step^[t] (2 * (54 * 511 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 55222 = 1228) (by decide : step^[15] 1228 = 27)) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_512 :
    ∃ t : ℕ, step^[t] (2 * (54 * 512 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 55330 = 102) (by decide : step^[15] 102 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_513 :
    ∃ t : ℕ, step^[t] (2 * (54 * 513 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 55438 = 29602) (by decide : step^[15] 29602 = 1318)) (by decide : step^[15] 1318 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_514 :
    ∃ t : ℕ, step^[t] (2 * (54 * 514 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 55546 = 4943) (by decide : step^[15] 4943 = 126710)) (by decide : step^[15] 126710 = 33828)) (by decide : step^[15] 33828 = 72251)) (by decide : step^[15] 72251 = 6430)) (by decide : step^[15] 6430 = 572)) (by decide : step^[15] 572 = 1838)) (by decide : step^[15] 1838 = 41)) (by decide : step^[15] 41 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_515 :
    ∃ t : ℕ, step^[t] (2 * (54 * 515 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 55654 = 4954) (by decide : step^[15] 4954 = 110)) (by decide : step^[15] 110 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_516 :
    ∃ t : ℕ, step^[t] (2 * (54 * 516 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 55762 = 1240) (by decide : step^[15] 1240 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_517 :
    ∃ t : ℕ, step^[t] (2 * (54 * 517 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 55870 = 2486) (by decide : step^[15] 2486 = 221)) (by decide : step^[15] 221 = 238)) (by decide : step^[15] 238 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_518 :
    ∃ t : ℕ, step^[t] (2 * (54 * 518 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 55978 = 214) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_519 :
    ∃ t : ℕ, step^[t] (2 * (54 * 519 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 56086 = 4991) (by decide : step^[15] 4991 = 255878)) (by decide : step^[15] 255878 = 11385)) (by decide : step^[15] 11385 = 506)) (by decide : step^[15] 506 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_520 :
    ∃ t : ℕ, step^[t] (2 * (54 * 520 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 56194 = 30010) (by decide : step^[15] 30010 = 1335)) (by decide : step^[15] 1335 = 17122)) (by decide : step^[14] 17122 = 2))⟩
private theorem exists_521 :
    ∃ t : ℕ, step^[t] (2 * (54 * 521 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 56302 = 5010) (by decide : step^[15] 5010 = 111)) (by decide : step^[15] 111 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_522 :
    ∃ t : ℕ, step^[t] (2 * (54 * 522 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 56410 = 5021) (by decide : step^[15] 5021 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_523 :
    ∃ t : ℕ, step^[t] (2 * (54 * 523 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 56518 = 2518) (by decide : step^[15] 2518 = 1346)) (by decide : step^[15] 1346 = 180)) (by decide : step^[15] 180 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_524 :
    ∃ t : ℕ, step^[t] (2 * (54 * 524 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 56626 = 60478) (by decide : step^[15] 60478 = 32292)) (by decide : step^[15] 32292 = 34485)) (by decide : step^[15] 34485 = 36827)) (by decide : step^[15] 36827 = 78658)) (by decide : step^[15] 78658 = 10500)) (by decide : step^[15] 10500 = 467)) (by decide : step^[15] 467 = 250)) (by decide : step^[15] 250 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_525 :
    ∃ t : ℕ, step^[t] (2 * (54 * 525 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 56734 = 242350) (by decide : step^[15] 242350 = 224)) (by decide : step^[15] 224 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_526 :
    ∃ t : ℕ, step^[t] (2 * (54 * 526 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 56842 = 1265) (by decide : step^[15] 1265 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_527 :
    ∃ t : ℕ, step^[t] (2 * (54 * 527 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 56950 = 2534) (by decide : step^[15] 2534 = 226)) (by decide : step^[5] 226 = 2))⟩
private theorem exists_528 :
    ∃ t : ℕ, step^[t] (2 * (54 * 528 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 57058 = 635) (by decide : step^[15] 635 = 682)) (by decide : step^[4] 682 = 2))⟩
private theorem exists_529 :
    ∃ t : ℕ, step^[t] (2 * (54 * 529 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 57166 = 30524) (by decide : step^[15] 30524 = 32597)) (by decide : step^[15] 32597 = 208870)) (by decide : step^[15] 208870 = 223054)) (by decide : step^[15] 223054 = 119098)) (by decide : step^[15] 119098 = 441)) (by decide : step^[15] 441 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_530 :
    ∃ t : ℕ, step^[t] (2 * (54 * 530 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 57274 = 5098) (by decide : step^[15] 5098 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_531 :
    ∃ t : ℕ, step^[t] (2 * (54 * 531 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 57382 = 2553) (by decide : step^[15] 2553 = 1364)) (by decide : step^[15] 1364 = 69982)) (by decide : step^[15] 69982 = 149470)) (by decide : step^[15] 149470 = 319234)) (by decide : step^[15] 319234 = 42614)) (by decide : step^[15] 42614 = 1896)) (by decide : step^[15] 1896 = 254)) (by decide : step^[15] 254 = 546)) (by decide : step^[15] 546 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_532 :
    ∃ t : ℕ, step^[t] (2 * (54 * 532 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 57490 = 122794) (by decide : step^[15] 122794 = 10934)) (by decide : step^[15] 10934 = 486)) (by decide : step^[15] 486 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_533 :
    ∃ t : ℕ, step^[t] (2 * (54 * 533 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 57598 = 123018) (by decide : step^[15] 123018 = 1370)) (by decide : step^[15] 1370 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_534 :
    ∃ t : ℕ, step^[t] (2 * (54 * 534 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 57706 = 1286) (by decide : step^[15] 1286 = 2))⟩
private theorem exists_535 :
    ∃ t : ℕ, step^[t] (2 * (54 * 535 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 57814 = 15435) (by decide : step^[15] 15435 = 114)) (by decide : step^[15] 114 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_536 :
    ∃ t : ℕ, step^[t] (2 * (54 * 536 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 57922 = 2578) (by decide : step^[15] 2578 = 689)) (by decide : step^[15] 689 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_537 :
    ∃ t : ℕ, step^[t] (2 * (54 * 537 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 58030 = 2582) (by decide : step^[15] 2582 = 57)) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_538 :
    ∃ t : ℕ, step^[t] (2 * (54 * 538 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 58138 = 5182) (by decide : step^[15] 5182 = 230)) (by decide : step^[15] 230 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_539 :
    ∃ t : ℕ, step^[t] (2 * (54 * 539 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 58246 = 124414) (by decide : step^[15] 124414 = 531440)) (by decide : step^[15] 531440 = 283755)) (by decide : step^[15] 283755 = 12625)) (by decide : step^[15] 12625 = 2247)) (by decide : step^[15] 2247 = 2402)) (by decide : step^[15] 2402 = 1294)) (by decide : step^[15] 1294 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_540 :
    ∃ t : ℕ, step^[t] (2 * (54 * 540 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 58354 = 7790) (by decide : step^[15] 7790 = 693)) (by decide : step^[15] 693 = 742)) (by decide : step^[15] 742 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_541 :
    ∃ t : ℕ, step^[t] (2 * (54 * 541 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 58462 = 62432) (by decide : step^[15] 62432 = 1390)) (by decide : step^[15] 1390 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_542 :
    ∃ t : ℕ, step^[t] (2 * (54 * 542 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 58570 = 108) (by decide : step^[15] 108 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_543 :
    ∃ t : ℕ, step^[t] (2 * (54 * 543 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 58678 = 62663) (by decide : step^[15] 62663 = 5576)) (by decide : step^[15] 5576 = 746)) (by decide : step^[11] 746 = 2))⟩
private theorem exists_544 :
    ∃ t : ℕ, step^[t] (2 * (54 * 544 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 58786 = 54) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_545 :
    ∃ t : ℕ, step^[t] (2 * (54 * 545 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 58894 = 2620) (by decide : step^[15] 2620 = 16798)) (by decide : step^[15] 16798 = 35882)) (by decide : step^[15] 35882 = 66)) (by decide : step^[15] 66 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_546 :
    ∃ t : ℕ, step^[t] (2 * (54 * 546 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 59002 = 10502) (by decide : step^[15] 10502 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_547 :
    ∃ t : ℕ, step^[t] (2 * (54 * 547 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 59110 = 109) (by decide : step^[15] 109 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_548 :
    ∃ t : ℕ, step^[t] (2 * (54 * 548 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 59218 = 63240) (by decide : step^[15] 63240 = 2814)) (by decide : step^[15] 2814 = 6014)) (by decide : step^[15] 6014 = 12848)) (by decide : step^[15] 12848 = 6862)) (by decide : step^[15] 6862 = 14660)) (by decide : step^[15] 14660 = 15656)) (by decide : step^[15] 15656 = 16721)) (by decide : step^[15] 16721 = 2976)) (by decide : step^[15] 2976 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_549 :
    ∃ t : ℕ, step^[t] (2 * (54 * 549 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 59326 = 126710) (by decide : step^[15] 126710 = 33828)) (by decide : step^[15] 33828 = 72251)) (by decide : step^[15] 72251 = 6430)) (by decide : step^[15] 6430 = 572)) (by decide : step^[15] 572 = 1838)) (by decide : step^[15] 1838 = 41)) (by decide : step^[15] 41 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_550 :
    ∃ t : ℕ, step^[t] (2 * (54 * 550 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 59434 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_551 :
    ∃ t : ℕ, step^[t] (2 * (54 * 551 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 59542 = 110) (by decide : step^[15] 110 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_552 :
    ∃ t : ℕ, step^[t] (2 * (54 * 552 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 59650 = 15926) (by decide : step^[15] 15926 = 34019)) (by decide : step^[15] 34019 = 217978)) (by decide : step^[15] 217978 = 116390)) (by decide : step^[15] 116390 = 20715)) (by decide : step^[15] 20715 = 11061)) (by decide : step^[15] 11061 = 70882)) (by decide : step^[15] 70882 = 3158)) (by decide : step^[15] 3158 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_553 :
    ∃ t : ℕ, step^[t] (2 * (54 * 553 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 59758 = 63818) (by decide : step^[15] 63818 = 236)) (by decide : step^[15] 236 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_554 :
    ∃ t : ℕ, step^[t] (2 * (54 * 554 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 59866 = 4) (by decide : step^[11] 4 = 2))⟩
private theorem exists_555 :
    ∃ t : ℕ, step^[t] (2 * (54 * 555 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 59974 = 2669) (by decide : step^[15] 2669 = 237)) (by decide : step^[15] 237 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_556 :
    ∃ t : ℕ, step^[t] (2 * (54 * 556 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 60082 = 668) (by decide : step^[15] 668 = 357)) (by decide : step^[14] 357 = 2))⟩
private theorem exists_557 :
    ∃ t : ℕ, step^[t] (2 * (54 * 557 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 60190 = 2678) (by decide : step^[15] 2678 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_558 :
    ∃ t : ℕ, step^[t] (2 * (54 * 558 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 60298 = 674) (by decide : step^[15] 674 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_559 :
    ∃ t : ℕ, step^[t] (2 * (54 * 559 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 60406 = 64510) (by decide : step^[15] 64510 = 275561)) (by decide : step^[15] 275561 = 294266)) (by decide : step^[15] 294266 = 13094)) (by decide : step^[15] 13094 = 48)) (by decide : step^[15] 48 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_560 :
    ∃ t : ℕ, step^[t] (2 * (54 * 560 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 60514 = 32318) (by decide : step^[15] 32318 = 34514)) (by decide : step^[15] 34514 = 36862)) (by decide : step^[15] 36862 = 157463)) (by decide : step^[15] 157463 = 4035634)) (by decide : step^[15] 4035634 = 179564)) (by decide : step^[15] 179564 = 15982)) (by decide : step^[15] 15982 = 1422)) (by decide : step^[15] 1422 = 382)) (by decide : step^[15] 382 = 410)) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_561 :
    ∃ t : ℕ, step^[t] (2 * (54 * 561 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 60622 = 129478) (by decide : step^[15] 129478 = 240)) (by decide : step^[15] 240 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_562 :
    ∃ t : ℕ, step^[t] (2 * (54 * 562 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 60730 = 2702) (by decide : step^[15] 2702 = 2888)) (by decide : step^[15] 2888 = 1546)) (by decide : step^[15] 1546 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_563 :
    ∃ t : ℕ, step^[t] (2 * (54 * 563 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 60838 = 5414) (by decide : step^[15] 5414 = 482)) (by decide : step^[12] 482 = 2))⟩
private theorem exists_564 :
    ∃ t : ℕ, step^[t] (2 * (54 * 564 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 60946 = 32543) (by decide : step^[15] 32543 = 69506)) (by decide : step^[15] 69506 = 3094)) (by decide : step^[15] 3094 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_565 :
    ∃ t : ℕ, step^[t] (2 * (54 * 565 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 61054 = 10866) (by decide : step^[15] 10866 = 5804)) (by decide : step^[15] 5804 = 64)) (by decide : step^[15] 64 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_566 :
    ∃ t : ℕ, step^[t] (2 * (54 * 566 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 61162 = 454) (by decide : step^[6] 454 = 2))⟩
private theorem exists_567 :
    ∃ t : ℕ, step^[t] (2 * (54 * 567 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 61270 = 16358) (by decide : step^[15] 16358 = 8738)) (by decide : step^[15] 8738 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_568 :
    ∃ t : ℕ, step^[t] (2 * (54 * 568 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 61378 = 32774) (by decide : step^[15] 32774 = 4378)) (by decide : step^[15] 4378 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_569 :
    ∃ t : ℕ, step^[t] (2 * (54 * 569 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 61486 = 9) (by decide : step^[12] 9 = 2))⟩
private theorem exists_570 :
    ∃ t : ℕ, step^[t] (2 * (54 * 570 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 61594 = 2741) (by decide : step^[15] 2741 = 1464)) (by decide : step^[15] 1464 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_571 :
    ∃ t : ℕ, step^[t] (2 * (54 * 571 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 61702 = 1373) (by decide : step^[15] 1373 = 734)) (by decide : step^[15] 734 = 65)) (by decide : step^[15] 65 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_572 :
    ∃ t : ℕ, step^[t] (2 * (54 * 572 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 61810 = 2750) (by decide : step^[15] 2750 = 490)) (by decide : step^[13] 490 = 2))⟩
private theorem exists_573 :
    ∃ t : ℕ, step^[t] (2 * (54 * 573 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 61918 = 132245) (by decide : step^[15] 132245 = 70611)) (by decide : step^[15] 70611 = 904858)) (by decide : step^[15] 904858 = 40262)) (by decide : step^[15] 40262 = 298)) (by decide : step^[14] 298 = 2))⟩
private theorem exists_574 :
    ∃ t : ℕ, step^[t] (2 * (54 * 574 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 62026 = 2760) (by decide : step^[15] 2760 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_575 :
    ∃ t : ℕ, step^[t] (2 * (54 * 575 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 62134 = 33178) (by decide : step^[15] 33178 = 1478)) (by decide : step^[11] 1478 = 2))⟩
private theorem exists_576 :
    ∃ t : ℕ, step^[t] (2 * (54 * 576 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 62242 = 1385) (by decide : step^[15] 1385 = 123)) (by decide : step^[15] 123 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_577 :
    ∃ t : ℕ, step^[t] (2 * (54 * 577 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 62350 = 16646) (by decide : step^[15] 16646 = 742)) (by decide : step^[15] 742 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_578 :
    ∃ t : ℕ, step^[t] (2 * (54 * 578 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 62458 = 133406) (by decide : step^[15] 133406 = 494)) (by decide : step^[15] 494 = 44)) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_579 :
    ∃ t : ℕ, step^[t] (2 * (54 * 579 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 62566 = 5568) (by decide : step^[15] 5568 = 17846)) (by decide : step^[15] 17846 = 38122)) (by decide : step^[15] 38122 = 1697)) (by decide : step^[15] 1697 = 75)) (by decide : step^[7] 75 = 2))⟩
private theorem exists_580 :
    ∃ t : ℕ, step^[t] (2 * (54 * 580 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 62674 = 5577) (by decide : step^[15] 5577 = 248)) (by decide : step^[12] 248 = 2))⟩
private theorem exists_581 :
    ∃ t : ℕ, step^[t] (2 * (54 * 581 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 62782 = 134090) (by decide : step^[15] 134090 = 143206)) (by decide : step^[15] 143206 = 44)) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_582 :
    ∃ t : ℕ, step^[t] (2 * (54 * 582 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 62890 = 2806) (by decide : step^[15] 2806 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_583 :
    ∃ t : ℕ, step^[t] (2 * (54 * 583 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 62998 = 67282) (by decide : step^[15] 67282 = 71854)) (by decide : step^[15] 71854 = 266)) (by decide : step^[15] 266 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_584 :
    ∃ t : ℕ, step^[t] (2 * (54 * 584 + 17)) = 2 :=
  ⟨_, (by decide : step^[15] 63106 = 2)⟩
private theorem exists_585 :
    ∃ t : ℕ, step^[t] (2 * (54 * 585 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 63214 = 5626) (by decide : step^[15] 5626 = 6014)) (by decide : step^[15] 6014 = 12848)) (by decide : step^[15] 12848 = 6862)) (by decide : step^[15] 6862 = 14660)) (by decide : step^[15] 14660 = 15656)) (by decide : step^[15] 15656 = 16721)) (by decide : step^[15] 16721 = 2976)) (by decide : step^[15] 2976 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_586 :
    ∃ t : ℕ, step^[t] (2 * (54 * 586 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 63322 = 2818) (by decide : step^[15] 2818 = 1510)) (by decide : step^[15] 1510 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_587 :
    ∃ t : ℕ, step^[t] (2 * (54 * 587 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 63430 = 5650) (by decide : step^[15] 5650 = 1509)) (by decide : step^[15] 1509 = 1618)) (by decide : step^[15] 1618 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_588 :
    ∃ t : ℕ, step^[t] (2 * (54 * 588 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 63538 = 67858) (by decide : step^[15] 67858 = 72467)) (by decide : step^[15] 72467 = 3224)) (by decide : step^[15] 3224 = 1726)) (by decide : step^[15] 1726 = 154)) (by decide : step^[14] 154 = 2))⟩
private theorem exists_589 :
    ∃ t : ℕ, step^[t] (2 * (54 * 589 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 63646 = 19) (by decide : step^[15] 19 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_590 :
    ∃ t : ℕ, step^[t] (2 * (54 * 590 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 63754 = 710) (by decide : step^[15] 710 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_591 :
    ∃ t : ℕ, step^[t] (2 * (54 * 591 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 63862 = 136402) (by decide : step^[15] 136402 = 12138)) (by decide : step^[15] 12138 = 135)) (by decide : step^[15] 135 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_592 :
    ∃ t : ℕ, step^[t] (2 * (54 * 592 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 63970 = 118) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_593 :
    ∃ t : ℕ, step^[t] (2 * (54 * 593 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 64078 = 5702) (by decide : step^[15] 5702 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_594 :
    ∃ t : ℕ, step^[t] (2 * (54 * 594 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 64186 = 1428) (by decide : step^[15] 1428 = 1526)) (by decide : step^[15] 1526 = 816)) (by decide : step^[15] 816 = 110)) (by decide : step^[15] 110 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_595 :
    ∃ t : ℕ, step^[t] (2 * (54 * 595 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 64294 = 11446) (by decide : step^[15] 11446 = 12226)) (by decide : step^[15] 12226 = 6530)) (by decide : step^[15] 6530 = 36)) (by decide : step^[15] 36 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_596 :
    ∃ t : ℕ, step^[t] (2 * (54 * 596 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 64402 = 2866) (by decide : step^[15] 2866 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_597 :
    ∃ t : ℕ, step^[t] (2 * (54 * 597 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 64510 = 275561) (by decide : step^[15] 275561 = 294266)) (by decide : step^[15] 294266 = 13094)) (by decide : step^[15] 13094 = 48)) (by decide : step^[15] 48 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_598 :
    ∃ t : ℕ, step^[t] (2 * (54 * 598 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 64618 = 242) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_599 :
    ∃ t : ℕ, step^[t] (2 * (54 * 599 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 64726 = 8640) (by decide : step^[15] 8640 = 1153)) (by decide : step^[15] 1153 = 617)) (by decide : step^[15] 617 = 1322)) (by decide : step^[15] 1322 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_600 :
    ∃ t : ℕ, step^[t] (2 * (54 * 600 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 64834 = 1442) (by decide : step^[15] 1442 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩

private theorem block_451_475 (i : ℕ) (hlo : 451 ≤ i) (hhi : i ≤ 475) :
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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

def H1 : Prop := ∀ i : ℕ, 450 < i → i ≤ 600 → ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2

def H2 : Prop := ∀ i : ℕ, 600 < i → ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2

theorem H1_holds : H1 := by
  intro i hlo hhi
  have hl : 451 ≤ i := by omega
  exact of_range i hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 i hlo
  by_cases hle : i ≤ 600
  · exact h1 i hlo hle
  · exact h2 i (by omega)

end OMA.R_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
