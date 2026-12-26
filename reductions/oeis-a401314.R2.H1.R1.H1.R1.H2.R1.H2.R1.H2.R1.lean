import OMAReductions.R_oeis_a401314_R2_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R2.H1.R1.H1.R1.H2.R1.H2.R1 at i = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a401314_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_451 :
    ∃ t : ℕ, step^[t] (2 * (9 * 451 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8132 = 52114) (by decide : step^[15] 52114 = 96)) (by decide : step^[15] 96 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_452 :
    ∃ t : ℕ, step^[t] (2 * (9 * 452 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8150 = 4353) (by decide : step^[15] 4353 = 48)) (by decide : step^[15] 48 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_453 :
    ∃ t : ℕ, step^[t] (2 * (9 * 453 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 8168 = 363) (by decide : step^[15] 363 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_454 :
    ∃ t : ℕ, step^[t] (2 * (9 * 454 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 8186 = 34990) (by decide : step^[15] 34990 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_455 :
    ∃ t : ℕ, step^[t] (2 * (9 * 455 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8204 = 4382) (by decide : step^[15] 4382 = 2342)) (by decide : step^[15] 2342 = 418)) (by decide : step^[15] 418 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_456 :
    ∃ t : ℕ, step^[t] (2 * (9 * 456 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 8222 = 30) (by decide : step^[11] 30 = 2))⟩
private theorem exists_457 :
    ∃ t : ℕ, step^[t] (2 * (9 * 457 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8240 = 8801) (by decide : step^[15] 8801 = 4702)) (by decide : step^[15] 4702 = 104)) (by decide : step^[15] 104 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_458 :
    ∃ t : ℕ, step^[t] (2 * (9 * 458 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8258 = 4414) (by decide : step^[15] 4414 = 9431)) (by decide : step^[15] 9431 = 5036)) (by decide : step^[15] 5036 = 224)) (by decide : step^[15] 224 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_459 :
    ∃ t : ℕ, step^[t] (2 * (9 * 459 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8276 = 212138) (by decide : step^[15] 212138 = 393)) (by decide : step^[15] 393 = 422)) (by decide : step^[15] 422 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_460 :
    ∃ t : ℕ, step^[t] (2 * (9 * 460 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 8294 = 369) (by decide : step^[10] 369 = 2))⟩
private theorem exists_461 :
    ∃ t : ℕ, step^[t] (2 * (9 * 461 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 8312 = 185) (by decide : step^[15] 185 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_462 :
    ∃ t : ℕ, step^[t] (2 * (9 * 462 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8330 = 15) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_463 :
    ∃ t : ℕ, step^[t] (2 * (9 * 463 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 8348 = 26750) (by decide : step^[15] 26750 = 2380)) (by decide : step^[15] 2380 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_464 :
    ∃ t : ℕ, step^[t] (2 * (9 * 464 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 8366 = 186) (by decide : step^[10] 186 = 2))⟩
private theorem exists_465 :
    ∃ t : ℕ, step^[t] (2 * (9 * 465 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 8384 = 186) (by decide : step^[10] 186 = 2))⟩
private theorem exists_466 :
    ∃ t : ℕ, step^[t] (2 * (9 * 466 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 8402 = 374) (by decide : step^[15] 374 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_467 :
    ∃ t : ℕ, step^[t] (2 * (9 * 467 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 8420 = 4498) (by decide : step^[15] 4498 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_468 :
    ∃ t : ℕ, step^[t] (2 * (9 * 468 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8438 = 375) (by decide : step^[15] 375 = 9638)) (by decide : step^[15] 9638 = 71)) (by decide : step^[15] 71 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_469 :
    ∃ t : ℕ, step^[t] (2 * (9 * 469 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8456 = 377) (by decide : step^[15] 377 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_470 :
    ∃ t : ℕ, step^[t] (2 * (9 * 470 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 8474 = 34) (by decide : step^[6] 34 = 2))⟩
private theorem exists_471 :
    ∃ t : ℕ, step^[t] (2 * (9 * 471 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8492 = 9071) (by decide : step^[15] 9071 = 1614)) (by decide : step^[15] 1614 = 3454)) (by decide : step^[15] 3454 = 3690)) (by decide : step^[15] 3690 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_472 :
    ∃ t : ℕ, step^[t] (2 * (9 * 472 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8510 = 18179) (by decide : step^[15] 18179 = 9707)) (by decide : step^[15] 9707 = 20735)) (by decide : step^[15] 20735 = 2125762)) (by decide : step^[15] 2125762 = 1135022)) (by decide : step^[15] 1135022 = 50502)) (by decide : step^[15] 50502 = 8990)) (by decide : step^[15] 8990 = 800)) (by decide : step^[15] 800 = 215)) (by decide : step^[15] 215 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_473 :
    ∃ t : ℕ, step^[t] (2 * (9 * 473 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 8528 = 1138) (by decide : step^[15] 1138 = 305)) (by decide : step^[15] 305 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_474 :
    ∃ t : ℕ, step^[t] (2 * (9 * 474 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 8546 = 95) (by decide : step^[15] 95 = 102)) (by decide : step^[15] 102 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_475 :
    ∃ t : ℕ, step^[t] (2 * (9 * 475 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 8564 = 109762) (by decide : step^[15] 109762 = 203)) (by decide : step^[15] 203 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_476 :
    ∃ t : ℕ, step^[t] (2 * (9 * 476 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 8582 = 764) (by decide : step^[15] 764 = 204)) (by decide : step^[15] 204 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_477 :
    ∃ t : ℕ, step^[t] (2 * (9 * 477 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 8600 = 191) (by decide : step^[15] 191 = 410)) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_478 :
    ∃ t : ℕ, step^[t] (2 * (9 * 478 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 8618 = 34) (by decide : step^[6] 34 = 2))⟩
private theorem exists_479 :
    ∃ t : ℕ, step^[t] (2 * (9 * 479 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8636 = 110686) (by decide : step^[15] 110686 = 59100)) (by decide : step^[15] 59100 = 657)) (by decide : step^[15] 657 = 29)) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_480 :
    ∃ t : ℕ, step^[t] (2 * (9 * 480 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8654 = 4622) (by decide : step^[15] 4622 = 411)) (by decide : step^[15] 411 = 1762)) (by decide : step^[15] 1762 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_481 :
    ∃ t : ℕ, step^[t] (2 * (9 * 481 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8672 = 96) (by decide : step^[15] 96 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_482 :
    ∃ t : ℕ, step^[t] (2 * (9 * 482 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 8690 = 9286) (by decide : step^[15] 9286 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_483 :
    ∃ t : ℕ, step^[t] (2 * (9 * 483 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8708 = 4650) (by decide : step^[15] 4650 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_484 :
    ∃ t : ℕ, step^[t] (2 * (9 * 484 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8726 = 194) (by decide : step^[15] 194 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_485 :
    ∃ t : ℕ, step^[t] (2 * (9 * 485 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8744 = 18682) (by decide : step^[15] 18682 = 831)) (by decide : step^[15] 831 = 42646)) (by decide : step^[15] 42646 = 1898)) (by decide : step^[15] 1898 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_486 :
    ∃ t : ℕ, step^[t] (2 * (9 * 486 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 8762 = 2342) (by decide : step^[15] 2342 = 418)) (by decide : step^[15] 418 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_487 :
    ∃ t : ℕ, step^[t] (2 * (9 * 487 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8780 = 195) (by decide : step^[15] 195 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_488 :
    ∃ t : ℕ, step^[t] (2 * (9 * 488 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8798 = 2349) (by decide : step^[15] 2349 = 30118)) (by decide : step^[15] 30118 = 5362)) (by decide : step^[15] 5362 = 2866)) (by decide : step^[15] 2866 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_489 :
    ∃ t : ℕ, step^[t] (2 * (9 * 489 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8816 = 112994) (by decide : step^[15] 112994 = 15086)) (by decide : step^[15] 15086 = 2686)) (by decide : step^[15] 2686 = 11482)) (by decide : step^[15] 11482 = 1022)) (by decide : step^[15] 1022 = 4373)) (by decide : step^[15] 4373 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_490 :
    ∃ t : ℕ, step^[t] (2 * (9 * 490 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8834 = 197) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_491 :
    ∃ t : ℕ, step^[t] (2 * (9 * 491 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 8852 = 18908) (by decide : step^[15] 18908 = 10097)) (by decide : step^[15] 10097 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_492 :
    ∃ t : ℕ, step^[t] (2 * (9 * 492 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 8870 = 37906) (by decide : step^[15] 37906 = 843)) (by decide : step^[15] 843 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_493 :
    ∃ t : ℕ, step^[t] (2 * (9 * 493 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 8888 = 8) (by decide : step^[5] 8 = 2))⟩
private theorem exists_494 :
    ∃ t : ℕ, step^[t] (2 * (9 * 494 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8906 = 99) (by decide : step^[15] 99 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_495 :
    ∃ t : ℕ, step^[t] (2 * (9 * 495 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8924 = 99) (by decide : step^[15] 99 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_496 :
    ∃ t : ℕ, step^[t] (2 * (9 * 496 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 8942 = 1592) (by decide : step^[15] 1592 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_497 :
    ∃ t : ℕ, step^[t] (2 * (9 * 497 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8960 = 28714) (by decide : step^[15] 28714 = 320)) (by decide : step^[15] 320 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_498 :
    ∃ t : ℕ, step^[t] (2 * (9 * 498 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8978 = 399) (by decide : step^[15] 399 = 854)) (by decide : step^[15] 854 = 458)) (by decide : step^[15] 458 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_499 :
    ∃ t : ℕ, step^[t] (2 * (9 * 499 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8996 = 9608) (by decide : step^[15] 9608 = 5134)) (by decide : step^[15] 5134 = 228)) (by decide : step^[15] 228 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_500 :
    ∃ t : ℕ, step^[t] (2 * (9 * 500 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9014 = 19258) (by decide : step^[15] 19258 = 41146)) (by decide : step^[15] 41146 = 305)) (by decide : step^[15] 305 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_501 :
    ∃ t : ℕ, step^[t] (2 * (9 * 501 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 9032 = 202) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_502 :
    ∃ t : ℕ, step^[t] (2 * (9 * 502 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 9050 = 201) (by decide : step^[10] 201 = 2))⟩
private theorem exists_503 :
    ∃ t : ℕ, step^[t] (2 * (9 * 503 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9068 = 4846) (by decide : step^[15] 4846 = 863)) (by decide : step^[15] 863 = 922)) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_504 :
    ∃ t : ℕ, step^[t] (2 * (9 * 504 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9086 = 19409) (by decide : step^[15] 19409 = 3455)) (by decide : step^[15] 3455 = 177146)) (by decide : step^[15] 177146 = 378350)) (by decide : step^[15] 378350 = 202018)) (by decide : step^[15] 202018 = 4494)) (by decide : step^[15] 4494 = 2402)) (by decide : step^[15] 2402 = 1294)) (by decide : step^[15] 1294 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_505 :
    ∃ t : ℕ, step^[t] (2 * (9 * 505 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 9104 = 50) (by decide : step^[15] 50 = 2))⟩
private theorem exists_506 :
    ∃ t : ℕ, step^[t] (2 * (9 * 506 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 9122 = 203) (by decide : step^[15] 203 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_507 :
    ∃ t : ℕ, step^[t] (2 * (9 * 507 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9140 = 4882) (by decide : step^[15] 4882 = 5218)) (by decide : step^[15] 5218 = 2794)) (by decide : step^[15] 2794 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_508 :
    ∃ t : ℕ, step^[t] (2 * (9 * 508 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9158 = 206) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_509 :
    ∃ t : ℕ, step^[t] (2 * (9 * 509 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9176 = 51) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_510 :
    ∃ t : ℕ, step^[t] (2 * (9 * 510 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 9194 = 410) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_511 :
    ∃ t : ℕ, step^[t] (2 * (9 * 511 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 9212 = 4919) (by decide : step^[15] 4919 = 5254)) (by decide : step^[15] 5254 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_512 :
    ∃ t : ℕ, step^[t] (2 * (9 * 512 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9230 = 9862) (by decide : step^[15] 9862 = 219)) (by decide : step^[15] 219 = 19)) (by decide : step^[15] 19 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_513 :
    ∃ t : ℕ, step^[t] (2 * (9 * 513 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9248 = 4940) (by decide : step^[15] 4940 = 5278)) (by decide : step^[15] 5278 = 470)) (by decide : step^[15] 470 = 126)) (by decide : step^[15] 126 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_514 :
    ∃ t : ℕ, step^[t] (2 * (9 * 514 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9266 = 826) (by decide : step^[15] 826 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_515 :
    ∃ t : ℕ, step^[t] (2 * (9 * 515 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 9284 = 9915) (by decide : step^[15] 9915 = 882)) (by decide : step^[15] 882 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_516 :
    ∃ t : ℕ, step^[t] (2 * (9 * 516 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 9302 = 17) (by decide : step^[6] 17 = 2))⟩
private theorem exists_517 :
    ∃ t : ℕ, step^[t] (2 * (9 * 517 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 9320 = 4978) (by decide : step^[15] 4978 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_518 :
    ∃ t : ℕ, step^[t] (2 * (9 * 518 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 9338 = 34) (by decide : step^[6] 34 = 2))⟩
private theorem exists_519 :
    ∃ t : ℕ, step^[t] (2 * (9 * 519 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9356 = 9994) (by decide : step^[15] 9994 = 10690)) (by decide : step^[15] 10690 = 11420)) (by decide : step^[15] 11420 = 6098)) (by decide : step^[15] 6098 = 6515)) (by decide : step^[15] 6515 = 167002)) (by decide : step^[15] 167002 = 7431)) (by decide : step^[15] 7431 = 31750)) (by decide : step^[15] 31750 = 29)) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_520 :
    ∃ t : ℕ, step^[t] (2 * (9 * 520 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9374 = 834) (by decide : step^[15] 834 = 224)) (by decide : step^[15] 224 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_521 :
    ∃ t : ℕ, step^[t] (2 * (9 * 521 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 9392 = 60190) (by decide : step^[15] 60190 = 2678)) (by decide : step^[15] 2678 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_522 :
    ∃ t : ℕ, step^[t] (2 * (9 * 522 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 9410 = 209) (by decide : step^[15] 209 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_523 :
    ∃ t : ℕ, step^[t] (2 * (9 * 523 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 9428 = 20138) (by decide : step^[15] 20138 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_524 :
    ∃ t : ℕ, step^[t] (2 * (9 * 524 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 9446 = 420) (by decide : step^[15] 420 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_525 :
    ∃ t : ℕ, step^[t] (2 * (9 * 525 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 9464 = 422) (by decide : step^[15] 422 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_526 :
    ∃ t : ℕ, step^[t] (2 * (9 * 526 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9482 = 5074) (by decide : step^[15] 5074 = 5422)) (by decide : step^[15] 5422 = 970)) (by decide : step^[15] 970 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_527 :
    ∃ t : ℕ, step^[t] (2 * (9 * 527 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 9500 = 30442) (by decide : step^[15] 30442 = 226)) (by decide : step^[5] 226 = 2))⟩
private theorem exists_528 :
    ∃ t : ℕ, step^[t] (2 * (9 * 528 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 9518 = 850) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_529 :
    ∃ t : ℕ, step^[t] (2 * (9 * 529 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 9536 = 61114) (by decide : step^[15] 61114 = 226)) (by decide : step^[5] 226 = 2))⟩
private theorem exists_530 :
    ∃ t : ℕ, step^[t] (2 * (9 * 530 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9554 = 20411) (by decide : step^[15] 20411 = 3634)) (by decide : step^[15] 3634 = 7774)) (by decide : step^[15] 7774 = 346)) (by decide : step^[15] 346 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_531 :
    ∃ t : ℕ, step^[t] (2 * (9 * 531 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9572 = 35) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_532 :
    ∃ t : ℕ, step^[t] (2 * (9 * 532 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9590 = 10246) (by decide : step^[15] 10246 = 1370)) (by decide : step^[15] 1370 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_533 :
    ∃ t : ℕ, step^[t] (2 * (9 * 533 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9608 = 5134) (by decide : step^[15] 5134 = 228)) (by decide : step^[15] 228 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_534 :
    ∃ t : ℕ, step^[t] (2 * (9 * 534 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 9626 = 862) (by decide : step^[15] 862 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_535 :
    ∃ t : ℕ, step^[t] (2 * (9 * 535 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9644 = 2578) (by decide : step^[15] 2578 = 689)) (by decide : step^[15] 689 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_536 :
    ∃ t : ℕ, step^[t] (2 * (9 * 536 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9662 = 71) (by decide : step^[15] 71 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_537 :
    ∃ t : ℕ, step^[t] (2 * (9 * 537 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 9680 = 5170) (by decide : step^[15] 5170 = 230)) (by decide : step^[15] 230 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_538 :
    ∃ t : ℕ, step^[t] (2 * (9 * 538 + 7)) = 2 :=
  ⟨_, (by decide : step^[10] 9698 = 2)⟩
private theorem exists_539 :
    ∃ t : ℕ, step^[t] (2 * (9 * 539 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9716 = 249046) (by decide : step^[15] 249046 = 66488)) (by decide : step^[15] 66488 = 61)) (by decide : step^[15] 61 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_540 :
    ∃ t : ℕ, step^[t] (2 * (9 * 540 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 9734 = 108) (by decide : step^[15] 108 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_541 :
    ∃ t : ℕ, step^[t] (2 * (9 * 541 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9752 = 5210) (by decide : step^[15] 5210 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_542 :
    ∃ t : ℕ, step^[t] (2 * (9 * 542 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 9770 = 4) (by decide : step^[11] 4 = 2))⟩
private theorem exists_543 :
    ∃ t : ℕ, step^[t] (2 * (9 * 543 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 9788 = 2613) (by decide : step^[15] 2613 = 698)) (by decide : step^[15] 698 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_544 :
    ∃ t : ℕ, step^[t] (2 * (9 * 544 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9806 = 20950) (by decide : step^[15] 20950 = 5594)) (by decide : step^[15] 5594 = 249)) (by decide : step^[15] 249 = 538)) (by decide : step^[15] 538 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_545 :
    ∃ t : ℕ, step^[t] (2 * (9 * 545 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 9824 = 2626) (by decide : step^[15] 2626 = 2))⟩
private theorem exists_546 :
    ∃ t : ℕ, step^[t] (2 * (9 * 546 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 9842 = 1314) (by decide : step^[15] 1314 = 29)) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_547 :
    ∃ t : ℕ, step^[t] (2 * (9 * 547 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 9860 = 31594) (by decide : step^[15] 31594 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_548 :
    ∃ t : ℕ, step^[t] (2 * (9 * 548 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9878 = 440) (by decide : step^[15] 440 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_549 :
    ∃ t : ℕ, step^[t] (2 * (9 * 549 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9896 = 21140) (by decide : step^[15] 21140 = 45152)) (by decide : step^[15] 45152 = 24110)) (by decide : step^[15] 24110 = 4292)) (by decide : step^[15] 4292 = 2292)) (by decide : step^[15] 2292 = 1224)) (by decide : step^[15] 1224 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_550 :
    ∃ t : ℕ, step^[t] (2 * (9 * 550 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9914 = 442) (by decide : step^[15] 442 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_551 :
    ∃ t : ℕ, step^[t] (2 * (9 * 551 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9932 = 10610) (by decide : step^[15] 10610 = 11338)) (by decide : step^[15] 11338 = 252)) (by decide : step^[15] 252 = 814)) (by decide : step^[15] 814 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_552 :
    ∃ t : ℕ, step^[t] (2 * (9 * 552 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 9950 = 885) (by decide : step^[15] 885 = 473)) (by decide : step^[15] 473 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_553 :
    ∃ t : ℕ, step^[t] (2 * (9 * 553 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 9968 = 10646) (by decide : step^[15] 10646 = 238)) (by decide : step^[15] 238 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_554 :
    ∃ t : ℕ, step^[t] (2 * (9 * 554 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9986 = 1334) (by decide : step^[15] 1334 = 1427)) (by decide : step^[15] 1427 = 3050)) (by decide : step^[15] 3050 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_555 :
    ∃ t : ℕ, step^[t] (2 * (9 * 555 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10004 = 256426) (by decide : step^[15] 256426 = 951)) (by decide : step^[15] 951 = 2033)) (by decide : step^[15] 2033 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_556 :
    ∃ t : ℕ, step^[t] (2 * (9 * 556 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10022 = 446) (by decide : step^[15] 446 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_557 :
    ∃ t : ℕ, step^[t] (2 * (9 * 557 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10040 = 224) (by decide : step^[15] 224 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_558 :
    ∃ t : ℕ, step^[t] (2 * (9 * 558 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 10058 = 18) (by decide : step^[12] 18 = 2))⟩
private theorem exists_559 :
    ∃ t : ℕ, step^[t] (2 * (9 * 559 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10076 = 5381) (by decide : step^[15] 5381 = 5750)) (by decide : step^[15] 5750 = 512)) (by decide : step^[15] 512 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_560 :
    ∃ t : ℕ, step^[t] (2 * (9 * 560 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10094 = 1798) (by decide : step^[15] 1798 = 161)) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_561 :
    ∃ t : ℕ, step^[t] (2 * (9 * 561 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 10112 = 58) (by decide : step^[11] 58 = 2))⟩
private theorem exists_562 :
    ∃ t : ℕ, step^[t] (2 * (9 * 562 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 10130 = 225) (by decide : step^[15] 225 = 485)) (by decide : step^[15] 485 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_563 :
    ∃ t : ℕ, step^[t] (2 * (9 * 563 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10148 = 451) (by decide : step^[15] 451 = 970)) (by decide : step^[15] 970 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_564 :
    ∃ t : ℕ, step^[t] (2 * (9 * 564 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10166 = 452) (by decide : step^[15] 452 = 2906)) (by decide : step^[15] 2906 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_565 :
    ∃ t : ℕ, step^[t] (2 * (9 * 565 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 10184 = 226) (by decide : step^[5] 226 = 2))⟩
private theorem exists_566 :
    ∃ t : ℕ, step^[t] (2 * (9 * 566 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10202 = 10906) (by decide : step^[15] 10906 = 1943)) (by decide : step^[15] 1943 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_567 :
    ∃ t : ℕ, step^[t] (2 * (9 * 567 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 10220 = 455) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_568 :
    ∃ t : ℕ, step^[t] (2 * (9 * 568 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10238 = 43739) (by decide : step^[15] 43739 = 186838)) (by decide : step^[15] 186838 = 99761)) (by decide : step^[15] 99761 = 370)) (by decide : step^[15] 370 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_569 :
    ∃ t : ℕ, step^[t] (2 * (9 * 569 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10256 = 5477) (by decide : step^[15] 5477 = 2926)) (by decide : step^[15] 2926 = 521)) (by decide : step^[15] 521 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_570 :
    ∃ t : ℕ, step^[t] (2 * (9 * 570 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 10274 = 458) (by decide : step^[15] 458 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_571 :
    ∃ t : ℕ, step^[t] (2 * (9 * 571 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 10292 = 458) (by decide : step^[15] 458 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_572 :
    ∃ t : ℕ, step^[t] (2 * (9 * 572 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 10310 = 1) (by decide : step^[2] 1 = 2))⟩
private theorem exists_573 :
    ∃ t : ℕ, step^[t] (2 * (9 * 573 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 10328 = 57) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_574 :
    ∃ t : ℕ, step^[t] (2 * (9 * 574 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10346 = 466) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_575 :
    ∃ t : ℕ, step^[t] (2 * (9 * 575 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 10364 = 11069) (by decide : step^[15] 11069 = 492)) (by decide : step^[12] 492 = 2))⟩
private theorem exists_576 :
    ∃ t : ℕ, step^[t] (2 * (9 * 576 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 10382 = 2772) (by decide : step^[15] 2772 = 2961)) (by decide : step^[15] 2961 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_577 :
    ∃ t : ℕ, step^[t] (2 * (9 * 577 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10400 = 231) (by decide : step^[15] 231 = 20)) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_578 :
    ∃ t : ℕ, step^[t] (2 * (9 * 578 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 10418 = 9) (by decide : step^[12] 9 = 2))⟩
private theorem exists_579 :
    ∃ t : ℕ, step^[t] (2 * (9 * 579 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 10436 = 11146) (by decide : step^[15] 11146 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_580 :
    ∃ t : ℕ, step^[t] (2 * (9 * 580 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 10454 = 232) (by decide : step^[15] 232 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_581 :
    ∃ t : ℕ, step^[t] (2 * (9 * 581 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10472 = 2798) (by decide : step^[15] 2798 = 249)) (by decide : step^[15] 249 = 538)) (by decide : step^[15] 538 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_582 :
    ∃ t : ℕ, step^[t] (2 * (9 * 582 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10490 = 934) (by decide : step^[15] 934 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_583 :
    ∃ t : ℕ, step^[t] (2 * (9 * 583 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10508 = 935) (by decide : step^[15] 935 = 41)) (by decide : step^[15] 41 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_584 :
    ∃ t : ℕ, step^[t] (2 * (9 * 584 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10526 = 468) (by decide : step^[15] 468 = 6014)) (by decide : step^[15] 6014 = 12848)) (by decide : step^[15] 12848 = 6862)) (by decide : step^[15] 6862 = 14660)) (by decide : step^[15] 14660 = 15656)) (by decide : step^[15] 15656 = 16721)) (by decide : step^[15] 16721 = 2976)) (by decide : step^[15] 2976 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_585 :
    ∃ t : ℕ, step^[t] (2 * (9 * 585 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 10544 = 234) (by decide : step^[12] 234 = 2))⟩
private theorem exists_586 :
    ∃ t : ℕ, step^[t] (2 * (9 * 586 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 10562 = 5642) (by decide : step^[15] 5642 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_587 :
    ∃ t : ℕ, step^[t] (2 * (9 * 587 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10580 = 542374) (by decide : step^[15] 542374 = 96531)) (by decide : step^[15] 96531 = 206170)) (by decide : step^[15] 206170 = 2294)) (by decide : step^[15] 2294 = 614)) (by decide : step^[15] 614 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_588 :
    ∃ t : ℕ, step^[t] (2 * (9 * 588 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10598 = 944) (by decide : step^[15] 944 = 252)) (by decide : step^[15] 252 = 814)) (by decide : step^[15] 814 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_589 :
    ∃ t : ℕ, step^[t] (2 * (9 * 589 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 10616 = 1) (by decide : step^[2] 1 = 2))⟩
private theorem exists_590 :
    ∃ t : ℕ, step^[t] (2 * (9 * 590 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 10634 = 238) (by decide : step^[15] 238 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_591 :
    ∃ t : ℕ, step^[t] (2 * (9 * 591 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 10652 = 17066) (by decide : step^[15] 17066 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_592 :
    ∃ t : ℕ, step^[t] (2 * (9 * 592 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 10670 = 237) (by decide : step^[15] 237 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_593 :
    ∃ t : ℕ, step^[t] (2 * (9 * 593 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 10688 = 2854) (by decide : step^[15] 2854 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_594 :
    ∃ t : ℕ, step^[t] (2 * (9 * 594 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 10706 = 476) (by decide : step^[15] 476 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_595 :
    ∃ t : ℕ, step^[t] (2 * (9 * 595 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 10724 = 238) (by decide : step^[15] 238 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_596 :
    ∃ t : ℕ, step^[t] (2 * (9 * 596 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10742 = 11474) (by decide : step^[15] 11474 = 24514)) (by decide : step^[15] 24514 = 13091)) (by decide : step^[15] 13091 = 6990)) (by decide : step^[15] 6990 = 3734)) (by decide : step^[15] 3734 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_597 :
    ∃ t : ℕ, step^[t] (2 * (9 * 597 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 10760 = 5750) (by decide : step^[15] 5750 = 512)) (by decide : step^[15] 512 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_598 :
    ∃ t : ℕ, step^[t] (2 * (9 * 598 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 10778 = 240) (by decide : step^[15] 240 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_599 :
    ∃ t : ℕ, step^[t] (2 * (9 * 599 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 10796 = 1442) (by decide : step^[15] 1442 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_600 :
    ∃ t : ℕ, step^[t] (2 * (9 * 600 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 10814 = 962) (by decide : step^[15] 962 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩

private theorem block_451_475 (i : ℕ) (hlo : 451 ≤ i) (hhi : i ≤ 475) :
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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

def H1 : Prop := ∀ i : ℕ, 450 < i → i ≤ 600 → ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2

def H2 : Prop := ∀ i : ℕ, 600 < i → ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2

theorem H1_holds : H1 := by
  intro i hlo hhi
  have hl : 451 ≤ i := by omega
  exact of_range i hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 i hlo
  by_cases hle : i ≤ 600
  · exact h1 i hlo hle
  · exact h2 i (by omega)

end OMA.R_oeis_a401314_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
