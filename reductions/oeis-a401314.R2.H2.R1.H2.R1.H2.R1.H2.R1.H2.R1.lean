import OMAReductions.R_oeis_a401314_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R2.H2.R1.H2.R1.H2.R1.H2.R1 at i = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a401314_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_451 :
    ∃ t : ℕ, step^[t] (2 * (162 * 451 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 146446 = 39098) (by decide : step^[15] 39098 = 3482)) (by decide : step^[15] 3482 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_452 :
    ∃ t : ℕ, step^[t] (2 * (162 * 452 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 146770 = 313469) (by decide : step^[15] 313469 = 8033902)) (by decide : step^[15] 8033902 = 1429862)) (by decide : step^[15] 1429862 = 63622)) (by decide : step^[15] 63622 = 2831)) (by decide : step^[15] 2831 = 18146)) (by decide : step^[15] 18146 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_453 :
    ∃ t : ℕ, step^[t] (2 * (162 * 453 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 147094 = 545) (by decide : step^[15] 545 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_454 :
    ∃ t : ℕ, step^[t] (2 * (162 * 454 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 147418 = 78718) (by decide : step^[15] 78718 = 168125)) (by decide : step^[15] 168125 = 1077226)) (by decide : step^[15] 1077226 = 191726)) (by decide : step^[15] 191726 = 34126)) (by decide : step^[15] 34126 = 18222)) (by decide : step^[15] 18222 = 406)) (by decide : step^[15] 406 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_455 :
    ∃ t : ℕ, step^[t] (2 * (162 * 455 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 147742 = 157774) (by decide : step^[15] 157774 = 42122)) (by decide : step^[15] 42122 = 938)) (by decide : step^[13] 938 = 2))⟩
private theorem exists_456 :
    ∃ t : ℕ, step^[t] (2 * (162 * 456 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 148066 = 823) (by decide : step^[15] 823 = 36)) (by decide : step^[15] 36 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_457 :
    ∃ t : ℕ, step^[t] (2 * (162 * 457 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 148390 = 13205) (by decide : step^[15] 13205 = 7054)) (by decide : step^[15] 7054 = 78)) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_458 :
    ∃ t : ℕ, step^[t] (2 * (162 * 458 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 148714 = 551) (by decide : step^[15] 551 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_459 :
    ∃ t : ℕ, step^[t] (2 * (162 * 459 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 149038 = 13263) (by decide : step^[15] 13263 = 28328)) (by decide : step^[15] 28328 = 60506)) (by decide : step^[15] 60506 = 5386)) (by decide : step^[15] 5386 = 722)) (by decide : step^[15] 722 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_460 :
    ∃ t : ℕ, step^[t] (2 * (162 * 460 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 149362 = 39878) (by decide : step^[15] 39878 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_461 :
    ∃ t : ℕ, step^[t] (2 * (162 * 461 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 149686 = 159848) (by decide : step^[15] 159848 = 7112)) (by decide : step^[15] 7112 = 950)) (by decide : step^[15] 950 = 42)) (by decide : step^[2] 42 = 2))⟩
private theorem exists_462 :
    ∃ t : ℕ, step^[t] (2 * (162 * 462 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 150010 = 26699) (by decide : step^[15] 26699 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_463 :
    ∃ t : ℕ, step^[t] (2 * (162 * 463 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 150334 = 160539) (by decide : step^[15] 160539 = 685745)) (by decide : step^[15] 685745 = 7628)) (by decide : step^[15] 7628 = 339)) (by decide : step^[15] 339 = 181)) (by decide : step^[15] 181 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_464 :
    ∃ t : ℕ, step^[t] (2 * (162 * 464 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 150658 = 20114) (by decide : step^[15] 20114 = 1790)) (by decide : step^[15] 1790 = 7654)) (by decide : step^[15] 7654 = 681)) (by decide : step^[15] 681 = 2915)) (by decide : step^[15] 2915 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_465 :
    ∃ t : ℕ, step^[t] (2 * (162 * 465 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 150982 = 6722) (by decide : step^[15] 6722 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_466 :
    ∃ t : ℕ, step^[t] (2 * (162 * 466 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 151306 = 3366) (by decide : step^[15] 3366 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_467 :
    ∃ t : ℕ, step^[t] (2 * (162 * 467 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 151630 = 161926) (by decide : step^[15] 161926 = 7205)) (by decide : step^[15] 7205 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_468 :
    ∃ t : ℕ, step^[t] (2 * (162 * 468 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 151954 = 563) (by decide : step^[15] 563 = 14458)) (by decide : step^[15] 14458 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_469 :
    ∃ t : ℕ, step^[t] (2 * (162 * 469 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 152278 = 81310) (by decide : step^[15] 81310 = 347326)) (by decide : step^[15] 347326 = 30908)) (by decide : step^[15] 30908 = 792178)) (by decide : step^[15] 792178 = 211487)) (by decide : step^[15] 211487 = 225842)) (by decide : step^[15] 225842 = 20098)) (by decide : step^[15] 20098 = 224)) (by decide : step^[15] 224 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_470 :
    ∃ t : ℕ, step^[t] (2 * (162 * 470 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 152602 = 566) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_471 :
    ∃ t : ℕ, step^[t] (2 * (162 * 471 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 152926 = 6804) (by decide : step^[15] 6804 = 14534)) (by decide : step^[15] 14534 = 1295)) (by decide : step^[15] 1295 = 57)) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_472 :
    ∃ t : ℕ, step^[t] (2 * (162 * 472 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 153250 = 81830) (by decide : step^[15] 81830 = 174778)) (by decide : step^[15] 174778 = 1944)) (by decide : step^[15] 1944 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_473 :
    ∃ t : ℕ, step^[t] (2 * (162 * 473 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 153574 = 6833) (by decide : step^[15] 6833 = 152)) (by decide : step^[15] 152 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_474 :
    ∃ t : ℕ, step^[t] (2 * (162 * 474 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 153898 = 285) (by decide : step^[15] 285 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_475 :
    ∃ t : ℕ, step^[t] (2 * (162 * 475 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 154222 = 329386) (by decide : step^[15] 329386 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_476 :
    ∃ t : ℕ, step^[t] (2 * (162 * 476 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 154546 = 1719) (by decide : step^[15] 1719 = 918)) (by decide : step^[15] 918 = 250)) (by decide : step^[15] 250 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_477 :
    ∃ t : ℕ, step^[t] (2 * (162 * 477 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 154870 = 3446) (by decide : step^[15] 3446 = 153)) (by decide : step^[15] 153 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_478 :
    ∃ t : ℕ, step^[t] (2 * (162 * 478 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 155194 = 82870) (by decide : step^[15] 82870 = 3687)) (by decide : step^[15] 3687 = 15754)) (by decide : step^[14] 15754 = 2))⟩
private theorem exists_479 :
    ∃ t : ℕ, step^[t] (2 * (162 * 479 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 155518 = 332150) (by decide : step^[15] 332150 = 354698)) (by decide : step^[15] 354698 = 7892)) (by decide : step^[15] 7892 = 16858)) (by decide : step^[15] 16858 = 375)) (by decide : step^[15] 375 = 9638)) (by decide : step^[15] 9638 = 71)) (by decide : step^[15] 71 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_480 :
    ∃ t : ℕ, step^[t] (2 * (162 * 480 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 155842 = 166426) (by decide : step^[15] 166426 = 7406)) (by decide : step^[15] 7406 = 27)) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_481 :
    ∃ t : ℕ, step^[t] (2 * (162 * 481 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 156166 = 3474) (by decide : step^[15] 3474 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_482 :
    ∃ t : ℕ, step^[t] (2 * (162 * 482 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 156490 = 6963) (by decide : step^[15] 6963 = 14873)) (by decide : step^[15] 14873 = 662)) (by decide : step^[15] 662 = 2))⟩
private theorem exists_483 :
    ∃ t : ℕ, step^[t] (2 * (162 * 483 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 156814 = 6977) (by decide : step^[15] 6977 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_484 :
    ∃ t : ℕ, step^[t] (2 * (162 * 484 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 157138 = 83903) (by decide : step^[15] 83903 = 358394)) (by decide : step^[15] 358394 = 1530898)) (by decide : step^[15] 1530898 = 34058)) (by decide : step^[15] 34058 = 9098)) (by decide : step^[10] 9098 = 2))⟩
private theorem exists_485 :
    ∃ t : ℕ, step^[t] (2 * (162 * 485 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 157462 = 336310) (by decide : step^[15] 336310 = 179570)) (by decide : step^[15] 179570 = 47942)) (by decide : step^[15] 47942 = 2134)) (by decide : step^[15] 2134 = 574)) (by decide : step^[15] 574 = 25)) (by decide : step^[15] 25 = 2))⟩
private theorem exists_486 :
    ∃ t : ℕ, step^[t] (2 * (162 * 486 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 157786 = 1755) (by decide : step^[15] 1755 = 312)) (by decide : step^[14] 312 = 2))⟩
private theorem exists_487 :
    ∃ t : ℕ, step^[t] (2 * (162 * 487 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 158110 = 28140) (by decide : step^[15] 28140 = 104)) (by decide : step^[15] 104 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_488 :
    ∃ t : ℕ, step^[t] (2 * (162 * 488 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 158434 = 1763) (by decide : step^[15] 1763 = 19)) (by decide : step^[15] 19 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_489 :
    ∃ t : ℕ, step^[t] (2 * (162 * 489 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 158758 = 84770) (by decide : step^[15] 84770 = 1886)) (by decide : step^[15] 1886 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_490 :
    ∃ t : ℕ, step^[t] (2 * (162 * 490 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 159082 = 147) (by decide : step^[15] 147 = 158)) (by decide : step^[15] 158 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_491 :
    ∃ t : ℕ, step^[t] (2 * (162 * 491 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 159406 = 3546) (by decide : step^[15] 3546 = 158)) (by decide : step^[15] 158 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_492 :
    ∃ t : ℕ, step^[t] (2 * (162 * 492 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 159730 = 3553) (by decide : step^[15] 3553 = 7594)) (by decide : step^[15] 7594 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_493 :
    ∃ t : ℕ, step^[t] (2 * (162 * 493 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 160054 = 7121) (by decide : step^[15] 7121 = 1268)) (by decide : step^[15] 1268 = 1355)) (by decide : step^[15] 1355 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_494 :
    ∃ t : ℕ, step^[t] (2 * (162 * 494 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 160378 = 28546) (by decide : step^[15] 28546 = 635)) (by decide : step^[15] 635 = 682)) (by decide : step^[4] 682 = 2))⟩
private theorem exists_495 :
    ∃ t : ℕ, step^[t] (2 * (162 * 495 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 160702 = 686446) (by decide : step^[15] 686446 = 61086)) (by decide : step^[15] 61086 = 32618)) (by decide : step^[15] 32618 = 726)) (by decide : step^[15] 726 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_496 :
    ∃ t : ℕ, step^[t] (2 * (162 * 496 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 161026 = 42990) (by decide : step^[15] 42990 = 3826)) (by decide : step^[15] 3826 = 4090)) (by decide : step^[15] 4090 = 17494)) (by decide : step^[15] 17494 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_497 :
    ∃ t : ℕ, step^[t] (2 * (162 * 497 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 161350 = 14362) (by decide : step^[15] 14362 = 320)) (by decide : step^[15] 320 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_498 :
    ∃ t : ℕ, step^[t] (2 * (162 * 498 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 161674 = 12) (by decide : step^[14] 12 = 2))⟩
private theorem exists_499 :
    ∃ t : ℕ, step^[t] (2 * (162 * 499 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 161998 = 172995) (by decide : step^[15] 172995 = 7697)) (by decide : step^[15] 7697 = 28)) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_500 :
    ∃ t : ℕ, step^[t] (2 * (162 * 500 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 162322 = 1805) (by decide : step^[15] 1805 = 3857)) (by decide : step^[15] 3857 = 28)) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_501 :
    ∃ t : ℕ, step^[t] (2 * (162 * 501 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 162646 = 43422) (by decide : step^[15] 43422 = 7728)) (by decide : step^[15] 7728 = 4127)) (by decide : step^[15] 4127 = 8816)) (by decide : step^[15] 8816 = 112994)) (by decide : step^[15] 112994 = 15086)) (by decide : step^[15] 15086 = 2686)) (by decide : step^[15] 2686 = 11482)) (by decide : step^[15] 11482 = 1022)) (by decide : step^[15] 1022 = 4373)) (by decide : step^[15] 4373 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_502 :
    ∃ t : ℕ, step^[t] (2 * (162 * 502 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 162970 = 14506) (by decide : step^[8] 14506 = 2))⟩
private theorem exists_503 :
    ∃ t : ℕ, step^[t] (2 * (162 * 503 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 163294 = 348758) (by decide : step^[15] 348758 = 186218)) (by decide : step^[15] 186218 = 690)) (by decide : step^[15] 690 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_504 :
    ∃ t : ℕ, step^[t] (2 * (162 * 504 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 163618 = 87370) (by decide : step^[15] 87370 = 186622)) (by decide : step^[15] 186622 = 398580)) (by decide : step^[15] 398580 = 425633)) (by decide : step^[15] 425633 = 18938)) (by decide : step^[15] 18938 = 3371)) (by decide : step^[15] 3371 = 1802)) (by decide : step^[15] 1802 = 1942)) (by decide : step^[15] 1942 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_505 :
    ∃ t : ℕ, step^[t] (2 * (162 * 505 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 163942 = 14590) (by decide : step^[15] 14590 = 31164)) (by decide : step^[15] 31164 = 399370)) (by decide : step^[15] 399370 = 2222)) (by decide : step^[15] 2222 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_506 :
    ∃ t : ℕ, step^[t] (2 * (162 * 506 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 164266 = 305) (by decide : step^[15] 305 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_507 :
    ∃ t : ℕ, step^[t] (2 * (162 * 507 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 164590 = 29294) (by decide : step^[15] 29294 = 31286)) (by decide : step^[15] 31286 = 66824)) (by decide : step^[15] 66824 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_508 :
    ∃ t : ℕ, step^[t] (2 * (162 * 508 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 164914 = 611) (by decide : step^[15] 611 = 13)) (by decide : step^[15] 13 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_509 :
    ∃ t : ℕ, step^[t] (2 * (162 * 509 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 165238 = 176458) (by decide : step^[15] 176458 = 188446)) (by decide : step^[15] 188446 = 1397)) (by decide : step^[15] 1397 = 1493)) (by decide : step^[15] 1493 = 16)) (by decide : step^[15] 16 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_510 :
    ∃ t : ℕ, step^[t] (2 * (162 * 510 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 165562 = 7367) (by decide : step^[15] 7367 = 7870)) (by decide : step^[15] 7870 = 1402)) (by decide : step^[15] 1402 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_511 :
    ∃ t : ℕ, step^[t] (2 * (162 * 511 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 165886 = 708587) (by decide : step^[15] 708587 = 756681)) (by decide : step^[15] 756681 = 808042)) (by decide : step^[15] 808042 = 5993)) (by decide : step^[15] 5993 = 533)) (by decide : step^[15] 533 = 143)) (by decide : step^[15] 143 = 154)) (by decide : step^[14] 154 = 2))⟩
private theorem exists_512 :
    ∃ t : ℕ, step^[t] (2 * (162 * 512 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 166210 = 88748) (by decide : step^[15] 88748 = 493)) (by decide : step^[15] 493 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_513 :
    ∃ t : ℕ, step^[t] (2 * (162 * 513 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 166534 = 44462) (by decide : step^[15] 44462 = 3958)) (by decide : step^[15] 3958 = 176)) (by decide : step^[15] 176 = 47)) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_514 :
    ∃ t : ℕ, step^[t] (2 * (162 * 514 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 166858 = 178198) (by decide : step^[15] 178198 = 330)) (by decide : step^[15] 330 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_515 :
    ∃ t : ℕ, step^[t] (2 * (162 * 515 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 167182 = 3719) (by decide : step^[15] 3719 = 165)) (by decide : step^[14] 165 = 2))⟩
private theorem exists_516 :
    ∃ t : ℕ, step^[t] (2 * (162 * 516 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 167506 = 14906) (by decide : step^[15] 14906 = 663)) (by decide : step^[15] 663 = 354)) (by decide : step^[15] 354 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_517 :
    ∃ t : ℕ, step^[t] (2 * (162 * 517 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 167830 = 3734) (by decide : step^[15] 3734 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_518 :
    ∃ t : ℕ, step^[t] (2 * (162 * 518 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 168154 = 14964) (by decide : step^[15] 14964 = 15982)) (by decide : step^[15] 15982 = 1422)) (by decide : step^[15] 1422 = 382)) (by decide : step^[15] 382 = 410)) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_519 :
    ∃ t : ℕ, step^[t] (2 * (162 * 519 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 168478 = 14993) (by decide : step^[15] 14993 = 16018)) (by decide : step^[15] 16018 = 1426)) (by decide : step^[15] 1426 = 2))⟩
private theorem exists_520 :
    ∃ t : ℕ, step^[t] (2 * (162 * 520 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 168802 = 156) (by decide : step^[15] 156 = 506)) (by decide : step^[15] 506 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_521 :
    ∃ t : ℕ, step^[t] (2 * (162 * 521 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 169126 = 30101) (by decide : step^[15] 30101 = 16073)) (by decide : step^[15] 16073 = 2861)) (by decide : step^[15] 2861 = 3056)) (by decide : step^[15] 3056 = 1632)) (by decide : step^[15] 1632 = 110)) (by decide : step^[15] 110 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_522 :
    ∃ t : ℕ, step^[t] (2 * (162 * 522 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 169450 = 15082) (by decide : step^[15] 15082 = 674)) (by decide : step^[15] 674 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_523 :
    ∃ t : ℕ, step^[t] (2 * (162 * 523 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 169774 = 3777) (by decide : step^[15] 3777 = 168)) (by decide : step^[15] 168 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_524 :
    ∃ t : ℕ, step^[t] (2 * (162 * 524 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 170098 = 90826) (by decide : step^[15] 90826 = 2021)) (by decide : step^[13] 2021 = 2))⟩
private theorem exists_525 :
    ∃ t : ℕ, step^[t] (2 * (162 * 525 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 170422 = 15166) (by decide : step^[15] 15166 = 16197)) (by decide : step^[15] 16197 = 360)) (by decide : step^[15] 360 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_526 :
    ∃ t : ℕ, step^[t] (2 * (162 * 526 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 170746 = 7598) (by decide : step^[15] 7598 = 338)) (by decide : step^[15] 338 = 728)) (by decide : step^[15] 728 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_527 :
    ∃ t : ℕ, step^[t] (2 * (162 * 527 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 171070 = 91341) (by decide : step^[15] 91341 = 195083)) (by decide : step^[15] 195083 = 34721)) (by decide : step^[15] 34721 = 1546)) (by decide : step^[15] 1546 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_528 :
    ∃ t : ℕ, step^[t] (2 * (162 * 528 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 171394 = 3813) (by decide : step^[15] 3813 = 2038)) (by decide : step^[15] 2038 = 1090)) (by decide : step^[15] 1090 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_529 :
    ∃ t : ℕ, step^[t] (2 * (162 * 529 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 171718 = 159) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_530 :
    ∃ t : ℕ, step^[t] (2 * (162 * 530 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 172042 = 958) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_531 :
    ∃ t : ℕ, step^[t] (2 * (162 * 531 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 172366 = 184067) (by decide : step^[15] 184067 = 49140)) (by decide : step^[15] 49140 = 52476)) (by decide : step^[15] 52476 = 336238)) (by decide : step^[15] 336238 = 718126)) (by decide : step^[15] 718126 = 5325)) (by decide : step^[15] 5325 = 11375)) (by decide : step^[15] 11375 = 24296)) (by decide : step^[15] 24296 = 270)) (by decide : step^[15] 270 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_532 :
    ∃ t : ℕ, step^[t] (2 * (162 * 532 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 172690 = 3842) (by decide : step^[15] 3842 = 514)) (by decide : step^[15] 514 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_533 :
    ∃ t : ℕ, step^[t] (2 * (162 * 533 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 173014 = 184760) (by decide : step^[15] 184760 = 197314)) (by decide : step^[15] 197314 = 52678)) (by decide : step^[15] 52678 = 195)) (by decide : step^[15] 195 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_534 :
    ∃ t : ℕ, step^[t] (2 * (162 * 534 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 173338 = 15430) (by decide : step^[15] 15430 = 114)) (by decide : step^[15] 114 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_535 :
    ∃ t : ℕ, step^[t] (2 * (162 * 535 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 173662 = 92726) (by decide : step^[15] 92726 = 198044)) (by decide : step^[15] 198044 = 1268926)) (by decide : step^[15] 1268926 = 56460)) (by decide : step^[15] 56460 = 5024)) (by decide : step^[15] 5024 = 674)) (by decide : step^[15] 674 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_536 :
    ∃ t : ℕ, step^[t] (2 * (162 * 536 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 173986 = 7742) (by decide : step^[15] 7742 = 8270)) (by decide : step^[15] 8270 = 4418)) (by decide : step^[15] 4418 = 2362)) (by decide : step^[15] 2362 = 105)) (by decide : step^[15] 105 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_537 :
    ∃ t : ℕ, step^[t] (2 * (162 * 537 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 174310 = 46538) (by decide : step^[15] 46538 = 518)) (by decide : step^[15] 518 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_538 :
    ∃ t : ℕ, step^[t] (2 * (162 * 538 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 174634 = 15550) (by decide : step^[15] 15550 = 57)) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_539 :
    ∃ t : ℕ, step^[t] (2 * (162 * 539 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 174958 = 31139) (by decide : step^[15] 31139 = 399046)) (by decide : step^[15] 399046 = 61)) (by decide : step^[15] 61 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_540 :
    ∃ t : ℕ, step^[t] (2 * (162 * 540 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 175282 = 7799) (by decide : step^[15] 7799 = 399814)) (by decide : step^[15] 399814 = 123)) (by decide : step^[15] 123 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_541 :
    ∃ t : ℕ, step^[t] (2 * (162 * 541 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 175606 = 7813) (by decide : step^[15] 7813 = 4174)) (by decide : step^[15] 4174 = 4462)) (by decide : step^[15] 4462 = 9538)) (by decide : step^[15] 9538 = 1274)) (by decide : step^[15] 1274 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_542 :
    ∃ t : ℕ, step^[t] (2 * (162 * 542 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 175930 = 15656) (by decide : step^[15] 15656 = 16721)) (by decide : step^[15] 16721 = 2976)) (by decide : step^[15] 2976 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_543 :
    ∃ t : ℕ, step^[t] (2 * (162 * 543 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 176254 = 376438) (by decide : step^[15] 376438 = 16750)) (by decide : step^[15] 16750 = 35782)) (by decide : step^[15] 35782 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_544 :
    ∃ t : ℕ, step^[t] (2 * (162 * 544 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 176578 = 188567) (by decide : step^[15] 188567 = 50341)) (by decide : step^[15] 50341 = 26882)) (by decide : step^[15] 26882 = 7178)) (by decide : step^[15] 7178 = 962)) (by decide : step^[15] 962 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_545 :
    ∃ t : ℕ, step^[t] (2 * (162 * 545 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 176902 = 13) (by decide : step^[15] 13 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_546 :
    ∃ t : ℕ, step^[t] (2 * (162 * 546 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 177226 = 94634) (by decide : step^[14] 94634 = 2))⟩
private theorem exists_547 :
    ∃ t : ℕ, step^[t] (2 * (162 * 547 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 177550 = 47402) (by decide : step^[15] 47402 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_548 :
    ∃ t : ℕ, step^[t] (2 * (162 * 548 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 177874 = 7914) (by decide : step^[15] 7914 = 29)) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_549 :
    ∃ t : ℕ, step^[t] (2 * (162 * 549 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 178198 = 330) (by decide : step^[15] 330 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_550 :
    ∃ t : ℕ, step^[t] (2 * (162 * 550 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 178522 = 165) (by decide : step^[14] 165 = 2))⟩
private theorem exists_551 :
    ∃ t : ℕ, step^[t] (2 * (162 * 551 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 178846 = 15915) (by decide : step^[15] 15915 = 708)) (by decide : step^[15] 708 = 189)) (by decide : step^[15] 189 = 1222)) (by decide : step^[15] 1222 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_552 :
    ∃ t : ℕ, step^[t] (2 * (162 * 552 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 179170 = 7973) (by decide : step^[15] 7973 = 177)) (by decide : step^[15] 177 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_553 :
    ∃ t : ℕ, step^[t] (2 * (162 * 553 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 179494 = 15974) (by decide : step^[15] 15974 = 59)) (by decide : step^[15] 59 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_554 :
    ∃ t : ℕ, step^[t] (2 * (162 * 554 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 179818 = 333) (by decide : step^[15] 333 = 8566)) (by decide : step^[15] 8566 = 762)) (by decide : step^[15] 762 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_555 :
    ∃ t : ℕ, step^[t] (2 * (162 * 555 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 180142 = 192374) (by decide : step^[15] 192374 = 356)) (by decide : step^[14] 356 = 2))⟩
private theorem exists_556 :
    ∃ t : ℕ, step^[t] (2 * (162 * 556 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 180466 = 96359) (by decide : step^[15] 96359 = 205800)) (by decide : step^[15] 205800 = 18314)) (by decide : step^[15] 18314 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_557 :
    ∃ t : ℕ, step^[t] (2 * (162 * 557 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 180790 = 386126) (by decide : step^[15] 386126 = 34361)) (by decide : step^[15] 34361 = 764)) (by decide : step^[15] 764 = 204)) (by decide : step^[15] 204 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_558 :
    ∃ t : ℕ, step^[t] (2 * (162 * 558 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 181114 = 193414) (by decide : step^[15] 193414 = 413098)) (by decide : step^[15] 413098 = 18386)) (by decide : step^[15] 18386 = 19637)) (by decide : step^[15] 19637 = 10486)) (by decide : step^[15] 10486 = 5602)) (by decide : step^[15] 5602 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_559 :
    ∃ t : ℕ, step^[t] (2 * (162 * 559 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 181438 = 96878) (by decide : step^[15] 96878 = 206914)) (by decide : step^[15] 206914 = 220966)) (by decide : step^[15] 220966 = 19664)) (by decide : step^[15] 19664 = 31502)) (by decide : step^[15] 31502 = 2806)) (by decide : step^[15] 2806 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_560 :
    ∃ t : ℕ, step^[t] (2 * (162 * 560 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 181762 = 506) (by decide : step^[15] 506 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_561 :
    ∃ t : ℕ, step^[t] (2 * (162 * 561 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 182086 = 337) (by decide : step^[15] 337 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_562 :
    ∃ t : ℕ, step^[t] (2 * (162 * 562 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 182410 = 338) (by decide : step^[15] 338 = 728)) (by decide : step^[15] 728 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_563 :
    ∃ t : ℕ, step^[t] (2 * (162 * 563 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 182734 = 97569) (by decide : step^[15] 97569 = 4342)) (by decide : step^[15] 4342 = 4642)) (by decide : step^[15] 4642 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_564 :
    ∃ t : ℕ, step^[t] (2 * (162 * 564 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 183058 = 4072) (by decide : step^[15] 4072 = 4354)) (by decide : step^[15] 4354 = 48)) (by decide : step^[15] 48 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_565 :
    ∃ t : ℕ, step^[t] (2 * (162 * 565 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 183382 = 170) (by decide : step^[3] 170 = 2))⟩
private theorem exists_566 :
    ∃ t : ℕ, step^[t] (2 * (162 * 566 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 183706 = 681) (by decide : step^[15] 681 = 2915)) (by decide : step^[15] 2915 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_567 :
    ∃ t : ℕ, step^[t] (2 * (162 * 567 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 184030 = 393046) (by decide : step^[15] 393046 = 52466)) (by decide : step^[15] 52466 = 2334)) (by decide : step^[15] 2334 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_568 :
    ∃ t : ℕ, step^[t] (2 * (162 * 568 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 184354 = 8206) (by decide : step^[15] 8206 = 365)) (by decide : step^[15] 365 = 782)) (by decide : step^[15] 782 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_569 :
    ∃ t : ℕ, step^[t] (2 * (162 * 569 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 184678 = 8218) (by decide : step^[15] 8218 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_570 :
    ∃ t : ℕ, step^[t] (2 * (162 * 570 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 185002 = 28) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_571 :
    ∃ t : ℕ, step^[t] (2 * (162 * 571 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 185326 = 395818) (by decide : step^[15] 395818 = 734)) (by decide : step^[15] 734 = 65)) (by decide : step^[15] 65 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_572 :
    ∃ t : ℕ, step^[t] (2 * (162 * 572 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 185650 = 99130) (by decide : step^[15] 99130 = 105866)) (by decide : step^[15] 105866 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_573 :
    ∃ t : ℕ, step^[t] (2 * (162 * 573 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 185974 = 16550) (by decide : step^[15] 16550 = 17678)) (by decide : step^[15] 17678 = 393)) (by decide : step^[15] 393 = 422)) (by decide : step^[15] 422 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_574 :
    ∃ t : ℕ, step^[t] (2 * (162 * 574 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 186298 = 8290) (by decide : step^[15] 8290 = 2218)) (by decide : step^[9] 2218 = 2))⟩
private theorem exists_575 :
    ∃ t : ℕ, step^[t] (2 * (162 * 575 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 186622 = 398580) (by decide : step^[15] 398580 = 425633)) (by decide : step^[15] 425633 = 18938)) (by decide : step^[15] 18938 = 3371)) (by decide : step^[15] 3371 = 1802)) (by decide : step^[15] 1802 = 1942)) (by decide : step^[15] 1942 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_576 :
    ∃ t : ℕ, step^[t] (2 * (162 * 576 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 186946 = 86) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_577 :
    ∃ t : ℕ, step^[t] (2 * (162 * 577 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 187270 = 16665) (by decide : step^[15] 16665 = 2966)) (by decide : step^[15] 2966 = 398)) (by decide : step^[15] 398 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_578 :
    ∃ t : ℕ, step^[t] (2 * (162 * 578 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 187594 = 8350) (by decide : step^[15] 8350 = 743)) (by decide : step^[15] 743 = 1589)) (by decide : step^[15] 1589 = 424)) (by decide : step^[15] 424 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_579 :
    ∃ t : ℕ, step^[t] (2 * (162 * 579 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 187918 = 8361) (by decide : step^[15] 8361 = 35720)) (by decide : step^[15] 35720 = 38150)) (by decide : step^[15] 38150 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_580 :
    ∃ t : ℕ, step^[t] (2 * (162 * 580 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 188242 = 201021) (by decide : step^[15] 201021 = 107333)) (by decide : step^[15] 107333 = 114622)) (by decide : step^[15] 114622 = 20400)) (by decide : step^[15] 20400 = 5446)) (by decide : step^[15] 5446 = 971)) (by decide : step^[15] 971 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_581 :
    ∃ t : ℕ, step^[t] (2 * (162 * 581 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 188566 = 4198) (by decide : step^[15] 4198 = 374)) (by decide : step^[15] 374 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_582 :
    ∃ t : ℕ, step^[t] (2 * (162 * 582 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 188890 = 8405) (by decide : step^[15] 8405 = 4488)) (by decide : step^[15] 4488 = 16)) (by decide : step^[15] 16 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_583 :
    ∃ t : ℕ, step^[t] (2 * (162 * 583 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 189214 = 16838) (by decide : step^[15] 16838 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_584 :
    ∃ t : ℕ, step^[t] (2 * (162 * 584 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 189538 = 8434) (by decide : step^[15] 8434 = 4505)) (by decide : step^[15] 4505 = 401)) (by decide : step^[10] 401 = 2))⟩
private theorem exists_585 :
    ∃ t : ℕ, step^[t] (2 * (162 * 585 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 189862 = 58) (by decide : step^[11] 58 = 2))⟩
private theorem exists_586 :
    ∃ t : ℕ, step^[t] (2 * (162 * 586 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 190186 = 1410) (by decide : step^[15] 1410 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_587 :
    ∃ t : ℕ, step^[t] (2 * (162 * 587 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 190510 = 33910) (by decide : step^[15] 33910 = 1510)) (by decide : step^[15] 1510 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_588 :
    ∃ t : ℕ, step^[t] (2 * (162 * 588 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 190834 = 203794) (by decide : step^[15] 203794 = 4534)) (by decide : step^[15] 4534 = 4846)) (by decide : step^[15] 4846 = 863)) (by decide : step^[15] 863 = 922)) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_589 :
    ∃ t : ℕ, step^[t] (2 * (162 * 589 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 191158 = 8505) (by decide : step^[15] 8505 = 4542)) (by decide : step^[15] 4542 = 9706)) (by decide : step^[15] 9706 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_590 :
    ∃ t : ℕ, step^[t] (2 * (162 * 590 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 191482 = 34080) (by decide : step^[15] 34080 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_591 :
    ∃ t : ℕ, step^[t] (2 * (162 * 591 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 191806 = 409652) (by decide : step^[15] 409652 = 437458)) (by decide : step^[15] 437458 = 934306)) (by decide : step^[15] 934306 = 20786)) (by decide : step^[15] 20786 = 462)) (by decide : step^[15] 462 = 20)) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_592 :
    ∃ t : ℕ, step^[t] (2 * (162 * 592 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 192130 = 1070) (by decide : step^[13] 1070 = 2))⟩
private theorem exists_593 :
    ∃ t : ℕ, step^[t] (2 * (162 * 593 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 192454 = 1427) (by decide : step^[15] 1427 = 3050)) (by decide : step^[15] 3050 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_594 :
    ∃ t : ℕ, step^[t] (2 * (162 * 594 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 192778 = 4289) (by decide : step^[15] 4289 = 2294)) (by decide : step^[15] 2294 = 614)) (by decide : step^[15] 614 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_595 :
    ∃ t : ℕ, step^[t] (2 * (162 * 595 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 193102 = 103106) (by decide : step^[15] 103106 = 27527)) (by decide : step^[15] 27527 = 2450)) (by decide : step^[15] 2450 = 27)) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_596 :
    ∃ t : ℕ, step^[t] (2 * (162 * 596 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 193426 = 103282) (by decide : step^[15] 103282 = 191)) (by decide : step^[15] 191 = 410)) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_597 :
    ∃ t : ℕ, step^[t] (2 * (162 * 597 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 193750 = 4310) (by decide : step^[15] 4310 = 2303)) (by decide : step^[15] 2303 = 236194)) (by decide : step^[15] 236194 = 504466)) (by decide : step^[15] 504466 = 134678)) (by decide : step^[15] 134678 = 71914)) (by decide : step^[15] 71914 = 3202)) (by decide : step^[15] 3202 = 862)) (by decide : step^[15] 862 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_598 :
    ∃ t : ℕ, step^[t] (2 * (162 * 598 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 194074 = 8636) (by decide : step^[15] 8636 = 110686)) (by decide : step^[15] 110686 = 59100)) (by decide : step^[15] 59100 = 657)) (by decide : step^[15] 657 = 29)) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_599 :
    ∃ t : ℕ, step^[t] (2 * (162 * 599 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 194398 = 8650) (by decide : step^[15] 8650 = 96)) (by decide : step^[15] 96 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_600 :
    ∃ t : ℕ, step^[t] (2 * (162 * 600 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 194722 = 8664) (by decide : step^[15] 8664 = 96)) (by decide : step^[15] 96 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩

private theorem block_451_475 (i : ℕ) (hlo : 451 ≤ i) (hhi : i ≤ 475) :
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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

def H1 : Prop := ∀ i : ℕ, 450 < i → i ≤ 600 → ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2

def H2 : Prop := ∀ i : ℕ, 600 < i → ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2

theorem H1_holds : H1 := by
  intro i hlo hhi
  have hl : 451 ≤ i := by omega
  exact of_range i hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 i hlo
  by_cases hle : i ≤ 600
  · exact h1 i hlo hle
  · exact h2 i (by omega)

end OMA.R_oeis_a401314_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
