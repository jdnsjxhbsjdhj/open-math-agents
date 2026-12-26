import OMAReductions.R_oeis_a401314_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1 at i = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a401314_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_601 :
    ∃ t : ℕ, step^[t] (2 * (9 * 601 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10832 = 5784) (by decide : step^[15] 5784 = 1545)) (by decide : step^[15] 1545 = 1654)) (by decide : step^[15] 1654 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_602 :
    ∃ t : ℕ, step^[t] (2 * (9 * 602 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10850 = 2902) (by decide : step^[15] 2902 = 64)) (by decide : step^[15] 64 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_603 :
    ∃ t : ℕ, step^[t] (2 * (9 * 603 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10868 = 483) (by decide : step^[15] 483 = 258)) (by decide : step^[15] 258 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_604 :
    ∃ t : ℕ, step^[t] (2 * (9 * 604 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 10886 = 5818) (by decide : step^[15] 5818 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_605 :
    ∃ t : ℕ, step^[t] (2 * (9 * 605 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 10904 = 2912) (by decide : step^[15] 2912 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_606 :
    ∃ t : ℕ, step^[t] (2 * (9 * 606 + 7)) = 2 :=
  ⟨_, (by decide : step^[6] 10922 = 2)⟩
private theorem exists_607 :
    ∃ t : ℕ, step^[t] (2 * (9 * 607 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 10940 = 140210) (by decide : step^[15] 140210 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_608 :
    ∃ t : ℕ, step^[t] (2 * (9 * 608 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10958 = 23408) (by decide : step^[15] 23408 = 24998)) (by decide : step^[15] 24998 = 4450)) (by decide : step^[15] 4450 = 598)) (by decide : step^[15] 598 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_609 :
    ∃ t : ℕ, step^[t] (2 * (9 * 609 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10976 = 488) (by decide : step^[15] 488 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_610 :
    ∃ t : ℕ, step^[t] (2 * (9 * 610 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10994 = 11744) (by decide : step^[15] 11744 = 6272)) (by decide : step^[15] 6272 = 838)) (by decide : step^[15] 838 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_611 :
    ∃ t : ℕ, step^[t] (2 * (9 * 611 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 11012 = 2940) (by decide : step^[15] 2940 = 65)) (by decide : step^[15] 65 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_612 :
    ∃ t : ℕ, step^[t] (2 * (9 * 612 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11030 = 982) (by decide : step^[15] 982 = 1052)) (by decide : step^[15] 1052 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_613 :
    ∃ t : ℕ, step^[t] (2 * (9 * 613 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 11048 = 5900) (by decide : step^[15] 5900 = 262)) (by decide : step^[15] 262 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_614 :
    ∃ t : ℕ, step^[t] (2 * (9 * 614 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11066 = 23650) (by decide : step^[15] 23650 = 25270)) (by decide : step^[15] 25270 = 1124)) (by decide : step^[15] 1124 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_615 :
    ∃ t : ℕ, step^[t] (2 * (9 * 615 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11084 = 5919) (by decide : step^[15] 5919 = 1053)) (by decide : step^[15] 1053 = 563)) (by decide : step^[15] 563 = 14458)) (by decide : step^[15] 14458 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_616 :
    ∃ t : ℕ, step^[t] (2 * (9 * 616 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 11102 = 5930) (by decide : step^[15] 5930 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_617 :
    ∃ t : ℕ, step^[t] (2 * (9 * 617 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11120 = 11876) (by decide : step^[15] 11876 = 528)) (by decide : step^[15] 528 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_618 :
    ∃ t : ℕ, step^[t] (2 * (9 * 618 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11138 = 20) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_619 :
    ∃ t : ℕ, step^[t] (2 * (9 * 619 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11156 = 23830) (by decide : step^[15] 23830 = 2122)) (by decide : step^[15] 2122 = 47)) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_620 :
    ∃ t : ℕ, step^[t] (2 * (9 * 620 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11174 = 11938) (by decide : step^[15] 11938 = 531)) (by decide : step^[15] 531 = 284)) (by decide : step^[15] 284 = 1834)) (by decide : step^[15] 1834 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_621 :
    ∃ t : ℕ, step^[t] (2 * (9 * 621 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 11192 = 249) (by decide : step^[15] 249 = 538)) (by decide : step^[15] 538 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_622 :
    ∃ t : ℕ, step^[t] (2 * (9 * 622 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11210 = 11986) (by decide : step^[15] 11986 = 533)) (by decide : step^[15] 533 = 143)) (by decide : step^[15] 143 = 154)) (by decide : step^[14] 154 = 2))⟩
private theorem exists_623 :
    ∃ t : ℕ, step^[t] (2 * (9 * 623 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 11228 = 1499) (by decide : step^[15] 1499 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_624 :
    ∃ t : ℕ, step^[t] (2 * (9 * 624 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 11246 = 12014) (by decide : step^[15] 12014 = 1070)) (by decide : step^[13] 1070 = 2))⟩
private theorem exists_625 :
    ∃ t : ℕ, step^[t] (2 * (9 * 625 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11264 = 62) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_626 :
    ∃ t : ℕ, step^[t] (2 * (9 * 626 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 11282 = 3014) (by decide : step^[12] 3014 = 2))⟩
private theorem exists_627 :
    ∃ t : ℕ, step^[t] (2 * (9 * 627 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11300 = 24137) (by decide : step^[15] 24137 = 25778)) (by decide : step^[15] 25778 = 27538)) (by decide : step^[15] 27538 = 306)) (by decide : step^[15] 306 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_628 :
    ∃ t : ℕ, step^[t] (2 * (9 * 628 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 11318 = 24178) (by decide : step^[15] 24178 = 538)) (by decide : step^[15] 538 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_629 :
    ∃ t : ℕ, step^[t] (2 * (9 * 629 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11336 = 6054) (by decide : step^[15] 6054 = 6470)) (by decide : step^[15] 6470 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_630 :
    ∃ t : ℕ, step^[t] (2 * (9 * 630 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11354 = 506) (by decide : step^[15] 506 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_631 :
    ∃ t : ℕ, step^[t] (2 * (9 * 631 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 11372 = 24298) (by decide : step^[15] 24298 = 542)) (by decide : step^[15] 542 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_632 :
    ∃ t : ℕ, step^[t] (2 * (9 * 632 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11390 = 2027) (by decide : step^[15] 2027 = 2166)) (by decide : step^[15] 2166 = 96)) (by decide : step^[15] 96 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_633 :
    ∃ t : ℕ, step^[t] (2 * (9 * 633 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 11408 = 254) (by decide : step^[15] 254 = 546)) (by decide : step^[15] 546 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_634 :
    ∃ t : ℕ, step^[t] (2 * (9 * 634 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11426 = 6106) (by decide : step^[15] 6106 = 3266)) (by decide : step^[15] 3266 = 36)) (by decide : step^[15] 36 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_635 :
    ∃ t : ℕ, step^[t] (2 * (9 * 635 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 11444 = 509) (by decide : step^[15] 509 = 272)) (by decide : step^[15] 272 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_636 :
    ∃ t : ℕ, step^[t] (2 * (9 * 636 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 11462 = 42) (by decide : step^[2] 42 = 2))⟩
private theorem exists_637 :
    ∃ t : ℕ, step^[t] (2 * (9 * 637 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 11480 = 255) (by decide : step^[15] 255 = 26242)) (by decide : step^[15] 26242 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_638 :
    ∃ t : ℕ, step^[t] (2 * (9 * 638 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 11498 = 1025) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_639 :
    ∃ t : ℕ, step^[t] (2 * (9 * 639 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11516 = 73798) (by decide : step^[15] 73798 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_640 :
    ∃ t : ℕ, step^[t] (2 * (9 * 640 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 11534 = 3082) (by decide : step^[15] 3082 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_641 :
    ∃ t : ℕ, step^[t] (2 * (9 * 641 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11552 = 1546) (by decide : step^[15] 1546 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_642 :
    ∃ t : ℕ, step^[t] (2 * (9 * 642 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 11570 = 6182) (by decide : step^[15] 6182 = 275)) (by decide : step^[15] 275 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_643 :
    ∃ t : ℕ, step^[t] (2 * (9 * 643 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 11588 = 515) (by decide : step^[15] 515 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_644 :
    ∃ t : ℕ, step^[t] (2 * (9 * 644 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11606 = 1550) (by decide : step^[15] 1550 = 830)) (by decide : step^[15] 830 = 888)) (by decide : step^[15] 888 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_645 :
    ∃ t : ℕ, step^[t] (2 * (9 * 645 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11624 = 12418) (by decide : step^[15] 12418 = 276)) (by decide : step^[15] 276 = 3554)) (by decide : step^[15] 3554 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_646 :
    ∃ t : ℕ, step^[t] (2 * (9 * 646 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11642 = 518) (by decide : step^[15] 518 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_647 :
    ∃ t : ℕ, step^[t] (2 * (9 * 647 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 11660 = 12453) (by decide : step^[15] 12453 = 554)) (by decide : step^[8] 554 = 2))⟩
private theorem exists_648 :
    ∃ t : ℕ, step^[t] (2 * (9 * 648 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11678 = 49894) (by decide : step^[15] 49894 = 2220)) (by decide : step^[15] 2220 = 1187)) (by decide : step^[15] 1187 = 30454)) (by decide : step^[15] 30454 = 16262)) (by decide : step^[15] 16262 = 17374)) (by decide : step^[15] 17374 = 18555)) (by decide : step^[15] 18555 = 39634)) (by decide : step^[15] 39634 = 3527)) (by decide : step^[15] 3527 = 78)) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_649 :
    ∃ t : ℕ, step^[t] (2 * (9 * 649 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11696 = 149902) (by decide : step^[15] 149902 = 6670)) (by decide : step^[15] 6670 = 14254)) (by decide : step^[15] 14254 = 30454)) (by decide : step^[15] 30454 = 16262)) (by decide : step^[15] 16262 = 17374)) (by decide : step^[15] 17374 = 18555)) (by decide : step^[15] 18555 = 39634)) (by decide : step^[15] 39634 = 3527)) (by decide : step^[15] 3527 = 78)) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_650 :
    ∃ t : ℕ, step^[t] (2 * (9 * 650 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11714 = 12514) (by decide : step^[15] 12514 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_651 :
    ∃ t : ℕ, step^[t] (2 * (9 * 651 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11732 = 12529) (by decide : step^[15] 12529 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_652 :
    ∃ t : ℕ, step^[t] (2 * (9 * 652 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 11750 = 12554) (by decide : step^[15] 12554 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_653 :
    ∃ t : ℕ, step^[t] (2 * (9 * 653 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 11768 = 43) (by decide : step^[15] 43 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_654 :
    ∃ t : ℕ, step^[t] (2 * (9 * 654 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11786 = 526) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_655 :
    ∃ t : ℕ, step^[t] (2 * (9 * 655 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 11804 = 262) (by decide : step^[15] 262 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_656 :
    ∃ t : ℕ, step^[t] (2 * (9 * 656 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11822 = 2105) (by decide : step^[15] 2105 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_657 :
    ∃ t : ℕ, step^[t] (2 * (9 * 657 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11840 = 3161) (by decide : step^[15] 3161 = 3382)) (by decide : step^[15] 3382 = 3614)) (by decide : step^[15] 3614 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_658 :
    ∃ t : ℕ, step^[t] (2 * (9 * 658 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11858 = 1055) (by decide : step^[15] 1055 = 2255)) (by decide : step^[15] 2255 = 28910)) (by decide : step^[15] 28910 = 2573)) (by decide : step^[15] 2573 = 65974)) (by decide : step^[15] 65974 = 2935)) (by decide : step^[15] 2935 = 6270)) (by decide : step^[15] 6270 = 6698)) (by decide : step^[15] 6698 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_659 :
    ∃ t : ℕ, step^[t] (2 * (9 * 659 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11876 = 528) (by decide : step^[15] 528 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_660 :
    ∃ t : ℕ, step^[t] (2 * (9 * 660 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11894 = 530) (by decide : step^[15] 530 = 286)) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_661 :
    ∃ t : ℕ, step^[t] (2 * (9 * 661 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11912 = 530) (by decide : step^[15] 530 = 286)) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_662 :
    ∃ t : ℕ, step^[t] (2 * (9 * 662 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11930 = 531) (by decide : step^[15] 531 = 284)) (by decide : step^[15] 284 = 1834)) (by decide : step^[15] 1834 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_663 :
    ∃ t : ℕ, step^[t] (2 * (9 * 663 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 11948 = 66) (by decide : step^[15] 66 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_664 :
    ∃ t : ℕ, step^[t] (2 * (9 * 664 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 11966 = 1066) (by decide : step^[15] 1066 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_665 :
    ∃ t : ℕ, step^[t] (2 * (9 * 665 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 11984 = 66) (by decide : step^[15] 66 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_666 :
    ∃ t : ℕ, step^[t] (2 * (9 * 666 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 12002 = 538) (by decide : step^[15] 538 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_667 :
    ∃ t : ℕ, step^[t] (2 * (9 * 667 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12020 = 6418) (by decide : step^[15] 6418 = 6857)) (by decide : step^[15] 6857 = 1222)) (by decide : step^[15] 1222 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_668 :
    ∃ t : ℕ, step^[t] (2 * (9 * 668 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 12038 = 536) (by decide : step^[12] 536 = 2))⟩
private theorem exists_669 :
    ∃ t : ℕ, step^[t] (2 * (9 * 669 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12056 = 12878) (by decide : step^[15] 12878 = 6878)) (by decide : step^[15] 6878 = 3674)) (by decide : step^[15] 3674 = 41)) (by decide : step^[15] 41 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_670 :
    ∃ t : ℕ, step^[t] (2 * (9 * 670 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 12074 = 539) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_671 :
    ∃ t : ℕ, step^[t] (2 * (9 * 671 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12092 = 12914) (by decide : step^[15] 12914 = 6898)) (by decide : step^[15] 6898 = 7370)) (by decide : step^[15] 7370 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_672 :
    ∃ t : ℕ, step^[t] (2 * (9 * 672 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12110 = 6467) (by decide : step^[15] 6467 = 6910)) (by decide : step^[15] 6910 = 14762)) (by decide : step^[15] 14762 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_673 :
    ∃ t : ℕ, step^[t] (2 * (9 * 673 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12128 = 12958) (by decide : step^[15] 12958 = 27682)) (by decide : step^[15] 27682 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_674 :
    ∃ t : ℕ, step^[t] (2 * (9 * 674 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 12146 = 67) (by decide : step^[15] 67 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_675 :
    ∃ t : ℕ, step^[t] (2 * (9 * 675 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12164 = 6495) (by decide : step^[15] 6495 = 166486)) (by decide : step^[15] 166486 = 308)) (by decide : step^[15] 308 = 330)) (by decide : step^[15] 330 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_676 :
    ∃ t : ℕ, step^[t] (2 * (9 * 676 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 12182 = 5) (by decide : step^[7] 5 = 2))⟩
private theorem exists_677 :
    ∃ t : ℕ, step^[t] (2 * (9 * 677 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12200 = 26062) (by decide : step^[15] 26062 = 27833)) (by decide : step^[15] 27833 = 29726)) (by decide : step^[15] 29726 = 5291)) (by decide : step^[15] 5291 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_678 :
    ∃ t : ℕ, step^[t] (2 * (9 * 678 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12218 = 1088) (by decide : step^[15] 1088 = 146)) (by decide : step^[15] 146 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_679 :
    ∃ t : ℕ, step^[t] (2 * (9 * 679 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12236 = 274) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_680 :
    ∃ t : ℕ, step^[t] (2 * (9 * 680 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 12254 = 1090) (by decide : step^[15] 1090 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_681 :
    ∃ t : ℕ, step^[t] (2 * (9 * 681 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 12272 = 157282) (by decide : step^[15] 157282 = 291)) (by decide : step^[15] 291 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_682 :
    ∃ t : ℕ, step^[t] (2 * (9 * 682 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 12290 = 1642) (by decide : step^[15] 1642 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_683 :
    ∃ t : ℕ, step^[t] (2 * (9 * 683 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 12308 = 157738) (by decide : step^[15] 157738 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_684 :
    ∃ t : ℕ, step^[t] (2 * (9 * 684 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12326 = 1097) (by decide : step^[15] 1097 = 195)) (by decide : step^[15] 195 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_685 :
    ∃ t : ℕ, step^[t] (2 * (9 * 685 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 12344 = 11) (by decide : step^[8] 11 = 2))⟩
private theorem exists_686 :
    ∃ t : ℕ, step^[t] (2 * (9 * 686 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 12362 = 275) (by decide : step^[15] 275 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_687 :
    ∃ t : ℕ, step^[t] (2 * (9 * 687 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 12380 = 6611) (by decide : step^[15] 6611 = 3530)) (by decide : step^[15] 3530 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_688 :
    ∃ t : ℕ, step^[t] (2 * (9 * 688 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12398 = 26486) (by decide : step^[15] 26486 = 2357)) (by decide : step^[15] 2357 = 1259)) (by decide : step^[15] 1259 = 1346)) (by decide : step^[15] 1346 = 180)) (by decide : step^[15] 180 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_689 :
    ∃ t : ℕ, step^[t] (2 * (9 * 689 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12416 = 1658) (by decide : step^[15] 1658 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_690 :
    ∃ t : ℕ, step^[t] (2 * (9 * 690 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12434 = 26566) (by decide : step^[15] 26566 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_691 :
    ∃ t : ℕ, step^[t] (2 * (9 * 691 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12452 = 6650) (by decide : step^[15] 6650 = 1184)) (by decide : step^[15] 1184 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_692 :
    ∃ t : ℕ, step^[t] (2 * (9 * 692 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12470 = 13319) (by decide : step^[15] 13319 = 1185)) (by decide : step^[15] 1185 = 1268)) (by decide : step^[15] 1268 = 1355)) (by decide : step^[15] 1355 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_693 :
    ∃ t : ℕ, step^[t] (2 * (9 * 693 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 12488 = 278) (by decide : step^[15] 278 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_694 :
    ∃ t : ℕ, step^[t] (2 * (9 * 694 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12506 = 1113) (by decide : step^[15] 1113 = 598)) (by decide : step^[15] 598 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_695 :
    ∃ t : ℕ, step^[t] (2 * (9 * 695 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12524 = 6694) (by decide : step^[15] 6694 = 7154)) (by decide : step^[15] 7154 = 79)) (by decide : step^[15] 79 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_696 :
    ∃ t : ℕ, step^[t] (2 * (9 * 696 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12542 = 26790) (by decide : step^[15] 26790 = 57226)) (by decide : step^[15] 57226 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_697 :
    ∃ t : ℕ, step^[t] (2 * (9 * 697 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12560 = 279) (by decide : step^[15] 279 = 3590)) (by decide : step^[15] 3590 = 962)) (by decide : step^[15] 962 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_698 :
    ∃ t : ℕ, step^[t] (2 * (9 * 698 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 12578 = 6722) (by decide : step^[15] 6722 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_699 :
    ∃ t : ℕ, step^[t] (2 * (9 * 699 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12596 = 13452) (by decide : step^[15] 13452 = 598)) (by decide : step^[15] 598 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_700 :
    ∃ t : ℕ, step^[t] (2 * (9 * 700 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 12614 = 93) (by decide : step^[15] 93 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_701 :
    ∃ t : ℕ, step^[t] (2 * (9 * 701 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 12632 = 3374) (by decide : step^[15] 3374 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_702 :
    ∃ t : ℕ, step^[t] (2 * (9 * 702 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 12650 = 566) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_703 :
    ∃ t : ℕ, step^[t] (2 * (9 * 703 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12668 = 6766) (by decide : step^[15] 6766 = 14458)) (by decide : step^[15] 14458 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_704 :
    ∃ t : ℕ, step^[t] (2 * (9 * 704 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 12686 = 564) (by decide : step^[15] 564 = 302)) (by decide : step^[8] 302 = 2))⟩
private theorem exists_705 :
    ∃ t : ℕ, step^[t] (2 * (9 * 705 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 12704 = 566) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_706 :
    ∃ t : ℕ, step^[t] (2 * (9 * 706 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12722 = 1133) (by decide : step^[15] 1133 = 1211)) (by decide : step^[15] 1211 = 5182)) (by decide : step^[15] 5182 = 230)) (by decide : step^[15] 230 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_707 :
    ∃ t : ℕ, step^[t] (2 * (9 * 707 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12740 = 81638) (by decide : step^[15] 81638 = 3634)) (by decide : step^[15] 3634 = 7774)) (by decide : step^[15] 7774 = 346)) (by decide : step^[15] 346 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_708 :
    ∃ t : ℕ, step^[t] (2 * (9 * 708 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 12758 = 6814) (by decide : step^[15] 6814 = 606)) (by decide : step^[15] 606 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_709 :
    ∃ t : ℕ, step^[t] (2 * (9 * 709 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 12776 = 568) (by decide : step^[8] 568 = 2))⟩
private theorem exists_710 :
    ∃ t : ℕ, step^[t] (2 * (9 * 710 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 12794 = 2278) (by decide : step^[15] 2278 = 1222)) (by decide : step^[15] 1222 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_711 :
    ∃ t : ℕ, step^[t] (2 * (9 * 711 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 12812 = 6842) (by decide : step^[15] 6842 = 305)) (by decide : step^[15] 305 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_712 :
    ∃ t : ℕ, step^[t] (2 * (9 * 712 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 12830 = 1142) (by decide : step^[15] 1142 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_713 :
    ∃ t : ℕ, step^[t] (2 * (9 * 713 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12848 = 6862) (by decide : step^[15] 6862 = 14660)) (by decide : step^[15] 14660 = 15656)) (by decide : step^[15] 15656 = 16721)) (by decide : step^[15] 16721 = 2976)) (by decide : step^[15] 2976 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_714 :
    ∃ t : ℕ, step^[t] (2 * (9 * 714 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 12866 = 574) (by decide : step^[15] 574 = 25)) (by decide : step^[15] 25 = 2))⟩
private theorem exists_715 :
    ∃ t : ℕ, step^[t] (2 * (9 * 715 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12884 = 27519) (by decide : step^[15] 27519 = 1410614)) (by decide : step^[15] 1410614 = 3012713)) (by decide : step^[15] 3012713 = 536198)) (by decide : step^[15] 536198 = 23858)) (by decide : step^[15] 23858 = 25486)) (by decide : step^[15] 25486 = 3402)) (by decide : step^[15] 3402 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_716 :
    ∃ t : ℕ, step^[t] (2 * (9 * 716 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 12902 = 1150) (by decide : step^[15] 1150 = 102)) (by decide : step^[15] 102 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_717 :
    ∃ t : ℕ, step^[t] (2 * (9 * 717 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 12920 = 575) (by decide : step^[15] 575 = 14762)) (by decide : step^[15] 14762 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_718 :
    ∃ t : ℕ, step^[t] (2 * (9 * 718 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 12938 = 288) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_719 :
    ∃ t : ℕ, step^[t] (2 * (9 * 719 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12956 = 6918) (by decide : step^[15] 6918 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_720 :
    ∃ t : ℕ, step^[t] (2 * (9 * 720 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 12974 = 144) (by decide : step^[15] 144 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_721 :
    ∃ t : ℕ, step^[t] (2 * (9 * 721 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 12992 = 6938) (by decide : step^[15] 6938 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_722 :
    ∃ t : ℕ, step^[t] (2 * (9 * 722 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13010 = 290) (by decide : step^[15] 290 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_723 :
    ∃ t : ℕ, step^[t] (2 * (9 * 723 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13028 = 290) (by decide : step^[15] 290 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_724 :
    ∃ t : ℕ, step^[t] (2 * (9 * 724 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13046 = 1742) (by decide : step^[15] 1742 = 3725)) (by decide : step^[15] 3725 = 95498)) (by decide : step^[15] 95498 = 1062)) (by decide : step^[15] 1062 = 47)) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_725 :
    ∃ t : ℕ, step^[t] (2 * (9 * 725 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13064 = 146) (by decide : step^[15] 146 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_726 :
    ∃ t : ℕ, step^[t] (2 * (9 * 726 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 13082 = 24) (by decide : step^[14] 24 = 2))⟩
private theorem exists_727 :
    ∃ t : ℕ, step^[t] (2 * (9 * 727 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 13100 = 291) (by decide : step^[15] 291 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_728 :
    ∃ t : ℕ, step^[t] (2 * (9 * 728 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 13118 = 14010) (by decide : step^[15] 14010 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_729 :
    ∃ t : ℕ, step^[t] (2 * (9 * 729 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13136 = 3507) (by decide : step^[15] 3507 = 179818)) (by decide : step^[15] 179818 = 333)) (by decide : step^[15] 333 = 8566)) (by decide : step^[15] 8566 = 762)) (by decide : step^[15] 762 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_730 :
    ∃ t : ℕ, step^[t] (2 * (9 * 730 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13154 = 293) (by decide : step^[15] 293 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_731 :
    ∃ t : ℕ, step^[t] (2 * (9 * 731 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13172 = 84406) (by decide : step^[15] 84406 = 7511)) (by decide : step^[15] 7511 = 668)) (by decide : step^[15] 668 = 357)) (by decide : step^[14] 357 = 2))⟩
private theorem exists_732 :
    ∃ t : ℕ, step^[t] (2 * (9 * 732 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13190 = 28186) (by decide : step^[15] 28186 = 2510)) (by decide : step^[15] 2510 = 1341)) (by decide : step^[15] 1341 = 718)) (by decide : step^[15] 718 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_733 :
    ∃ t : ℕ, step^[t] (2 * (9 * 733 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 13208 = 74) (by decide : step^[13] 74 = 2))⟩
private theorem exists_734 :
    ∃ t : ℕ, step^[t] (2 * (9 * 734 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13226 = 1186) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_735 :
    ∃ t : ℕ, step^[t] (2 * (9 * 735 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13244 = 14144) (by decide : step^[15] 14144 = 90638)) (by decide : step^[15] 90638 = 96794)) (by decide : step^[15] 96794 = 179)) (by decide : step^[15] 179 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_736 :
    ∃ t : ℕ, step^[t] (2 * (9 * 736 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13262 = 28330) (by decide : step^[15] 28330 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_737 :
    ∃ t : ℕ, step^[t] (2 * (9 * 737 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 13280 = 24) (by decide : step^[14] 24 = 2))⟩
private theorem exists_738 :
    ∃ t : ℕ, step^[t] (2 * (9 * 738 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13298 = 3551) (by decide : step^[15] 3551 = 91034)) (by decide : step^[15] 91034 = 2026)) (by decide : step^[15] 2026 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_739 :
    ∃ t : ℕ, step^[t] (2 * (9 * 739 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13316 = 3555) (by decide : step^[15] 3555 = 45574)) (by decide : step^[15] 45574 = 12170)) (by decide : step^[15] 12170 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_740 :
    ∃ t : ℕ, step^[t] (2 * (9 * 740 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13334 = 1187) (by decide : step^[15] 1187 = 30454)) (by decide : step^[15] 30454 = 16262)) (by decide : step^[15] 16262 = 17374)) (by decide : step^[15] 17374 = 18555)) (by decide : step^[15] 18555 = 39634)) (by decide : step^[15] 39634 = 3527)) (by decide : step^[15] 3527 = 78)) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_741 :
    ∃ t : ℕ, step^[t] (2 * (9 * 741 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 13352 = 3566) (by decide : step^[15] 3566 = 3814)) (by decide : step^[15] 3814 = 170)) (by decide : step^[3] 170 = 2))⟩
private theorem exists_742 :
    ∃ t : ℕ, step^[t] (2 * (9 * 742 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 13370 = 298) (by decide : step^[14] 298 = 2))⟩
private theorem exists_743 :
    ∃ t : ℕ, step^[t] (2 * (9 * 743 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 13388 = 7150) (by decide : step^[15] 7150 = 636)) (by decide : step^[15] 636 = 682)) (by decide : step^[4] 682 = 2))⟩
private theorem exists_744 :
    ∃ t : ℕ, step^[t] (2 * (9 * 744 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13406 = 14318) (by decide : step^[15] 14318 = 1274)) (by decide : step^[15] 1274 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_745 :
    ∃ t : ℕ, step^[t] (2 * (9 * 745 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13424 = 344086) (by decide : step^[15] 344086 = 7655)) (by decide : step^[15] 7655 = 1362)) (by decide : step^[15] 1362 = 2915)) (by decide : step^[15] 2915 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_746 :
    ∃ t : ℕ, step^[t] (2 * (9 * 746 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 13442 = 38) (by decide : step^[13] 38 = 2))⟩
private theorem exists_747 :
    ∃ t : ℕ, step^[t] (2 * (9 * 747 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13460 = 28750) (by decide : step^[15] 28750 = 30706)) (by decide : step^[15] 30706 = 16397)) (by decide : step^[15] 16397 = 210134)) (by decide : step^[15] 210134 = 2337)) (by decide : step^[15] 2337 = 104)) (by decide : step^[15] 104 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_748 :
    ∃ t : ℕ, step^[t] (2 * (9 * 748 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13478 = 2399) (by decide : step^[15] 2399 = 61510)) (by decide : step^[15] 61510 = 1370)) (by decide : step^[15] 1370 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_749 :
    ∃ t : ℕ, step^[t] (2 * (9 * 749 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 13496 = 12) (by decide : step^[14] 12 = 2))⟩
private theorem exists_750 :
    ∃ t : ℕ, step^[t] (2 * (9 * 750 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 13514 = 602) (by decide : step^[8] 602 = 2))⟩

private theorem block_601_625 (i : ℕ) (hlo : 601 ≤ i) (hhi : i ≤ 625) :
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
  interval_cases i
  · exact exists_601
  · exact exists_602
  · exact exists_603
  · exact exists_604
  · exact exists_605
  · exact exists_606
  · exact exists_607
  · exact exists_608
  · exact exists_609
  · exact exists_610
  · exact exists_611
  · exact exists_612
  · exact exists_613
  · exact exists_614
  · exact exists_615
  · exact exists_616
  · exact exists_617
  · exact exists_618
  · exact exists_619
  · exact exists_620
  · exact exists_621
  · exact exists_622
  · exact exists_623
  · exact exists_624
  · exact exists_625
private theorem block_626_650 (i : ℕ) (hlo : 626 ≤ i) (hhi : i ≤ 650) :
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
  interval_cases i
  · exact exists_626
  · exact exists_627
  · exact exists_628
  · exact exists_629
  · exact exists_630
  · exact exists_631
  · exact exists_632
  · exact exists_633
  · exact exists_634
  · exact exists_635
  · exact exists_636
  · exact exists_637
  · exact exists_638
  · exact exists_639
  · exact exists_640
  · exact exists_641
  · exact exists_642
  · exact exists_643
  · exact exists_644
  · exact exists_645
  · exact exists_646
  · exact exists_647
  · exact exists_648
  · exact exists_649
  · exact exists_650
private theorem block_651_675 (i : ℕ) (hlo : 651 ≤ i) (hhi : i ≤ 675) :
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
  interval_cases i
  · exact exists_651
  · exact exists_652
  · exact exists_653
  · exact exists_654
  · exact exists_655
  · exact exists_656
  · exact exists_657
  · exact exists_658
  · exact exists_659
  · exact exists_660
  · exact exists_661
  · exact exists_662
  · exact exists_663
  · exact exists_664
  · exact exists_665
  · exact exists_666
  · exact exists_667
  · exact exists_668
  · exact exists_669
  · exact exists_670
  · exact exists_671
  · exact exists_672
  · exact exists_673
  · exact exists_674
  · exact exists_675
private theorem block_676_700 (i : ℕ) (hlo : 676 ≤ i) (hhi : i ≤ 700) :
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
  interval_cases i
  · exact exists_676
  · exact exists_677
  · exact exists_678
  · exact exists_679
  · exact exists_680
  · exact exists_681
  · exact exists_682
  · exact exists_683
  · exact exists_684
  · exact exists_685
  · exact exists_686
  · exact exists_687
  · exact exists_688
  · exact exists_689
  · exact exists_690
  · exact exists_691
  · exact exists_692
  · exact exists_693
  · exact exists_694
  · exact exists_695
  · exact exists_696
  · exact exists_697
  · exact exists_698
  · exact exists_699
  · exact exists_700
private theorem block_701_725 (i : ℕ) (hlo : 701 ≤ i) (hhi : i ≤ 725) :
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
  interval_cases i
  · exact exists_701
  · exact exists_702
  · exact exists_703
  · exact exists_704
  · exact exists_705
  · exact exists_706
  · exact exists_707
  · exact exists_708
  · exact exists_709
  · exact exists_710
  · exact exists_711
  · exact exists_712
  · exact exists_713
  · exact exists_714
  · exact exists_715
  · exact exists_716
  · exact exists_717
  · exact exists_718
  · exact exists_719
  · exact exists_720
  · exact exists_721
  · exact exists_722
  · exact exists_723
  · exact exists_724
  · exact exists_725
private theorem block_726_750 (i : ℕ) (hlo : 726 ≤ i) (hhi : i ≤ 750) :
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
  interval_cases i
  · exact exists_726
  · exact exists_727
  · exact exists_728
  · exact exists_729
  · exact exists_730
  · exact exists_731
  · exact exists_732
  · exact exists_733
  · exact exists_734
  · exact exists_735
  · exact exists_736
  · exact exists_737
  · exact exists_738
  · exact exists_739
  · exact exists_740
  · exact exists_741
  · exact exists_742
  · exact exists_743
  · exact exists_744
  · exact exists_745
  · exact exists_746
  · exact exists_747
  · exact exists_748
  · exact exists_749
  · exact exists_750

private theorem of_range (i : ℕ) (hlo : 601 ≤ i) (hN : i ≤ 750) :
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
  rcases Nat.lt_or_ge i 626 with h626 | h626
  · exact block_601_625 i hlo (Nat.lt_succ_iff.mp h626)
  rcases Nat.lt_or_ge i 651 with h651 | h651
  · exact block_626_650 i h626 (Nat.lt_succ_iff.mp h651)
  rcases Nat.lt_or_ge i 676 with h676 | h676
  · exact block_651_675 i h651 (Nat.lt_succ_iff.mp h676)
  rcases Nat.lt_or_ge i 701 with h701 | h701
  · exact block_676_700 i h676 (Nat.lt_succ_iff.mp h701)
  rcases Nat.lt_or_ge i 726 with h726 | h726
  · exact block_701_725 i h701 (Nat.lt_succ_iff.mp h726)
  exact block_726_750 i h726 hN

def H1 : Prop := ∀ i : ℕ, 600 < i → i ≤ 750 → ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2

def H2 : Prop := ∀ i : ℕ, 750 < i → ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2

theorem H1_holds : H1 := by
  intro i hlo hhi
  have hl : 601 ≤ i := by omega
  exact of_range i hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 i hlo
  by_cases hle : i ≤ 750
  · exact h1 i hlo hle
  · exact h2 i (by omega)

end OMA.R_oeis_a401314_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
