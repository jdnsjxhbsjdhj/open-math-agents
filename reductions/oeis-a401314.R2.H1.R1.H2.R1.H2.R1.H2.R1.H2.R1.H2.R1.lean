import OMAReductions.R_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at i = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_601 :
    ∃ t : ℕ, step^[t] (2 * (54 * 601 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 64942 = 2890) (by decide : step^[15] 2890 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_602 :
    ∃ t : ℕ, step^[t] (2 * (54 * 602 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 65050 = 2895) (by decide : step^[15] 2895 = 74222)) (by decide : step^[15] 74222 = 6605)) (by decide : step^[15] 6605 = 14110)) (by decide : step^[15] 14110 = 314)) (by decide : step^[15] 314 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_603 :
    ∃ t : ℕ, step^[t] (2 * (54 * 603 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 65158 = 1450) (by decide : step^[11] 1450 = 2))⟩
private theorem exists_604 :
    ∃ t : ℕ, step^[t] (2 * (54 * 604 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 65266 = 34850) (by decide : step^[15] 34850 = 64)) (by decide : step^[15] 64 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_605 :
    ∃ t : ℕ, step^[t] (2 * (54 * 605 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 65374 = 5818) (by decide : step^[15] 5818 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_606 :
    ∃ t : ℕ, step^[t] (2 * (54 * 606 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 65482 = 17486) (by decide : step^[15] 17486 = 1556)) (by decide : step^[15] 1556 = 831)) (by decide : step^[15] 831 = 42646)) (by decide : step^[15] 42646 = 1898)) (by decide : step^[15] 1898 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_607 :
    ∃ t : ℕ, step^[t] (2 * (54 * 607 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 65590 = 70044) (by decide : step^[15] 70044 = 9350)) (by decide : step^[15] 9350 = 418)) (by decide : step^[15] 418 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_608 :
    ∃ t : ℕ, step^[t] (2 * (54 * 608 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 65698 = 243) (by decide : step^[15] 243 = 521)) (by decide : step^[15] 521 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_609 :
    ∃ t : ℕ, step^[t] (2 * (54 * 609 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 65806 = 17570) (by decide : step^[15] 17570 = 9386)) (by decide : step^[15] 9386 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_610 :
    ∃ t : ℕ, step^[t] (2 * (54 * 610 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 65914 = 35198) (by decide : step^[15] 35198 = 75178)) (by decide : step^[15] 75178 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_611 :
    ∃ t : ℕ, step^[t] (2 * (54 * 611 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 66022 = 70510) (by decide : step^[15] 70510 = 12550)) (by decide : step^[15] 12550 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_612 :
    ∃ t : ℕ, step^[t] (2 * (54 * 612 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 66130 = 70622) (by decide : step^[15] 70622 = 75417)) (by decide : step^[15] 75417 = 6711)) (by decide : step^[15] 6711 = 7167)) (by decide : step^[15] 7167 = 734830)) (by decide : step^[15] 734830 = 130784)) (by decide : step^[15] 130784 = 2909)) (by decide : step^[15] 2909 = 129)) (by decide : step^[15] 129 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_613 :
    ∃ t : ℕ, step^[t] (2 * (54 * 613 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 66238 = 11789) (by decide : step^[15] 11789 = 302170)) (by decide : step^[15] 302170 = 26891)) (by decide : step^[15] 26891 = 2393)) (by decide : step^[15] 2393 = 1282)) (by decide : step^[15] 1282 = 28)) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_614 :
    ∃ t : ℕ, step^[t] (2 * (54 * 614 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 66346 = 1478) (by decide : step^[11] 1478 = 2))⟩
private theorem exists_615 :
    ∃ t : ℕ, step^[t] (2 * (54 * 615 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 66454 = 17746) (by decide : step^[15] 17746 = 37907)) (by decide : step^[15] 37907 = 40481)) (by decide : step^[15] 40481 = 43234)) (by decide : step^[15] 43234 = 161)) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_616 :
    ∃ t : ℕ, step^[t] (2 * (54 * 616 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 66562 = 740) (by decide : step^[15] 740 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_617 :
    ∃ t : ℕ, step^[t] (2 * (54 * 617 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 66670 = 284794) (by decide : step^[15] 284794 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_618 :
    ∃ t : ℕ, step^[t] (2 * (54 * 618 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 66778 = 2971) (by decide : step^[15] 2971 = 264)) (by decide : step^[15] 264 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_619 :
    ∃ t : ℕ, step^[t] (2 * (54 * 619 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 66886 = 11906) (by decide : step^[15] 11906 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_620 :
    ∃ t : ℕ, step^[t] (2 * (54 * 620 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 66994 = 248) (by decide : step^[12] 248 = 2))⟩
private theorem exists_621 :
    ∃ t : ℕ, step^[t] (2 * (54 * 621 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 67102 = 5974) (by decide : step^[15] 5974 = 66)) (by decide : step^[15] 66 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_622 :
    ∃ t : ℕ, step^[t] (2 * (54 * 622 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 67210 = 124) (by decide : step^[15] 124 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_623 :
    ∃ t : ℕ, step^[t] (2 * (54 * 623 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 67318 = 35945) (by decide : step^[15] 35945 = 76774)) (by decide : step^[15] 76774 = 3416)) (by decide : step^[15] 3416 = 458)) (by decide : step^[15] 458 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_624 :
    ∃ t : ℕ, step^[t] (2 * (54 * 624 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 67426 = 375) (by decide : step^[15] 375 = 9638)) (by decide : step^[15] 9638 = 71)) (by decide : step^[15] 71 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_625 :
    ∃ t : ℕ, step^[t] (2 * (54 * 625 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 67534 = 6010) (by decide : step^[15] 6010 = 12850)) (by decide : step^[15] 12850 = 47)) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_626 :
    ∃ t : ℕ, step^[t] (2 * (54 * 626 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 67642 = 6020) (by decide : step^[15] 6020 = 38582)) (by decide : step^[15] 38582 = 20602)) (by decide : step^[15] 20602 = 3670)) (by decide : step^[15] 3670 = 82)) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_627 :
    ∃ t : ℕ, step^[t] (2 * (54 * 627 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 67750 = 144706) (by decide : step^[15] 144706 = 38633)) (by decide : step^[15] 38633 = 20628)) (by decide : step^[15] 20628 = 22029)) (by decide : step^[15] 22029 = 564610)) (by decide : step^[15] 564610 = 12561)) (by decide : step^[15] 12561 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_628 :
    ∃ t : ℕ, step^[t] (2 * (54 * 628 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 67858 = 72467) (by decide : step^[15] 72467 = 3224)) (by decide : step^[15] 3224 = 1726)) (by decide : step^[15] 1726 = 154)) (by decide : step^[14] 154 = 2))⟩
private theorem exists_629 :
    ∃ t : ℕ, step^[t] (2 * (54 * 629 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 67966 = 145162) (by decide : step^[15] 145162 = 6459)) (by decide : step^[15] 6459 = 575)) (by decide : step^[15] 575 = 14762)) (by decide : step^[15] 14762 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_630 :
    ∃ t : ℕ, step^[t] (2 * (54 * 630 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 68074 = 252) (by decide : step^[15] 252 = 814)) (by decide : step^[15] 814 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_631 :
    ∃ t : ℕ, step^[t] (2 * (54 * 631 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 68182 = 3034) (by decide : step^[15] 3034 = 814)) (by decide : step^[15] 814 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_632 :
    ∃ t : ℕ, step^[t] (2 * (54 * 632 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 68290 = 36466) (by decide : step^[15] 36466 = 19474)) (by decide : step^[15] 19474 = 10402)) (by decide : step^[15] 10402 = 926)) (by decide : step^[15] 926 = 82)) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_633 :
    ∃ t : ℕ, step^[t] (2 * (54 * 633 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 68398 = 253) (by decide : step^[15] 253 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_634 :
    ∃ t : ℕ, step^[t] (2 * (54 * 634 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 68506 = 3050) (by decide : step^[15] 3050 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_635 :
    ∃ t : ℕ, step^[t] (2 * (54 * 635 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 68614 = 63) (by decide : step^[15] 63 = 136)) (by decide : step^[15] 136 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_636 :
    ∃ t : ℕ, step^[t] (2 * (54 * 636 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 68722 = 764) (by decide : step^[15] 764 = 204)) (by decide : step^[15] 204 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_637 :
    ∃ t : ℕ, step^[t] (2 * (54 * 637 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 68830 = 3062) (by decide : step^[15] 3062 = 3274)) (by decide : step^[15] 3274 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_638 :
    ∃ t : ℕ, step^[t] (2 * (54 * 638 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 68938 = 6135) (by decide : step^[15] 6135 = 6552)) (by decide : step^[15] 6552 = 146)) (by decide : step^[15] 146 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_639 :
    ∃ t : ℕ, step^[t] (2 * (54 * 639 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 69046 = 6144) (by decide : step^[15] 6144 = 410)) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_640 :
    ∃ t : ℕ, step^[t] (2 * (54 * 640 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 69154 = 6155) (by decide : step^[15] 6155 = 548)) (by decide : step^[15] 548 = 1174)) (by decide : step^[15] 1174 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_641 :
    ∃ t : ℕ, step^[t] (2 * (54 * 641 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 69262 = 73966) (by decide : step^[15] 73966 = 3291)) (by decide : step^[15] 3291 = 586)) (by decide : step^[15] 586 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_642 :
    ∃ t : ℕ, step^[t] (2 * (54 * 642 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 69370 = 12347) (by decide : step^[15] 12347 = 549)) (by decide : step^[15] 549 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_643 :
    ∃ t : ℕ, step^[t] (2 * (54 * 643 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 69478 = 130) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_644 :
    ∃ t : ℕ, step^[t] (2 * (54 * 644 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 69586 = 74312) (by decide : step^[15] 74312 = 3306)) (by decide : step^[15] 3306 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_645 :
    ∃ t : ℕ, step^[t] (2 * (54 * 645 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 69694 = 74426) (by decide : step^[15] 74426 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_646 :
    ∃ t : ℕ, step^[t] (2 * (54 * 646 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 69802 = 130) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_647 :
    ∃ t : ℕ, step^[t] (2 * (54 * 647 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 69910 = 74662) (by decide : step^[15] 74662 = 6644)) (by decide : step^[15] 6644 = 170314)) (by decide : step^[15] 170314 = 7578)) (by decide : step^[15] 7578 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_648 :
    ∃ t : ℕ, step^[t] (2 * (54 * 648 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 70018 = 1558) (by decide : step^[15] 1558 = 69)) (by decide : step^[15] 69 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_649 :
    ∃ t : ℕ, step^[t] (2 * (54 * 649 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 70126 = 3120) (by decide : step^[15] 3120 = 3334)) (by decide : step^[15] 3334 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_650 :
    ∃ t : ℕ, step^[t] (2 * (54 * 650 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 70234 = 3130) (by decide : step^[15] 3130 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_651 :
    ∃ t : ℕ, step^[t] (2 * (54 * 651 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 70342 = 3131) (by decide : step^[15] 3131 = 6694)) (by decide : step^[15] 6694 = 7154)) (by decide : step^[15] 7154 = 79)) (by decide : step^[15] 79 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_652 :
    ∃ t : ℕ, step^[t] (2 * (54 * 652 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 70450 = 130) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_653 :
    ∃ t : ℕ, step^[t] (2 * (54 * 653 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 70558 = 75350) (by decide : step^[15] 75350 = 1676)) (by decide : step^[15] 1676 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_654 :
    ∃ t : ℕ, step^[t] (2 * (54 * 654 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 70666 = 1572) (by decide : step^[15] 1572 = 1680)) (by decide : step^[15] 1680 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_655 :
    ∃ t : ℕ, step^[t] (2 * (54 * 655 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 70774 = 3149) (by decide : step^[15] 3149 = 1682)) (by decide : step^[15] 1682 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_656 :
    ∃ t : ℕ, step^[t] (2 * (54 * 656 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 70882 = 3158) (by decide : step^[15] 3158 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_657 :
    ∃ t : ℕ, step^[t] (2 * (54 * 657 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 70990 = 37905) (by decide : step^[15] 37905 = 3374)) (by decide : step^[15] 3374 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_658 :
    ∃ t : ℕ, step^[t] (2 * (54 * 658 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 71098 = 263) (by decide : step^[15] 263 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_659 :
    ∃ t : ℕ, step^[t] (2 * (54 * 659 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 71206 = 3168) (by decide : step^[15] 3168 = 423)) (by decide : step^[15] 423 = 454)) (by decide : step^[6] 454 = 2))⟩
private theorem exists_660 :
    ∃ t : ℕ, step^[t] (2 * (54 * 660 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 71314 = 3173) (by decide : step^[15] 3173 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_661 :
    ∃ t : ℕ, step^[t] (2 * (54 * 661 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 71422 = 305086) (by decide : step^[15] 305086 = 651590)) (by decide : step^[15] 651590 = 57986)) (by decide : step^[15] 57986 = 645)) (by decide : step^[15] 645 = 346)) (by decide : step^[15] 346 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_662 :
    ∃ t : ℕ, step^[t] (2 * (54 * 662 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 71530 = 6370) (by decide : step^[15] 6370 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_663 :
    ∃ t : ℕ, step^[t] (2 * (54 * 663 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 71638 = 3187) (by decide : step^[15] 3187 = 3404)) (by decide : step^[15] 3404 = 909)) (by decide : step^[15] 909 = 46654)) (by decide : step^[15] 46654 = 99646)) (by decide : step^[15] 99646 = 212822)) (by decide : step^[15] 212822 = 56818)) (by decide : step^[15] 56818 = 2528)) (by decide : step^[15] 2528 = 338)) (by decide : step^[15] 338 = 728)) (by decide : step^[15] 728 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_664 :
    ∃ t : ℕ, step^[t] (2 * (54 * 664 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 71746 = 3192) (by decide : step^[15] 3192 = 71)) (by decide : step^[15] 71 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_665 :
    ∃ t : ℕ, step^[t] (2 * (54 * 665 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 71854 = 266) (by decide : step^[15] 266 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_666 :
    ∃ t : ℕ, step^[t] (2 * (54 * 666 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 71962 = 134) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_667 :
    ∃ t : ℕ, step^[t] (2 * (54 * 667 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 72070 = 133) (by decide : step^[11] 133 = 2))⟩
private theorem exists_668 :
    ∃ t : ℕ, step^[t] (2 * (54 * 668 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 72178 = 38542) (by decide : step^[15] 38542 = 20580)) (by decide : step^[15] 20580 = 1834)) (by decide : step^[15] 1834 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_669 :
    ∃ t : ℕ, step^[t] (2 * (54 * 669 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 72286 = 38597) (by decide : step^[15] 38597 = 82438)) (by decide : step^[15] 82438 = 3668)) (by decide : step^[15] 3668 = 7836)) (by decide : step^[15] 7836 = 100438)) (by decide : step^[15] 100438 = 26818)) (by decide : step^[15] 26818 = 1193)) (by decide : step^[15] 1193 = 5102)) (by decide : step^[15] 5102 = 10906)) (by decide : step^[15] 10906 = 1943)) (by decide : step^[15] 1943 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_670 :
    ∃ t : ℕ, step^[t] (2 * (54 * 670 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 72394 = 134) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_671 :
    ∃ t : ℕ, step^[t] (2 * (54 * 671 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 72502 = 77426) (by decide : step^[15] 77426 = 1722)) (by decide : step^[15] 1722 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_672 :
    ∃ t : ℕ, step^[t] (2 * (54 * 672 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 72610 = 269) (by decide : step^[15] 269 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_673 :
    ∃ t : ℕ, step^[t] (2 * (54 * 673 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 72718 = 38830) (by decide : step^[15] 38830 = 82942)) (by decide : step^[15] 82942 = 354293)) (by decide : step^[15] 354293 = 4540090)) (by decide : step^[15] 4540090 = 202010)) (by decide : step^[15] 202010 = 35962)) (by decide : step^[15] 35962 = 3202)) (by decide : step^[15] 3202 = 862)) (by decide : step^[15] 862 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_674 :
    ∃ t : ℕ, step^[t] (2 * (54 * 674 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 72826 = 1620) (by decide : step^[15] 1620 = 3462)) (by decide : step^[15] 3462 = 3706)) (by decide : step^[15] 3706 = 330)) (by decide : step^[15] 330 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_675 :
    ∃ t : ℕ, step^[t] (2 * (54 * 675 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 72934 = 3245) (by decide : step^[15] 3245 = 1733)) (by decide : step^[15] 1733 = 3706)) (by decide : step^[15] 3706 = 330)) (by decide : step^[15] 330 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_676 :
    ∃ t : ℕ, step^[t] (2 * (54 * 676 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 73042 = 156005) (by decide : step^[15] 156005 = 6941)) (by decide : step^[15] 6941 = 3707)) (by decide : step^[15] 3707 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_677 :
    ∃ t : ℕ, step^[t] (2 * (54 * 677 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 73150 = 13019) (by decide : step^[15] 13019 = 55618)) (by decide : step^[15] 55618 = 29699)) (by decide : step^[15] 29699 = 1322)) (by decide : step^[15] 1322 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_678 :
    ∃ t : ℕ, step^[t] (2 * (54 * 678 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 73258 = 68) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_679 :
    ∃ t : ℕ, step^[t] (2 * (54 * 679 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 73366 = 3266) (by decide : step^[15] 3266 = 36)) (by decide : step^[15] 36 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_680 :
    ∃ t : ℕ, step^[t] (2 * (54 * 680 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 73474 = 19618) (by decide : step^[15] 19618 = 436)) (by decide : step^[15] 436 = 467)) (by decide : step^[15] 467 = 250)) (by decide : step^[15] 250 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_681 :
    ∃ t : ℕ, step^[t] (2 * (54 * 681 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 73582 = 6548) (by decide : step^[15] 6548 = 6994)) (by decide : step^[15] 6994 = 622)) (by decide : step^[15] 622 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_682 :
    ∃ t : ℕ, step^[t] (2 * (54 * 682 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 73690 = 1639) (by decide : step^[15] 1639 = 7006)) (by decide : step^[15] 7006 = 7486)) (by decide : step^[15] 7486 = 15992)) (by decide : step^[15] 15992 = 29)) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_683 :
    ∃ t : ℕ, step^[t] (2 * (54 * 683 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 73798 = 274) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_684 :
    ∃ t : ℕ, step^[t] (2 * (54 * 684 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 73906 = 1644) (by decide : step^[15] 1644 = 1762)) (by decide : step^[15] 1762 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_685 :
    ∃ t : ℕ, step^[t] (2 * (54 * 685 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 74014 = 79042) (by decide : step^[15] 79042 = 1758)) (by decide : step^[15] 1758 = 156)) (by decide : step^[15] 156 = 506)) (by decide : step^[15] 506 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_686 :
    ∃ t : ℕ, step^[t] (2 * (54 * 686 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 74122 = 137) (by decide : step^[15] 137 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_687 :
    ∃ t : ℕ, step^[t] (2 * (54 * 687 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 74230 = 79271) (by decide : step^[15] 79271 = 169306)) (by decide : step^[15] 169306 = 1883)) (by decide : step^[15] 1883 = 2012)) (by decide : step^[15] 2012 = 1078)) (by decide : step^[15] 1078 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_688 :
    ∃ t : ℕ, step^[t] (2 * (54 * 688 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 74338 = 9926) (by decide : step^[15] 9926 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_689 :
    ∃ t : ℕ, step^[t] (2 * (54 * 689 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 74446 = 159002) (by decide : step^[15] 159002 = 7078)) (by decide : step^[15] 7078 = 3782)) (by decide : step^[15] 3782 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_690 :
    ∃ t : ℕ, step^[t] (2 * (54 * 690 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 74554 = 79622) (by decide : step^[15] 79622 = 3543)) (by decide : step^[15] 3543 = 1894)) (by decide : step^[15] 1894 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_691 :
    ∃ t : ℕ, step^[t] (2 * (54 * 691 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 74662 = 6644) (by decide : step^[15] 6644 = 170314)) (by decide : step^[15] 170314 = 7578)) (by decide : step^[15] 7578 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_692 :
    ∃ t : ℕ, step^[t] (2 * (54 * 692 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 74770 = 138) (by decide : step^[7] 138 = 2))⟩
private theorem exists_693 :
    ∃ t : ℕ, step^[t] (2 * (54 * 693 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 74878 = 6663) (by decide : step^[15] 6663 = 7118)) (by decide : step^[15] 7118 = 633)) (by decide : step^[15] 633 = 56)) (by decide : step^[4] 56 = 2))⟩
private theorem exists_694 :
    ∃ t : ℕ, step^[t] (2 * (54 * 694 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 74986 = 3338) (by decide : step^[15] 3338 = 898)) (by decide : step^[15] 898 = 970)) (by decide : step^[15] 970 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_695 :
    ∃ t : ℕ, step^[t] (2 * (54 * 695 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 75094 = 20050) (by decide : step^[15] 20050 = 1784)) (by decide : step^[15] 1784 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_696 :
    ∃ t : ℕ, step^[t] (2 * (54 * 696 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 75202 = 40155) (by decide : step^[15] 40155 = 3573)) (by decide : step^[15] 3573 = 1908)) (by decide : step^[15] 1908 = 1019)) (by decide : step^[15] 1019 = 1090)) (by decide : step^[15] 1090 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_697 :
    ∃ t : ℕ, step^[t] (2 * (54 * 697 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 75310 = 6702) (by decide : step^[15] 6702 = 598)) (by decide : step^[15] 598 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_698 :
    ∃ t : ℕ, step^[t] (2 * (54 * 698 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 75418 = 13426) (by decide : step^[15] 13426 = 3586)) (by decide : step^[15] 3586 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_699 :
    ∃ t : ℕ, step^[t] (2 * (54 * 699 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 75526 = 6722) (by decide : step^[15] 6722 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_700 :
    ∃ t : ℕ, step^[t] (2 * (54 * 700 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 75634 = 40390) (by decide : step^[15] 40390 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_701 :
    ∃ t : ℕ, step^[t] (2 * (54 * 701 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 75742 = 161770) (by decide : step^[15] 161770 = 14397)) (by decide : step^[15] 14397 = 640)) (by decide : step^[15] 640 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_702 :
    ∃ t : ℕ, step^[t] (2 * (54 * 702 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 75850 = 20254) (by decide : step^[15] 20254 = 21634)) (by decide : step^[15] 21634 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_703 :
    ∃ t : ℕ, step^[t] (2 * (54 * 703 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 75958 = 81116) (by decide : step^[15] 81116 = 21658)) (by decide : step^[15] 21658 = 1930)) (by decide : step^[13] 1930 = 2))⟩
private theorem exists_704 :
    ∃ t : ℕ, step^[t] (2 * (54 * 704 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 76066 = 1692) (by decide : step^[15] 1692 = 21706)) (by decide : step^[15] 21706 = 483)) (by decide : step^[15] 483 = 258)) (by decide : step^[15] 258 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_705 :
    ∃ t : ℕ, step^[t] (2 * (54 * 705 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 76174 = 3389) (by decide : step^[15] 3389 = 905)) (by decide : step^[15] 905 = 968)) (by decide : step^[15] 968 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_706 :
    ∃ t : ℕ, step^[t] (2 * (54 * 706 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 76282 = 13577) (by decide : step^[15] 13577 = 7250)) (by decide : step^[15] 7250 = 7745)) (by decide : step^[15] 7745 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_707 :
    ∃ t : ℕ, step^[t] (2 * (54 * 707 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 76390 = 3399) (by decide : step^[15] 3399 = 7262)) (by decide : step^[15] 7262 = 7757)) (by decide : step^[15] 7757 = 99418)) (by decide : step^[15] 99418 = 4424)) (by decide : step^[15] 4424 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_708 :
    ∃ t : ℕ, step^[t] (2 * (54 * 708 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 76498 = 283) (by decide : step^[15] 283 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_709 :
    ∃ t : ℕ, step^[t] (2 * (54 * 709 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 76606 = 81807) (by decide : step^[15] 81807 = 87360)) (by decide : step^[15] 87360 = 559750)) (by decide : step^[15] 559750 = 149438)) (by decide : step^[15] 149438 = 319166)) (by decide : step^[15] 319166 = 56806)) (by decide : step^[15] 56806 = 5055)) (by decide : step^[15] 5055 = 21596)) (by decide : step^[15] 21596 = 480)) (by decide : step^[15] 480 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_710 :
    ∃ t : ℕ, step^[t] (2 * (54 * 710 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 76714 = 286) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_711 :
    ∃ t : ℕ, step^[t] (2 * (54 * 711 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 76822 = 6838) (by decide : step^[15] 6838 = 7306)) (by decide : step^[15] 7306 = 82)) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_712 :
    ∃ t : ℕ, step^[t] (2 * (54 * 712 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 76930 = 35) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_713 :
    ∃ t : ℕ, step^[t] (2 * (54 * 713 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 77038 = 13714) (by decide : step^[15] 13714 = 1222)) (by decide : step^[15] 1222 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_714 :
    ∃ t : ℕ, step^[t] (2 * (54 * 714 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 77146 = 1716) (by decide : step^[15] 1716 = 3670)) (by decide : step^[15] 3670 = 82)) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_715 :
    ∃ t : ℕ, step^[t] (2 * (54 * 715 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 77254 = 3442) (by decide : step^[15] 3442 = 922)) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_716 :
    ∃ t : ℕ, step^[t] (2 * (54 * 716 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 77362 = 165238) (by decide : step^[15] 165238 = 176458)) (by decide : step^[15] 176458 = 188446)) (by decide : step^[15] 188446 = 1397)) (by decide : step^[15] 1397 = 1493)) (by decide : step^[15] 1493 = 16)) (by decide : step^[15] 16 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_717 :
    ∃ t : ℕ, step^[t] (2 * (54 * 717 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 77470 = 41366) (by decide : step^[15] 41366 = 920)) (by decide : step^[15] 920 = 250)) (by decide : step^[15] 250 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_718 :
    ∃ t : ℕ, step^[t] (2 * (54 * 718 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 77578 = 3452) (by decide : step^[15] 3452 = 1844)) (by decide : step^[15] 1844 = 3941)) (by decide : step^[15] 3941 = 4211)) (by decide : step^[15] 4211 = 4498)) (by decide : step^[15] 4498 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_719 :
    ∃ t : ℕ, step^[t] (2 * (54 * 719 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 77686 = 1728) (by decide : step^[15] 1728 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_720 :
    ∃ t : ℕ, step^[t] (2 * (54 * 720 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 77794 = 3462) (by decide : step^[15] 3462 = 3706)) (by decide : step^[15] 3706 = 330)) (by decide : step^[15] 330 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_721 :
    ∃ t : ℕ, step^[t] (2 * (54 * 721 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 77902 = 83194) (by decide : step^[15] 83194 = 177694)) (by decide : step^[15] 177694 = 1318)) (by decide : step^[15] 1318 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_722 :
    ∃ t : ℕ, step^[t] (2 * (54 * 722 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 78010 = 6946) (by decide : step^[15] 6946 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_723 :
    ∃ t : ℕ, step^[t] (2 * (54 * 723 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 78118 = 13904) (by decide : step^[15] 13904 = 178198)) (by decide : step^[15] 178198 = 330)) (by decide : step^[15] 330 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_724 :
    ∃ t : ℕ, step^[t] (2 * (54 * 724 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 78226 = 3482) (by decide : step^[15] 3482 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_725 :
    ∃ t : ℕ, step^[t] (2 * (54 * 725 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 78334 = 334610) (by decide : step^[15] 334610 = 14888)) (by decide : step^[15] 14888 = 15902)) (by decide : step^[15] 15902 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_726 :
    ∃ t : ℕ, step^[t] (2 * (54 * 726 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 78442 = 146) (by decide : step^[15] 146 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_727 :
    ∃ t : ℕ, step^[t] (2 * (54 * 727 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 78550 = 1747) (by decide : step^[15] 1747 = 933)) (by decide : step^[15] 933 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_728 :
    ∃ t : ℕ, step^[t] (2 * (54 * 728 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 78658 = 10500) (by decide : step^[15] 10500 = 467)) (by decide : step^[15] 467 = 250)) (by decide : step^[15] 250 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_729 :
    ∃ t : ℕ, step^[t] (2 * (54 * 729 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 78766 = 84118) (by decide : step^[15] 84118 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_730 :
    ∃ t : ℕ, step^[t] (2 * (54 * 730 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 78874 = 74) (by decide : step^[13] 74 = 2))⟩
private theorem exists_731 :
    ∃ t : ℕ, step^[t] (2 * (54 * 731 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 78982 = 146) (by decide : step^[15] 146 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_732 :
    ∃ t : ℕ, step^[t] (2 * (54 * 732 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 79090 = 1759) (by decide : step^[15] 1759 = 90214)) (by decide : step^[15] 90214 = 4014)) (by decide : step^[15] 4014 = 357)) (by decide : step^[14] 357 = 2))⟩
private theorem exists_733 :
    ∃ t : ℕ, step^[t] (2 * (54 * 733 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 79198 = 293) (by decide : step^[15] 293 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_734 :
    ∃ t : ℕ, step^[t] (2 * (54 * 734 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 79306 = 882) (by decide : step^[15] 882 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_735 :
    ∃ t : ℕ, step^[t] (2 * (54 * 735 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 79414 = 169613) (by decide : step^[15] 169613 = 4347026)) (by decide : step^[15] 4347026 = 193419)) (by decide : step^[15] 193419 = 826198)) (by decide : step^[15] 826198 = 220569)) (by decide : step^[15] 220569 = 39257)) (by decide : step^[15] 39257 = 873)) (by decide : step^[15] 873 = 1870)) (by decide : step^[15] 1870 = 41)) (by decide : step^[15] 41 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_736 :
    ∃ t : ℕ, step^[t] (2 * (54 * 736 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 79522 = 3538) (by decide : step^[15] 3538 = 945)) (by decide : step^[15] 945 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_737 :
    ∃ t : ℕ, step^[t] (2 * (54 * 737 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 79630 = 3543) (by decide : step^[15] 3543 = 1894)) (by decide : step^[15] 1894 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_738 :
    ∃ t : ℕ, step^[t] (2 * (54 * 738 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 79738 = 170314) (by decide : step^[15] 170314 = 7578)) (by decide : step^[15] 7578 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_739 :
    ∃ t : ℕ, step^[t] (2 * (54 * 739 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 79846 = 1776) (by decide : step^[15] 1776 = 1898)) (by decide : step^[15] 1898 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_740 :
    ∃ t : ℕ, step^[t] (2 * (54 * 740 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 79954 = 3557) (by decide : step^[15] 3557 = 158)) (by decide : step^[15] 158 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_741 :
    ∃ t : ℕ, step^[t] (2 * (54 * 741 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 80062 = 170998) (by decide : step^[15] 170998 = 7608)) (by decide : step^[15] 7608 = 170)) (by decide : step^[3] 170 = 2))⟩
private theorem exists_742 :
    ∃ t : ℕ, step^[t] (2 * (54 * 742 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 80170 = 1786) (by decide : step^[15] 1786 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_743 :
    ∃ t : ℕ, step^[t] (2 * (54 * 743 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 80278 = 3572) (by decide : step^[15] 3572 = 91582)) (by decide : step^[15] 91582 = 8150)) (by decide : step^[15] 8150 = 4353)) (by decide : step^[15] 4353 = 48)) (by decide : step^[15] 48 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_744 :
    ∃ t : ℕ, step^[t] (2 * (54 * 744 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 80386 = 1788) (by decide : step^[15] 1788 = 478)) (by decide : step^[15] 478 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_745 :
    ∃ t : ℕ, step^[t] (2 * (54 * 745 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 80494 = 171922) (by decide : step^[15] 171922 = 183598)) (by decide : step^[15] 183598 = 16342)) (by decide : step^[15] 16342 = 8727)) (by decide : step^[15] 8727 = 9320)) (by decide : step^[15] 9320 = 4978)) (by decide : step^[15] 4978 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_746 :
    ∃ t : ℕ, step^[t] (2 * (54 * 746 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 80602 = 43042) (by decide : step^[15] 43042 = 1916)) (by decide : step^[15] 1916 = 2050)) (by decide : step^[15] 2050 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_747 :
    ∃ t : ℕ, step^[t] (2 * (54 * 747 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 80710 = 149) (by decide : step^[15] 149 = 161)) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_748 :
    ∃ t : ℕ, step^[t] (2 * (54 * 748 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 80818 = 3598) (by decide : step^[15] 3598 = 320)) (by decide : step^[15] 320 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_749 :
    ∃ t : ℕ, step^[t] (2 * (54 * 749 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 80926 = 7202) (by decide : step^[15] 7202 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_750 :
    ∃ t : ℕ, step^[t] (2 * (54 * 750 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 81034 = 902) (by decide : step^[15] 902 = 1942)) (by decide : step^[15] 1942 = 3)) (by decide : step^[9] 3 = 2))⟩

private theorem block_601_625 (i : ℕ) (hlo : 601 ≤ i) (hhi : i ≤ 625) :
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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

def H1 : Prop := ∀ i : ℕ, 600 < i → i ≤ 750 → ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2

def H2 : Prop := ∀ i : ℕ, 750 < i → ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2

theorem H1_holds : H1 := by
  intro i hlo hhi
  have hl : 601 ≤ i := by omega
  exact of_range i hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 i hlo
  by_cases hle : i ≤ 750
  · exact h1 i hlo hle
  · exact h2 i (by omega)

end OMA.R_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
