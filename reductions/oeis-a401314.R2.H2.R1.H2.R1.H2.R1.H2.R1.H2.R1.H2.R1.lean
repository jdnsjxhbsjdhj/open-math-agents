import OMAReductions.R_oeis_a401314_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at i = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a401314_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_601 :
    ∃ t : ℕ, step^[t] (2 * (162 * 601 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 195046 = 17357) (by decide : step^[15] 17357 = 18536)) (by decide : step^[15] 18536 = 19798)) (by decide : step^[15] 19798 = 2643)) (by decide : step^[15] 2643 = 2823)) (by decide : step^[15] 2823 = 6034)) (by decide : step^[15] 6034 = 3226)) (by decide : step^[12] 3226 = 2))⟩
private theorem exists_602 :
    ∃ t : ℕ, step^[t] (2 * (162 * 602 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 195370 = 182) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_603 :
    ∃ t : ℕ, step^[t] (2 * (162 * 603 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 195694 = 835918) (by decide : step^[15] 835918 = 892655)) (by decide : step^[15] 892655 = 3812966)) (by decide : step^[15] 3812966 = 169658)) (by decide : step^[15] 169658 = 7550)) (by decide : step^[15] 7550 = 8064)) (by decide : step^[15] 8064 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_604 :
    ∃ t : ℕ, step^[t] (2 * (162 * 604 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 196018 = 4361) (by decide : step^[15] 4361 = 2330)) (by decide : step^[15] 2330 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_605 :
    ∃ t : ℕ, step^[t] (2 * (162 * 605 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 196342 = 52418) (by decide : step^[15] 52418 = 1166)) (by decide : step^[15] 1166 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_606 :
    ∃ t : ℕ, step^[t] (2 * (162 * 606 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 196666 = 364) (by decide : step^[15] 364 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_607 :
    ∃ t : ℕ, step^[t] (2 * (162 * 607 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 196990 = 210362) (by decide : step^[15] 210362 = 9360)) (by decide : step^[15] 9360 = 5002)) (by decide : step^[15] 5002 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_608 :
    ∃ t : ℕ, step^[t] (2 * (162 * 608 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 197314 = 52678) (by decide : step^[15] 52678 = 195)) (by decide : step^[15] 195 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_609 :
    ∃ t : ℕ, step^[t] (2 * (162 * 609 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 197638 = 4397) (by decide : step^[15] 4397 = 56362)) (by decide : step^[15] 56362 = 2510)) (by decide : step^[15] 2510 = 1341)) (by decide : step^[15] 1341 = 718)) (by decide : step^[15] 718 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_610 :
    ∃ t : ℕ, step^[t] (2 * (162 * 610 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 197962 = 422818) (by decide : step^[15] 422818 = 18814)) (by decide : step^[15] 18814 = 40186)) (by decide : step^[15] 40186 = 3576)) (by decide : step^[15] 3576 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_611 :
    ∃ t : ℕ, step^[t] (2 * (162 * 611 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 198286 = 105873) (by decide : step^[15] 105873 = 9422)) (by decide : step^[15] 9422 = 838)) (by decide : step^[15] 838 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_612 :
    ∃ t : ℕ, step^[t] (2 * (162 * 612 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 198610 = 212093) (by decide : step^[15] 212093 = 5435746)) (by decide : step^[15] 5435746 = 60465)) (by decide : step^[15] 60465 = 5381)) (by decide : step^[15] 5381 = 5750)) (by decide : step^[15] 5750 = 512)) (by decide : step^[15] 512 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_613 :
    ∃ t : ℕ, step^[t] (2 * (162 * 613 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 198934 = 106222) (by decide : step^[15] 106222 = 9454)) (by decide : step^[15] 9454 = 422)) (by decide : step^[15] 422 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_614 :
    ∃ t : ℕ, step^[t] (2 * (162 * 614 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 199258 = 369) (by decide : step^[10] 369 = 2))⟩
private theorem exists_615 :
    ∃ t : ℕ, step^[t] (2 * (162 * 615 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 199582 = 426262) (by decide : step^[15] 426262 = 18966)) (by decide : step^[15] 18966 = 5066)) (by decide : step^[15] 5066 = 226)) (by decide : step^[5] 226 = 2))⟩
private theorem exists_616 :
    ∃ t : ℕ, step^[t] (2 * (162 * 616 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 199906 = 742) (by decide : step^[15] 742 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_617 :
    ∃ t : ℕ, step^[t] (2 * (162 * 617 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 200230 = 213826) (by decide : step^[15] 213826 = 57086)) (by decide : step^[15] 57086 = 243850)) (by decide : step^[15] 243850 = 21706)) (by decide : step^[15] 21706 = 483)) (by decide : step^[15] 483 = 258)) (by decide : step^[15] 258 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_618 :
    ∃ t : ℕ, step^[t] (2 * (162 * 618 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 200554 = 8926) (by decide : step^[15] 8926 = 794)) (by decide : step^[15] 794 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_619 :
    ∃ t : ℕ, step^[t] (2 * (162 * 619 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 200878 = 4469) (by decide : step^[15] 4469 = 4774)) (by decide : step^[15] 4774 = 20410)) (by decide : step^[15] 20410 = 1817)) (by decide : step^[15] 1817 = 7774)) (by decide : step^[15] 7774 = 346)) (by decide : step^[15] 346 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_620 :
    ∃ t : ℕ, step^[t] (2 * (162 * 620 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 201202 = 8952) (by decide : step^[15] 8952 = 4786)) (by decide : step^[15] 4786 = 1282)) (by decide : step^[15] 1282 = 28)) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_621 :
    ∃ t : ℕ, step^[t] (2 * (162 * 621 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 201526 = 430414) (by decide : step^[15] 430414 = 459629)) (by decide : step^[15] 459629 = 490826)) (by decide : step^[15] 490826 = 524150)) (by decide : step^[15] 524150 = 1943)) (by decide : step^[15] 1943 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_622 :
    ∃ t : ℕ, step^[t] (2 * (162 * 622 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 201850 = 17963) (by decide : step^[15] 17963 = 66)) (by decide : step^[15] 66 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_623 :
    ∃ t : ℕ, step^[t] (2 * (162 * 623 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 202174 = 17991) (by decide : step^[15] 17991 = 19214)) (by decide : step^[15] 19214 = 71)) (by decide : step^[15] 71 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_624 :
    ∃ t : ℕ, step^[t] (2 * (162 * 624 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 202498 = 54062) (by decide : step^[15] 54062 = 200)) (by decide : step^[9] 200 = 2))⟩
private theorem exists_625 :
    ∃ t : ℕ, step^[t] (2 * (162 * 625 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 202822 = 752) (by decide : step^[15] 752 = 402)) (by decide : step^[10] 402 = 2))⟩
private theorem exists_626 :
    ∃ t : ℕ, step^[t] (2 * (162 * 626 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 203146 = 4522) (by decide : step^[10] 4522 = 2))⟩
private theorem exists_627 :
    ∃ t : ℕ, step^[t] (2 * (162 * 627 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 203470 = 434564) (by decide : step^[15] 434564 = 232030)) (by decide : step^[15] 232030 = 123890)) (by decide : step^[15] 123890 = 16538)) (by decide : step^[15] 16538 = 1474)) (by decide : step^[15] 1474 = 789)) (by decide : step^[15] 789 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_628 :
    ∃ t : ℕ, step^[t] (2 * (162 * 628 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 203794 = 4534) (by decide : step^[15] 4534 = 4846)) (by decide : step^[15] 4846 = 863)) (by decide : step^[15] 863 = 922)) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_629 :
    ∃ t : ℕ, step^[t] (2 * (162 * 629 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 204118 = 54494) (by decide : step^[15] 54494 = 29097)) (by decide : step^[15] 29097 = 124294)) (by decide : step^[15] 124294 = 66370)) (by decide : step^[15] 66370 = 17720)) (by decide : step^[15] 17720 = 789)) (by decide : step^[15] 789 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_630 :
    ∃ t : ℕ, step^[t] (2 * (162 * 630 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 204442 = 18194) (by decide : step^[15] 18194 = 9716)) (by decide : step^[15] 9716 = 249046)) (by decide : step^[15] 249046 = 66488)) (by decide : step^[15] 66488 = 61)) (by decide : step^[15] 61 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_631 :
    ∃ t : ℕ, step^[t] (2 * (162 * 631 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 204766 = 218666) (by decide : step^[15] 218666 = 101)) (by decide : step^[15] 101 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_632 :
    ∃ t : ℕ, step^[t] (2 * (162 * 632 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 205090 = 219022) (by decide : step^[15] 219022 = 116945)) (by decide : step^[15] 116945 = 5203)) (by decide : step^[15] 5203 = 133378)) (by decide : step^[15] 133378 = 35609)) (by decide : step^[15] 35609 = 76058)) (by decide : step^[15] 76058 = 1694)) (by decide : step^[15] 1694 = 75)) (by decide : step^[7] 75 = 2))⟩
private theorem exists_633 :
    ∃ t : ℕ, step^[t] (2 * (162 * 633 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 205414 = 9140) (by decide : step^[15] 9140 = 4882)) (by decide : step^[15] 4882 = 5218)) (by decide : step^[15] 5218 = 2794)) (by decide : step^[15] 2794 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_634 :
    ∃ t : ℕ, step^[t] (2 * (162 * 634 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 205738 = 381) (by decide : step^[15] 381 = 2450)) (by decide : step^[15] 2450 = 27)) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_635 :
    ∃ t : ℕ, step^[t] (2 * (162 * 635 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 206062 = 9170) (by decide : step^[15] 9170 = 4898)) (by decide : step^[15] 4898 = 27)) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_636 :
    ∃ t : ℕ, step^[t] (2 * (162 * 636 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 206386 = 18366) (by decide : step^[15] 18366 = 39230)) (by decide : step^[15] 39230 = 83789)) (by decide : step^[15] 83789 = 1073726)) (by decide : step^[15] 1073726 = 573302)) (by decide : step^[15] 573302 = 25510)) (by decide : step^[15] 25510 = 2270)) (by decide : step^[15] 2270 = 2426)) (by decide : step^[15] 2426 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_637 :
    ∃ t : ℕ, step^[t] (2 * (162 * 637 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 206710 = 18395) (by decide : step^[15] 18395 = 19646)) (by decide : step^[15] 19646 = 1748)) (by decide : step^[15] 1748 = 155)) (by decide : step^[15] 155 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_638 :
    ∃ t : ℕ, step^[t] (2 * (162 * 638 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 207034 = 1535) (by decide : step^[15] 1535 = 157462)) (by decide : step^[15] 157462 = 336310)) (by decide : step^[15] 336310 = 179570)) (by decide : step^[15] 179570 = 47942)) (by decide : step^[15] 47942 = 2134)) (by decide : step^[15] 2134 = 574)) (by decide : step^[15] 574 = 25)) (by decide : step^[15] 25 = 2))⟩
private theorem exists_639 :
    ∃ t : ℕ, step^[t] (2 * (162 * 639 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 207358 = 885734) (by decide : step^[15] 885734 = 78821)) (by decide : step^[15] 78821 = 21046)) (by decide : step^[15] 21046 = 44954)) (by decide : step^[15] 44954 = 2002)) (by decide : step^[15] 2002 = 2141)) (by decide : step^[15] 2141 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_640 :
    ∃ t : ℕ, step^[t] (2 * (162 * 640 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 207682 = 13862) (by decide : step^[15] 13862 = 1234)) (by decide : step^[15] 1234 = 1322)) (by decide : step^[15] 1322 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_641 :
    ∃ t : ℕ, step^[t] (2 * (162 * 641 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 208006 = 385) (by decide : step^[15] 385 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_642 :
    ∃ t : ℕ, step^[t] (2 * (162 * 642 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 208330 = 386) (by decide : step^[15] 386 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_643 :
    ∃ t : ℕ, step^[t] (2 * (162 * 643 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 208654 = 9284) (by decide : step^[15] 9284 = 9915)) (by decide : step^[15] 9915 = 882)) (by decide : step^[15] 882 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_644 :
    ∃ t : ℕ, step^[t] (2 * (162 * 644 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 208978 = 111582) (by decide : step^[15] 111582 = 119157)) (by decide : step^[15] 119157 = 127246)) (by decide : step^[15] 127246 = 5662)) (by decide : step^[15] 5662 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_645 :
    ∃ t : ℕ, step^[t] (2 * (162 * 645 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 209302 = 4656) (by decide : step^[15] 4656 = 103)) (by decide : step^[15] 103 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_646 :
    ∃ t : ℕ, step^[t] (2 * (162 * 646 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 209626 = 9327) (by decide : step^[15] 9327 = 19922)) (by decide : step^[15] 19922 = 5319)) (by decide : step^[15] 5319 = 473)) (by decide : step^[15] 473 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_647 :
    ∃ t : ℕ, step^[t] (2 * (162 * 647 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 209950 = 37367) (by decide : step^[15] 37367 = 79808)) (by decide : step^[15] 79808 = 10653)) (by decide : step^[15] 10653 = 5690)) (by decide : step^[15] 5690 = 63)) (by decide : step^[15] 63 = 136)) (by decide : step^[15] 136 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_648 :
    ∃ t : ℕ, step^[t] (2 * (162 * 648 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 210274 = 2339) (by decide : step^[15] 2339 = 1250)) (by decide : step^[15] 1250 = 2))⟩
private theorem exists_649 :
    ∃ t : ℕ, step^[t] (2 * (162 * 649 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 210598 = 37482) (by decide : step^[15] 37482 = 278)) (by decide : step^[15] 278 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_650 :
    ∃ t : ℕ, step^[t] (2 * (162 * 650 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 210922 = 18771) (by decide : step^[15] 18771 = 120278)) (by decide : step^[15] 120278 = 128446)) (by decide : step^[15] 128446 = 11430)) (by decide : step^[15] 11430 = 1017)) (by decide : step^[15] 1017 = 1088)) (by decide : step^[15] 1088 = 146)) (by decide : step^[15] 146 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_651 :
    ∃ t : ℕ, step^[t] (2 * (162 * 651 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 211246 = 4702) (by decide : step^[15] 4702 = 104)) (by decide : step^[15] 104 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_652 :
    ∃ t : ℕ, step^[t] (2 * (162 * 652 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 211570 = 112967) (by decide : step^[15] 112967 = 241271)) (by decide : step^[15] 241271 = 12367078)) (by decide : step^[15] 12367078 = 13206454)) (by decide : step^[15] 13206454 = 587616)) (by decide : step^[15] 587616 = 26146)) (by decide : step^[15] 26146 = 48)) (by decide : step^[15] 48 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_653 :
    ∃ t : ℕ, step^[t] (2 * (162 * 653 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 211894 = 9428) (by decide : step^[15] 9428 = 20138)) (by decide : step^[15] 20138 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_654 :
    ∃ t : ℕ, step^[t] (2 * (162 * 654 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 212218 = 18885) (by decide : step^[15] 18885 = 40337)) (by decide : step^[15] 40337 = 3590)) (by decide : step^[15] 3590 = 962)) (by decide : step^[15] 962 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_655 :
    ∃ t : ℕ, step^[t] (2 * (162 * 655 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 212542 = 226970) (by decide : step^[15] 226970 = 841)) (by decide : step^[15] 841 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_656 :
    ∃ t : ℕ, step^[t] (2 * (162 * 656 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 212866 = 394) (by decide : step^[15] 394 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_657 :
    ∃ t : ℕ, step^[t] (2 * (162 * 657 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 213190 = 4743) (by decide : step^[15] 4743 = 422)) (by decide : step^[15] 422 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_658 :
    ∃ t : ℕ, step^[t] (2 * (162 * 658 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 213514 = 4751) (by decide : step^[15] 4751 = 10150)) (by decide : step^[15] 10150 = 903)) (by decide : step^[15] 903 = 161)) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_659 :
    ∃ t : ℕ, step^[t] (2 * (162 * 659 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 213838 = 114178) (by decide : step^[15] 114178 = 635)) (by decide : step^[15] 635 = 682)) (by decide : step^[4] 682 = 2))⟩
private theorem exists_660 :
    ∃ t : ℕ, step^[t] (2 * (162 * 660 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 214162 = 19058) (by decide : step^[15] 19058 = 10178)) (by decide : step^[15] 10178 = 2718)) (by decide : step^[15] 2718 = 2906)) (by decide : step^[15] 2906 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_661 :
    ∃ t : ℕ, step^[t] (2 * (162 * 661 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 214486 = 9543) (by decide : step^[15] 9543 = 20384)) (by decide : step^[15] 20384 = 454)) (by decide : step^[6] 454 = 2))⟩
private theorem exists_662 :
    ∃ t : ℕ, step^[t] (2 * (162 * 662 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 214810 = 33) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_663 :
    ∃ t : ℕ, step^[t] (2 * (162 * 663 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 215134 = 229738) (by decide : step^[15] 229738 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_664 :
    ∃ t : ℕ, step^[t] (2 * (162 * 664 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 215458 = 115046) (by decide : step^[15] 115046 = 426)) (by decide : step^[6] 426 = 2))⟩
private theorem exists_665 :
    ∃ t : ℕ, step^[t] (2 * (162 * 665 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 215782 = 9602) (by decide : step^[15] 9602 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_666 :
    ∃ t : ℕ, step^[t] (2 * (162 * 666 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 216106 = 4810) (by decide : step^[15] 4810 = 215)) (by decide : step^[15] 215 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_667 :
    ∃ t : ℕ, step^[t] (2 * (162 * 667 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 216430 = 115562) (by decide : step^[15] 115562 = 10286)) (by decide : step^[15] 10286 = 1834)) (by decide : step^[15] 1834 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_668 :
    ∃ t : ℕ, step^[t] (2 * (162 * 668 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 216754 = 9646) (by decide : step^[15] 9646 = 429)) (by decide : step^[15] 429 = 2758)) (by decide : step^[15] 2758 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_669 :
    ∃ t : ℕ, step^[t] (2 * (162 * 669 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 217078 = 115907) (by decide : step^[15] 115907 = 30946)) (by decide : step^[15] 30946 = 2))⟩
private theorem exists_670 :
    ∃ t : ℕ, step^[t] (2 * (162 * 670 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 217402 = 9674) (by decide : step^[15] 9674 = 431)) (by decide : step^[15] 431 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_671 :
    ∃ t : ℕ, step^[t] (2 * (162 * 671 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 217726 = 930022) (by decide : step^[15] 930022 = 41381)) (by decide : step^[15] 41381 = 1841)) (by decide : step^[15] 1841 = 41)) (by decide : step^[15] 41 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_672 :
    ∃ t : ℕ, step^[t] (2 * (162 * 672 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 218050 = 58214) (by decide : step^[15] 58214 = 10366)) (by decide : step^[15] 10366 = 922)) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_673 :
    ∃ t : ℕ, step^[t] (2 * (162 * 673 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 218374 = 19438) (by decide : step^[15] 19438 = 20762)) (by decide : step^[15] 20762 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_674 :
    ∃ t : ℕ, step^[t] (2 * (162 * 674 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 218698 = 405) (by decide : step^[15] 405 = 54)) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_675 :
    ∃ t : ℕ, step^[t] (2 * (162 * 675 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 219022 = 116945) (by decide : step^[15] 116945 = 5203)) (by decide : step^[15] 5203 = 133378)) (by decide : step^[15] 133378 = 35609)) (by decide : step^[15] 35609 = 76058)) (by decide : step^[15] 76058 = 1694)) (by decide : step^[15] 1694 = 75)) (by decide : step^[7] 75 = 2))⟩
private theorem exists_676 :
    ∃ t : ℕ, step^[t] (2 * (162 * 676 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 219346 = 234238) (by decide : step^[15] 234238 = 41689)) (by decide : step^[15] 41689 = 154)) (by decide : step^[14] 154 = 2))⟩
private theorem exists_677 :
    ∃ t : ℕ, step^[t] (2 * (162 * 677 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 219670 = 2443) (by decide : step^[15] 2443 = 217)) (by decide : step^[15] 217 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_678 :
    ∃ t : ℕ, step^[t] (2 * (162 * 678 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 219994 = 9790) (by decide : step^[15] 9790 = 20914)) (by decide : step^[15] 20914 = 1862)) (by decide : step^[15] 1862 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_679 :
    ∃ t : ℕ, step^[t] (2 * (162 * 679 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 220318 = 39212) (by decide : step^[15] 39212 = 41876)) (by decide : step^[15] 41876 = 3726)) (by decide : step^[15] 3726 = 3982)) (by decide : step^[15] 3982 = 88)) (by decide : step^[15] 88 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_680 :
    ∃ t : ℕ, step^[t] (2 * (162 * 680 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 220642 = 818) (by decide : step^[15] 818 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_681 :
    ∃ t : ℕ, step^[t] (2 * (162 * 681 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 220966 = 19664) (by decide : step^[15] 19664 = 31502)) (by decide : step^[15] 31502 = 2806)) (by decide : step^[15] 2806 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_682 :
    ∃ t : ℕ, step^[t] (2 * (162 * 682 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 221290 = 410) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_683 :
    ∃ t : ℕ, step^[t] (2 * (162 * 683 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 221614 = 236662) (by decide : step^[15] 236662 = 2632)) (by decide : step^[15] 2632 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_684 :
    ∃ t : ℕ, step^[t] (2 * (162 * 684 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 221938 = 237005) (by decide : step^[15] 237005 = 10545)) (by decide : step^[15] 10545 = 117)) (by decide : step^[15] 117 = 31)) (by decide : step^[15] 31 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_685 :
    ∃ t : ℕ, step^[t] (2 * (162 * 685 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 222262 = 237350) (by decide : step^[15] 237350 = 21122)) (by decide : step^[15] 21122 = 19)) (by decide : step^[15] 19 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_686 :
    ∃ t : ℕ, step^[t] (2 * (162 * 686 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 222586 = 19808) (by decide : step^[15] 19808 = 10582)) (by decide : step^[15] 10582 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_687 :
    ∃ t : ℕ, step^[t] (2 * (162 * 687 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 222910 = 9918) (by decide : step^[15] 9918 = 441)) (by decide : step^[15] 441 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_688 :
    ∃ t : ℕ, step^[t] (2 * (162 * 688 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 223234 = 2483) (by decide : step^[15] 2483 = 127330)) (by decide : step^[15] 127330 = 1416)) (by decide : step^[15] 1416 = 31)) (by decide : step^[15] 31 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_689 :
    ∃ t : ℕ, step^[t] (2 * (162 * 689 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 223558 = 19895) (by decide : step^[15] 19895 = 21246)) (by decide : step^[15] 21246 = 3781)) (by decide : step^[15] 3781 = 336)) (by decide : step^[15] 336 = 542)) (by decide : step^[15] 542 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_690 :
    ∃ t : ℕ, step^[t] (2 * (162 * 690 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 223882 = 19925) (by decide : step^[15] 19925 = 221)) (by decide : step^[15] 221 = 238)) (by decide : step^[15] 238 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_691 :
    ∃ t : ℕ, step^[t] (2 * (162 * 691 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 224206 = 239426) (by decide : step^[15] 239426 = 63922)) (by decide : step^[15] 63922 = 1422)) (by decide : step^[15] 1422 = 382)) (by decide : step^[15] 382 = 410)) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_692 :
    ∃ t : ℕ, step^[t] (2 * (162 * 692 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 224530 = 119886) (by decide : step^[15] 119886 = 5334)) (by decide : step^[15] 5334 = 1426)) (by decide : step^[15] 1426 = 2))⟩
private theorem exists_693 :
    ∃ t : ℕ, step^[t] (2 * (162 * 693 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 224854 = 10006) (by decide : step^[15] 10006 = 21382)) (by decide : step^[15] 21382 = 45682)) (by decide : step^[15] 45682 = 24394)) (by decide : step^[15] 24394 = 26062)) (by decide : step^[15] 26062 = 27833)) (by decide : step^[15] 27833 = 29726)) (by decide : step^[15] 29726 = 5291)) (by decide : step^[15] 5291 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_694 :
    ∃ t : ℕ, step^[t] (2 * (162 * 694 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 225178 = 417) (by decide : step^[15] 417 = 224)) (by decide : step^[15] 224 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_695 :
    ∃ t : ℕ, step^[t] (2 * (162 * 695 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 225502 = 240809) (by decide : step^[15] 240809 = 1028618)) (by decide : step^[15] 1028618 = 5721)) (by decide : step^[15] 5721 = 509)) (by decide : step^[15] 509 = 272)) (by decide : step^[15] 272 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_696 :
    ∃ t : ℕ, step^[t] (2 * (162 * 696 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 225826 = 5026) (by decide : step^[15] 5026 = 224)) (by decide : step^[15] 224 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_697 :
    ∃ t : ℕ, step^[t] (2 * (162 * 697 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 226150 = 838) (by decide : step^[15] 838 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_698 :
    ∃ t : ℕ, step^[t] (2 * (162 * 698 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 226474 = 5042) (by decide : step^[15] 5042 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_699 :
    ∃ t : ℕ, step^[t] (2 * (162 * 699 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 226798 = 10091) (by decide : step^[15] 10091 = 5390)) (by decide : step^[15] 5390 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_700 :
    ∃ t : ℕ, step^[t] (2 * (162 * 700 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 227122 = 10106) (by decide : step^[15] 10106 = 21598)) (by decide : step^[15] 21598 = 23066)) (by decide : step^[15] 23066 = 514)) (by decide : step^[15] 514 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_701 :
    ∃ t : ℕ, step^[t] (2 * (162 * 701 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 227446 = 242890) (by decide : step^[15] 242890 = 10808)) (by decide : step^[15] 10808 = 970)) (by decide : step^[15] 970 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_702 :
    ∃ t : ℕ, step^[t] (2 * (162 * 702 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 227770 = 20270) (by decide : step^[15] 20270 = 37)) (by decide : step^[6] 37 = 2))⟩
private theorem exists_703 :
    ∃ t : ℕ, step^[t] (2 * (162 * 703 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 228094 = 487154) (by decide : step^[15] 487154 = 520222)) (by decide : step^[15] 520222 = 92590)) (by decide : step^[15] 92590 = 171)) (by decide : step^[15] 171 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_704 :
    ∃ t : ℕ, step^[t] (2 * (162 * 704 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 228418 = 121966) (by decide : step^[15] 121966 = 520990)) (by decide : step^[15] 520990 = 23181)) (by decide : step^[15] 23181 = 594134)) (by decide : step^[15] 594134 = 317231)) (by decide : step^[15] 317231 = 169382)) (by decide : step^[15] 169382 = 15074)) (by decide : step^[15] 15074 = 168)) (by decide : step^[15] 168 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_705 :
    ∃ t : ℕ, step^[t] (2 * (162 * 705 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 228742 = 122138) (by decide : step^[15] 122138 = 454)) (by decide : step^[6] 454 = 2))⟩
private theorem exists_706 :
    ∃ t : ℕ, step^[t] (2 * (162 * 706 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 229066 = 850) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_707 :
    ∃ t : ℕ, step^[t] (2 * (162 * 707 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 229390 = 5103) (by decide : step^[15] 5103 = 21802)) (by decide : step^[15] 21802 = 1943)) (by decide : step^[15] 1943 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_708 :
    ∃ t : ℕ, step^[t] (2 * (162 * 708 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 229714 = 490616) (by decide : step^[15] 490616 = 5457)) (by decide : step^[15] 5457 = 23326)) (by decide : step^[15] 23326 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_709 :
    ∃ t : ℕ, step^[t] (2 * (162 * 709 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 230038 = 426) (by decide : step^[6] 426 = 2))⟩
private theorem exists_710 :
    ∃ t : ℕ, step^[t] (2 * (162 * 710 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 230362 = 10250) (by decide : step^[15] 10250 = 114)) (by decide : step^[15] 114 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_711 :
    ∃ t : ℕ, step^[t] (2 * (162 * 711 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 230686 = 492694) (by decide : step^[15] 492694 = 21923)) (by decide : step^[15] 21923 = 140474)) (by decide : step^[15] 140474 = 521)) (by decide : step^[15] 521 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_712 :
    ∃ t : ℕ, step^[t] (2 * (162 * 712 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 231010 = 2570) (by decide : step^[15] 2570 = 2))⟩
private theorem exists_713 :
    ∃ t : ℕ, step^[t] (2 * (162 * 713 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 231334 = 20586) (by decide : step^[15] 20586 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_714 :
    ∃ t : ℕ, step^[t] (2 * (162 * 714 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 231658 = 5154) (by decide : step^[15] 5154 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_715 :
    ∃ t : ℕ, step^[t] (2 * (162 * 715 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 231982 = 41290) (by decide : step^[15] 41290 = 1837)) (by decide : step^[15] 1837 = 981)) (by decide : step^[15] 981 = 6298)) (by decide : step^[15] 6298 = 562)) (by decide : step^[15] 562 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_716 :
    ∃ t : ℕ, step^[t] (2 * (162 * 716 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 232306 = 5170) (by decide : step^[15] 5170 = 230)) (by decide : step^[15] 230 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_717 :
    ∃ t : ℕ, step^[t] (2 * (162 * 717 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 232630 = 248422) (by decide : step^[15] 248422 = 11054)) (by decide : step^[15] 11054 = 492)) (by decide : step^[12] 492 = 2))⟩
private theorem exists_718 :
    ∃ t : ℕ, step^[t] (2 * (162 * 718 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 232954 = 497542) (by decide : step^[15] 497542 = 44276)) (by decide : step^[15] 44276 = 47282)) (by decide : step^[15] 47282 = 12626)) (by decide : step^[15] 12626 = 26972)) (by decide : step^[15] 26972 = 7202)) (by decide : step^[15] 7202 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_719 :
    ∃ t : ℕ, step^[t] (2 * (162 * 719 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 233278 = 498226) (by decide : step^[15] 498226 = 22168)) (by decide : step^[15] 22168 = 5919)) (by decide : step^[15] 5919 = 1053)) (by decide : step^[15] 1053 = 563)) (by decide : step^[15] 563 = 14458)) (by decide : step^[15] 14458 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_720 :
    ∃ t : ℕ, step^[t] (2 * (162 * 720 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 233602 = 124738) (by decide : step^[15] 124738 = 1387)) (by decide : step^[15] 1387 = 123)) (by decide : step^[15] 123 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_721 :
    ∃ t : ℕ, step^[t] (2 * (162 * 721 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 233926 = 218) (by decide : step^[15] 218 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_722 :
    ∃ t : ℕ, step^[t] (2 * (162 * 722 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 234250 = 2606) (by decide : step^[15] 2606 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_723 :
    ∃ t : ℕ, step^[t] (2 * (162 * 723 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 234574 = 10437) (by decide : step^[15] 10437 = 11147)) (by decide : step^[15] 11147 = 47626)) (by decide : step^[15] 47626 = 44)) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_724 :
    ∃ t : ℕ, step^[t] (2 * (162 * 724 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 234898 = 435) (by decide : step^[15] 435 = 22354)) (by decide : step^[15] 22354 = 23874)) (by decide : step^[15] 23874 = 265)) (by decide : step^[15] 265 = 286)) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_725 :
    ∃ t : ℕ, step^[t] (2 * (162 * 725 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 235222 = 10466) (by decide : step^[15] 10466 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_726 :
    ∃ t : ℕ, step^[t] (2 * (162 * 726 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 235546 = 5242) (by decide : step^[15] 5242 = 467)) (by decide : step^[15] 467 = 250)) (by decide : step^[15] 250 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_727 :
    ∃ t : ℕ, step^[t] (2 * (162 * 727 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 235870 = 251882) (by decide : step^[15] 251882 = 22416)) (by decide : step^[15] 22416 = 249)) (by decide : step^[15] 249 = 538)) (by decide : step^[15] 538 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_728 :
    ∃ t : ℕ, step^[t] (2 * (162 * 728 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 236194 = 504466) (by decide : step^[15] 504466 = 134678)) (by decide : step^[15] 134678 = 71914)) (by decide : step^[15] 71914 = 3202)) (by decide : step^[15] 3202 = 862)) (by decide : step^[15] 862 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_729 :
    ∃ t : ℕ, step^[t] (2 * (162 * 729 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 236518 = 438) (by decide : step^[15] 438 = 19)) (by decide : step^[15] 19 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_730 :
    ∃ t : ℕ, step^[t] (2 * (162 * 730 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 236842 = 5270) (by decide : step^[15] 5270 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_731 :
    ∃ t : ℕ, step^[t] (2 * (162 * 731 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 237166 = 21105) (by decide : step^[15] 21105 = 78)) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_732 :
    ∃ t : ℕ, step^[t] (2 * (162 * 732 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 237490 = 10570) (by decide : step^[15] 10570 = 941)) (by decide : step^[15] 941 = 6038)) (by decide : step^[15] 6038 = 269)) (by decide : step^[15] 269 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_733 :
    ∃ t : ℕ, step^[t] (2 * (162 * 733 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 237814 = 10581) (by decide : step^[15] 10581 = 2825)) (by decide : step^[15] 2825 = 1509)) (by decide : step^[15] 1509 = 1618)) (by decide : step^[15] 1618 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_734 :
    ∃ t : ℕ, step^[t] (2 * (162 * 734 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 238138 = 63578) (by decide : step^[15] 63578 = 2830)) (by decide : step^[15] 2830 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_735 :
    ∃ t : ℕ, step^[t] (2 * (162 * 735 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 238462 = 509297) (by decide : step^[15] 509297 = 944)) (by decide : step^[15] 944 = 252)) (by decide : step^[15] 252 = 814)) (by decide : step^[15] 814 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_736 :
    ∃ t : ℕ, step^[t] (2 * (162 * 736 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 238786 = 5312) (by decide : step^[15] 5312 = 710)) (by decide : step^[15] 710 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_737 :
    ∃ t : ℕ, step^[t] (2 * (162 * 737 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 239110 = 221) (by decide : step^[15] 221 = 238)) (by decide : step^[15] 238 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_738 :
    ∃ t : ℕ, step^[t] (2 * (162 * 738 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 239434 = 10654) (by decide : step^[15] 10654 = 1896)) (by decide : step^[15] 1896 = 254)) (by decide : step^[15] 254 = 546)) (by decide : step^[15] 546 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_739 :
    ∃ t : ℕ, step^[t] (2 * (162 * 739 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 239758 = 64008) (by decide : step^[15] 64008 = 68362)) (by decide : step^[15] 68362 = 760)) (by decide : step^[15] 760 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_740 :
    ∃ t : ℕ, step^[t] (2 * (162 * 740 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 240082 = 10682) (by decide : step^[15] 10682 = 951)) (by decide : step^[15] 951 = 2033)) (by decide : step^[15] 2033 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_741 :
    ∃ t : ℕ, step^[t] (2 * (162 * 741 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 240406 = 21394) (by decide : step^[15] 21394 = 5714)) (by decide : step^[15] 5714 = 6106)) (by decide : step^[15] 6106 = 3266)) (by decide : step^[15] 3266 = 36)) (by decide : step^[15] 36 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_742 :
    ∃ t : ℕ, step^[t] (2 * (162 * 742 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 240730 = 892) (by decide : step^[15] 892 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_743 :
    ∃ t : ℕ, step^[t] (2 * (162 * 743 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 241054 = 1029670) (by decide : step^[15] 1029670 = 91630)) (by decide : step^[15] 91630 = 2038)) (by decide : step^[15] 2038 = 1090)) (by decide : step^[15] 1090 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_744 :
    ∃ t : ℕ, step^[t] (2 * (162 * 744 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 241378 = 447) (by decide : step^[15] 447 = 1913)) (by decide : step^[15] 1913 = 4090)) (by decide : step^[15] 4090 = 17494)) (by decide : step^[15] 17494 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_745 :
    ∃ t : ℕ, step^[t] (2 * (162 * 745 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 241702 = 21509) (by decide : step^[15] 21509 = 478)) (by decide : step^[15] 478 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_746 :
    ∃ t : ℕ, step^[t] (2 * (162 * 746 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 242026 = 897) (by decide : step^[15] 897 = 240)) (by decide : step^[15] 240 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_747 :
    ∃ t : ℕ, step^[t] (2 * (162 * 747 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 242350 = 224) (by decide : step^[15] 224 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_748 :
    ∃ t : ℕ, step^[t] (2 * (162 * 748 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 242674 = 64787) (by decide : step^[15] 64787 = 5765)) (by decide : step^[15] 5765 = 770)) (by decide : step^[15] 770 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_749 :
    ∃ t : ℕ, step^[t] (2 * (162 * 749 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 242998 = 259493) (by decide : step^[15] 259493 = 11546)) (by decide : step^[15] 11546 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_750 :
    ∃ t : ℕ, step^[t] (2 * (162 * 750 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 243322 = 43307) (by decide : step^[15] 43307 = 46250)) (by decide : step^[15] 46250 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩

private theorem block_601_625 (i : ℕ) (hlo : 601 ≤ i) (hhi : i ≤ 625) :
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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

def H1 : Prop := ∀ i : ℕ, 600 < i → i ≤ 750 → ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2

def H2 : Prop := ∀ i : ℕ, 750 < i → ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2

theorem H1_holds : H1 := by
  intro i hlo hhi
  have hl : 601 ≤ i := by omega
  exact of_range i hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 i hlo
  by_cases hle : i ≤ 750
  · exact h1 i hlo hle
  · exact h2 i (by omega)

end OMA.R_oeis_a401314_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
