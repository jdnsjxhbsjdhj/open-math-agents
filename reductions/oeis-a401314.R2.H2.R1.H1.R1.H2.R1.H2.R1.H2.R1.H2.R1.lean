import OMAReductions.R_oeis_a401314_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 at i = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a401314_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_601 :
    ∃ t : ℕ, step^[t] (2 * (27 * 601 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 32480 = 722) (by decide : step^[15] 722 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_602 :
    ∃ t : ℕ, step^[t] (2 * (27 * 602 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 32534 = 2895) (by decide : step^[15] 2895 = 74222)) (by decide : step^[15] 74222 = 6605)) (by decide : step^[15] 6605 = 14110)) (by decide : step^[15] 14110 = 314)) (by decide : step^[15] 314 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_603 :
    ∃ t : ℕ, step^[t] (2 * (27 * 603 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 32588 = 34802) (by decide : step^[15] 34802 = 18584)) (by decide : step^[15] 18584 = 2481)) (by decide : step^[15] 2481 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_604 :
    ∃ t : ℕ, step^[t] (2 * (27 * 604 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 32642 = 726) (by decide : step^[15] 726 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_605 :
    ∃ t : ℕ, step^[t] (2 * (27 * 605 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 32696 = 8734) (by decide : step^[15] 8734 = 778)) (by decide : step^[15] 778 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_606 :
    ∃ t : ℕ, step^[t] (2 * (27 * 606 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 32750 = 34978) (by decide : step^[15] 34978 = 3113)) (by decide : step^[15] 3113 = 3326)) (by decide : step^[15] 3326 = 7107)) (by decide : step^[15] 7107 = 7594)) (by decide : step^[15] 7594 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_607 :
    ∃ t : ℕ, step^[t] (2 * (27 * 607 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 32804 = 70064) (by decide : step^[15] 70064 = 37410)) (by decide : step^[15] 37410 = 69)) (by decide : step^[15] 69 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_608 :
    ∃ t : ℕ, step^[t] (2 * (27 * 608 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 32858 = 30) (by decide : step^[11] 30 = 2))⟩
private theorem exists_609 :
    ∃ t : ℕ, step^[t] (2 * (27 * 609 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 32912 = 1464) (by decide : step^[15] 1464 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_610 :
    ∃ t : ℕ, step^[t] (2 * (27 * 610 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 32966 = 734) (by decide : step^[15] 734 = 65)) (by decide : step^[15] 65 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_611 :
    ∃ t : ℕ, step^[t] (2 * (27 * 611 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 33020 = 105790) (by decide : step^[15] 105790 = 225944)) (by decide : step^[15] 225944 = 60322)) (by decide : step^[15] 60322 = 2686)) (by decide : step^[15] 2686 = 11482)) (by decide : step^[15] 11482 = 1022)) (by decide : step^[15] 1022 = 4373)) (by decide : step^[15] 4373 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_612 :
    ∃ t : ℕ, step^[t] (2 * (27 * 612 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 33074 = 30) (by decide : step^[11] 30 = 2))⟩
private theorem exists_613 :
    ∃ t : ℕ, step^[t] (2 * (27 * 613 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 33128 = 8846) (by decide : step^[15] 8846 = 9449)) (by decide : step^[15] 9449 = 420)) (by decide : step^[15] 420 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_614 :
    ∃ t : ℕ, step^[t] (2 * (27 * 614 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 33182 = 70874) (by decide : step^[15] 70874 = 75694)) (by decide : step^[15] 75694 = 161674)) (by decide : step^[15] 161674 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_615 :
    ∃ t : ℕ, step^[t] (2 * (27 * 615 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 33236 = 425918) (by decide : step^[15] 425918 = 75804)) (by decide : step^[15] 75804 = 421)) (by decide : step^[15] 421 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_616 :
    ∃ t : ℕ, step^[t] (2 * (27 * 616 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 33290 = 742) (by decide : step^[15] 742 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_617 :
    ∃ t : ℕ, step^[t] (2 * (27 * 617 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 33344 = 213658) (by decide : step^[15] 213658 = 19014)) (by decide : step^[15] 19014 = 423)) (by decide : step^[15] 423 = 454)) (by decide : step^[6] 454 = 2))⟩
private theorem exists_618 :
    ∃ t : ℕ, step^[t] (2 * (27 * 618 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 33398 = 743) (by decide : step^[15] 743 = 1589)) (by decide : step^[15] 1589 = 424)) (by decide : step^[15] 424 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_619 :
    ∃ t : ℕ, step^[t] (2 * (27 * 619 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 33452 = 4466) (by decide : step^[15] 4466 = 99)) (by decide : step^[15] 99 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_620 :
    ∃ t : ℕ, step^[t] (2 * (27 * 620 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 33506 = 62) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_621 :
    ∃ t : ℕ, step^[t] (2 * (27 * 621 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 33560 = 35842) (by decide : step^[15] 35842 = 4785)) (by decide : step^[15] 4785 = 1282)) (by decide : step^[15] 1282 = 28)) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_622 :
    ∃ t : ℕ, step^[t] (2 * (27 * 622 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 33614 = 17950) (by decide : step^[15] 17950 = 66)) (by decide : step^[15] 66 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_623 :
    ∃ t : ℕ, step^[t] (2 * (27 * 623 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 33668 = 431458) (by decide : step^[15] 431458 = 57598)) (by decide : step^[15] 57598 = 123018)) (by decide : step^[15] 123018 = 1370)) (by decide : step^[15] 1370 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_624 :
    ∃ t : ℕ, step^[t] (2 * (27 * 624 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 33722 = 1502) (by decide : step^[15] 1502 = 3212)) (by decide : step^[15] 3212 = 286)) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_625 :
    ∃ t : ℕ, step^[t] (2 * (27 * 625 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 33776 = 216422) (by decide : step^[15] 216422 = 401)) (by decide : step^[10] 401 = 2))⟩
private theorem exists_626 :
    ∃ t : ℕ, step^[t] (2 * (27 * 626 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 33830 = 1505) (by decide : step^[15] 1505 = 1610)) (by decide : step^[11] 1610 = 2))⟩
private theorem exists_627 :
    ∃ t : ℕ, step^[t] (2 * (27 * 627 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 33884 = 18094) (by decide : step^[15] 18094 = 19330)) (by decide : step^[15] 19330 = 860)) (by decide : step^[15] 860 = 230)) (by decide : step^[15] 230 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_628 :
    ∃ t : ℕ, step^[t] (2 * (27 * 628 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 33938 = 3020) (by decide : step^[15] 3020 = 269)) (by decide : step^[15] 269 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_629 :
    ∃ t : ℕ, step^[t] (2 * (27 * 629 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 33992 = 2270) (by decide : step^[15] 2270 = 2426)) (by decide : step^[15] 2426 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_630 :
    ∃ t : ℕ, step^[t] (2 * (27 * 630 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 34046 = 72717) (by decide : step^[15] 72717 = 77653)) (by decide : step^[15] 77653 = 497554)) (by decide : step^[15] 497554 = 265666)) (by decide : step^[15] 265666 = 283702)) (by decide : step^[15] 283702 = 25246)) (by decide : step^[15] 25246 = 53926)) (by decide : step^[15] 53926 = 230362)) (by decide : step^[15] 230362 = 10250)) (by decide : step^[15] 10250 = 114)) (by decide : step^[15] 114 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_631 :
    ∃ t : ℕ, step^[t] (2 * (27 * 631 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 34100 = 3034) (by decide : step^[15] 3034 = 814)) (by decide : step^[15] 814 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_632 :
    ∃ t : ℕ, step^[t] (2 * (27 * 632 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 34154 = 382) (by decide : step^[15] 382 = 410)) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_633 :
    ∃ t : ℕ, step^[t] (2 * (27 * 633 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 34208 = 382) (by decide : step^[15] 382 = 410)) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_634 :
    ∃ t : ℕ, step^[t] (2 * (27 * 634 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 34262 = 1524) (by decide : step^[15] 1524 = 39094)) (by decide : step^[15] 39094 = 41750)) (by decide : step^[15] 41750 = 44590)) (by decide : step^[15] 44590 = 7937)) (by decide : step^[15] 7937 = 178)) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_635 :
    ∃ t : ℕ, step^[t] (2 * (27 * 635 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 34316 = 36647) (by decide : step^[15] 36647 = 6522)) (by decide : step^[15] 6522 = 290)) (by decide : step^[15] 290 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_636 :
    ∃ t : ℕ, step^[t] (2 * (27 * 636 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 34370 = 18358) (by decide : step^[15] 18358 = 408)) (by decide : step^[15] 408 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_637 :
    ∃ t : ℕ, step^[t] (2 * (27 * 637 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 34424 = 18386) (by decide : step^[15] 18386 = 19637)) (by decide : step^[15] 19637 = 10486)) (by decide : step^[15] 10486 = 5602)) (by decide : step^[15] 5602 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_638 :
    ∃ t : ℕ, step^[t] (2 * (27 * 638 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 34478 = 36826) (by decide : step^[15] 36826 = 819)) (by decide : step^[15] 819 = 1751)) (by decide : step^[15] 1751 = 1871)) (by decide : step^[15] 1871 = 47978)) (by decide : step^[15] 47978 = 178)) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_639 :
    ∃ t : ℕ, step^[t] (2 * (27 * 639 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 34532 = 1536) (by decide : step^[15] 1536 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_640 :
    ∃ t : ℕ, step^[t] (2 * (27 * 640 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 34586 = 5) (by decide : step^[7] 5 = 2))⟩
private theorem exists_641 :
    ∃ t : ℕ, step^[t] (2 * (27 * 641 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 34640 = 9248) (by decide : step^[15] 9248 = 4940)) (by decide : step^[15] 4940 = 5278)) (by decide : step^[15] 5278 = 470)) (by decide : step^[15] 470 = 126)) (by decide : step^[15] 126 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_642 :
    ∃ t : ℕ, step^[t] (2 * (27 * 642 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 34694 = 128) (by decide : step^[15] 128 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_643 :
    ∃ t : ℕ, step^[t] (2 * (27 * 643 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 34748 = 18554) (by decide : step^[15] 18554 = 1654)) (by decide : step^[15] 1654 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_644 :
    ∃ t : ℕ, step^[t] (2 * (27 * 644 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 34802 = 18584) (by decide : step^[15] 18584 = 2481)) (by decide : step^[15] 2481 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_645 :
    ∃ t : ℕ, step^[t] (2 * (27 * 645 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 34856 = 64) (by decide : step^[15] 64 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_646 :
    ∃ t : ℕ, step^[t] (2 * (27 * 646 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 34910 = 37282) (by decide : step^[15] 37282 = 829)) (by decide : step^[15] 829 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_647 :
    ∃ t : ℕ, step^[t] (2 * (27 * 647 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 34964 = 37338) (by decide : step^[15] 37338 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_648 :
    ∃ t : ℕ, step^[t] (2 * (27 * 648 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 35018 = 3118) (by decide : step^[15] 3118 = 278)) (by decide : step^[15] 278 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_649 :
    ∃ t : ℕ, step^[t] (2 * (27 * 649 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 35072 = 4682) (by decide : step^[15] 4682 = 418)) (by decide : step^[15] 418 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_650 :
    ∃ t : ℕ, step^[t] (2 * (27 * 650 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 35126 = 18756) (by decide : step^[15] 18756 = 20030)) (by decide : step^[15] 20030 = 1782)) (by decide : step^[15] 1782 = 953)) (by decide : step^[15] 953 = 42)) (by decide : step^[2] 42 = 2))⟩
private theorem exists_651 :
    ∃ t : ℕ, step^[t] (2 * (27 * 651 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 35180 = 3131) (by decide : step^[15] 3131 = 6694)) (by decide : step^[15] 6694 = 7154)) (by decide : step^[15] 7154 = 79)) (by decide : step^[15] 79 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_652 :
    ∃ t : ℕ, step^[t] (2 * (27 * 652 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 35234 = 18818) (by decide : step^[15] 18818 = 209)) (by decide : step^[15] 209 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_653 :
    ∃ t : ℕ, step^[t] (2 * (27 * 653 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 35288 = 394) (by decide : step^[15] 394 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_654 :
    ∃ t : ℕ, step^[t] (2 * (27 * 654 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 35342 = 75490) (by decide : step^[15] 75490 = 1680)) (by decide : step^[15] 1680 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_655 :
    ∃ t : ℕ, step^[t] (2 * (27 * 655 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 35396 = 907198) (by decide : step^[15] 907198 = 1937546)) (by decide : step^[15] 1937546 = 1796)) (by decide : step^[15] 1796 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_656 :
    ∃ t : ℕ, step^[t] (2 * (27 * 656 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 35450 = 3155) (by decide : step^[15] 3155 = 80890)) (by decide : step^[15] 80890 = 14397)) (by decide : step^[15] 14397 = 640)) (by decide : step^[15] 640 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_657 :
    ∃ t : ℕ, step^[t] (2 * (27 * 657 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 35504 = 18958) (by decide : step^[15] 18958 = 40498)) (by decide : step^[15] 40498 = 86506)) (by decide : step^[15] 86506 = 7702)) (by decide : step^[15] 7702 = 171)) (by decide : step^[15] 171 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_658 :
    ∃ t : ℕ, step^[t] (2 * (27 * 658 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 35558 = 3166) (by decide : step^[15] 3166 = 3383)) (by decide : step^[15] 3383 = 43366)) (by decide : step^[15] 43366 = 3860)) (by decide : step^[15] 3860 = 98962)) (by decide : step^[15] 98962 = 4403)) (by decide : step^[15] 4403 = 9406)) (by decide : step^[15] 9406 = 418)) (by decide : step^[15] 418 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_659 :
    ∃ t : ℕ, step^[t] (2 * (27 * 659 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 35612 = 4754) (by decide : step^[15] 4754 = 2542)) (by decide : step^[15] 2542 = 113)) (by decide : step^[5] 113 = 2))⟩
private theorem exists_660 :
    ∃ t : ℕ, step^[t] (2 * (27 * 660 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 35666 = 38090) (by decide : step^[15] 38090 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_661 :
    ∃ t : ℕ, step^[t] (2 * (27 * 661 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 35720 = 38150) (by decide : step^[15] 38150 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_662 :
    ∃ t : ℕ, step^[t] (2 * (27 * 662 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 35774 = 152818) (by decide : step^[15] 152818 = 81598)) (by decide : step^[15] 81598 = 7262)) (by decide : step^[15] 7262 = 7757)) (by decide : step^[15] 7757 = 99418)) (by decide : step^[15] 99418 = 4424)) (by decide : step^[15] 4424 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_663 :
    ∃ t : ℕ, step^[t] (2 * (27 * 663 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 35828 = 459134) (by decide : step^[15] 459134 = 490298)) (by decide : step^[15] 490298 = 1047166)) (by decide : step^[15] 1047166 = 4472962)) (by decide : step^[15] 4472962 = 1194142)) (by decide : step^[15] 1194142 = 8855)) (by decide : step^[15] 8855 = 4728)) (by decide : step^[15] 4728 = 105)) (by decide : step^[15] 105 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_664 :
    ∃ t : ℕ, step^[t] (2 * (27 * 664 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 35882 = 66) (by decide : step^[15] 66 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_665 :
    ∃ t : ℕ, step^[t] (2 * (27 * 665 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 35936 = 4797) (by decide : step^[15] 4797 = 1282)) (by decide : step^[15] 1282 = 28)) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_666 :
    ∃ t : ℕ, step^[t] (2 * (27 * 666 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 35990 = 33) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_667 :
    ∃ t : ℕ, step^[t] (2 * (27 * 667 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 36044 = 133) (by decide : step^[11] 133 = 2))⟩
private theorem exists_668 :
    ∃ t : ℕ, step^[t] (2 * (27 * 668 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 36098 = 19277) (by decide : step^[15] 19277 = 20586)) (by decide : step^[15] 20586 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_669 :
    ∃ t : ℕ, step^[t] (2 * (27 * 669 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 36152 = 1610) (by decide : step^[11] 1610 = 2))⟩
private theorem exists_670 :
    ∃ t : ℕ, step^[t] (2 * (27 * 670 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 36206 = 19334) (by decide : step^[15] 19334 = 20654)) (by decide : step^[15] 20654 = 230)) (by decide : step^[15] 230 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_671 :
    ∃ t : ℕ, step^[t] (2 * (27 * 671 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 36260 = 1613) (by decide : step^[15] 1613 = 20686)) (by decide : step^[15] 20686 = 22092)) (by decide : step^[15] 22092 = 11798)) (by decide : step^[15] 11798 = 262)) (by decide : step^[15] 262 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_672 :
    ∃ t : ℕ, step^[t] (2 * (27 * 672 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 36314 = 1616) (by decide : step^[15] 1616 = 20734)) (by decide : step^[15] 20734 = 44286)) (by decide : step^[15] 44286 = 94587)) (by decide : step^[15] 94587 = 50504)) (by decide : step^[15] 50504 = 1123)) (by decide : step^[15] 1123 = 600)) (by decide : step^[15] 600 = 323)) (by decide : step^[15] 323 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_673 :
    ∃ t : ℕ, step^[t] (2 * (27 * 673 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 36368 = 19419) (by decide : step^[15] 19419 = 10370)) (by decide : step^[15] 10370 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_674 :
    ∃ t : ℕ, step^[t] (2 * (27 * 674 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 36422 = 405) (by decide : step^[15] 405 = 54)) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_675 :
    ∃ t : ℕ, step^[t] (2 * (27 * 675 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 36476 = 9738) (by decide : step^[15] 9738 = 54)) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_676 :
    ∃ t : ℕ, step^[t] (2 * (27 * 676 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 36530 = 814) (by decide : step^[15] 814 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_677 :
    ∃ t : ℕ, step^[t] (2 * (27 * 677 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 36584 = 1628) (by decide : step^[15] 1628 = 870)) (by decide : step^[15] 870 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_678 :
    ∃ t : ℕ, step^[t] (2 * (27 * 678 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 36638 = 39130) (by decide : step^[15] 39130 = 83590)) (by decide : step^[15] 83590 = 44638)) (by decide : step^[15] 44638 = 11918)) (by decide : step^[15] 11918 = 12730)) (by decide : step^[15] 12730 = 2267)) (by decide : step^[15] 2267 = 4846)) (by decide : step^[15] 4846 = 863)) (by decide : step^[15] 863 = 922)) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_679 :
    ∃ t : ℕ, step^[t] (2 * (27 * 679 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 36692 = 1880818) (by decide : step^[15] 1880818 = 2008475)) (by decide : step^[15] 2008475 = 357465)) (by decide : step^[15] 357465 = 15905)) (by decide : step^[15] 15905 = 16990)) (by decide : step^[15] 16990 = 4536)) (by decide : step^[15] 4536 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_680 :
    ∃ t : ℕ, step^[t] (2 * (27 * 680 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 36746 = 68) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_681 :
    ∃ t : ℕ, step^[t] (2 * (27 * 681 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 36800 = 9826) (by decide : step^[15] 9826 = 110)) (by decide : step^[15] 110 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_682 :
    ∃ t : ℕ, step^[t] (2 * (27 * 682 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 36854 = 19679) (by decide : step^[15] 19679 = 1008754)) (by decide : step^[15] 1008754 = 269306)) (by decide : step^[15] 269306 = 47931)) (by decide : step^[15] 47931 = 8531)) (by decide : step^[15] 8531 = 4555)) (by decide : step^[15] 4555 = 101)) (by decide : step^[15] 101 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_683 :
    ∃ t : ℕ, step^[t] (2 * (27 * 683 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 36908 = 39418) (by decide : step^[15] 39418 = 7016)) (by decide : step^[15] 7016 = 1874)) (by decide : step^[15] 1874 = 2004)) (by decide : step^[15] 2004 = 51394)) (by decide : step^[15] 51394 = 1143)) (by decide : step^[15] 1143 = 58642)) (by decide : step^[15] 58642 = 62626)) (by decide : step^[15] 62626 = 66886)) (by decide : step^[15] 66886 = 11906)) (by decide : step^[15] 11906 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_684 :
    ∃ t : ℕ, step^[t] (2 * (27 * 684 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 36962 = 822) (by decide : step^[15] 822 = 1762)) (by decide : step^[15] 1762 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_685 :
    ∃ t : ℕ, step^[t] (2 * (27 * 685 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 37016 = 4942) (by decide : step^[15] 4942 = 110)) (by decide : step^[15] 110 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_686 :
    ∃ t : ℕ, step^[t] (2 * (27 * 686 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 37070 = 39588) (by decide : step^[15] 39588 = 21138)) (by decide : step^[15] 21138 = 11290)) (by decide : step^[15] 11290 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_687 :
    ∃ t : ℕ, step^[t] (2 * (27 * 687 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 37124 = 826) (by decide : step^[15] 826 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_688 :
    ∃ t : ℕ, step^[t] (2 * (27 * 688 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 37178 = 3310) (by decide : step^[15] 3310 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_689 :
    ∃ t : ℕ, step^[t] (2 * (27 * 689 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 37232 = 477130) (by decide : step^[15] 477130 = 21230)) (by decide : step^[15] 21230 = 3779)) (by decide : step^[15] 3779 = 168)) (by decide : step^[15] 168 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_690 :
    ∃ t : ℕ, step^[t] (2 * (27 * 690 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 37286 = 3318) (by decide : step^[15] 3318 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_691 :
    ∃ t : ℕ, step^[t] (2 * (27 * 691 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 37340 = 9969) (by decide : step^[15] 9969 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_692 :
    ∃ t : ℕ, step^[t] (2 * (27 * 692 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 37394 = 34) (by decide : step^[6] 34 = 2))⟩
private theorem exists_693 :
    ∃ t : ℕ, step^[t] (2 * (27 * 693 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 37448 = 39994) (by decide : step^[15] 39994 = 3562)) (by decide : step^[15] 3562 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_694 :
    ∃ t : ℕ, step^[t] (2 * (27 * 694 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 37502 = 160198) (by decide : step^[15] 160198 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_695 :
    ∃ t : ℕ, step^[t] (2 * (27 * 695 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 37556 = 20054) (by decide : step^[15] 20054 = 446)) (by decide : step^[15] 446 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_696 :
    ∃ t : ℕ, step^[t] (2 * (27 * 696 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 37610 = 142) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_697 :
    ∃ t : ℕ, step^[t] (2 * (27 * 697 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 37664 = 5028) (by decide : step^[15] 5028 = 447)) (by decide : step^[15] 447 = 1913)) (by decide : step^[15] 1913 = 4090)) (by decide : step^[15] 4090 = 17494)) (by decide : step^[15] 17494 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_698 :
    ∃ t : ℕ, step^[t] (2 * (27 * 698 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 37718 = 20141) (by decide : step^[15] 20141 = 21509)) (by decide : step^[15] 21509 = 478)) (by decide : step^[15] 478 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_699 :
    ∃ t : ℕ, step^[t] (2 * (27 * 699 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 37772 = 80675) (by decide : step^[15] 80675 = 3589)) (by decide : step^[15] 3589 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_700 :
    ∃ t : ℕ, step^[t] (2 * (27 * 700 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 37826 = 841) (by decide : step^[15] 841 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_701 :
    ∃ t : ℕ, step^[t] (2 * (27 * 701 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 37880 = 3371) (by decide : step^[15] 3371 = 1802)) (by decide : step^[15] 1802 = 1942)) (by decide : step^[15] 1942 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_702 :
    ∃ t : ℕ, step^[t] (2 * (27 * 702 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 37934 = 1688) (by decide : step^[15] 1688 = 37)) (by decide : step^[6] 37 = 2))⟩
private theorem exists_703 :
    ∃ t : ℕ, step^[t] (2 * (27 * 703 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 37988 = 3382) (by decide : step^[15] 3382 = 3614)) (by decide : step^[15] 3614 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_704 :
    ∃ t : ℕ, step^[t] (2 * (27 * 704 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 38042 = 1694) (by decide : step^[15] 1694 = 75)) (by decide : step^[7] 75 = 2))⟩
private theorem exists_705 :
    ∃ t : ℕ, step^[t] (2 * (27 * 705 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 38096 = 5085) (by decide : step^[15] 5085 = 5434)) (by decide : step^[15] 5434 = 2906)) (by decide : step^[15] 2906 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_706 :
    ∃ t : ℕ, step^[t] (2 * (27 * 706 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 38150 = 141) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_707 :
    ∃ t : ℕ, step^[t] (2 * (27 * 707 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 38204 = 20399) (by decide : step^[15] 20399 = 1815)) (by decide : step^[15] 1815 = 46546)) (by decide : step^[15] 46546 = 24854)) (by decide : step^[15] 24854 = 13274)) (by decide : step^[15] 13274 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_708 :
    ∃ t : ℕ, step^[t] (2 * (27 * 708 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 38258 = 851) (by decide : step^[15] 851 = 910)) (by decide : step^[15] 910 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_709 :
    ∃ t : ℕ, step^[t] (2 * (27 * 709 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 38312 = 20457) (by decide : step^[15] 20457 = 43694)) (by decide : step^[15] 43694 = 5834)) (by decide : step^[15] 5834 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_710 :
    ∃ t : ℕ, step^[t] (2 * (27 * 710 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 38366 = 81944) (by decide : step^[15] 81944 = 21878)) (by decide : step^[15] 21878 = 973)) (by decide : step^[15] 973 = 1040)) (by decide : step^[15] 1040 = 1114)) (by decide : step^[15] 1114 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_711 :
    ∃ t : ℕ, step^[t] (2 * (27 * 711 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 38420 = 20514) (by decide : step^[15] 20514 = 458)) (by decide : step^[15] 458 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_712 :
    ∃ t : ℕ, step^[t] (2 * (27 * 712 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 38474 = 1714) (by decide : step^[15] 1714 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_713 :
    ∃ t : ℕ, step^[t] (2 * (27 * 713 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 38528 = 20573) (by decide : step^[15] 20573 = 43942)) (by decide : step^[15] 43942 = 46930)) (by decide : step^[15] 46930 = 50118)) (by decide : step^[15] 50118 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_714 :
    ∃ t : ℕ, step^[t] (2 * (27 * 714 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 38582 = 20602) (by decide : step^[15] 20602 = 3670)) (by decide : step^[15] 3670 = 82)) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_715 :
    ∃ t : ℕ, step^[t] (2 * (27 * 715 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 38636 = 10318) (by decide : step^[15] 10318 = 229)) (by decide : step^[15] 229 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_716 :
    ∃ t : ℕ, step^[t] (2 * (27 * 716 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 38690 = 862) (by decide : step^[15] 862 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_717 :
    ∃ t : ℕ, step^[t] (2 * (27 * 717 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 38744 = 5174) (by decide : step^[15] 5174 = 460)) (by decide : step^[15] 460 = 250)) (by decide : step^[15] 250 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_718 :
    ∃ t : ℕ, step^[t] (2 * (27 * 718 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 38798 = 20717) (by decide : step^[15] 20717 = 22126)) (by decide : step^[15] 22126 = 3938)) (by decide : step^[13] 3938 = 2))⟩
private theorem exists_719 :
    ∃ t : ℕ, step^[t] (2 * (27 * 719 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 38852 = 10372) (by decide : step^[15] 10372 = 2769)) (by decide : step^[15] 2769 = 123)) (by decide : step^[15] 123 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_720 :
    ∃ t : ℕ, step^[t] (2 * (27 * 720 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 38906 = 166210) (by decide : step^[15] 166210 = 88748)) (by decide : step^[15] 88748 = 493)) (by decide : step^[15] 493 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_721 :
    ∃ t : ℕ, step^[t] (2 * (27 * 721 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 38960 = 41606) (by decide : step^[15] 41606 = 1851)) (by decide : step^[15] 1851 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_722 :
    ∃ t : ℕ, step^[t] (2 * (27 * 722 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 39014 = 6946) (by decide : step^[15] 6946 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_723 :
    ∃ t : ℕ, step^[t] (2 * (27 * 723 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 39068 = 250330) (by decide : step^[15] 250330 = 5570)) (by decide : step^[15] 5570 = 2976)) (by decide : step^[15] 2976 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_724 :
    ∃ t : ℕ, step^[t] (2 * (27 * 724 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 39122 = 41782) (by decide : step^[15] 41782 = 89242)) (by decide : step^[15] 89242 = 165)) (by decide : step^[14] 165 = 2))⟩
private theorem exists_725 :
    ∃ t : ℕ, step^[t] (2 * (27 * 725 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 39176 = 872) (by decide : step^[15] 872 = 467)) (by decide : step^[15] 467 = 250)) (by decide : step^[15] 250 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_726 :
    ∃ t : ℕ, step^[t] (2 * (27 * 726 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 39230 = 83789) (by decide : step^[15] 83789 = 1073726)) (by decide : step^[15] 1073726 = 573302)) (by decide : step^[15] 573302 = 25510)) (by decide : step^[15] 25510 = 2270)) (by decide : step^[15] 2270 = 2426)) (by decide : step^[15] 2426 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_727 :
    ∃ t : ℕ, step^[t] (2 * (27 * 727 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 39284 = 503422) (by decide : step^[15] 503422 = 89598)) (by decide : step^[15] 89598 = 382724)) (by decide : step^[15] 382724 = 8514)) (by decide : step^[15] 8514 = 2274)) (by decide : step^[9] 2274 = 2))⟩
private theorem exists_728 :
    ∃ t : ℕ, step^[t] (2 * (27 * 728 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 39338 = 74) (by decide : step^[13] 74 = 2))⟩
private theorem exists_729 :
    ∃ t : ℕ, step^[t] (2 * (27 * 729 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 39392 = 10517) (by decide : step^[15] 10517 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_730 :
    ∃ t : ℕ, step^[t] (2 * (27 * 730 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 39446 = 10534) (by decide : step^[15] 10534 = 938)) (by decide : step^[13] 938 = 2))⟩
private theorem exists_731 :
    ∃ t : ℕ, step^[t] (2 * (27 * 731 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 39500 = 21094) (by decide : step^[15] 21094 = 470)) (by decide : step^[15] 470 = 126)) (by decide : step^[15] 126 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_732 :
    ∃ t : ℕ, step^[t] (2 * (27 * 732 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 39554 = 1762) (by decide : step^[15] 1762 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_733 :
    ∃ t : ℕ, step^[t] (2 * (27 * 733 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 39608 = 10582) (by decide : step^[15] 10582 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_734 :
    ∃ t : ℕ, step^[t] (2 * (27 * 734 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 39662 = 3530) (by decide : step^[15] 3530 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_735 :
    ∃ t : ℕ, step^[t] (2 * (27 * 735 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 39716 = 42413) (by decide : step^[15] 42413 = 22646)) (by decide : step^[15] 22646 = 24190)) (by decide : step^[15] 24190 = 4305)) (by decide : step^[15] 4305 = 383)) (by decide : step^[15] 383 = 19682)) (by decide : step^[15] 19682 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_736 :
    ∃ t : ℕ, step^[t] (2 * (27 * 736 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 39770 = 886) (by decide : step^[15] 886 = 39)) (by decide : step^[15] 39 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_737 :
    ∃ t : ℕ, step^[t] (2 * (27 * 737 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 39824 = 5316) (by decide : step^[15] 5316 = 5678)) (by decide : step^[15] 5678 = 506)) (by decide : step^[15] 506 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_738 :
    ∃ t : ℕ, step^[t] (2 * (27 * 738 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 39878 = 296) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_739 :
    ∃ t : ℕ, step^[t] (2 * (27 * 739 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 39932 = 21322) (by decide : step^[15] 21322 = 1898)) (by decide : step^[15] 1898 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_740 :
    ∃ t : ℕ, step^[t] (2 * (27 * 740 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 39986 = 1779) (by decide : step^[15] 1779 = 3802)) (by decide : step^[15] 3802 = 170)) (by decide : step^[3] 170 = 2))⟩
private theorem exists_741 :
    ∃ t : ℕ, step^[t] (2 * (27 * 741 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 40040 = 21380) (by decide : step^[15] 21380 = 273994)) (by decide : step^[15] 273994 = 254)) (by decide : step^[15] 254 = 546)) (by decide : step^[15] 546 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_742 :
    ∃ t : ℕ, step^[t] (2 * (27 * 742 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 40094 = 7136) (by decide : step^[15] 7136 = 3814)) (by decide : step^[15] 3814 = 170)) (by decide : step^[3] 170 = 2))⟩
private theorem exists_743 :
    ∃ t : ℕ, step^[t] (2 * (27 * 743 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 40148 = 85748) (by decide : step^[15] 85748 = 45784)) (by decide : step^[15] 45784 = 2038)) (by decide : step^[15] 2038 = 1090)) (by decide : step^[15] 1090 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_744 :
    ∃ t : ℕ, step^[t] (2 * (27 * 744 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 40202 = 447) (by decide : step^[15] 447 = 1913)) (by decide : step^[15] 1913 = 4090)) (by decide : step^[15] 4090 = 17494)) (by decide : step^[15] 17494 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_745 :
    ∃ t : ℕ, step^[t] (2 * (27 * 745 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 40256 = 10747) (by decide : step^[15] 10747 = 956)) (by decide : step^[15] 956 = 1022)) (by decide : step^[15] 1022 = 4373)) (by decide : step^[15] 4373 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_746 :
    ∃ t : ℕ, step^[t] (2 * (27 * 746 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 40310 = 3587) (by decide : step^[15] 3587 = 7666)) (by decide : step^[15] 7666 = 341)) (by decide : step^[15] 341 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_747 :
    ∃ t : ℕ, step^[t] (2 * (27 * 747 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 40364 = 5390) (by decide : step^[15] 5390 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_748 :
    ∃ t : ℕ, step^[t] (2 * (27 * 748 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 40418 = 38) (by decide : step^[13] 38 = 2))⟩
private theorem exists_749 :
    ∃ t : ℕ, step^[t] (2 * (27 * 749 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 40472 = 900) (by decide : step^[15] 900 = 11554)) (by decide : step^[15] 11554 = 257)) (by decide : step^[15] 257 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_750 :
    ∃ t : ℕ, step^[t] (2 * (27 * 750 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 40526 = 3606) (by decide : step^[15] 3606 = 1930)) (by decide : step^[13] 1930 = 2))⟩

private theorem block_601_625 (i : ℕ) (hlo : 601 ≤ i) (hhi : i ≤ 625) :
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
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

def H1 : Prop := ∀ i : ℕ, 600 < i → i ≤ 750 → ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2

def H2 : Prop := ∀ i : ℕ, 750 < i → ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2

theorem H1_holds : H1 := by
  intro i hlo hhi
  have hl : 601 ≤ i := by omega
  exact of_range i hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 i hlo
  by_cases hle : i ≤ 750
  · exact h1 i hlo hle
  · exact h2 i (by omega)

end OMA.R_oeis_a401314_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
