import OMAReductions.R_oeis_a346643_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a346643.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a346643_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a346643

private theorem exists_601 (he : Even 601) (h16 : ¬ (16 ∣ 601)) (hne : 601 ≠ 158) : ∃ w x y z : ℕ, P 601 w x y z :=
  absurd he (by decide)
private theorem exists_602 (he : Even 602) (h16 : ¬ (16 ∣ 602)) (hne : 602 ≠ 158) : ∃ w x y z : ℕ, P 602 w x y z :=
  ⟨10, 15, 2, 1, by unfold P; norm_num⟩
private theorem exists_603 (he : Even 603) (h16 : ¬ (16 ∣ 603)) (hne : 603 ≠ 158) : ∃ w x y z : ℕ, P 603 w x y z :=
  absurd he (by decide)
private theorem exists_604 (he : Even 604) (h16 : ¬ (16 ∣ 604)) (hne : 604 ≠ 158) : ∃ w x y z : ℕ, P 604 w x y z :=
  ⟨23, 6, 1, 0, by unfold P; norm_num⟩
private theorem exists_605 (he : Even 605) (h16 : ¬ (16 ∣ 605)) (hne : 605 ≠ 158) : ∃ w x y z : ℕ, P 605 w x y z :=
  absurd he (by decide)
private theorem exists_606 (he : Even 606) (h16 : ¬ (16 ∣ 606)) (hne : 606 ≠ 158) : ∃ w x y z : ℕ, P 606 w x y z :=
  ⟨21, 9, 1, 0, by unfold P; norm_num⟩
private theorem exists_607 (he : Even 607) (h16 : ¬ (16 ∣ 607)) (hne : 607 ≠ 158) : ∃ w x y z : ℕ, P 607 w x y z :=
  absurd he (by decide)
private theorem exists_608 (he : Even 608) (h16 : ¬ (16 ∣ 608)) (hne : 608 ≠ 158) : ∃ w x y z : ℕ, P 608 w x y z :=
  by exact absurd (by decide) h16
private theorem exists_609 (he : Even 609) (h16 : ¬ (16 ∣ 609)) (hne : 609 ≠ 158) : ∃ w x y z : ℕ, P 609 w x y z :=
  absurd he (by decide)
private theorem exists_610 (he : Even 610) (h16 : ¬ (16 ∣ 610)) (hne : 610 ≠ 158) : ∃ w x y z : ℕ, P 610 w x y z :=
  ⟨20, 9, 2, 0, by unfold P; norm_num⟩
private theorem exists_611 (he : Even 611) (h16 : ¬ (16 ∣ 611)) (hne : 611 ≠ 158) : ∃ w x y z : ℕ, P 611 w x y z :=
  absurd he (by decide)
private theorem exists_612 (he : Even 612) (h16 : ¬ (16 ∣ 612)) (hne : 612 ≠ 158) : ∃ w x y z : ℕ, P 612 w x y z :=
  ⟨22, 8, 0, 0, by unfold P; norm_num⟩
private theorem exists_613 (he : Even 613) (h16 : ¬ (16 ∣ 613)) (hne : 613 ≠ 158) : ∃ w x y z : ℕ, P 613 w x y z :=
  absurd he (by decide)
private theorem exists_614 (he : Even 614) (h16 : ¬ (16 ∣ 614)) (hne : 614 ≠ 158) : ∃ w x y z : ℕ, P 614 w x y z :=
  ⟨6, 17, 0, 0, by unfold P; norm_num⟩
private theorem exists_615 (he : Even 615) (h16 : ¬ (16 ∣ 615)) (hne : 615 ≠ 158) : ∃ w x y z : ℕ, P 615 w x y z :=
  absurd he (by decide)
private theorem exists_616 (he : Even 616) (h16 : ¬ (16 ∣ 616)) (hne : 616 ≠ 158) : ∃ w x y z : ℕ, P 616 w x y z :=
  ⟨22, 8, 0, 1, by unfold P; norm_num⟩
private theorem exists_617 (he : Even 617) (h16 : ¬ (16 ∣ 617)) (hne : 617 ≠ 158) : ∃ w x y z : ℕ, P 617 w x y z :=
  absurd he (by decide)
private theorem exists_618 (he : Even 618) (h16 : ¬ (16 ∣ 618)) (hne : 618 ≠ 158) : ∃ w x y z : ℕ, P 618 w x y z :=
  ⟨6, 17, 0, 1, by unfold P; norm_num⟩
private theorem exists_619 (he : Even 619) (h16 : ¬ (16 ∣ 619)) (hne : 619 ≠ 158) : ∃ w x y z : ℕ, P 619 w x y z :=
  absurd he (by decide)
private theorem exists_620 (he : Even 620) (h16 : ¬ (16 ∣ 620)) (hne : 620 ≠ 158) : ∃ w x y z : ℕ, P 620 w x y z :=
  ⟨15, 14, 1, 0, by unfold P; norm_num⟩
private theorem exists_621 (he : Even 621) (h16 : ¬ (16 ∣ 621)) (hne : 621 ≠ 158) : ∃ w x y z : ℕ, P 621 w x y z :=
  absurd he (by decide)
private theorem exists_622 (he : Even 622) (h16 : ¬ (16 ∣ 622)) (hne : 622 ≠ 158) : ∃ w x y z : ℕ, P 622 w x y z :=
  ⟨13, 15, 1, 0, by unfold P; norm_num⟩
private theorem exists_623 (he : Even 623) (h16 : ¬ (16 ∣ 623)) (hne : 623 ≠ 158) : ∃ w x y z : ℕ, P 623 w x y z :=
  absurd he (by decide)
private theorem exists_624 (he : Even 624) (h16 : ¬ (16 ∣ 624)) (hne : 624 ≠ 158) : ∃ w x y z : ℕ, P 624 w x y z :=
  by exact absurd (by decide) h16
private theorem exists_625 (he : Even 625) (h16 : ¬ (16 ∣ 625)) (hne : 625 ≠ 158) : ∃ w x y z : ℕ, P 625 w x y z :=
  absurd he (by decide)
private theorem exists_626 (he : Even 626) (h16 : ¬ (16 ∣ 626)) (hne : 626 ≠ 158) : ∃ w x y z : ℕ, P 626 w x y z :=
  ⟨24, 5, 0, 0, by unfold P; norm_num⟩
private theorem exists_627 (he : Even 627) (h16 : ¬ (16 ∣ 627)) (hne : 627 ≠ 158) : ∃ w x y z : ℕ, P 627 w x y z :=
  absurd he (by decide)
private theorem exists_628 (he : Even 628) (h16 : ¬ (16 ∣ 628)) (hne : 628 ≠ 158) : ∃ w x y z : ℕ, P 628 w x y z :=
  ⟨25, 0, 1, 0, by unfold P; norm_num⟩
private theorem exists_629 (he : Even 629) (h16 : ¬ (16 ∣ 629)) (hne : 629 ≠ 158) : ∃ w x y z : ℕ, P 629 w x y z :=
  absurd he (by decide)
private theorem exists_630 (he : Even 630) (h16 : ¬ (16 ∣ 630)) (hne : 630 ≠ 158) : ∃ w x y z : ℕ, P 630 w x y z :=
  ⟨25, 1, 1, 0, by unfold P; norm_num⟩
private theorem exists_631 (he : Even 631) (h16 : ¬ (16 ∣ 631)) (hne : 631 ≠ 158) : ∃ w x y z : ℕ, P 631 w x y z :=
  absurd he (by decide)
private theorem exists_632 (he : Even 632) (h16 : ¬ (16 ∣ 632)) (hne : 632 ≠ 158) : ∃ w x y z : ℕ, P 632 w x y z :=
  ⟨24, 2, 2, 0, by unfold P; norm_num⟩
private theorem exists_633 (he : Even 633) (h16 : ¬ (16 ∣ 633)) (hne : 633 ≠ 158) : ∃ w x y z : ℕ, P 633 w x y z :=
  absurd he (by decide)
private theorem exists_634 (he : Even 634) (h16 : ¬ (16 ∣ 634)) (hne : 634 ≠ 158) : ∃ w x y z : ℕ, P 634 w x y z :=
  ⟨25, 1, 1, 1, by unfold P; norm_num⟩
private theorem exists_635 (he : Even 635) (h16 : ¬ (16 ∣ 635)) (hne : 635 ≠ 158) : ∃ w x y z : ℕ, P 635 w x y z :=
  absurd he (by decide)
private theorem exists_636 (he : Even 636) (h16 : ¬ (16 ∣ 636)) (hne : 636 ≠ 158) : ∃ w x y z : ℕ, P 636 w x y z :=
  ⟨25, 2, 1, 0, by unfold P; norm_num⟩
private theorem exists_637 (he : Even 637) (h16 : ¬ (16 ∣ 637)) (hne : 637 ≠ 158) : ∃ w x y z : ℕ, P 637 w x y z :=
  absurd he (by decide)
private theorem exists_638 (he : Even 638) (h16 : ¬ (16 ∣ 638)) (hne : 638 ≠ 158) : ∃ w x y z : ℕ, P 638 w x y z :=
  ⟨11, 15, 1, 2, by unfold P; norm_num⟩
private theorem exists_639 (he : Even 639) (h16 : ¬ (16 ∣ 639)) (hne : 639 ≠ 158) : ∃ w x y z : ℕ, P 639 w x y z :=
  absurd he (by decide)
private theorem exists_640 (he : Even 640) (h16 : ¬ (16 ∣ 640)) (hne : 640 ≠ 158) : ∃ w x y z : ℕ, P 640 w x y z :=
  by exact absurd (by decide) h16
private theorem exists_641 (he : Even 641) (h16 : ¬ (16 ∣ 641)) (hne : 641 ≠ 158) : ∃ w x y z : ℕ, P 641 w x y z :=
  absurd he (by decide)
private theorem exists_642 (he : Even 642) (h16 : ¬ (16 ∣ 642)) (hne : 642 ≠ 158) : ∃ w x y z : ℕ, P 642 w x y z :=
  ⟨20, 11, 0, 0, by unfold P; norm_num⟩
private theorem exists_643 (he : Even 643) (h16 : ¬ (16 ∣ 643)) (hne : 643 ≠ 158) : ∃ w x y z : ℕ, P 643 w x y z :=
  absurd he (by decide)
private theorem exists_644 (he : Even 644) (h16 : ¬ (16 ∣ 644)) (hne : 644 ≠ 158) : ∃ w x y z : ℕ, P 644 w x y z :=
  ⟨21, 10, 1, 0, by unfold P; norm_num⟩
private theorem exists_645 (he : Even 645) (h16 : ¬ (16 ∣ 645)) (hne : 645 ≠ 158) : ∃ w x y z : ℕ, P 645 w x y z :=
  absurd he (by decide)
private theorem exists_646 (he : Even 646) (h16 : ¬ (16 ∣ 646)) (hne : 646 ≠ 158) : ∃ w x y z : ℕ, P 646 w x y z :=
  ⟨22, 9, 0, 0, by unfold P; norm_num⟩
private theorem exists_647 (he : Even 647) (h16 : ¬ (16 ∣ 647)) (hne : 647 ≠ 158) : ∃ w x y z : ℕ, P 647 w x y z :=
  absurd he (by decide)
private theorem exists_648 (he : Even 648) (h16 : ¬ (16 ∣ 648)) (hne : 648 ≠ 158) : ∃ w x y z : ℕ, P 648 w x y z :=
  ⟨24, 6, 0, 0, by unfold P; norm_num⟩
private theorem exists_649 (he : Even 649) (h16 : ¬ (16 ∣ 649)) (hne : 649 ≠ 158) : ∃ w x y z : ℕ, P 649 w x y z :=
  absurd he (by decide)
private theorem exists_650 (he : Even 650) (h16 : ¬ (16 ∣ 650)) (hne : 650 ≠ 158) : ∃ w x y z : ℕ, P 650 w x y z :=
  ⟨22, 9, 0, 1, by unfold P; norm_num⟩
private theorem exists_651 (he : Even 651) (h16 : ¬ (16 ∣ 651)) (hne : 651 ≠ 158) : ∃ w x y z : ℕ, P 651 w x y z :=
  absurd he (by decide)
private theorem exists_652 (he : Even 652) (h16 : ¬ (16 ∣ 652)) (hne : 652 ≠ 158) : ∃ w x y z : ℕ, P 652 w x y z :=
  ⟨2, 18, 0, 0, by unfold P; norm_num⟩
private theorem exists_653 (he : Even 653) (h16 : ¬ (16 ∣ 653)) (hne : 653 ≠ 158) : ∃ w x y z : ℕ, P 653 w x y z :=
  absurd he (by decide)
private theorem exists_654 (he : Even 654) (h16 : ¬ (16 ∣ 654)) (hne : 654 ≠ 158) : ∃ w x y z : ℕ, P 654 w x y z :=
  ⟨19, 5, 3, 0, by unfold P; norm_num⟩
private theorem exists_655 (he : Even 655) (h16 : ¬ (16 ∣ 655)) (hne : 655 ≠ 158) : ∃ w x y z : ℕ, P 655 w x y z :=
  absurd he (by decide)
private theorem exists_656 (he : Even 656) (h16 : ¬ (16 ∣ 656)) (hne : 656 ≠ 158) : ∃ w x y z : ℕ, P 656 w x y z :=
  by exact absurd (by decide) h16
private theorem exists_657 (he : Even 657) (h16 : ¬ (16 ∣ 657)) (hne : 657 ≠ 158) : ∃ w x y z : ℕ, P 657 w x y z :=
  absurd he (by decide)
private theorem exists_658 (he : Even 658) (h16 : ¬ (16 ∣ 658)) (hne : 658 ≠ 158) : ∃ w x y z : ℕ, P 658 w x y z :=
  ⟨19, 5, 3, 1, by unfold P; norm_num⟩
private theorem exists_659 (he : Even 659) (h16 : ¬ (16 ∣ 659)) (hne : 659 ≠ 158) : ∃ w x y z : ℕ, P 659 w x y z :=
  absurd he (by decide)
private theorem exists_660 (he : Even 660) (h16 : ¬ (16 ∣ 660)) (hne : 660 ≠ 158) : ∃ w x y z : ℕ, P 660 w x y z :=
  ⟨25, 4, 1, 0, by unfold P; norm_num⟩
private theorem exists_661 (he : Even 661) (h16 : ¬ (16 ∣ 661)) (hne : 661 ≠ 158) : ∃ w x y z : ℕ, P 661 w x y z :=
  absurd he (by decide)
private theorem exists_662 (he : Even 662) (h16 : ¬ (16 ∣ 662)) (hne : 662 ≠ 158) : ∃ w x y z : ℕ, P 662 w x y z :=
  ⟨18, 13, 0, 0, by unfold P; norm_num⟩
private theorem exists_663 (he : Even 663) (h16 : ¬ (16 ∣ 663)) (hne : 663 ≠ 158) : ∃ w x y z : ℕ, P 663 w x y z :=
  absurd he (by decide)
private theorem exists_664 (he : Even 664) (h16 : ¬ (16 ∣ 664)) (hne : 664 ≠ 158) : ∃ w x y z : ℕ, P 664 w x y z :=
  ⟨4, 18, 0, 0, by unfold P; norm_num⟩
private theorem exists_665 (he : Even 665) (h16 : ¬ (16 ∣ 665)) (hne : 665 ≠ 158) : ∃ w x y z : ℕ, P 665 w x y z :=
  absurd he (by decide)
private theorem exists_666 (he : Even 666) (h16 : ¬ (16 ∣ 666)) (hne : 666 ≠ 158) : ∃ w x y z : ℕ, P 666 w x y z :=
  ⟨18, 13, 0, 1, by unfold P; norm_num⟩
private theorem exists_667 (he : Even 667) (h16 : ¬ (16 ∣ 667)) (hne : 667 ≠ 158) : ∃ w x y z : ℕ, P 667 w x y z :=
  absurd he (by decide)
private theorem exists_668 (he : Even 668) (h16 : ¬ (16 ∣ 668)) (hne : 668 ≠ 158) : ∃ w x y z : ℕ, P 668 w x y z :=
  ⟨15, 10, 3, 0, by unfold P; norm_num⟩
private theorem exists_669 (he : Even 669) (h16 : ¬ (16 ∣ 669)) (hne : 669 ≠ 158) : ∃ w x y z : ℕ, P 669 w x y z :=
  absurd he (by decide)
private theorem exists_670 (he : Even 670) (h16 : ¬ (16 ∣ 670)) (hne : 670 ≠ 158) : ∃ w x y z : ℕ, P 670 w x y z :=
  ⟨21, 9, 1, 2, by unfold P; norm_num⟩
private theorem exists_671 (he : Even 671) (h16 : ¬ (16 ∣ 671)) (hne : 671 ≠ 158) : ∃ w x y z : ℕ, P 671 w x y z :=
  absurd he (by decide)
private theorem exists_672 (he : Even 672) (h16 : ¬ (16 ∣ 672)) (hne : 672 ≠ 158) : ∃ w x y z : ℕ, P 672 w x y z :=
  by exact absurd (by decide) h16
private theorem exists_673 (he : Even 673) (h16 : ¬ (16 ∣ 673)) (hne : 673 ≠ 158) : ∃ w x y z : ℕ, P 673 w x y z :=
  absurd he (by decide)
private theorem exists_674 (he : Even 674) (h16 : ¬ (16 ∣ 674)) (hne : 674 ≠ 158) : ∃ w x y z : ℕ, P 674 w x y z :=
  ⟨24, 7, 0, 0, by unfold P; norm_num⟩
private theorem exists_675 (he : Even 675) (h16 : ¬ (16 ∣ 675)) (hne : 675 ≠ 158) : ∃ w x y z : ℕ, P 675 w x y z :=
  absurd he (by decide)
private theorem exists_676 (he : Even 676) (h16 : ¬ (16 ∣ 676)) (hne : 676 ≠ 158) : ∃ w x y z : ℕ, P 676 w x y z :=
  ⟨26, 0, 0, 0, by unfold P; norm_num⟩
private theorem exists_677 (he : Even 677) (h16 : ¬ (16 ∣ 677)) (hne : 677 ≠ 158) : ∃ w x y z : ℕ, P 677 w x y z :=
  absurd he (by decide)
private theorem exists_678 (he : Even 678) (h16 : ¬ (16 ∣ 678)) (hne : 678 ≠ 158) : ∃ w x y z : ℕ, P 678 w x y z :=
  ⟨26, 1, 0, 0, by unfold P; norm_num⟩
private theorem exists_679 (he : Even 679) (h16 : ¬ (16 ∣ 679)) (hne : 679 ≠ 158) : ∃ w x y z : ℕ, P 679 w x y z :=
  absurd he (by decide)
private theorem exists_680 (he : Even 680) (h16 : ¬ (16 ∣ 680)) (hne : 680 ≠ 158) : ∃ w x y z : ℕ, P 680 w x y z :=
  ⟨26, 0, 0, 1, by unfold P; norm_num⟩
private theorem exists_681 (he : Even 681) (h16 : ¬ (16 ∣ 681)) (hne : 681 ≠ 158) : ∃ w x y z : ℕ, P 681 w x y z :=
  absurd he (by decide)
private theorem exists_682 (he : Even 682) (h16 : ¬ (16 ∣ 682)) (hne : 682 ≠ 158) : ∃ w x y z : ℕ, P 682 w x y z :=
  ⟨26, 1, 0, 1, by unfold P; norm_num⟩
private theorem exists_683 (he : Even 683) (h16 : ¬ (16 ∣ 683)) (hne : 683 ≠ 158) : ∃ w x y z : ℕ, P 683 w x y z :=
  absurd he (by decide)
private theorem exists_684 (he : Even 684) (h16 : ¬ (16 ∣ 684)) (hne : 684 ≠ 158) : ∃ w x y z : ℕ, P 684 w x y z :=
  ⟨26, 2, 0, 0, by unfold P; norm_num⟩
private theorem exists_685 (he : Even 685) (h16 : ¬ (16 ∣ 685)) (hne : 685 ≠ 158) : ∃ w x y z : ℕ, P 685 w x y z :=
  absurd he (by decide)
private theorem exists_686 (he : Even 686) (h16 : ¬ (16 ∣ 686)) (hne : 686 ≠ 158) : ∃ w x y z : ℕ, P 686 w x y z :=
  ⟨21, 11, 1, 0, by unfold P; norm_num⟩
private theorem exists_687 (he : Even 687) (h16 : ¬ (16 ∣ 687)) (hne : 687 ≠ 158) : ∃ w x y z : ℕ, P 687 w x y z :=
  absurd he (by decide)
private theorem exists_688 (he : Even 688) (h16 : ¬ (16 ∣ 688)) (hne : 688 ≠ 158) : ∃ w x y z : ℕ, P 688 w x y z :=
  by exact absurd (by decide) h16
private theorem exists_689 (he : Even 689) (h16 : ¬ (16 ∣ 689)) (hne : 689 ≠ 158) : ∃ w x y z : ℕ, P 689 w x y z :=
  absurd he (by decide)
private theorem exists_690 (he : Even 690) (h16 : ¬ (16 ∣ 690)) (hne : 690 ≠ 158) : ∃ w x y z : ℕ, P 690 w x y z :=
  ⟨20, 11, 2, 0, by unfold P; norm_num⟩
private theorem exists_691 (he : Even 691) (h16 : ¬ (16 ∣ 691)) (hne : 691 ≠ 158) : ∃ w x y z : ℕ, P 691 w x y z :=
  absurd he (by decide)
private theorem exists_692 (he : Even 692) (h16 : ¬ (16 ∣ 692)) (hne : 692 ≠ 158) : ∃ w x y z : ℕ, P 692 w x y z :=
  ⟨21, 2, 3, 0, by unfold P; norm_num⟩
private theorem exists_693 (he : Even 693) (h16 : ¬ (16 ∣ 693)) (hne : 693 ≠ 158) : ∃ w x y z : ℕ, P 693 w x y z :=
  absurd he (by decide)
private theorem exists_694 (he : Even 694) (h16 : ¬ (16 ∣ 694)) (hne : 694 ≠ 158) : ∃ w x y z : ℕ, P 694 w x y z :=
  ⟨26, 3, 0, 0, by unfold P; norm_num⟩
private theorem exists_695 (he : Even 695) (h16 : ¬ (16 ∣ 695)) (hne : 695 ≠ 158) : ∃ w x y z : ℕ, P 695 w x y z :=
  absurd he (by decide)
private theorem exists_696 (he : Even 696) (h16 : ¬ (16 ∣ 696)) (hne : 696 ≠ 158) : ∃ w x y z : ℕ, P 696 w x y z :=
  ⟨24, 6, 2, 0, by unfold P; norm_num⟩
private theorem exists_697 (he : Even 697) (h16 : ¬ (16 ∣ 697)) (hne : 697 ≠ 158) : ∃ w x y z : ℕ, P 697 w x y z :=
  absurd he (by decide)
private theorem exists_698 (he : Even 698) (h16 : ¬ (16 ∣ 698)) (hne : 698 ≠ 158) : ∃ w x y z : ℕ, P 698 w x y z :=
  ⟨26, 3, 0, 1, by unfold P; norm_num⟩
private theorem exists_699 (he : Even 699) (h16 : ¬ (16 ∣ 699)) (hne : 699 ≠ 158) : ∃ w x y z : ℕ, P 699 w x y z :=
  absurd he (by decide)
private theorem exists_700 (he : Even 700) (h16 : ¬ (16 ∣ 700)) (hne : 700 ≠ 158) : ∃ w x y z : ℕ, P 700 w x y z :=
  ⟨25, 6, 1, 0, by unfold P; norm_num⟩
private theorem exists_701 (he : Even 701) (h16 : ¬ (16 ∣ 701)) (hne : 701 ≠ 158) : ∃ w x y z : ℕ, P 701 w x y z :=
  absurd he (by decide)
private theorem exists_702 (he : Even 702) (h16 : ¬ (16 ∣ 702)) (hne : 702 ≠ 158) : ∃ w x y z : ℕ, P 702 w x y z :=
  ⟨19, 13, 1, 0, by unfold P; norm_num⟩
private theorem exists_703 (he : Even 703) (h16 : ¬ (16 ∣ 703)) (hne : 703 ≠ 158) : ∃ w x y z : ℕ, P 703 w x y z :=
  absurd he (by decide)
private theorem exists_704 (he : Even 704) (h16 : ¬ (16 ∣ 704)) (hne : 704 ≠ 158) : ∃ w x y z : ℕ, P 704 w x y z :=
  by exact absurd (by decide) h16
private theorem exists_705 (he : Even 705) (h16 : ¬ (16 ∣ 705)) (hne : 705 ≠ 158) : ∃ w x y z : ℕ, P 705 w x y z :=
  absurd he (by decide)
private theorem exists_706 (he : Even 706) (h16 : ¬ (16 ∣ 706)) (hne : 706 ≠ 158) : ∃ w x y z : ℕ, P 706 w x y z :=
  ⟨16, 15, 0, 0, by unfold P; norm_num⟩
private theorem exists_707 (he : Even 707) (h16 : ¬ (16 ∣ 707)) (hne : 707 ≠ 158) : ∃ w x y z : ℕ, P 707 w x y z :=
  absurd he (by decide)
private theorem exists_708 (he : Even 708) (h16 : ¬ (16 ∣ 708)) (hne : 708 ≠ 158) : ∃ w x y z : ℕ, P 708 w x y z :=
  ⟨26, 4, 0, 0, by unfold P; norm_num⟩
private theorem exists_709 (he : Even 709) (h16 : ¬ (16 ∣ 709)) (hne : 709 ≠ 158) : ∃ w x y z : ℕ, P 709 w x y z :=
  absurd he (by decide)
private theorem exists_710 (he : Even 710) (h16 : ¬ (16 ∣ 710)) (hne : 710 ≠ 158) : ∃ w x y z : ℕ, P 710 w x y z :=
  ⟨18, 13, 2, 0, by unfold P; norm_num⟩
private theorem exists_711 (he : Even 711) (h16 : ¬ (16 ∣ 711)) (hne : 711 ≠ 158) : ∃ w x y z : ℕ, P 711 w x y z :=
  absurd he (by decide)
private theorem exists_712 (he : Even 712) (h16 : ¬ (16 ∣ 712)) (hne : 712 ≠ 158) : ∃ w x y z : ℕ, P 712 w x y z :=
  ⟨8, 18, 0, 0, by unfold P; norm_num⟩
private theorem exists_713 (he : Even 713) (h16 : ¬ (16 ∣ 713)) (hne : 713 ≠ 158) : ∃ w x y z : ℕ, P 713 w x y z :=
  absurd he (by decide)
private theorem exists_714 (he : Even 714) (h16 : ¬ (16 ∣ 714)) (hne : 714 ≠ 158) : ∃ w x y z : ℕ, P 714 w x y z :=
  ⟨18, 13, 2, 1, by unfold P; norm_num⟩
private theorem exists_715 (he : Even 715) (h16 : ¬ (16 ∣ 715)) (hne : 715 ≠ 158) : ∃ w x y z : ℕ, P 715 w x y z :=
  absurd he (by decide)
private theorem exists_716 (he : Even 716) (h16 : ¬ (16 ∣ 716)) (hne : 716 ≠ 158) : ∃ w x y z : ℕ, P 716 w x y z :=
  ⟨18, 14, 0, 0, by unfold P; norm_num⟩
private theorem exists_717 (he : Even 717) (h16 : ¬ (16 ∣ 717)) (hne : 717 ≠ 158) : ∃ w x y z : ℕ, P 717 w x y z :=
  absurd he (by decide)
private theorem exists_718 (he : Even 718) (h16 : ¬ (16 ∣ 718)) (hne : 718 ≠ 158) : ∃ w x y z : ℕ, P 718 w x y z :=
  ⟨5, 15, 3, 0, by unfold P; norm_num⟩
private theorem exists_719 (he : Even 719) (h16 : ¬ (16 ∣ 719)) (hne : 719 ≠ 158) : ∃ w x y z : ℕ, P 719 w x y z :=
  absurd he (by decide)
private theorem exists_720 (he : Even 720) (h16 : ¬ (16 ∣ 720)) (hne : 720 ≠ 158) : ∃ w x y z : ℕ, P 720 w x y z :=
  by exact absurd (by decide) h16
private theorem exists_721 (he : Even 721) (h16 : ¬ (16 ∣ 721)) (hne : 721 ≠ 158) : ∃ w x y z : ℕ, P 721 w x y z :=
  absurd he (by decide)
private theorem exists_722 (he : Even 722) (h16 : ¬ (16 ∣ 722)) (hne : 722 ≠ 158) : ∃ w x y z : ℕ, P 722 w x y z :=
  ⟨12, 17, 0, 0, by unfold P; norm_num⟩
private theorem exists_723 (he : Even 723) (h16 : ¬ (16 ∣ 723)) (hne : 723 ≠ 158) : ∃ w x y z : ℕ, P 723 w x y z :=
  absurd he (by decide)
private theorem exists_724 (he : Even 724) (h16 : ¬ (16 ∣ 724)) (hne : 724 ≠ 158) : ∃ w x y z : ℕ, P 724 w x y z :=
  ⟨26, 0, 2, 0, by unfold P; norm_num⟩
private theorem exists_725 (he : Even 725) (h16 : ¬ (16 ∣ 725)) (hne : 725 ≠ 158) : ∃ w x y z : ℕ, P 725 w x y z :=
  absurd he (by decide)
private theorem exists_726 (he : Even 726) (h16 : ¬ (16 ∣ 726)) (hne : 726 ≠ 158) : ∃ w x y z : ℕ, P 726 w x y z :=
  ⟨26, 5, 0, 0, by unfold P; norm_num⟩
private theorem exists_727 (he : Even 727) (h16 : ¬ (16 ∣ 727)) (hne : 727 ≠ 158) : ∃ w x y z : ℕ, P 727 w x y z :=
  absurd he (by decide)
private theorem exists_728 (he : Even 728) (h16 : ¬ (16 ∣ 728)) (hne : 728 ≠ 158) : ∃ w x y z : ℕ, P 728 w x y z :=
  ⟨26, 0, 2, 1, by unfold P; norm_num⟩
private theorem exists_729 (he : Even 729) (h16 : ¬ (16 ∣ 729)) (hne : 729 ≠ 158) : ∃ w x y z : ℕ, P 729 w x y z :=
  absurd he (by decide)
private theorem exists_730 (he : Even 730) (h16 : ¬ (16 ∣ 730)) (hne : 730 ≠ 158) : ∃ w x y z : ℕ, P 730 w x y z :=
  ⟨26, 5, 0, 1, by unfold P; norm_num⟩
private theorem exists_731 (he : Even 731) (h16 : ¬ (16 ∣ 731)) (hne : 731 ≠ 158) : ∃ w x y z : ℕ, P 731 w x y z :=
  absurd he (by decide)
private theorem exists_732 (he : Even 732) (h16 : ¬ (16 ∣ 732)) (hne : 732 ≠ 158) : ∃ w x y z : ℕ, P 732 w x y z :=
  ⟨27, 0, 1, 0, by unfold P; norm_num⟩
private theorem exists_733 (he : Even 733) (h16 : ¬ (16 ∣ 733)) (hne : 733 ≠ 158) : ∃ w x y z : ℕ, P 733 w x y z :=
  absurd he (by decide)
private theorem exists_734 (he : Even 734) (h16 : ¬ (16 ∣ 734)) (hne : 734 ≠ 158) : ∃ w x y z : ℕ, P 734 w x y z :=
  ⟨27, 1, 1, 0, by unfold P; norm_num⟩
private theorem exists_735 (he : Even 735) (h16 : ¬ (16 ∣ 735)) (hne : 735 ≠ 158) : ∃ w x y z : ℕ, P 735 w x y z :=
  absurd he (by decide)
private theorem exists_736 (he : Even 736) (h16 : ¬ (16 ∣ 736)) (hne : 736 ≠ 158) : ∃ w x y z : ℕ, P 736 w x y z :=
  by exact absurd (by decide) h16
private theorem exists_737 (he : Even 737) (h16 : ¬ (16 ∣ 737)) (hne : 737 ≠ 158) : ∃ w x y z : ℕ, P 737 w x y z :=
  absurd he (by decide)
private theorem exists_738 (he : Even 738) (h16 : ¬ (16 ∣ 738)) (hne : 738 ≠ 158) : ∃ w x y z : ℕ, P 738 w x y z :=
  ⟨24, 9, 0, 0, by unfold P; norm_num⟩
private theorem exists_739 (he : Even 739) (h16 : ¬ (16 ∣ 739)) (hne : 739 ≠ 158) : ∃ w x y z : ℕ, P 739 w x y z :=
  absurd he (by decide)
private theorem exists_740 (he : Even 740) (h16 : ¬ (16 ∣ 740)) (hne : 740 ≠ 158) : ∃ w x y z : ℕ, P 740 w x y z :=
  ⟨27, 2, 1, 0, by unfold P; norm_num⟩
private theorem exists_741 (he : Even 741) (h16 : ¬ (16 ∣ 741)) (hne : 741 ≠ 158) : ∃ w x y z : ℕ, P 741 w x y z :=
  absurd he (by decide)
private theorem exists_742 (he : Even 742) (h16 : ¬ (16 ∣ 742)) (hne : 742 ≠ 158) : ∃ w x y z : ℕ, P 742 w x y z :=
  ⟨17, 15, 1, 0, by unfold P; norm_num⟩
private theorem exists_743 (he : Even 743) (h16 : ¬ (16 ∣ 743)) (hne : 743 ≠ 158) : ∃ w x y z : ℕ, P 743 w x y z :=
  absurd he (by decide)
private theorem exists_744 (he : Even 744) (h16 : ¬ (16 ∣ 744)) (hne : 744 ≠ 158) : ∃ w x y z : ℕ, P 744 w x y z :=
  ⟨27, 2, 1, 1, by unfold P; norm_num⟩
private theorem exists_745 (he : Even 745) (h16 : ¬ (16 ∣ 745)) (hne : 745 ≠ 158) : ∃ w x y z : ℕ, P 745 w x y z :=
  absurd he (by decide)
private theorem exists_746 (he : Even 746) (h16 : ¬ (16 ∣ 746)) (hne : 746 ≠ 158) : ∃ w x y z : ℕ, P 746 w x y z :=
  ⟨17, 15, 1, 1, by unfold P; norm_num⟩
private theorem exists_747 (he : Even 747) (h16 : ¬ (16 ∣ 747)) (hne : 747 ≠ 158) : ∃ w x y z : ℕ, P 747 w x y z :=
  absurd he (by decide)
private theorem exists_748 (he : Even 748) (h16 : ¬ (16 ∣ 748)) (hne : 748 ≠ 158) : ∃ w x y z : ℕ, P 748 w x y z :=
  ⟨26, 6, 0, 0, by unfold P; norm_num⟩
private theorem exists_749 (he : Even 749) (h16 : ¬ (16 ∣ 749)) (hne : 749 ≠ 158) : ∃ w x y z : ℕ, P 749 w x y z :=
  absurd he (by decide)
private theorem exists_750 (he : Even 750) (h16 : ¬ (16 ∣ 750)) (hne : 750 ≠ 158) : ∃ w x y z : ℕ, P 750 w x y z :=
  ⟨27, 3, 1, 0, by unfold P; norm_num⟩

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_601 h0 h1 h2
  · exact exists_602 h0 h1 h2
  · exact exists_603 h0 h1 h2
  · exact exists_604 h0 h1 h2
  · exact exists_605 h0 h1 h2
  · exact exists_606 h0 h1 h2
  · exact exists_607 h0 h1 h2
  · exact exists_608 h0 h1 h2
  · exact exists_609 h0 h1 h2
  · exact exists_610 h0 h1 h2
  · exact exists_611 h0 h1 h2
  · exact exists_612 h0 h1 h2
  · exact exists_613 h0 h1 h2
  · exact exists_614 h0 h1 h2
  · exact exists_615 h0 h1 h2
  · exact exists_616 h0 h1 h2
  · exact exists_617 h0 h1 h2
  · exact exists_618 h0 h1 h2
  · exact exists_619 h0 h1 h2
  · exact exists_620 h0 h1 h2
  · exact exists_621 h0 h1 h2
  · exact exists_622 h0 h1 h2
  · exact exists_623 h0 h1 h2
  · exact exists_624 h0 h1 h2
  · exact exists_625 h0 h1 h2
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_626 h0 h1 h2
  · exact exists_627 h0 h1 h2
  · exact exists_628 h0 h1 h2
  · exact exists_629 h0 h1 h2
  · exact exists_630 h0 h1 h2
  · exact exists_631 h0 h1 h2
  · exact exists_632 h0 h1 h2
  · exact exists_633 h0 h1 h2
  · exact exists_634 h0 h1 h2
  · exact exists_635 h0 h1 h2
  · exact exists_636 h0 h1 h2
  · exact exists_637 h0 h1 h2
  · exact exists_638 h0 h1 h2
  · exact exists_639 h0 h1 h2
  · exact exists_640 h0 h1 h2
  · exact exists_641 h0 h1 h2
  · exact exists_642 h0 h1 h2
  · exact exists_643 h0 h1 h2
  · exact exists_644 h0 h1 h2
  · exact exists_645 h0 h1 h2
  · exact exists_646 h0 h1 h2
  · exact exists_647 h0 h1 h2
  · exact exists_648 h0 h1 h2
  · exact exists_649 h0 h1 h2
  · exact exists_650 h0 h1 h2
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_651 h0 h1 h2
  · exact exists_652 h0 h1 h2
  · exact exists_653 h0 h1 h2
  · exact exists_654 h0 h1 h2
  · exact exists_655 h0 h1 h2
  · exact exists_656 h0 h1 h2
  · exact exists_657 h0 h1 h2
  · exact exists_658 h0 h1 h2
  · exact exists_659 h0 h1 h2
  · exact exists_660 h0 h1 h2
  · exact exists_661 h0 h1 h2
  · exact exists_662 h0 h1 h2
  · exact exists_663 h0 h1 h2
  · exact exists_664 h0 h1 h2
  · exact exists_665 h0 h1 h2
  · exact exists_666 h0 h1 h2
  · exact exists_667 h0 h1 h2
  · exact exists_668 h0 h1 h2
  · exact exists_669 h0 h1 h2
  · exact exists_670 h0 h1 h2
  · exact exists_671 h0 h1 h2
  · exact exists_672 h0 h1 h2
  · exact exists_673 h0 h1 h2
  · exact exists_674 h0 h1 h2
  · exact exists_675 h0 h1 h2
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_676 h0 h1 h2
  · exact exists_677 h0 h1 h2
  · exact exists_678 h0 h1 h2
  · exact exists_679 h0 h1 h2
  · exact exists_680 h0 h1 h2
  · exact exists_681 h0 h1 h2
  · exact exists_682 h0 h1 h2
  · exact exists_683 h0 h1 h2
  · exact exists_684 h0 h1 h2
  · exact exists_685 h0 h1 h2
  · exact exists_686 h0 h1 h2
  · exact exists_687 h0 h1 h2
  · exact exists_688 h0 h1 h2
  · exact exists_689 h0 h1 h2
  · exact exists_690 h0 h1 h2
  · exact exists_691 h0 h1 h2
  · exact exists_692 h0 h1 h2
  · exact exists_693 h0 h1 h2
  · exact exists_694 h0 h1 h2
  · exact exists_695 h0 h1 h2
  · exact exists_696 h0 h1 h2
  · exact exists_697 h0 h1 h2
  · exact exists_698 h0 h1 h2
  · exact exists_699 h0 h1 h2
  · exact exists_700 h0 h1 h2
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_701 h0 h1 h2
  · exact exists_702 h0 h1 h2
  · exact exists_703 h0 h1 h2
  · exact exists_704 h0 h1 h2
  · exact exists_705 h0 h1 h2
  · exact exists_706 h0 h1 h2
  · exact exists_707 h0 h1 h2
  · exact exists_708 h0 h1 h2
  · exact exists_709 h0 h1 h2
  · exact exists_710 h0 h1 h2
  · exact exists_711 h0 h1 h2
  · exact exists_712 h0 h1 h2
  · exact exists_713 h0 h1 h2
  · exact exists_714 h0 h1 h2
  · exact exists_715 h0 h1 h2
  · exact exists_716 h0 h1 h2
  · exact exists_717 h0 h1 h2
  · exact exists_718 h0 h1 h2
  · exact exists_719 h0 h1 h2
  · exact exists_720 h0 h1 h2
  · exact exists_721 h0 h1 h2
  · exact exists_722 h0 h1 h2
  · exact exists_723 h0 h1 h2
  · exact exists_724 h0 h1 h2
  · exact exists_725 h0 h1 h2
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_726 h0 h1 h2
  · exact exists_727 h0 h1 h2
  · exact exists_728 h0 h1 h2
  · exact exists_729 h0 h1 h2
  · exact exists_730 h0 h1 h2
  · exact exists_731 h0 h1 h2
  · exact exists_732 h0 h1 h2
  · exact exists_733 h0 h1 h2
  · exact exists_734 h0 h1 h2
  · exact exists_735 h0 h1 h2
  · exact exists_736 h0 h1 h2
  · exact exists_737 h0 h1 h2
  · exact exists_738 h0 h1 h2
  · exact exists_739 h0 h1 h2
  · exact exists_740 h0 h1 h2
  · exact exists_741 h0 h1 h2
  · exact exists_742 h0 h1 h2
  · exact exists_743 h0 h1 h2
  · exact exists_744 h0 h1 h2
  · exact exists_745 h0 h1 h2
  · exact exists_746 h0 h1 h2
  · exact exists_747 h0 h1 h2
  · exact exists_748 h0 h1 h2
  · exact exists_749 h0 h1 h2
  · exact exists_750 h0 h1 h2

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n hlo (Nat.lt_succ_iff.mp h626) h0 h1 h2
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651) h0 h1 h2
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676) h0 h1 h2
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701) h0 h1 h2
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726) h0 h1 h2
  exact block_726_750 n h726 hN h0 h1 h2

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → Even n → ¬ (16 ∣ n) → n ≠ 158 → ∃ w x y z : ℕ, P n w x y z

def H2 : Prop := ∀ n : ℕ, 750 < n → Even n → ¬ (16 ∣ n) → n ≠ 158 → ∃ w x y z : ℕ, P n w x y z

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a346643_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle a0 a1 a2
  · exact h2 n (by omega) a0 a1 a2

end OMA.R_oeis_a346643_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
