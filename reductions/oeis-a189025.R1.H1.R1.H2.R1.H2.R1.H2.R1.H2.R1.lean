import OMAReductions.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a189025.R1.H1.R1.H2.R1.H2.R1.H2.R1 at n = 753 (cases in [604, 753]). -/

namespace OMA.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_604 (he : Even 604) : ∃ p : ℕ, p.Prime ∧ p ≤ 604 ∧ (604 - p) ^ 2 < 4 * 604 :=
  ⟨601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 (he : Even 605) : ∃ p : ℕ, p.Prime ∧ p ≤ 605 ∧ (605 - p) ^ 2 < 4 * 605 :=
  absurd he (by decide)
private theorem exists_606 (he : Even 606) : ∃ p : ℕ, p.Prime ∧ p ≤ 606 ∧ (606 - p) ^ 2 < 4 * 606 :=
  ⟨601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 (he : Even 607) : ∃ p : ℕ, p.Prime ∧ p ≤ 607 ∧ (607 - p) ^ 2 < 4 * 607 :=
  absurd he (by decide)
private theorem exists_608 (he : Even 608) : ∃ p : ℕ, p.Prime ∧ p ≤ 608 ∧ (608 - p) ^ 2 < 4 * 608 :=
  ⟨607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 (he : Even 609) : ∃ p : ℕ, p.Prime ∧ p ≤ 609 ∧ (609 - p) ^ 2 < 4 * 609 :=
  absurd he (by decide)
private theorem exists_610 (he : Even 610) : ∃ p : ℕ, p.Prime ∧ p ≤ 610 ∧ (610 - p) ^ 2 < 4 * 610 :=
  ⟨607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 (he : Even 611) : ∃ p : ℕ, p.Prime ∧ p ≤ 611 ∧ (611 - p) ^ 2 < 4 * 611 :=
  absurd he (by decide)
private theorem exists_612 (he : Even 612) : ∃ p : ℕ, p.Prime ∧ p ≤ 612 ∧ (612 - p) ^ 2 < 4 * 612 :=
  ⟨607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 (he : Even 613) : ∃ p : ℕ, p.Prime ∧ p ≤ 613 ∧ (613 - p) ^ 2 < 4 * 613 :=
  absurd he (by decide)
private theorem exists_614 (he : Even 614) : ∃ p : ℕ, p.Prime ∧ p ≤ 614 ∧ (614 - p) ^ 2 < 4 * 614 :=
  ⟨613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 (he : Even 615) : ∃ p : ℕ, p.Prime ∧ p ≤ 615 ∧ (615 - p) ^ 2 < 4 * 615 :=
  absurd he (by decide)
private theorem exists_616 (he : Even 616) : ∃ p : ℕ, p.Prime ∧ p ≤ 616 ∧ (616 - p) ^ 2 < 4 * 616 :=
  ⟨613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 (he : Even 617) : ∃ p : ℕ, p.Prime ∧ p ≤ 617 ∧ (617 - p) ^ 2 < 4 * 617 :=
  absurd he (by decide)
private theorem exists_618 (he : Even 618) : ∃ p : ℕ, p.Prime ∧ p ≤ 618 ∧ (618 - p) ^ 2 < 4 * 618 :=
  ⟨617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 (he : Even 619) : ∃ p : ℕ, p.Prime ∧ p ≤ 619 ∧ (619 - p) ^ 2 < 4 * 619 :=
  absurd he (by decide)
private theorem exists_620 (he : Even 620) : ∃ p : ℕ, p.Prime ∧ p ≤ 620 ∧ (620 - p) ^ 2 < 4 * 620 :=
  ⟨619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 (he : Even 621) : ∃ p : ℕ, p.Prime ∧ p ≤ 621 ∧ (621 - p) ^ 2 < 4 * 621 :=
  absurd he (by decide)
private theorem exists_622 (he : Even 622) : ∃ p : ℕ, p.Prime ∧ p ≤ 622 ∧ (622 - p) ^ 2 < 4 * 622 :=
  ⟨619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 (he : Even 623) : ∃ p : ℕ, p.Prime ∧ p ≤ 623 ∧ (623 - p) ^ 2 < 4 * 623 :=
  absurd he (by decide)
private theorem exists_624 (he : Even 624) : ∃ p : ℕ, p.Prime ∧ p ≤ 624 ∧ (624 - p) ^ 2 < 4 * 624 :=
  ⟨619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 (he : Even 625) : ∃ p : ℕ, p.Prime ∧ p ≤ 625 ∧ (625 - p) ^ 2 < 4 * 625 :=
  absurd he (by decide)
private theorem exists_626 (he : Even 626) : ∃ p : ℕ, p.Prime ∧ p ≤ 626 ∧ (626 - p) ^ 2 < 4 * 626 :=
  ⟨619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 (he : Even 627) : ∃ p : ℕ, p.Prime ∧ p ≤ 627 ∧ (627 - p) ^ 2 < 4 * 627 :=
  absurd he (by decide)
private theorem exists_628 (he : Even 628) : ∃ p : ℕ, p.Prime ∧ p ≤ 628 ∧ (628 - p) ^ 2 < 4 * 628 :=
  ⟨619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 (he : Even 629) : ∃ p : ℕ, p.Prime ∧ p ≤ 629 ∧ (629 - p) ^ 2 < 4 * 629 :=
  absurd he (by decide)
private theorem exists_630 (he : Even 630) : ∃ p : ℕ, p.Prime ∧ p ≤ 630 ∧ (630 - p) ^ 2 < 4 * 630 :=
  ⟨619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 (he : Even 631) : ∃ p : ℕ, p.Prime ∧ p ≤ 631 ∧ (631 - p) ^ 2 < 4 * 631 :=
  absurd he (by decide)
private theorem exists_632 (he : Even 632) : ∃ p : ℕ, p.Prime ∧ p ≤ 632 ∧ (632 - p) ^ 2 < 4 * 632 :=
  ⟨631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 (he : Even 633) : ∃ p : ℕ, p.Prime ∧ p ≤ 633 ∧ (633 - p) ^ 2 < 4 * 633 :=
  absurd he (by decide)
private theorem exists_634 (he : Even 634) : ∃ p : ℕ, p.Prime ∧ p ≤ 634 ∧ (634 - p) ^ 2 < 4 * 634 :=
  ⟨631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 (he : Even 635) : ∃ p : ℕ, p.Prime ∧ p ≤ 635 ∧ (635 - p) ^ 2 < 4 * 635 :=
  absurd he (by decide)
private theorem exists_636 (he : Even 636) : ∃ p : ℕ, p.Prime ∧ p ≤ 636 ∧ (636 - p) ^ 2 < 4 * 636 :=
  ⟨631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 (he : Even 637) : ∃ p : ℕ, p.Prime ∧ p ≤ 637 ∧ (637 - p) ^ 2 < 4 * 637 :=
  absurd he (by decide)
private theorem exists_638 (he : Even 638) : ∃ p : ℕ, p.Prime ∧ p ≤ 638 ∧ (638 - p) ^ 2 < 4 * 638 :=
  ⟨631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 (he : Even 639) : ∃ p : ℕ, p.Prime ∧ p ≤ 639 ∧ (639 - p) ^ 2 < 4 * 639 :=
  absurd he (by decide)
private theorem exists_640 (he : Even 640) : ∃ p : ℕ, p.Prime ∧ p ≤ 640 ∧ (640 - p) ^ 2 < 4 * 640 :=
  ⟨631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 (he : Even 641) : ∃ p : ℕ, p.Prime ∧ p ≤ 641 ∧ (641 - p) ^ 2 < 4 * 641 :=
  absurd he (by decide)
private theorem exists_642 (he : Even 642) : ∃ p : ℕ, p.Prime ∧ p ≤ 642 ∧ (642 - p) ^ 2 < 4 * 642 :=
  ⟨641, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 (he : Even 643) : ∃ p : ℕ, p.Prime ∧ p ≤ 643 ∧ (643 - p) ^ 2 < 4 * 643 :=
  absurd he (by decide)
private theorem exists_644 (he : Even 644) : ∃ p : ℕ, p.Prime ∧ p ≤ 644 ∧ (644 - p) ^ 2 < 4 * 644 :=
  ⟨643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 (he : Even 645) : ∃ p : ℕ, p.Prime ∧ p ≤ 645 ∧ (645 - p) ^ 2 < 4 * 645 :=
  absurd he (by decide)
private theorem exists_646 (he : Even 646) : ∃ p : ℕ, p.Prime ∧ p ≤ 646 ∧ (646 - p) ^ 2 < 4 * 646 :=
  ⟨643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 (he : Even 647) : ∃ p : ℕ, p.Prime ∧ p ≤ 647 ∧ (647 - p) ^ 2 < 4 * 647 :=
  absurd he (by decide)
private theorem exists_648 (he : Even 648) : ∃ p : ℕ, p.Prime ∧ p ≤ 648 ∧ (648 - p) ^ 2 < 4 * 648 :=
  ⟨647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 (he : Even 649) : ∃ p : ℕ, p.Prime ∧ p ≤ 649 ∧ (649 - p) ^ 2 < 4 * 649 :=
  absurd he (by decide)
private theorem exists_650 (he : Even 650) : ∃ p : ℕ, p.Prime ∧ p ≤ 650 ∧ (650 - p) ^ 2 < 4 * 650 :=
  ⟨647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_651 (he : Even 651) : ∃ p : ℕ, p.Prime ∧ p ≤ 651 ∧ (651 - p) ^ 2 < 4 * 651 :=
  absurd he (by decide)
private theorem exists_652 (he : Even 652) : ∃ p : ℕ, p.Prime ∧ p ≤ 652 ∧ (652 - p) ^ 2 < 4 * 652 :=
  ⟨647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 (he : Even 653) : ∃ p : ℕ, p.Prime ∧ p ≤ 653 ∧ (653 - p) ^ 2 < 4 * 653 :=
  absurd he (by decide)
private theorem exists_654 (he : Even 654) : ∃ p : ℕ, p.Prime ∧ p ≤ 654 ∧ (654 - p) ^ 2 < 4 * 654 :=
  ⟨653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 (he : Even 655) : ∃ p : ℕ, p.Prime ∧ p ≤ 655 ∧ (655 - p) ^ 2 < 4 * 655 :=
  absurd he (by decide)
private theorem exists_656 (he : Even 656) : ∃ p : ℕ, p.Prime ∧ p ≤ 656 ∧ (656 - p) ^ 2 < 4 * 656 :=
  ⟨653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 (he : Even 657) : ∃ p : ℕ, p.Prime ∧ p ≤ 657 ∧ (657 - p) ^ 2 < 4 * 657 :=
  absurd he (by decide)
private theorem exists_658 (he : Even 658) : ∃ p : ℕ, p.Prime ∧ p ≤ 658 ∧ (658 - p) ^ 2 < 4 * 658 :=
  ⟨653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 (he : Even 659) : ∃ p : ℕ, p.Prime ∧ p ≤ 659 ∧ (659 - p) ^ 2 < 4 * 659 :=
  absurd he (by decide)
private theorem exists_660 (he : Even 660) : ∃ p : ℕ, p.Prime ∧ p ≤ 660 ∧ (660 - p) ^ 2 < 4 * 660 :=
  ⟨659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 (he : Even 661) : ∃ p : ℕ, p.Prime ∧ p ≤ 661 ∧ (661 - p) ^ 2 < 4 * 661 :=
  absurd he (by decide)
private theorem exists_662 (he : Even 662) : ∃ p : ℕ, p.Prime ∧ p ≤ 662 ∧ (662 - p) ^ 2 < 4 * 662 :=
  ⟨661, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 (he : Even 663) : ∃ p : ℕ, p.Prime ∧ p ≤ 663 ∧ (663 - p) ^ 2 < 4 * 663 :=
  absurd he (by decide)
private theorem exists_664 (he : Even 664) : ∃ p : ℕ, p.Prime ∧ p ≤ 664 ∧ (664 - p) ^ 2 < 4 * 664 :=
  ⟨661, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 (he : Even 665) : ∃ p : ℕ, p.Prime ∧ p ≤ 665 ∧ (665 - p) ^ 2 < 4 * 665 :=
  absurd he (by decide)
private theorem exists_666 (he : Even 666) : ∃ p : ℕ, p.Prime ∧ p ≤ 666 ∧ (666 - p) ^ 2 < 4 * 666 :=
  ⟨661, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 (he : Even 667) : ∃ p : ℕ, p.Prime ∧ p ≤ 667 ∧ (667 - p) ^ 2 < 4 * 667 :=
  absurd he (by decide)
private theorem exists_668 (he : Even 668) : ∃ p : ℕ, p.Prime ∧ p ≤ 668 ∧ (668 - p) ^ 2 < 4 * 668 :=
  ⟨661, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 (he : Even 669) : ∃ p : ℕ, p.Prime ∧ p ≤ 669 ∧ (669 - p) ^ 2 < 4 * 669 :=
  absurd he (by decide)
private theorem exists_670 (he : Even 670) : ∃ p : ℕ, p.Prime ∧ p ≤ 670 ∧ (670 - p) ^ 2 < 4 * 670 :=
  ⟨661, by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 (he : Even 671) : ∃ p : ℕ, p.Prime ∧ p ≤ 671 ∧ (671 - p) ^ 2 < 4 * 671 :=
  absurd he (by decide)
private theorem exists_672 (he : Even 672) : ∃ p : ℕ, p.Prime ∧ p ≤ 672 ∧ (672 - p) ^ 2 < 4 * 672 :=
  ⟨661, by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 (he : Even 673) : ∃ p : ℕ, p.Prime ∧ p ≤ 673 ∧ (673 - p) ^ 2 < 4 * 673 :=
  absurd he (by decide)
private theorem exists_674 (he : Even 674) : ∃ p : ℕ, p.Prime ∧ p ≤ 674 ∧ (674 - p) ^ 2 < 4 * 674 :=
  ⟨673, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 (he : Even 675) : ∃ p : ℕ, p.Prime ∧ p ≤ 675 ∧ (675 - p) ^ 2 < 4 * 675 :=
  absurd he (by decide)
private theorem exists_676 (he : Even 676) : ∃ p : ℕ, p.Prime ∧ p ≤ 676 ∧ (676 - p) ^ 2 < 4 * 676 :=
  ⟨673, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 (he : Even 677) : ∃ p : ℕ, p.Prime ∧ p ≤ 677 ∧ (677 - p) ^ 2 < 4 * 677 :=
  absurd he (by decide)
private theorem exists_678 (he : Even 678) : ∃ p : ℕ, p.Prime ∧ p ≤ 678 ∧ (678 - p) ^ 2 < 4 * 678 :=
  ⟨677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 (he : Even 679) : ∃ p : ℕ, p.Prime ∧ p ≤ 679 ∧ (679 - p) ^ 2 < 4 * 679 :=
  absurd he (by decide)
private theorem exists_680 (he : Even 680) : ∃ p : ℕ, p.Prime ∧ p ≤ 680 ∧ (680 - p) ^ 2 < 4 * 680 :=
  ⟨677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 (he : Even 681) : ∃ p : ℕ, p.Prime ∧ p ≤ 681 ∧ (681 - p) ^ 2 < 4 * 681 :=
  absurd he (by decide)
private theorem exists_682 (he : Even 682) : ∃ p : ℕ, p.Prime ∧ p ≤ 682 ∧ (682 - p) ^ 2 < 4 * 682 :=
  ⟨677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 (he : Even 683) : ∃ p : ℕ, p.Prime ∧ p ≤ 683 ∧ (683 - p) ^ 2 < 4 * 683 :=
  absurd he (by decide)
private theorem exists_684 (he : Even 684) : ∃ p : ℕ, p.Prime ∧ p ≤ 684 ∧ (684 - p) ^ 2 < 4 * 684 :=
  ⟨683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 (he : Even 685) : ∃ p : ℕ, p.Prime ∧ p ≤ 685 ∧ (685 - p) ^ 2 < 4 * 685 :=
  absurd he (by decide)
private theorem exists_686 (he : Even 686) : ∃ p : ℕ, p.Prime ∧ p ≤ 686 ∧ (686 - p) ^ 2 < 4 * 686 :=
  ⟨683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 (he : Even 687) : ∃ p : ℕ, p.Prime ∧ p ≤ 687 ∧ (687 - p) ^ 2 < 4 * 687 :=
  absurd he (by decide)
private theorem exists_688 (he : Even 688) : ∃ p : ℕ, p.Prime ∧ p ≤ 688 ∧ (688 - p) ^ 2 < 4 * 688 :=
  ⟨683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_689 (he : Even 689) : ∃ p : ℕ, p.Prime ∧ p ≤ 689 ∧ (689 - p) ^ 2 < 4 * 689 :=
  absurd he (by decide)
private theorem exists_690 (he : Even 690) : ∃ p : ℕ, p.Prime ∧ p ≤ 690 ∧ (690 - p) ^ 2 < 4 * 690 :=
  ⟨683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 (he : Even 691) : ∃ p : ℕ, p.Prime ∧ p ≤ 691 ∧ (691 - p) ^ 2 < 4 * 691 :=
  absurd he (by decide)
private theorem exists_692 (he : Even 692) : ∃ p : ℕ, p.Prime ∧ p ≤ 692 ∧ (692 - p) ^ 2 < 4 * 692 :=
  ⟨691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 (he : Even 693) : ∃ p : ℕ, p.Prime ∧ p ≤ 693 ∧ (693 - p) ^ 2 < 4 * 693 :=
  absurd he (by decide)
private theorem exists_694 (he : Even 694) : ∃ p : ℕ, p.Prime ∧ p ≤ 694 ∧ (694 - p) ^ 2 < 4 * 694 :=
  ⟨691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 (he : Even 695) : ∃ p : ℕ, p.Prime ∧ p ≤ 695 ∧ (695 - p) ^ 2 < 4 * 695 :=
  absurd he (by decide)
private theorem exists_696 (he : Even 696) : ∃ p : ℕ, p.Prime ∧ p ≤ 696 ∧ (696 - p) ^ 2 < 4 * 696 :=
  ⟨691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 (he : Even 697) : ∃ p : ℕ, p.Prime ∧ p ≤ 697 ∧ (697 - p) ^ 2 < 4 * 697 :=
  absurd he (by decide)
private theorem exists_698 (he : Even 698) : ∃ p : ℕ, p.Prime ∧ p ≤ 698 ∧ (698 - p) ^ 2 < 4 * 698 :=
  ⟨691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 (he : Even 699) : ∃ p : ℕ, p.Prime ∧ p ≤ 699 ∧ (699 - p) ^ 2 < 4 * 699 :=
  absurd he (by decide)
private theorem exists_700 (he : Even 700) : ∃ p : ℕ, p.Prime ∧ p ≤ 700 ∧ (700 - p) ^ 2 < 4 * 700 :=
  ⟨691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_701 (he : Even 701) : ∃ p : ℕ, p.Prime ∧ p ≤ 701 ∧ (701 - p) ^ 2 < 4 * 701 :=
  absurd he (by decide)
private theorem exists_702 (he : Even 702) : ∃ p : ℕ, p.Prime ∧ p ≤ 702 ∧ (702 - p) ^ 2 < 4 * 702 :=
  ⟨701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_703 (he : Even 703) : ∃ p : ℕ, p.Prime ∧ p ≤ 703 ∧ (703 - p) ^ 2 < 4 * 703 :=
  absurd he (by decide)
private theorem exists_704 (he : Even 704) : ∃ p : ℕ, p.Prime ∧ p ≤ 704 ∧ (704 - p) ^ 2 < 4 * 704 :=
  ⟨701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_705 (he : Even 705) : ∃ p : ℕ, p.Prime ∧ p ≤ 705 ∧ (705 - p) ^ 2 < 4 * 705 :=
  absurd he (by decide)
private theorem exists_706 (he : Even 706) : ∃ p : ℕ, p.Prime ∧ p ≤ 706 ∧ (706 - p) ^ 2 < 4 * 706 :=
  ⟨701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 (he : Even 707) : ∃ p : ℕ, p.Prime ∧ p ≤ 707 ∧ (707 - p) ^ 2 < 4 * 707 :=
  absurd he (by decide)
private theorem exists_708 (he : Even 708) : ∃ p : ℕ, p.Prime ∧ p ≤ 708 ∧ (708 - p) ^ 2 < 4 * 708 :=
  ⟨701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 (he : Even 709) : ∃ p : ℕ, p.Prime ∧ p ≤ 709 ∧ (709 - p) ^ 2 < 4 * 709 :=
  absurd he (by decide)
private theorem exists_710 (he : Even 710) : ∃ p : ℕ, p.Prime ∧ p ≤ 710 ∧ (710 - p) ^ 2 < 4 * 710 :=
  ⟨709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_711 (he : Even 711) : ∃ p : ℕ, p.Prime ∧ p ≤ 711 ∧ (711 - p) ^ 2 < 4 * 711 :=
  absurd he (by decide)
private theorem exists_712 (he : Even 712) : ∃ p : ℕ, p.Prime ∧ p ≤ 712 ∧ (712 - p) ^ 2 < 4 * 712 :=
  ⟨709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_713 (he : Even 713) : ∃ p : ℕ, p.Prime ∧ p ≤ 713 ∧ (713 - p) ^ 2 < 4 * 713 :=
  absurd he (by decide)
private theorem exists_714 (he : Even 714) : ∃ p : ℕ, p.Prime ∧ p ≤ 714 ∧ (714 - p) ^ 2 < 4 * 714 :=
  ⟨709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_715 (he : Even 715) : ∃ p : ℕ, p.Prime ∧ p ≤ 715 ∧ (715 - p) ^ 2 < 4 * 715 :=
  absurd he (by decide)
private theorem exists_716 (he : Even 716) : ∃ p : ℕ, p.Prime ∧ p ≤ 716 ∧ (716 - p) ^ 2 < 4 * 716 :=
  ⟨709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_717 (he : Even 717) : ∃ p : ℕ, p.Prime ∧ p ≤ 717 ∧ (717 - p) ^ 2 < 4 * 717 :=
  absurd he (by decide)
private theorem exists_718 (he : Even 718) : ∃ p : ℕ, p.Prime ∧ p ≤ 718 ∧ (718 - p) ^ 2 < 4 * 718 :=
  ⟨709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 (he : Even 719) : ∃ p : ℕ, p.Prime ∧ p ≤ 719 ∧ (719 - p) ^ 2 < 4 * 719 :=
  absurd he (by decide)
private theorem exists_720 (he : Even 720) : ∃ p : ℕ, p.Prime ∧ p ≤ 720 ∧ (720 - p) ^ 2 < 4 * 720 :=
  ⟨719, by norm_num, by norm_num, by norm_num⟩
private theorem exists_721 (he : Even 721) : ∃ p : ℕ, p.Prime ∧ p ≤ 721 ∧ (721 - p) ^ 2 < 4 * 721 :=
  absurd he (by decide)
private theorem exists_722 (he : Even 722) : ∃ p : ℕ, p.Prime ∧ p ≤ 722 ∧ (722 - p) ^ 2 < 4 * 722 :=
  ⟨719, by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 (he : Even 723) : ∃ p : ℕ, p.Prime ∧ p ≤ 723 ∧ (723 - p) ^ 2 < 4 * 723 :=
  absurd he (by decide)
private theorem exists_724 (he : Even 724) : ∃ p : ℕ, p.Prime ∧ p ≤ 724 ∧ (724 - p) ^ 2 < 4 * 724 :=
  ⟨719, by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 (he : Even 725) : ∃ p : ℕ, p.Prime ∧ p ≤ 725 ∧ (725 - p) ^ 2 < 4 * 725 :=
  absurd he (by decide)
private theorem exists_726 (he : Even 726) : ∃ p : ℕ, p.Prime ∧ p ≤ 726 ∧ (726 - p) ^ 2 < 4 * 726 :=
  ⟨719, by norm_num, by norm_num, by norm_num⟩
private theorem exists_727 (he : Even 727) : ∃ p : ℕ, p.Prime ∧ p ≤ 727 ∧ (727 - p) ^ 2 < 4 * 727 :=
  absurd he (by decide)
private theorem exists_728 (he : Even 728) : ∃ p : ℕ, p.Prime ∧ p ≤ 728 ∧ (728 - p) ^ 2 < 4 * 728 :=
  ⟨727, by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 (he : Even 729) : ∃ p : ℕ, p.Prime ∧ p ≤ 729 ∧ (729 - p) ^ 2 < 4 * 729 :=
  absurd he (by decide)
private theorem exists_730 (he : Even 730) : ∃ p : ℕ, p.Prime ∧ p ≤ 730 ∧ (730 - p) ^ 2 < 4 * 730 :=
  ⟨727, by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 (he : Even 731) : ∃ p : ℕ, p.Prime ∧ p ≤ 731 ∧ (731 - p) ^ 2 < 4 * 731 :=
  absurd he (by decide)
private theorem exists_732 (he : Even 732) : ∃ p : ℕ, p.Prime ∧ p ≤ 732 ∧ (732 - p) ^ 2 < 4 * 732 :=
  ⟨727, by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 (he : Even 733) : ∃ p : ℕ, p.Prime ∧ p ≤ 733 ∧ (733 - p) ^ 2 < 4 * 733 :=
  absurd he (by decide)
private theorem exists_734 (he : Even 734) : ∃ p : ℕ, p.Prime ∧ p ≤ 734 ∧ (734 - p) ^ 2 < 4 * 734 :=
  ⟨733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_735 (he : Even 735) : ∃ p : ℕ, p.Prime ∧ p ≤ 735 ∧ (735 - p) ^ 2 < 4 * 735 :=
  absurd he (by decide)
private theorem exists_736 (he : Even 736) : ∃ p : ℕ, p.Prime ∧ p ≤ 736 ∧ (736 - p) ^ 2 < 4 * 736 :=
  ⟨733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_737 (he : Even 737) : ∃ p : ℕ, p.Prime ∧ p ≤ 737 ∧ (737 - p) ^ 2 < 4 * 737 :=
  absurd he (by decide)
private theorem exists_738 (he : Even 738) : ∃ p : ℕ, p.Prime ∧ p ≤ 738 ∧ (738 - p) ^ 2 < 4 * 738 :=
  ⟨733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 (he : Even 739) : ∃ p : ℕ, p.Prime ∧ p ≤ 739 ∧ (739 - p) ^ 2 < 4 * 739 :=
  absurd he (by decide)
private theorem exists_740 (he : Even 740) : ∃ p : ℕ, p.Prime ∧ p ≤ 740 ∧ (740 - p) ^ 2 < 4 * 740 :=
  ⟨739, by norm_num, by norm_num, by norm_num⟩
private theorem exists_741 (he : Even 741) : ∃ p : ℕ, p.Prime ∧ p ≤ 741 ∧ (741 - p) ^ 2 < 4 * 741 :=
  absurd he (by decide)
private theorem exists_742 (he : Even 742) : ∃ p : ℕ, p.Prime ∧ p ≤ 742 ∧ (742 - p) ^ 2 < 4 * 742 :=
  ⟨739, by norm_num, by norm_num, by norm_num⟩
private theorem exists_743 (he : Even 743) : ∃ p : ℕ, p.Prime ∧ p ≤ 743 ∧ (743 - p) ^ 2 < 4 * 743 :=
  absurd he (by decide)
private theorem exists_744 (he : Even 744) : ∃ p : ℕ, p.Prime ∧ p ≤ 744 ∧ (744 - p) ^ 2 < 4 * 744 :=
  ⟨743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_745 (he : Even 745) : ∃ p : ℕ, p.Prime ∧ p ≤ 745 ∧ (745 - p) ^ 2 < 4 * 745 :=
  absurd he (by decide)
private theorem exists_746 (he : Even 746) : ∃ p : ℕ, p.Prime ∧ p ≤ 746 ∧ (746 - p) ^ 2 < 4 * 746 :=
  ⟨743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_747 (he : Even 747) : ∃ p : ℕ, p.Prime ∧ p ≤ 747 ∧ (747 - p) ^ 2 < 4 * 747 :=
  absurd he (by decide)
private theorem exists_748 (he : Even 748) : ∃ p : ℕ, p.Prime ∧ p ≤ 748 ∧ (748 - p) ^ 2 < 4 * 748 :=
  ⟨743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 (he : Even 749) : ∃ p : ℕ, p.Prime ∧ p ≤ 749 ∧ (749 - p) ^ 2 < 4 * 749 :=
  absurd he (by decide)
private theorem exists_750 (he : Even 750) : ∃ p : ℕ, p.Prime ∧ p ≤ 750 ∧ (750 - p) ^ 2 < 4 * 750 :=
  ⟨743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_751 (he : Even 751) : ∃ p : ℕ, p.Prime ∧ p ≤ 751 ∧ (751 - p) ^ 2 < 4 * 751 :=
  absurd he (by decide)
private theorem exists_752 (he : Even 752) : ∃ p : ℕ, p.Prime ∧ p ≤ 752 ∧ (752 - p) ^ 2 < 4 * 752 :=
  ⟨751, by norm_num, by norm_num, by norm_num⟩
private theorem exists_753 (he : Even 753) : ∃ p : ℕ, p.Prime ∧ p ≤ 753 ∧ (753 - p) ^ 2 < 4 * 753 :=
  absurd he (by decide)

private theorem block_604_628 (n : ℕ) (hlo : 604 ≤ n) (hhi : n ≤ 628) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_604 h0
  · exact exists_605 h0
  · exact exists_606 h0
  · exact exists_607 h0
  · exact exists_608 h0
  · exact exists_609 h0
  · exact exists_610 h0
  · exact exists_611 h0
  · exact exists_612 h0
  · exact exists_613 h0
  · exact exists_614 h0
  · exact exists_615 h0
  · exact exists_616 h0
  · exact exists_617 h0
  · exact exists_618 h0
  · exact exists_619 h0
  · exact exists_620 h0
  · exact exists_621 h0
  · exact exists_622 h0
  · exact exists_623 h0
  · exact exists_624 h0
  · exact exists_625 h0
  · exact exists_626 h0
  · exact exists_627 h0
  · exact exists_628 h0
private theorem block_629_653 (n : ℕ) (hlo : 629 ≤ n) (hhi : n ≤ 653) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_629 h0
  · exact exists_630 h0
  · exact exists_631 h0
  · exact exists_632 h0
  · exact exists_633 h0
  · exact exists_634 h0
  · exact exists_635 h0
  · exact exists_636 h0
  · exact exists_637 h0
  · exact exists_638 h0
  · exact exists_639 h0
  · exact exists_640 h0
  · exact exists_641 h0
  · exact exists_642 h0
  · exact exists_643 h0
  · exact exists_644 h0
  · exact exists_645 h0
  · exact exists_646 h0
  · exact exists_647 h0
  · exact exists_648 h0
  · exact exists_649 h0
  · exact exists_650 h0
  · exact exists_651 h0
  · exact exists_652 h0
  · exact exists_653 h0
private theorem block_654_678 (n : ℕ) (hlo : 654 ≤ n) (hhi : n ≤ 678) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_654 h0
  · exact exists_655 h0
  · exact exists_656 h0
  · exact exists_657 h0
  · exact exists_658 h0
  · exact exists_659 h0
  · exact exists_660 h0
  · exact exists_661 h0
  · exact exists_662 h0
  · exact exists_663 h0
  · exact exists_664 h0
  · exact exists_665 h0
  · exact exists_666 h0
  · exact exists_667 h0
  · exact exists_668 h0
  · exact exists_669 h0
  · exact exists_670 h0
  · exact exists_671 h0
  · exact exists_672 h0
  · exact exists_673 h0
  · exact exists_674 h0
  · exact exists_675 h0
  · exact exists_676 h0
  · exact exists_677 h0
  · exact exists_678 h0
private theorem block_679_703 (n : ℕ) (hlo : 679 ≤ n) (hhi : n ≤ 703) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_679 h0
  · exact exists_680 h0
  · exact exists_681 h0
  · exact exists_682 h0
  · exact exists_683 h0
  · exact exists_684 h0
  · exact exists_685 h0
  · exact exists_686 h0
  · exact exists_687 h0
  · exact exists_688 h0
  · exact exists_689 h0
  · exact exists_690 h0
  · exact exists_691 h0
  · exact exists_692 h0
  · exact exists_693 h0
  · exact exists_694 h0
  · exact exists_695 h0
  · exact exists_696 h0
  · exact exists_697 h0
  · exact exists_698 h0
  · exact exists_699 h0
  · exact exists_700 h0
  · exact exists_701 h0
  · exact exists_702 h0
  · exact exists_703 h0
private theorem block_704_728 (n : ℕ) (hlo : 704 ≤ n) (hhi : n ≤ 728) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_704 h0
  · exact exists_705 h0
  · exact exists_706 h0
  · exact exists_707 h0
  · exact exists_708 h0
  · exact exists_709 h0
  · exact exists_710 h0
  · exact exists_711 h0
  · exact exists_712 h0
  · exact exists_713 h0
  · exact exists_714 h0
  · exact exists_715 h0
  · exact exists_716 h0
  · exact exists_717 h0
  · exact exists_718 h0
  · exact exists_719 h0
  · exact exists_720 h0
  · exact exists_721 h0
  · exact exists_722 h0
  · exact exists_723 h0
  · exact exists_724 h0
  · exact exists_725 h0
  · exact exists_726 h0
  · exact exists_727 h0
  · exact exists_728 h0
private theorem block_729_753 (n : ℕ) (hlo : 729 ≤ n) (hhi : n ≤ 753) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_729 h0
  · exact exists_730 h0
  · exact exists_731 h0
  · exact exists_732 h0
  · exact exists_733 h0
  · exact exists_734 h0
  · exact exists_735 h0
  · exact exists_736 h0
  · exact exists_737 h0
  · exact exists_738 h0
  · exact exists_739 h0
  · exact exists_740 h0
  · exact exists_741 h0
  · exact exists_742 h0
  · exact exists_743 h0
  · exact exists_744 h0
  · exact exists_745 h0
  · exact exists_746 h0
  · exact exists_747 h0
  · exact exists_748 h0
  · exact exists_749 h0
  · exact exists_750 h0
  · exact exists_751 h0
  · exact exists_752 h0
  · exact exists_753 h0

private theorem of_range (n : ℕ) (hlo : 604 ≤ n) (hN : n ≤ 753) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  rcases Nat.lt_or_ge n 629 with h629 | h629
  · exact block_604_628 n hlo (Nat.lt_succ_iff.mp h629) h0
  rcases Nat.lt_or_ge n 654 with h654 | h654
  · exact block_629_653 n h629 (Nat.lt_succ_iff.mp h654) h0
  rcases Nat.lt_or_ge n 679 with h679 | h679
  · exact block_654_678 n h654 (Nat.lt_succ_iff.mp h679) h0
  rcases Nat.lt_or_ge n 704 with h704 | h704
  · exact block_679_703 n h679 (Nat.lt_succ_iff.mp h704) h0
  rcases Nat.lt_or_ge n 729 with h729 | h729
  · exact block_704_728 n h704 (Nat.lt_succ_iff.mp h729) h0
  exact block_729_753 n h729 hN h0

def H1 : Prop := ∀ n : ℕ, 603 < n → n ≤ 753 → Even n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n

def H2 : Prop := ∀ n : ℕ, 753 < n → Even n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 604 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 753
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
