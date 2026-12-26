import OMAReductions.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a391563.R2.H1.R1.H2.R1.H2.R1.H2.R1 at n = 770 (cases in [621, 770]). -/

namespace OMA.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_621 (hc1 : Even 621) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 621 :=
  by exact absurd hc1 (by decide)
private theorem exists_622 (hc1 : Even 622) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 622 :=
  by exact ⟨619, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_623 (hc1 : Even 623) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 623 :=
  by exact absurd hc1 (by decide)
private theorem exists_624 (hc1 : Even 624) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 624 :=
  by exact ⟨619, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_625 (hc1 : Even 625) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 625 :=
  by exact absurd hc1 (by decide)
private theorem exists_626 (hc1 : Even 626) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 626 :=
  by exact ⟨619, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_627 (hc1 : Even 627) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 627 :=
  by exact absurd hc1 (by decide)
private theorem exists_628 (hc1 : Even 628) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 628 :=
  by exact ⟨617, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_629 (hc1 : Even 629) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 629 :=
  by exact absurd hc1 (by decide)
private theorem exists_630 (hc1 : Even 630) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 630 :=
  by exact ⟨619, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_631 (hc1 : Even 631) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 631 :=
  by exact absurd hc1 (by decide)
private theorem exists_632 (hc1 : Even 632) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 632 :=
  by exact ⟨601, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_633 (hc1 : Even 633) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 633 :=
  by exact absurd hc1 (by decide)
private theorem exists_634 (hc1 : Even 634) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 634 :=
  by exact ⟨631, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_635 (hc1 : Even 635) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 635 :=
  by exact absurd hc1 (by decide)
private theorem exists_636 (hc1 : Even 636) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 636 :=
  by exact ⟨631, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_637 (hc1 : Even 637) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 637 :=
  by exact absurd hc1 (by decide)
private theorem exists_638 (hc1 : Even 638) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 638 :=
  by exact ⟨631, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_639 (hc1 : Even 639) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 639 :=
  by exact absurd hc1 (by decide)
private theorem exists_640 (hc1 : Even 640) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 640 :=
  by exact ⟨569, 17, by norm_num, by norm_num, by decide⟩
private theorem exists_641 (hc1 : Even 641) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 641 :=
  by exact absurd hc1 (by decide)
private theorem exists_642 (hc1 : Even 642) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 642 :=
  by exact ⟨631, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_643 (hc1 : Even 643) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 643 :=
  by exact absurd hc1 (by decide)
private theorem exists_644 (hc1 : Even 644) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 644 :=
  by exact ⟨641, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_645 (hc1 : Even 645) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 645 :=
  by exact absurd hc1 (by decide)
private theorem exists_646 (hc1 : Even 646) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 646 :=
  by exact ⟨643, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_647 (hc1 : Even 647) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 647 :=
  by exact absurd hc1 (by decide)
private theorem exists_648 (hc1 : Even 648) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 648 :=
  by exact ⟨643, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_649 (hc1 : Even 649) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 649 :=
  by exact absurd hc1 (by decide)
private theorem exists_650 (hc1 : Even 650) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 650 :=
  by exact ⟨647, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_651 (hc1 : Even 651) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 651 :=
  by exact absurd hc1 (by decide)
private theorem exists_652 (hc1 : Even 652) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 652 :=
  by exact ⟨647, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_653 (hc1 : Even 653) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 653 :=
  by exact absurd hc1 (by decide)
private theorem exists_654 (hc1 : Even 654) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 654 :=
  by exact ⟨647, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_655 (hc1 : Even 655) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 655 :=
  by exact absurd hc1 (by decide)
private theorem exists_656 (hc1 : Even 656) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 656 :=
  by exact ⟨653, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_657 (hc1 : Even 657) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 657 :=
  by exact absurd hc1 (by decide)
private theorem exists_658 (hc1 : Even 658) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 658 :=
  by exact ⟨653, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_659 (hc1 : Even 659) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 659 :=
  by exact absurd hc1 (by decide)
private theorem exists_660 (hc1 : Even 660) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 660 :=
  by exact ⟨653, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_661 (hc1 : Even 661) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 661 :=
  by exact absurd hc1 (by decide)
private theorem exists_662 (hc1 : Even 662) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 662 :=
  by exact ⟨659, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_663 (hc1 : Even 663) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 663 :=
  by exact absurd hc1 (by decide)
private theorem exists_664 (hc1 : Even 664) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 664 :=
  by exact ⟨661, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_665 (hc1 : Even 665) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 665 :=
  by exact absurd hc1 (by decide)
private theorem exists_666 (hc1 : Even 666) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 666 :=
  by exact ⟨661, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_667 (hc1 : Even 667) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 667 :=
  by exact absurd hc1 (by decide)
private theorem exists_668 (hc1 : Even 668) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 668 :=
  by exact ⟨661, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_669 (hc1 : Even 669) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 669 :=
  by exact absurd hc1 (by decide)
private theorem exists_670 (hc1 : Even 670) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 670 :=
  by exact ⟨659, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_671 (hc1 : Even 671) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 671 :=
  by exact absurd hc1 (by decide)
private theorem exists_672 (hc1 : Even 672) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 672 :=
  by exact ⟨661, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_673 (hc1 : Even 673) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 673 :=
  by exact absurd hc1 (by decide)
private theorem exists_674 (hc1 : Even 674) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 674 :=
  by exact ⟨643, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_675 (hc1 : Even 675) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 675 :=
  by exact absurd hc1 (by decide)
private theorem exists_676 (hc1 : Even 676) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 676 :=
  by exact ⟨673, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_677 (hc1 : Even 677) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 677 :=
  by exact absurd hc1 (by decide)
private theorem exists_678 (hc1 : Even 678) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 678 :=
  by exact ⟨673, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_679 (hc1 : Even 679) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 679 :=
  by exact absurd hc1 (by decide)
private theorem exists_680 (hc1 : Even 680) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 680 :=
  by exact ⟨677, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_681 (hc1 : Even 681) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 681 :=
  by exact absurd hc1 (by decide)
private theorem exists_682 (hc1 : Even 682) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 682 :=
  by exact ⟨677, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_683 (hc1 : Even 683) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 683 :=
  by exact absurd hc1 (by decide)
private theorem exists_684 (hc1 : Even 684) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 684 :=
  by exact ⟨677, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_685 (hc1 : Even 685) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 685 :=
  by exact absurd hc1 (by decide)
private theorem exists_686 (hc1 : Even 686) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 686 :=
  by exact ⟨683, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_687 (hc1 : Even 687) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 687 :=
  by exact absurd hc1 (by decide)
private theorem exists_688 (hc1 : Even 688) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 688 :=
  by exact ⟨683, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_689 (hc1 : Even 689) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 689 :=
  by exact absurd hc1 (by decide)
private theorem exists_690 (hc1 : Even 690) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 690 :=
  by exact ⟨683, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_691 (hc1 : Even 691) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 691 :=
  by exact absurd hc1 (by decide)
private theorem exists_692 (hc1 : Even 692) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 692 :=
  by exact ⟨661, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_693 (hc1 : Even 693) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 693 :=
  by exact absurd hc1 (by decide)
private theorem exists_694 (hc1 : Even 694) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 694 :=
  by exact ⟨691, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_695 (hc1 : Even 695) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 695 :=
  by exact absurd hc1 (by decide)
private theorem exists_696 (hc1 : Even 696) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 696 :=
  by exact ⟨691, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_697 (hc1 : Even 697) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 697 :=
  by exact absurd hc1 (by decide)
private theorem exists_698 (hc1 : Even 698) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 698 :=
  by exact ⟨691, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_699 (hc1 : Even 699) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 699 :=
  by exact absurd hc1 (by decide)
private theorem exists_700 (hc1 : Even 700) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 700 :=
  by exact ⟨683, 71, by norm_num, by norm_num, by decide⟩
private theorem exists_701 (hc1 : Even 701) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 701 :=
  by exact absurd hc1 (by decide)
private theorem exists_702 (hc1 : Even 702) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 702 :=
  by exact ⟨691, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_703 (hc1 : Even 703) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 703 :=
  by exact absurd hc1 (by decide)
private theorem exists_704 (hc1 : Even 704) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 704 :=
  by exact ⟨701, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_705 (hc1 : Even 705) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 705 :=
  by exact absurd hc1 (by decide)
private theorem exists_706 (hc1 : Even 706) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 706 :=
  by exact ⟨701, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_707 (hc1 : Even 707) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 707 :=
  by exact absurd hc1 (by decide)
private theorem exists_708 (hc1 : Even 708) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 708 :=
  by exact ⟨701, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_709 (hc1 : Even 709) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 709 :=
  by exact absurd hc1 (by decide)
private theorem exists_710 (hc1 : Even 710) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 710 :=
  by exact ⟨619, 19, by norm_num, by norm_num, by decide⟩
private theorem exists_711 (hc1 : Even 711) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 711 :=
  by exact absurd hc1 (by decide)
private theorem exists_712 (hc1 : Even 712) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 712 :=
  by exact ⟨709, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_713 (hc1 : Even 713) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 713 :=
  by exact absurd hc1 (by decide)
private theorem exists_714 (hc1 : Even 714) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 714 :=
  by exact ⟨709, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_715 (hc1 : Even 715) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 715 :=
  by exact absurd hc1 (by decide)
private theorem exists_716 (hc1 : Even 716) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 716 :=
  by exact ⟨709, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_717 (hc1 : Even 717) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 717 :=
  by exact absurd hc1 (by decide)
private theorem exists_718 (hc1 : Even 718) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 718 :=
  by exact ⟨647, 17, by norm_num, by norm_num, by decide⟩
private theorem exists_719 (hc1 : Even 719) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 719 :=
  by exact absurd hc1 (by decide)
private theorem exists_720 (hc1 : Even 720) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 720 :=
  by exact ⟨709, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_721 (hc1 : Even 721) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 721 :=
  by exact absurd hc1 (by decide)
private theorem exists_722 (hc1 : Even 722) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 722 :=
  by exact ⟨719, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_723 (hc1 : Even 723) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 723 :=
  by exact absurd hc1 (by decide)
private theorem exists_724 (hc1 : Even 724) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 724 :=
  by exact ⟨719, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_725 (hc1 : Even 725) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 725 :=
  by exact absurd hc1 (by decide)
private theorem exists_726 (hc1 : Even 726) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 726 :=
  by exact ⟨719, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_727 (hc1 : Even 727) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 727 :=
  by exact absurd hc1 (by decide)
private theorem exists_728 (hc1 : Even 728) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 728 :=
  by exact ⟨691, 73, by norm_num, by norm_num, by decide⟩
private theorem exists_729 (hc1 : Even 729) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 729 :=
  by exact absurd hc1 (by decide)
private theorem exists_730 (hc1 : Even 730) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 730 :=
  by exact ⟨727, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_731 (hc1 : Even 731) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 731 :=
  by exact absurd hc1 (by decide)
private theorem exists_732 (hc1 : Even 732) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 732 :=
  by exact ⟨727, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_733 (hc1 : Even 733) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 733 :=
  by exact absurd hc1 (by decide)
private theorem exists_734 (hc1 : Even 734) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 734 :=
  by exact ⟨727, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_735 (hc1 : Even 735) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 735 :=
  by exact absurd hc1 (by decide)
private theorem exists_736 (hc1 : Even 736) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 736 :=
  by exact ⟨733, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_737 (hc1 : Even 737) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 737 :=
  by exact absurd hc1 (by decide)
private theorem exists_738 (hc1 : Even 738) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 738 :=
  by exact ⟨733, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_739 (hc1 : Even 739) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 739 :=
  by exact absurd hc1 (by decide)
private theorem exists_740 (hc1 : Even 740) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 740 :=
  by exact ⟨733, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_741 (hc1 : Even 741) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 741 :=
  by exact absurd hc1 (by decide)
private theorem exists_742 (hc1 : Even 742) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 742 :=
  by exact ⟨739, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_743 (hc1 : Even 743) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 743 :=
  by exact absurd hc1 (by decide)
private theorem exists_744 (hc1 : Even 744) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 744 :=
  by exact ⟨739, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_745 (hc1 : Even 745) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 745 :=
  by exact absurd hc1 (by decide)
private theorem exists_746 (hc1 : Even 746) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 746 :=
  by exact ⟨743, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_747 (hc1 : Even 747) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 747 :=
  by exact absurd hc1 (by decide)
private theorem exists_748 (hc1 : Even 748) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 748 :=
  by exact ⟨743, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_749 (hc1 : Even 749) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 749 :=
  by exact absurd hc1 (by decide)
private theorem exists_750 (hc1 : Even 750) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 750 :=
  by exact ⟨743, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_751 (hc1 : Even 751) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 751 :=
  by exact absurd hc1 (by decide)
private theorem exists_752 (hc1 : Even 752) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 752 :=
  by exact ⟨661, 19, by norm_num, by norm_num, by decide⟩
private theorem exists_753 (hc1 : Even 753) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 753 :=
  by exact absurd hc1 (by decide)
private theorem exists_754 (hc1 : Even 754) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 754 :=
  by exact ⟨751, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_755 (hc1 : Even 755) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 755 :=
  by exact absurd hc1 (by decide)
private theorem exists_756 (hc1 : Even 756) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 756 :=
  by exact ⟨751, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_757 (hc1 : Even 757) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 757 :=
  by exact absurd hc1 (by decide)
private theorem exists_758 (hc1 : Even 758) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 758 :=
  by exact ⟨751, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_759 (hc1 : Even 759) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 759 :=
  by exact absurd hc1 (by decide)
private theorem exists_760 (hc1 : Even 760) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 760 :=
  by exact ⟨757, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_761 (hc1 : Even 761) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 761 :=
  by exact absurd hc1 (by decide)
private theorem exists_762 (hc1 : Even 762) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 762 :=
  by exact ⟨757, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_763 (hc1 : Even 763) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 763 :=
  by exact absurd hc1 (by decide)
private theorem exists_764 (hc1 : Even 764) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 764 :=
  by exact ⟨761, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_765 (hc1 : Even 765) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 765 :=
  by exact absurd hc1 (by decide)
private theorem exists_766 (hc1 : Even 766) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 766 :=
  by exact ⟨761, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_767 (hc1 : Even 767) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 767 :=
  by exact absurd hc1 (by decide)
private theorem exists_768 (hc1 : Even 768) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 768 :=
  by exact ⟨761, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_769 (hc1 : Even 769) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 769 :=
  by exact absurd hc1 (by decide)
private theorem exists_770 (hc1 : Even 770) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 770 :=
  by exact ⟨739, 13, by norm_num, by norm_num, by decide⟩

private theorem block_621_645 (n : ℕ) (hlo : 621 ≤ n) (hhi : n ≤ 645) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_621 h0
  · exact exists_622 h0
  · exact exists_623 h0
  · exact exists_624 h0
  · exact exists_625 h0
  · exact exists_626 h0
  · exact exists_627 h0
  · exact exists_628 h0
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
private theorem block_646_670 (n : ℕ) (hlo : 646 ≤ n) (hhi : n ≤ 670) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_646 h0
  · exact exists_647 h0
  · exact exists_648 h0
  · exact exists_649 h0
  · exact exists_650 h0
  · exact exists_651 h0
  · exact exists_652 h0
  · exact exists_653 h0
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
private theorem block_671_695 (n : ℕ) (hlo : 671 ≤ n) (hhi : n ≤ 695) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_671 h0
  · exact exists_672 h0
  · exact exists_673 h0
  · exact exists_674 h0
  · exact exists_675 h0
  · exact exists_676 h0
  · exact exists_677 h0
  · exact exists_678 h0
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
private theorem block_696_720 (n : ℕ) (hlo : 696 ≤ n) (hhi : n ≤ 720) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_696 h0
  · exact exists_697 h0
  · exact exists_698 h0
  · exact exists_699 h0
  · exact exists_700 h0
  · exact exists_701 h0
  · exact exists_702 h0
  · exact exists_703 h0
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
private theorem block_721_745 (n : ℕ) (hlo : 721 ≤ n) (hhi : n ≤ 745) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_721 h0
  · exact exists_722 h0
  · exact exists_723 h0
  · exact exists_724 h0
  · exact exists_725 h0
  · exact exists_726 h0
  · exact exists_727 h0
  · exact exists_728 h0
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
private theorem block_746_770 (n : ℕ) (hlo : 746 ≤ n) (hhi : n ≤ 770) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_746 h0
  · exact exists_747 h0
  · exact exists_748 h0
  · exact exists_749 h0
  · exact exists_750 h0
  · exact exists_751 h0
  · exact exists_752 h0
  · exact exists_753 h0
  · exact exists_754 h0
  · exact exists_755 h0
  · exact exists_756 h0
  · exact exists_757 h0
  · exact exists_758 h0
  · exact exists_759 h0
  · exact exists_760 h0
  · exact exists_761 h0
  · exact exists_762 h0
  · exact exists_763 h0
  · exact exists_764 h0
  · exact exists_765 h0
  · exact exists_766 h0
  · exact exists_767 h0
  · exact exists_768 h0
  · exact exists_769 h0
  · exact exists_770 h0

private theorem of_range (n : ℕ) (hlo : 621 ≤ n) (hN : n ≤ 770) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  rcases Nat.lt_or_ge n 646 with h646 | h646
  · exact block_621_645 n hlo (Nat.lt_succ_iff.mp h646) h0
  rcases Nat.lt_or_ge n 671 with h671 | h671
  · exact block_646_670 n h646 (Nat.lt_succ_iff.mp h671) h0
  rcases Nat.lt_or_ge n 696 with h696 | h696
  · exact block_671_695 n h671 (Nat.lt_succ_iff.mp h696) h0
  rcases Nat.lt_or_ge n 721 with h721 | h721
  · exact block_696_720 n h696 (Nat.lt_succ_iff.mp h721) h0
  rcases Nat.lt_or_ge n 746 with h746 | h746
  · exact block_721_745 n h721 (Nat.lt_succ_iff.mp h746) h0
  exact block_746_770 n h746 hN h0

def H1 : Prop := ∀ n : ℕ, 620 < n → n ≤ 770 → Even n → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

def H2 : Prop := ∀ n : ℕ, 770 < n → Even n → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 621 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 770
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
