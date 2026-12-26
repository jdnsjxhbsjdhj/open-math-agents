import OMAReductions.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a391563.R2.H2.R1.H2.R1.H2.R1.H2.R1 at n = 770 (cases in [621, 770]). -/

namespace OMA.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_621 (hc1 : Odd 621) (hc2 : ¬ (621 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 621 :=
  by exact absurd (by norm_num) hc2
private theorem exists_622 (hc1 : Odd 622) (hc2 : ¬ (622 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 622 :=
  by exact absurd hc1 (by decide)
private theorem exists_623 (hc1 : Odd 623) (hc2 : ¬ (623 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 623 :=
  by exact ⟨607, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_624 (hc1 : Odd 624) (hc2 : ¬ (624 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 624 :=
  by exact absurd hc1 (by decide)
private theorem exists_625 (hc1 : Odd 625) (hc2 : ¬ (625 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 625 :=
  by exact ⟨593, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_626 (hc1 : Odd 626) (hc2 : ¬ (626 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 626 :=
  by exact absurd hc1 (by decide)
private theorem exists_627 (hc1 : Odd 627) (hc2 : ¬ (627 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 627 :=
  by exact ⟨613, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_628 (hc1 : Odd 628) (hc2 : ¬ (628 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 628 :=
  by exact absurd hc1 (by decide)
private theorem exists_629 (hc1 : Odd 629) (hc2 : ¬ (629 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 629 :=
  by exact ⟨613, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_630 (hc1 : Odd 630) (hc2 : ¬ (630 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 630 :=
  by exact absurd hc1 (by decide)
private theorem exists_631 (hc1 : Odd 631) (hc2 : ¬ (631 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 631 :=
  by exact ⟨599, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_632 (hc1 : Odd 632) (hc2 : ¬ (632 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 632 :=
  by exact absurd hc1 (by decide)
private theorem exists_633 (hc1 : Odd 633) (hc2 : ¬ (633 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 633 :=
  by exact absurd (by norm_num) hc2
private theorem exists_634 (hc1 : Odd 634) (hc2 : ¬ (634 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 634 :=
  by exact absurd hc1 (by decide)
private theorem exists_635 (hc1 : Odd 635) (hc2 : ¬ (635 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 635 :=
  by exact ⟨601, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_636 (hc1 : Odd 636) (hc2 : ¬ (636 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 636 :=
  by exact absurd hc1 (by decide)
private theorem exists_637 (hc1 : Odd 637) (hc2 : ¬ (637 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 637 :=
  by exact ⟨563, 47, by norm_num, by norm_num, by decide⟩
private theorem exists_638 (hc1 : Odd 638) (hc2 : ¬ (638 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 638 :=
  by exact absurd hc1 (by decide)
private theorem exists_639 (hc1 : Odd 639) (hc2 : ¬ (639 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 639 :=
  by exact ⟨607, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_640 (hc1 : Odd 640) (hc2 : ¬ (640 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 640 :=
  by exact absurd hc1 (by decide)
private theorem exists_641 (hc1 : Odd 641) (hc2 : ¬ (641 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 641 :=
  by exact ⟨607, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_642 (hc1 : Odd 642) (hc2 : ¬ (642 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 642 :=
  by exact absurd hc1 (by decide)
private theorem exists_643 (hc1 : Odd 643) (hc2 : ¬ (643 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 643 :=
  by exact absurd (by norm_num) hc2
private theorem exists_644 (hc1 : Odd 644) (hc2 : ¬ (644 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 644 :=
  by exact absurd hc1 (by decide)
private theorem exists_645 (hc1 : Odd 645) (hc2 : ¬ (645 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 645 :=
  by exact absurd (by norm_num) hc2
private theorem exists_646 (hc1 : Odd 646) (hc2 : ¬ (646 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 646 :=
  by exact absurd hc1 (by decide)
private theorem exists_647 (hc1 : Odd 647) (hc2 : ¬ (647 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 647 :=
  by exact ⟨613, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_648 (hc1 : Odd 648) (hc2 : ¬ (648 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 648 :=
  by exact absurd hc1 (by decide)
private theorem exists_649 (hc1 : Odd 649) (hc2 : ¬ (649 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 649 :=
  by exact absurd (by norm_num) hc2
private theorem exists_650 (hc1 : Odd 650) (hc2 : ¬ (650 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 650 :=
  by exact absurd hc1 (by decide)
private theorem exists_651 (hc1 : Odd 651) (hc2 : ¬ (651 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 651 :=
  by exact ⟨619, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_652 (hc1 : Odd 652) (hc2 : ¬ (652 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 652 :=
  by exact absurd hc1 (by decide)
private theorem exists_653 (hc1 : Odd 653) (hc2 : ¬ (653 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 653 :=
  by exact ⟨619, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_654 (hc1 : Odd 654) (hc2 : ¬ (654 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 654 :=
  by exact absurd hc1 (by decide)
private theorem exists_655 (hc1 : Odd 655) (hc2 : ¬ (655 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 655 :=
  by exact absurd (by norm_num) hc2
private theorem exists_656 (hc1 : Odd 656) (hc2 : ¬ (656 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 656 :=
  by exact absurd hc1 (by decide)
private theorem exists_657 (hc1 : Odd 657) (hc2 : ¬ (657 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 657 :=
  by exact ⟨643, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_658 (hc1 : Odd 658) (hc2 : ¬ (658 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 658 :=
  by exact absurd hc1 (by decide)
private theorem exists_659 (hc1 : Odd 659) (hc2 : ¬ (659 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 659 :=
  by exact ⟨643, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_660 (hc1 : Odd 660) (hc2 : ¬ (660 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 660 :=
  by exact absurd hc1 (by decide)
private theorem exists_661 (hc1 : Odd 661) (hc2 : ¬ (661 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 661 :=
  by exact absurd (by norm_num) hc2
private theorem exists_662 (hc1 : Odd 662) (hc2 : ¬ (662 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 662 :=
  by exact absurd hc1 (by decide)
private theorem exists_663 (hc1 : Odd 663) (hc2 : ¬ (663 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 663 :=
  by exact absurd (by norm_num) hc2
private theorem exists_664 (hc1 : Odd 664) (hc2 : ¬ (664 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 664 :=
  by exact absurd hc1 (by decide)
private theorem exists_665 (hc1 : Odd 665) (hc2 : ¬ (665 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 665 :=
  by exact ⟨631, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_666 (hc1 : Odd 666) (hc2 : ¬ (666 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 666 :=
  by exact absurd hc1 (by decide)
private theorem exists_667 (hc1 : Odd 667) (hc2 : ¬ (667 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 667 :=
  by exact ⟨653, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_668 (hc1 : Odd 668) (hc2 : ¬ (668 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 668 :=
  by exact absurd hc1 (by decide)
private theorem exists_669 (hc1 : Odd 669) (hc2 : ¬ (669 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 669 :=
  by exact ⟨577, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_670 (hc1 : Odd 670) (hc2 : ¬ (670 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 670 :=
  by exact absurd hc1 (by decide)
private theorem exists_671 (hc1 : Odd 671) (hc2 : ¬ (671 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 671 :=
  by exact ⟨349, 223, by norm_num, by norm_num, by decide⟩
private theorem exists_672 (hc1 : Odd 672) (hc2 : ¬ (672 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 672 :=
  by exact absurd hc1 (by decide)
private theorem exists_673 (hc1 : Odd 673) (hc2 : ¬ (673 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 673 :=
  by exact ⟨641, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_674 (hc1 : Odd 674) (hc2 : ¬ (674 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 674 :=
  by exact absurd hc1 (by decide)
private theorem exists_675 (hc1 : Odd 675) (hc2 : ¬ (675 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 675 :=
  by exact absurd (by norm_num) hc2
private theorem exists_676 (hc1 : Odd 676) (hc2 : ¬ (676 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 676 :=
  by exact absurd hc1 (by decide)
private theorem exists_677 (hc1 : Odd 677) (hc2 : ¬ (677 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 677 :=
  by exact ⟨643, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_678 (hc1 : Odd 678) (hc2 : ¬ (678 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 678 :=
  by exact absurd hc1 (by decide)
private theorem exists_679 (hc1 : Odd 679) (hc2 : ¬ (679 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 679 :=
  by exact absurd (by norm_num) hc2
private theorem exists_680 (hc1 : Odd 680) (hc2 : ¬ (680 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 680 :=
  by exact absurd hc1 (by decide)
private theorem exists_681 (hc1 : Odd 681) (hc2 : ¬ (681 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 681 :=
  by exact ⟨647, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_682 (hc1 : Odd 682) (hc2 : ¬ (682 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 682 :=
  by exact absurd hc1 (by decide)
private theorem exists_683 (hc1 : Odd 683) (hc2 : ¬ (683 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 683 :=
  by exact ⟨607, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_684 (hc1 : Odd 684) (hc2 : ¬ (684 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 684 :=
  by exact absurd hc1 (by decide)
private theorem exists_685 (hc1 : Odd 685) (hc2 : ¬ (685 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 685 :=
  by exact absurd (by norm_num) hc2
private theorem exists_686 (hc1 : Odd 686) (hc2 : ¬ (686 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 686 :=
  by exact absurd hc1 (by decide)
private theorem exists_687 (hc1 : Odd 687) (hc2 : ¬ (687 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 687 :=
  by exact ⟨673, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_688 (hc1 : Odd 688) (hc2 : ¬ (688 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 688 :=
  by exact absurd hc1 (by decide)
private theorem exists_689 (hc1 : Odd 689) (hc2 : ¬ (689 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 689 :=
  by exact ⟨673, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_690 (hc1 : Odd 690) (hc2 : ¬ (690 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 690 :=
  by exact absurd hc1 (by decide)
private theorem exists_691 (hc1 : Odd 691) (hc2 : ¬ (691 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 691 :=
  by exact ⟨659, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_692 (hc1 : Odd 692) (hc2 : ¬ (692 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 692 :=
  by exact absurd hc1 (by decide)
private theorem exists_693 (hc1 : Odd 693) (hc2 : ¬ (693 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 693 :=
  by exact absurd (by norm_num) hc2
private theorem exists_694 (hc1 : Odd 694) (hc2 : ¬ (694 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 694 :=
  by exact absurd hc1 (by decide)
private theorem exists_695 (hc1 : Odd 695) (hc2 : ¬ (695 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 695 :=
  by exact ⟨661, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_696 (hc1 : Odd 696) (hc2 : ¬ (696 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 696 :=
  by exact absurd hc1 (by decide)
private theorem exists_697 (hc1 : Odd 697) (hc2 : ¬ (697 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 697 :=
  by exact ⟨683, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_698 (hc1 : Odd 698) (hc2 : ¬ (698 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 698 :=
  by exact absurd hc1 (by decide)
private theorem exists_699 (hc1 : Odd 699) (hc2 : ¬ (699 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 699 :=
  by exact ⟨607, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_700 (hc1 : Odd 700) (hc2 : ¬ (700 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 700 :=
  by exact absurd hc1 (by decide)
private theorem exists_701 (hc1 : Odd 701) (hc2 : ¬ (701 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 701 :=
  by exact ⟨379, 223, by norm_num, by norm_num, by decide⟩
private theorem exists_702 (hc1 : Odd 702) (hc2 : ¬ (702 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 702 :=
  by exact absurd hc1 (by decide)
private theorem exists_703 (hc1 : Odd 703) (hc2 : ¬ (703 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 703 :=
  by exact absurd (by norm_num) hc2
private theorem exists_704 (hc1 : Odd 704) (hc2 : ¬ (704 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 704 :=
  by exact absurd hc1 (by decide)
private theorem exists_705 (hc1 : Odd 705) (hc2 : ¬ (705 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 705 :=
  by exact ⟨673, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_706 (hc1 : Odd 706) (hc2 : ¬ (706 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 706 :=
  by exact absurd hc1 (by decide)
private theorem exists_707 (hc1 : Odd 707) (hc2 : ¬ (707 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 707 :=
  by exact ⟨673, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_708 (hc1 : Odd 708) (hc2 : ¬ (708 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 708 :=
  by exact absurd hc1 (by decide)
private theorem exists_709 (hc1 : Odd 709) (hc2 : ¬ (709 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 709 :=
  by exact ⟨677, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_710 (hc1 : Odd 710) (hc2 : ¬ (710 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 710 :=
  by exact absurd hc1 (by decide)
private theorem exists_711 (hc1 : Odd 711) (hc2 : ¬ (711 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 711 :=
  by exact absurd (by norm_num) hc2
private theorem exists_712 (hc1 : Odd 712) (hc2 : ¬ (712 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 712 :=
  by exact absurd hc1 (by decide)
private theorem exists_713 (hc1 : Odd 713) (hc2 : ¬ (713 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 713 :=
  by exact ⟨601, 211, by norm_num, by norm_num, by decide⟩
private theorem exists_714 (hc1 : Odd 714) (hc2 : ¬ (714 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 714 :=
  by exact absurd hc1 (by decide)
private theorem exists_715 (hc1 : Odd 715) (hc2 : ¬ (715 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 715 :=
  by exact ⟨683, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_716 (hc1 : Odd 716) (hc2 : ¬ (716 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 716 :=
  by exact absurd hc1 (by decide)
private theorem exists_717 (hc1 : Odd 717) (hc2 : ¬ (717 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 717 :=
  by exact ⟨683, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_718 (hc1 : Odd 718) (hc2 : ¬ (718 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 718 :=
  by exact absurd hc1 (by decide)
private theorem exists_719 (hc1 : Odd 719) (hc2 : ¬ (719 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 719 :=
  by exact ⟨643, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_720 (hc1 : Odd 720) (hc2 : ¬ (720 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 720 :=
  by exact absurd hc1 (by decide)
private theorem exists_721 (hc1 : Odd 721) (hc2 : ¬ (721 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 721 :=
  by exact absurd (by norm_num) hc2
private theorem exists_722 (hc1 : Odd 722) (hc2 : ¬ (722 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 722 :=
  by exact absurd hc1 (by decide)
private theorem exists_723 (hc1 : Odd 723) (hc2 : ¬ (723 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 723 :=
  by exact ⟨691, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_724 (hc1 : Odd 724) (hc2 : ¬ (724 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 724 :=
  by exact absurd hc1 (by decide)
private theorem exists_725 (hc1 : Odd 725) (hc2 : ¬ (725 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 725 :=
  by exact ⟨691, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_726 (hc1 : Odd 726) (hc2 : ¬ (726 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 726 :=
  by exact absurd hc1 (by decide)
private theorem exists_727 (hc1 : Odd 727) (hc2 : ¬ (727 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 727 :=
  by exact ⟨653, 47, by norm_num, by norm_num, by decide⟩
private theorem exists_728 (hc1 : Odd 728) (hc2 : ¬ (728 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 728 :=
  by exact absurd hc1 (by decide)
private theorem exists_729 (hc1 : Odd 729) (hc2 : ¬ (729 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 729 :=
  by exact absurd (by norm_num) hc2
private theorem exists_730 (hc1 : Odd 730) (hc2 : ¬ (730 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 730 :=
  by exact absurd hc1 (by decide)
private theorem exists_731 (hc1 : Odd 731) (hc2 : ¬ (731 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 731 :=
  by exact ⟨619, 211, by norm_num, by norm_num, by decide⟩
private theorem exists_732 (hc1 : Odd 732) (hc2 : ¬ (732 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 732 :=
  by exact absurd hc1 (by decide)
private theorem exists_733 (hc1 : Odd 733) (hc2 : ¬ (733 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 733 :=
  by exact ⟨701, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_734 (hc1 : Odd 734) (hc2 : ¬ (734 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 734 :=
  by exact absurd hc1 (by decide)
private theorem exists_735 (hc1 : Odd 735) (hc2 : ¬ (735 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 735 :=
  by exact absurd (by norm_num) hc2
private theorem exists_736 (hc1 : Odd 736) (hc2 : ¬ (736 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 736 :=
  by exact absurd hc1 (by decide)
private theorem exists_737 (hc1 : Odd 737) (hc2 : ¬ (737 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 737 :=
  by exact ⟨661, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_738 (hc1 : Odd 738) (hc2 : ¬ (738 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 738 :=
  by exact absurd hc1 (by decide)
private theorem exists_739 (hc1 : Odd 739) (hc2 : ¬ (739 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 739 :=
  by exact ⟨647, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_740 (hc1 : Odd 740) (hc2 : ¬ (740 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 740 :=
  by exact absurd hc1 (by decide)
private theorem exists_741 (hc1 : Odd 741) (hc2 : ¬ (741 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 741 :=
  by exact absurd (by norm_num) hc2
private theorem exists_742 (hc1 : Odd 742) (hc2 : ¬ (742 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 742 :=
  by exact absurd hc1 (by decide)
private theorem exists_743 (hc1 : Odd 743) (hc2 : ¬ (743 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 743 :=
  by exact ⟨709, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_744 (hc1 : Odd 744) (hc2 : ¬ (744 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 744 :=
  by exact absurd hc1 (by decide)
private theorem exists_745 (hc1 : Odd 745) (hc2 : ¬ (745 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 745 :=
  by exact absurd (by norm_num) hc2
private theorem exists_746 (hc1 : Odd 746) (hc2 : ¬ (746 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 746 :=
  by exact absurd hc1 (by decide)
private theorem exists_747 (hc1 : Odd 747) (hc2 : ¬ (747 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 747 :=
  by exact ⟨733, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_748 (hc1 : Odd 748) (hc2 : ¬ (748 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 748 :=
  by exact absurd hc1 (by decide)
private theorem exists_749 (hc1 : Odd 749) (hc2 : ¬ (749 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 749 :=
  by exact ⟨733, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_750 (hc1 : Odd 750) (hc2 : ¬ (750 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 750 :=
  by exact absurd hc1 (by decide)
private theorem exists_751 (hc1 : Odd 751) (hc2 : ¬ (751 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 751 :=
  by exact ⟨719, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_752 (hc1 : Odd 752) (hc2 : ¬ (752 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 752 :=
  by exact absurd hc1 (by decide)
private theorem exists_753 (hc1 : Odd 753) (hc2 : ¬ (753 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 753 :=
  by exact absurd (by norm_num) hc2
private theorem exists_754 (hc1 : Odd 754) (hc2 : ¬ (754 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 754 :=
  by exact absurd hc1 (by decide)
private theorem exists_755 (hc1 : Odd 755) (hc2 : ¬ (755 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 755 :=
  by exact ⟨739, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_756 (hc1 : Odd 756) (hc2 : ¬ (756 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 756 :=
  by exact absurd hc1 (by decide)
private theorem exists_757 (hc1 : Odd 757) (hc2 : ¬ (757 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 757 :=
  by exact ⟨743, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_758 (hc1 : Odd 758) (hc2 : ¬ (758 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 758 :=
  by exact absurd hc1 (by decide)
private theorem exists_759 (hc1 : Odd 759) (hc2 : ¬ (759 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 759 :=
  by exact absurd (by norm_num) hc2
private theorem exists_760 (hc1 : Odd 760) (hc2 : ¬ (760 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 760 :=
  by exact absurd hc1 (by decide)
private theorem exists_761 (hc1 : Odd 761) (hc2 : ¬ (761 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 761 :=
  by exact ⟨727, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_762 (hc1 : Odd 762) (hc2 : ¬ (762 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 762 :=
  by exact absurd hc1 (by decide)
private theorem exists_763 (hc1 : Odd 763) (hc2 : ¬ (763 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 763 :=
  by exact absurd (by norm_num) hc2
private theorem exists_764 (hc1 : Odd 764) (hc2 : ¬ (764 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 764 :=
  by exact absurd hc1 (by decide)
private theorem exists_765 (hc1 : Odd 765) (hc2 : ¬ (765 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 765 :=
  by exact ⟨733, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_766 (hc1 : Odd 766) (hc2 : ¬ (766 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 766 :=
  by exact absurd hc1 (by decide)
private theorem exists_767 (hc1 : Odd 767) (hc2 : ¬ (767 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 767 :=
  by exact ⟨733, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_768 (hc1 : Odd 768) (hc2 : ¬ (768 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 768 :=
  by exact absurd hc1 (by decide)
private theorem exists_769 (hc1 : Odd 769) (hc2 : ¬ (769 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 769 :=
  by exact ⟨677, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_770 (hc1 : Odd 770) (hc2 : ¬ (770 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 770 :=
  by exact absurd hc1 (by decide)

private theorem block_621_645 (n : ℕ) (hlo : 621 ≤ n) (hhi : n ≤ 645) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_621 h0 h1
  · exact exists_622 h0 h1
  · exact exists_623 h0 h1
  · exact exists_624 h0 h1
  · exact exists_625 h0 h1
  · exact exists_626 h0 h1
  · exact exists_627 h0 h1
  · exact exists_628 h0 h1
  · exact exists_629 h0 h1
  · exact exists_630 h0 h1
  · exact exists_631 h0 h1
  · exact exists_632 h0 h1
  · exact exists_633 h0 h1
  · exact exists_634 h0 h1
  · exact exists_635 h0 h1
  · exact exists_636 h0 h1
  · exact exists_637 h0 h1
  · exact exists_638 h0 h1
  · exact exists_639 h0 h1
  · exact exists_640 h0 h1
  · exact exists_641 h0 h1
  · exact exists_642 h0 h1
  · exact exists_643 h0 h1
  · exact exists_644 h0 h1
  · exact exists_645 h0 h1
private theorem block_646_670 (n : ℕ) (hlo : 646 ≤ n) (hhi : n ≤ 670) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_646 h0 h1
  · exact exists_647 h0 h1
  · exact exists_648 h0 h1
  · exact exists_649 h0 h1
  · exact exists_650 h0 h1
  · exact exists_651 h0 h1
  · exact exists_652 h0 h1
  · exact exists_653 h0 h1
  · exact exists_654 h0 h1
  · exact exists_655 h0 h1
  · exact exists_656 h0 h1
  · exact exists_657 h0 h1
  · exact exists_658 h0 h1
  · exact exists_659 h0 h1
  · exact exists_660 h0 h1
  · exact exists_661 h0 h1
  · exact exists_662 h0 h1
  · exact exists_663 h0 h1
  · exact exists_664 h0 h1
  · exact exists_665 h0 h1
  · exact exists_666 h0 h1
  · exact exists_667 h0 h1
  · exact exists_668 h0 h1
  · exact exists_669 h0 h1
  · exact exists_670 h0 h1
private theorem block_671_695 (n : ℕ) (hlo : 671 ≤ n) (hhi : n ≤ 695) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_671 h0 h1
  · exact exists_672 h0 h1
  · exact exists_673 h0 h1
  · exact exists_674 h0 h1
  · exact exists_675 h0 h1
  · exact exists_676 h0 h1
  · exact exists_677 h0 h1
  · exact exists_678 h0 h1
  · exact exists_679 h0 h1
  · exact exists_680 h0 h1
  · exact exists_681 h0 h1
  · exact exists_682 h0 h1
  · exact exists_683 h0 h1
  · exact exists_684 h0 h1
  · exact exists_685 h0 h1
  · exact exists_686 h0 h1
  · exact exists_687 h0 h1
  · exact exists_688 h0 h1
  · exact exists_689 h0 h1
  · exact exists_690 h0 h1
  · exact exists_691 h0 h1
  · exact exists_692 h0 h1
  · exact exists_693 h0 h1
  · exact exists_694 h0 h1
  · exact exists_695 h0 h1
private theorem block_696_720 (n : ℕ) (hlo : 696 ≤ n) (hhi : n ≤ 720) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_696 h0 h1
  · exact exists_697 h0 h1
  · exact exists_698 h0 h1
  · exact exists_699 h0 h1
  · exact exists_700 h0 h1
  · exact exists_701 h0 h1
  · exact exists_702 h0 h1
  · exact exists_703 h0 h1
  · exact exists_704 h0 h1
  · exact exists_705 h0 h1
  · exact exists_706 h0 h1
  · exact exists_707 h0 h1
  · exact exists_708 h0 h1
  · exact exists_709 h0 h1
  · exact exists_710 h0 h1
  · exact exists_711 h0 h1
  · exact exists_712 h0 h1
  · exact exists_713 h0 h1
  · exact exists_714 h0 h1
  · exact exists_715 h0 h1
  · exact exists_716 h0 h1
  · exact exists_717 h0 h1
  · exact exists_718 h0 h1
  · exact exists_719 h0 h1
  · exact exists_720 h0 h1
private theorem block_721_745 (n : ℕ) (hlo : 721 ≤ n) (hhi : n ≤ 745) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_721 h0 h1
  · exact exists_722 h0 h1
  · exact exists_723 h0 h1
  · exact exists_724 h0 h1
  · exact exists_725 h0 h1
  · exact exists_726 h0 h1
  · exact exists_727 h0 h1
  · exact exists_728 h0 h1
  · exact exists_729 h0 h1
  · exact exists_730 h0 h1
  · exact exists_731 h0 h1
  · exact exists_732 h0 h1
  · exact exists_733 h0 h1
  · exact exists_734 h0 h1
  · exact exists_735 h0 h1
  · exact exists_736 h0 h1
  · exact exists_737 h0 h1
  · exact exists_738 h0 h1
  · exact exists_739 h0 h1
  · exact exists_740 h0 h1
  · exact exists_741 h0 h1
  · exact exists_742 h0 h1
  · exact exists_743 h0 h1
  · exact exists_744 h0 h1
  · exact exists_745 h0 h1
private theorem block_746_770 (n : ℕ) (hlo : 746 ≤ n) (hhi : n ≤ 770) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_746 h0 h1
  · exact exists_747 h0 h1
  · exact exists_748 h0 h1
  · exact exists_749 h0 h1
  · exact exists_750 h0 h1
  · exact exists_751 h0 h1
  · exact exists_752 h0 h1
  · exact exists_753 h0 h1
  · exact exists_754 h0 h1
  · exact exists_755 h0 h1
  · exact exists_756 h0 h1
  · exact exists_757 h0 h1
  · exact exists_758 h0 h1
  · exact exists_759 h0 h1
  · exact exists_760 h0 h1
  · exact exists_761 h0 h1
  · exact exists_762 h0 h1
  · exact exists_763 h0 h1
  · exact exists_764 h0 h1
  · exact exists_765 h0 h1
  · exact exists_766 h0 h1
  · exact exists_767 h0 h1
  · exact exists_768 h0 h1
  · exact exists_769 h0 h1
  · exact exists_770 h0 h1

private theorem of_range (n : ℕ) (hlo : 621 ≤ n) (hN : n ≤ 770) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  rcases Nat.lt_or_ge n 646 with h646 | h646
  · exact block_621_645 n hlo (Nat.lt_succ_iff.mp h646) h0 h1
  rcases Nat.lt_or_ge n 671 with h671 | h671
  · exact block_646_670 n h646 (Nat.lt_succ_iff.mp h671) h0 h1
  rcases Nat.lt_or_ge n 696 with h696 | h696
  · exact block_671_695 n h671 (Nat.lt_succ_iff.mp h696) h0 h1
  rcases Nat.lt_or_ge n 721 with h721 | h721
  · exact block_696_720 n h696 (Nat.lt_succ_iff.mp h721) h0 h1
  rcases Nat.lt_or_ge n 746 with h746 | h746
  · exact block_721_745 n h721 (Nat.lt_succ_iff.mp h746) h0 h1
  exact block_746_770 n h746 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 620 < n → n ≤ 770 → Odd n → ¬ (n - 2).Prime → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

def H2 : Prop := ∀ n : ℕ, 770 < n → Odd n → ¬ (n - 2).Prime → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 621 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 770
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
