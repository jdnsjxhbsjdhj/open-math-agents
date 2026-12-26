import OMAReductions.R_oeis_a387959_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a387959.R1.H2.R1.H1.R1.H2.R1.H2.R1 at r = 752 (cases in [603, 752]). -/

namespace OMA.R_oeis_a387959_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_603 (hp : Nat.Prime 603) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 603 ∧ p + q = 2 * 603 + 2 :=
  absurd hp (by norm_num)
private theorem exists_604 (hp : Nat.Prime 604) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 604 ∧ p + q = 2 * 604 + 2 :=
  absurd hp (by norm_num)
private theorem exists_605 (hp : Nat.Prime 605) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 605 ∧ p + q = 2 * 605 + 2 :=
  absurd hp (by norm_num)
private theorem exists_606 (hp : Nat.Prime 606) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 606 ∧ p + q = 2 * 606 + 2 :=
  absurd hp (by norm_num)
private theorem exists_607 (hp : Nat.Prime 607) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 607 ∧ p + q = 2 * 607 + 2 :=
  ⟨3, 1213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 (hp : Nat.Prime 608) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 608 ∧ p + q = 2 * 608 + 2 :=
  absurd hp (by norm_num)
private theorem exists_609 (hp : Nat.Prime 609) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 609 ∧ p + q = 2 * 609 + 2 :=
  absurd hp (by norm_num)
private theorem exists_610 (hp : Nat.Prime 610) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 610 ∧ p + q = 2 * 610 + 2 :=
  absurd hp (by norm_num)
private theorem exists_611 (hp : Nat.Prime 611) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 611 ∧ p + q = 2 * 611 + 2 :=
  absurd hp (by norm_num)
private theorem exists_612 (hp : Nat.Prime 612) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 612 ∧ p + q = 2 * 612 + 2 :=
  absurd hp (by norm_num)
private theorem exists_613 (hp : Nat.Prime 613) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 613 ∧ p + q = 2 * 613 + 2 :=
  ⟨5, 1223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 (hp : Nat.Prime 614) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 614 ∧ p + q = 2 * 614 + 2 :=
  absurd hp (by norm_num)
private theorem exists_615 (hp : Nat.Prime 615) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 615 ∧ p + q = 2 * 615 + 2 :=
  absurd hp (by norm_num)
private theorem exists_616 (hp : Nat.Prime 616) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 616 ∧ p + q = 2 * 616 + 2 :=
  absurd hp (by norm_num)
private theorem exists_617 (hp : Nat.Prime 617) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 617 ∧ p + q = 2 * 617 + 2 :=
  ⟨5, 1231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 (hp : Nat.Prime 618) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 618 ∧ p + q = 2 * 618 + 2 :=
  absurd hp (by norm_num)
private theorem exists_619 (hp : Nat.Prime 619) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 619 ∧ p + q = 2 * 619 + 2 :=
  ⟨3, 1237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 (hp : Nat.Prime 620) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 620 ∧ p + q = 2 * 620 + 2 :=
  absurd hp (by norm_num)
private theorem exists_621 (hp : Nat.Prime 621) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 621 ∧ p + q = 2 * 621 + 2 :=
  absurd hp (by norm_num)
private theorem exists_622 (hp : Nat.Prime 622) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 622 ∧ p + q = 2 * 622 + 2 :=
  absurd hp (by norm_num)
private theorem exists_623 (hp : Nat.Prime 623) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 623 ∧ p + q = 2 * 623 + 2 :=
  absurd hp (by norm_num)
private theorem exists_624 (hp : Nat.Prime 624) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 624 ∧ p + q = 2 * 624 + 2 :=
  absurd hp (by norm_num)
private theorem exists_625 (hp : Nat.Prime 625) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 625 ∧ p + q = 2 * 625 + 2 :=
  absurd hp (by norm_num)
private theorem exists_626 (hp : Nat.Prime 626) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 626 ∧ p + q = 2 * 626 + 2 :=
  absurd hp (by norm_num)
private theorem exists_627 (hp : Nat.Prime 627) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 627 ∧ p + q = 2 * 627 + 2 :=
  absurd hp (by norm_num)
private theorem exists_628 (hp : Nat.Prime 628) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 628 ∧ p + q = 2 * 628 + 2 :=
  absurd hp (by norm_num)
private theorem exists_629 (hp : Nat.Prime 629) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 629 ∧ p + q = 2 * 629 + 2 :=
  absurd hp (by norm_num)
private theorem exists_630 (hp : Nat.Prime 630) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 630 ∧ p + q = 2 * 630 + 2 :=
  absurd hp (by norm_num)
private theorem exists_631 (hp : Nat.Prime 631) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 631 ∧ p + q = 2 * 631 + 2 :=
  ⟨5, 1259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 (hp : Nat.Prime 632) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 632 ∧ p + q = 2 * 632 + 2 :=
  absurd hp (by norm_num)
private theorem exists_633 (hp : Nat.Prime 633) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 633 ∧ p + q = 2 * 633 + 2 :=
  absurd hp (by norm_num)
private theorem exists_634 (hp : Nat.Prime 634) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 634 ∧ p + q = 2 * 634 + 2 :=
  absurd hp (by norm_num)
private theorem exists_635 (hp : Nat.Prime 635) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 635 ∧ p + q = 2 * 635 + 2 :=
  absurd hp (by norm_num)
private theorem exists_636 (hp : Nat.Prime 636) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 636 ∧ p + q = 2 * 636 + 2 :=
  absurd hp (by norm_num)
private theorem exists_637 (hp : Nat.Prime 637) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 637 ∧ p + q = 2 * 637 + 2 :=
  absurd hp (by norm_num)
private theorem exists_638 (hp : Nat.Prime 638) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 638 ∧ p + q = 2 * 638 + 2 :=
  absurd hp (by norm_num)
private theorem exists_639 (hp : Nat.Prime 639) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 639 ∧ p + q = 2 * 639 + 2 :=
  absurd hp (by norm_num)
private theorem exists_640 (hp : Nat.Prime 640) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 640 ∧ p + q = 2 * 640 + 2 :=
  absurd hp (by norm_num)
private theorem exists_641 (hp : Nat.Prime 641) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 641 ∧ p + q = 2 * 641 + 2 :=
  ⟨5, 1279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 (hp : Nat.Prime 642) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 642 ∧ p + q = 2 * 642 + 2 :=
  absurd hp (by norm_num)
private theorem exists_643 (hp : Nat.Prime 643) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 643 ∧ p + q = 2 * 643 + 2 :=
  ⟨5, 1283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 (hp : Nat.Prime 644) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 644 ∧ p + q = 2 * 644 + 2 :=
  absurd hp (by norm_num)
private theorem exists_645 (hp : Nat.Prime 645) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 645 ∧ p + q = 2 * 645 + 2 :=
  absurd hp (by norm_num)
private theorem exists_646 (hp : Nat.Prime 646) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 646 ∧ p + q = 2 * 646 + 2 :=
  absurd hp (by norm_num)
private theorem exists_647 (hp : Nat.Prime 647) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 647 ∧ p + q = 2 * 647 + 2 :=
  ⟨5, 1291, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 (hp : Nat.Prime 648) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 648 ∧ p + q = 2 * 648 + 2 :=
  absurd hp (by norm_num)
private theorem exists_649 (hp : Nat.Prime 649) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 649 ∧ p + q = 2 * 649 + 2 :=
  absurd hp (by norm_num)
private theorem exists_650 (hp : Nat.Prime 650) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 650 ∧ p + q = 2 * 650 + 2 :=
  absurd hp (by norm_num)
private theorem exists_651 (hp : Nat.Prime 651) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 651 ∧ p + q = 2 * 651 + 2 :=
  absurd hp (by norm_num)
private theorem exists_652 (hp : Nat.Prime 652) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 652 ∧ p + q = 2 * 652 + 2 :=
  absurd hp (by norm_num)
private theorem exists_653 (hp : Nat.Prime 653) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 653 ∧ p + q = 2 * 653 + 2 :=
  ⟨5, 1303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 (hp : Nat.Prime 654) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 654 ∧ p + q = 2 * 654 + 2 :=
  absurd hp (by norm_num)
private theorem exists_655 (hp : Nat.Prime 655) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 655 ∧ p + q = 2 * 655 + 2 :=
  absurd hp (by norm_num)
private theorem exists_656 (hp : Nat.Prime 656) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 656 ∧ p + q = 2 * 656 + 2 :=
  absurd hp (by norm_num)
private theorem exists_657 (hp : Nat.Prime 657) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 657 ∧ p + q = 2 * 657 + 2 :=
  absurd hp (by norm_num)
private theorem exists_658 (hp : Nat.Prime 658) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 658 ∧ p + q = 2 * 658 + 2 :=
  absurd hp (by norm_num)
private theorem exists_659 (hp : Nat.Prime 659) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 659 ∧ p + q = 2 * 659 + 2 :=
  ⟨13, 1307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 (hp : Nat.Prime 660) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 660 ∧ p + q = 2 * 660 + 2 :=
  absurd hp (by norm_num)
private theorem exists_661 (hp : Nat.Prime 661) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 661 ∧ p + q = 2 * 661 + 2 :=
  ⟨3, 1321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 (hp : Nat.Prime 662) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 662 ∧ p + q = 2 * 662 + 2 :=
  absurd hp (by norm_num)
private theorem exists_663 (hp : Nat.Prime 663) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 663 ∧ p + q = 2 * 663 + 2 :=
  absurd hp (by norm_num)
private theorem exists_664 (hp : Nat.Prime 664) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 664 ∧ p + q = 2 * 664 + 2 :=
  absurd hp (by norm_num)
private theorem exists_665 (hp : Nat.Prime 665) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 665 ∧ p + q = 2 * 665 + 2 :=
  absurd hp (by norm_num)
private theorem exists_666 (hp : Nat.Prime 666) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 666 ∧ p + q = 2 * 666 + 2 :=
  absurd hp (by norm_num)
private theorem exists_667 (hp : Nat.Prime 667) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 667 ∧ p + q = 2 * 667 + 2 :=
  absurd hp (by norm_num)
private theorem exists_668 (hp : Nat.Prime 668) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 668 ∧ p + q = 2 * 668 + 2 :=
  absurd hp (by norm_num)
private theorem exists_669 (hp : Nat.Prime 669) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 669 ∧ p + q = 2 * 669 + 2 :=
  absurd hp (by norm_num)
private theorem exists_670 (hp : Nat.Prime 670) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 670 ∧ p + q = 2 * 670 + 2 :=
  absurd hp (by norm_num)
private theorem exists_671 (hp : Nat.Prime 671) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 671 ∧ p + q = 2 * 671 + 2 :=
  absurd hp (by norm_num)
private theorem exists_672 (hp : Nat.Prime 672) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 672 ∧ p + q = 2 * 672 + 2 :=
  absurd hp (by norm_num)
private theorem exists_673 (hp : Nat.Prime 673) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 673 ∧ p + q = 2 * 673 + 2 :=
  ⟨29, 1319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 (hp : Nat.Prime 674) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 674 ∧ p + q = 2 * 674 + 2 :=
  absurd hp (by norm_num)
private theorem exists_675 (hp : Nat.Prime 675) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 675 ∧ p + q = 2 * 675 + 2 :=
  absurd hp (by norm_num)
private theorem exists_676 (hp : Nat.Prime 676) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 676 ∧ p + q = 2 * 676 + 2 :=
  absurd hp (by norm_num)
private theorem exists_677 (hp : Nat.Prime 677) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 677 ∧ p + q = 2 * 677 + 2 :=
  ⟨29, 1327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 (hp : Nat.Prime 678) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 678 ∧ p + q = 2 * 678 + 2 :=
  absurd hp (by norm_num)
private theorem exists_679 (hp : Nat.Prime 679) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 679 ∧ p + q = 2 * 679 + 2 :=
  absurd hp (by norm_num)
private theorem exists_680 (hp : Nat.Prime 680) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 680 ∧ p + q = 2 * 680 + 2 :=
  absurd hp (by norm_num)
private theorem exists_681 (hp : Nat.Prime 681) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 681 ∧ p + q = 2 * 681 + 2 :=
  absurd hp (by norm_num)
private theorem exists_682 (hp : Nat.Prime 682) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 682 ∧ p + q = 2 * 682 + 2 :=
  absurd hp (by norm_num)
private theorem exists_683 (hp : Nat.Prime 683) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 683 ∧ p + q = 2 * 683 + 2 :=
  ⟨7, 1361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 (hp : Nat.Prime 684) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 684 ∧ p + q = 2 * 684 + 2 :=
  absurd hp (by norm_num)
private theorem exists_685 (hp : Nat.Prime 685) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 685 ∧ p + q = 2 * 685 + 2 :=
  absurd hp (by norm_num)
private theorem exists_686 (hp : Nat.Prime 686) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 686 ∧ p + q = 2 * 686 + 2 :=
  absurd hp (by norm_num)
private theorem exists_687 (hp : Nat.Prime 687) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 687 ∧ p + q = 2 * 687 + 2 :=
  absurd hp (by norm_num)
private theorem exists_688 (hp : Nat.Prime 688) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 688 ∧ p + q = 2 * 688 + 2 :=
  absurd hp (by norm_num)
private theorem exists_689 (hp : Nat.Prime 689) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 689 ∧ p + q = 2 * 689 + 2 :=
  absurd hp (by norm_num)
private theorem exists_690 (hp : Nat.Prime 690) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 690 ∧ p + q = 2 * 690 + 2 :=
  absurd hp (by norm_num)
private theorem exists_691 (hp : Nat.Prime 691) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 691 ∧ p + q = 2 * 691 + 2 :=
  ⟨3, 1381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 (hp : Nat.Prime 692) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 692 ∧ p + q = 2 * 692 + 2 :=
  absurd hp (by norm_num)
private theorem exists_693 (hp : Nat.Prime 693) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 693 ∧ p + q = 2 * 693 + 2 :=
  absurd hp (by norm_num)
private theorem exists_694 (hp : Nat.Prime 694) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 694 ∧ p + q = 2 * 694 + 2 :=
  absurd hp (by norm_num)
private theorem exists_695 (hp : Nat.Prime 695) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 695 ∧ p + q = 2 * 695 + 2 :=
  absurd hp (by norm_num)
private theorem exists_696 (hp : Nat.Prime 696) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 696 ∧ p + q = 2 * 696 + 2 :=
  absurd hp (by norm_num)
private theorem exists_697 (hp : Nat.Prime 697) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 697 ∧ p + q = 2 * 697 + 2 :=
  absurd hp (by norm_num)
private theorem exists_698 (hp : Nat.Prime 698) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 698 ∧ p + q = 2 * 698 + 2 :=
  absurd hp (by norm_num)
private theorem exists_699 (hp : Nat.Prime 699) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 699 ∧ p + q = 2 * 699 + 2 :=
  absurd hp (by norm_num)
private theorem exists_700 (hp : Nat.Prime 700) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 700 ∧ p + q = 2 * 700 + 2 :=
  absurd hp (by norm_num)
private theorem exists_701 (hp : Nat.Prime 701) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 701 ∧ p + q = 2 * 701 + 2 :=
  ⟨5, 1399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 (hp : Nat.Prime 702) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 702 ∧ p + q = 2 * 702 + 2 :=
  absurd hp (by norm_num)
private theorem exists_703 (hp : Nat.Prime 703) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 703 ∧ p + q = 2 * 703 + 2 :=
  absurd hp (by norm_num)
private theorem exists_704 (hp : Nat.Prime 704) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 704 ∧ p + q = 2 * 704 + 2 :=
  absurd hp (by norm_num)
private theorem exists_705 (hp : Nat.Prime 705) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 705 ∧ p + q = 2 * 705 + 2 :=
  absurd hp (by norm_num)
private theorem exists_706 (hp : Nat.Prime 706) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 706 ∧ p + q = 2 * 706 + 2 :=
  absurd hp (by norm_num)
private theorem exists_707 (hp : Nat.Prime 707) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 707 ∧ p + q = 2 * 707 + 2 :=
  absurd hp (by norm_num)
private theorem exists_708 (hp : Nat.Prime 708) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 708 ∧ p + q = 2 * 708 + 2 :=
  absurd hp (by norm_num)
private theorem exists_709 (hp : Nat.Prime 709) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 709 ∧ p + q = 2 * 709 + 2 :=
  ⟨11, 1409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_710 (hp : Nat.Prime 710) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 710 ∧ p + q = 2 * 710 + 2 :=
  absurd hp (by norm_num)
private theorem exists_711 (hp : Nat.Prime 711) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 711 ∧ p + q = 2 * 711 + 2 :=
  absurd hp (by norm_num)
private theorem exists_712 (hp : Nat.Prime 712) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 712 ∧ p + q = 2 * 712 + 2 :=
  absurd hp (by norm_num)
private theorem exists_713 (hp : Nat.Prime 713) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 713 ∧ p + q = 2 * 713 + 2 :=
  absurd hp (by norm_num)
private theorem exists_714 (hp : Nat.Prime 714) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 714 ∧ p + q = 2 * 714 + 2 :=
  absurd hp (by norm_num)
private theorem exists_715 (hp : Nat.Prime 715) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 715 ∧ p + q = 2 * 715 + 2 :=
  absurd hp (by norm_num)
private theorem exists_716 (hp : Nat.Prime 716) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 716 ∧ p + q = 2 * 716 + 2 :=
  absurd hp (by norm_num)
private theorem exists_717 (hp : Nat.Prime 717) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 717 ∧ p + q = 2 * 717 + 2 :=
  absurd hp (by norm_num)
private theorem exists_718 (hp : Nat.Prime 718) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 718 ∧ p + q = 2 * 718 + 2 :=
  absurd hp (by norm_num)
private theorem exists_719 (hp : Nat.Prime 719) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 719 ∧ p + q = 2 * 719 + 2 :=
  ⟨7, 1433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 (hp : Nat.Prime 720) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 720 ∧ p + q = 2 * 720 + 2 :=
  absurd hp (by norm_num)
private theorem exists_721 (hp : Nat.Prime 721) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 721 ∧ p + q = 2 * 721 + 2 :=
  absurd hp (by norm_num)
private theorem exists_722 (hp : Nat.Prime 722) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 722 ∧ p + q = 2 * 722 + 2 :=
  absurd hp (by norm_num)
private theorem exists_723 (hp : Nat.Prime 723) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 723 ∧ p + q = 2 * 723 + 2 :=
  absurd hp (by norm_num)
private theorem exists_724 (hp : Nat.Prime 724) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 724 ∧ p + q = 2 * 724 + 2 :=
  absurd hp (by norm_num)
private theorem exists_725 (hp : Nat.Prime 725) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 725 ∧ p + q = 2 * 725 + 2 :=
  absurd hp (by norm_num)
private theorem exists_726 (hp : Nat.Prime 726) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 726 ∧ p + q = 2 * 726 + 2 :=
  absurd hp (by norm_num)
private theorem exists_727 (hp : Nat.Prime 727) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 727 ∧ p + q = 2 * 727 + 2 :=
  ⟨3, 1453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_728 (hp : Nat.Prime 728) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 728 ∧ p + q = 2 * 728 + 2 :=
  absurd hp (by norm_num)
private theorem exists_729 (hp : Nat.Prime 729) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 729 ∧ p + q = 2 * 729 + 2 :=
  absurd hp (by norm_num)
private theorem exists_730 (hp : Nat.Prime 730) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 730 ∧ p + q = 2 * 730 + 2 :=
  absurd hp (by norm_num)
private theorem exists_731 (hp : Nat.Prime 731) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 731 ∧ p + q = 2 * 731 + 2 :=
  absurd hp (by norm_num)
private theorem exists_732 (hp : Nat.Prime 732) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 732 ∧ p + q = 2 * 732 + 2 :=
  absurd hp (by norm_num)
private theorem exists_733 (hp : Nat.Prime 733) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 733 ∧ p + q = 2 * 733 + 2 :=
  ⟨17, 1451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 (hp : Nat.Prime 734) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 734 ∧ p + q = 2 * 734 + 2 :=
  absurd hp (by norm_num)
private theorem exists_735 (hp : Nat.Prime 735) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 735 ∧ p + q = 2 * 735 + 2 :=
  absurd hp (by norm_num)
private theorem exists_736 (hp : Nat.Prime 736) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 736 ∧ p + q = 2 * 736 + 2 :=
  absurd hp (by norm_num)
private theorem exists_737 (hp : Nat.Prime 737) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 737 ∧ p + q = 2 * 737 + 2 :=
  absurd hp (by norm_num)
private theorem exists_738 (hp : Nat.Prime 738) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 738 ∧ p + q = 2 * 738 + 2 :=
  absurd hp (by norm_num)
private theorem exists_739 (hp : Nat.Prime 739) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 739 ∧ p + q = 2 * 739 + 2 :=
  ⟨29, 1451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 (hp : Nat.Prime 740) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 740 ∧ p + q = 2 * 740 + 2 :=
  absurd hp (by norm_num)
private theorem exists_741 (hp : Nat.Prime 741) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 741 ∧ p + q = 2 * 741 + 2 :=
  absurd hp (by norm_num)
private theorem exists_742 (hp : Nat.Prime 742) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 742 ∧ p + q = 2 * 742 + 2 :=
  absurd hp (by norm_num)
private theorem exists_743 (hp : Nat.Prime 743) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 743 ∧ p + q = 2 * 743 + 2 :=
  ⟨5, 1483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 (hp : Nat.Prime 744) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 744 ∧ p + q = 2 * 744 + 2 :=
  absurd hp (by norm_num)
private theorem exists_745 (hp : Nat.Prime 745) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 745 ∧ p + q = 2 * 745 + 2 :=
  absurd hp (by norm_num)
private theorem exists_746 (hp : Nat.Prime 746) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 746 ∧ p + q = 2 * 746 + 2 :=
  absurd hp (by norm_num)
private theorem exists_747 (hp : Nat.Prime 747) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 747 ∧ p + q = 2 * 747 + 2 :=
  absurd hp (by norm_num)
private theorem exists_748 (hp : Nat.Prime 748) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 748 ∧ p + q = 2 * 748 + 2 :=
  absurd hp (by norm_num)
private theorem exists_749 (hp : Nat.Prime 749) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 749 ∧ p + q = 2 * 749 + 2 :=
  absurd hp (by norm_num)
private theorem exists_750 (hp : Nat.Prime 750) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 750 ∧ p + q = 2 * 750 + 2 :=
  absurd hp (by norm_num)
private theorem exists_751 (hp : Nat.Prime 751) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 751 ∧ p + q = 2 * 751 + 2 :=
  ⟨5, 1499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_752 (hp : Nat.Prime 752) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * 752 ∧ p + q = 2 * 752 + 2 :=
  absurd hp (by norm_num)

private theorem block_603_627 (r : ℕ) (hlo : 603 ≤ r) (hhi : r ≤ 627) (h0 : Nat.Prime r) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2 := by
  interval_cases r
  · exact exists_603 h0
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
private theorem block_628_652 (r : ℕ) (hlo : 628 ≤ r) (hhi : r ≤ 652) (h0 : Nat.Prime r) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2 := by
  interval_cases r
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
  · exact exists_646 h0
  · exact exists_647 h0
  · exact exists_648 h0
  · exact exists_649 h0
  · exact exists_650 h0
  · exact exists_651 h0
  · exact exists_652 h0
private theorem block_653_677 (r : ℕ) (hlo : 653 ≤ r) (hhi : r ≤ 677) (h0 : Nat.Prime r) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2 := by
  interval_cases r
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
  · exact exists_671 h0
  · exact exists_672 h0
  · exact exists_673 h0
  · exact exists_674 h0
  · exact exists_675 h0
  · exact exists_676 h0
  · exact exists_677 h0
private theorem block_678_702 (r : ℕ) (hlo : 678 ≤ r) (hhi : r ≤ 702) (h0 : Nat.Prime r) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2 := by
  interval_cases r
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
  · exact exists_696 h0
  · exact exists_697 h0
  · exact exists_698 h0
  · exact exists_699 h0
  · exact exists_700 h0
  · exact exists_701 h0
  · exact exists_702 h0
private theorem block_703_727 (r : ℕ) (hlo : 703 ≤ r) (hhi : r ≤ 727) (h0 : Nat.Prime r) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2 := by
  interval_cases r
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
  · exact exists_721 h0
  · exact exists_722 h0
  · exact exists_723 h0
  · exact exists_724 h0
  · exact exists_725 h0
  · exact exists_726 h0
  · exact exists_727 h0
private theorem block_728_752 (r : ℕ) (hlo : 728 ≤ r) (hhi : r ≤ 752) (h0 : Nat.Prime r) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2 := by
  interval_cases r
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
  · exact exists_746 h0
  · exact exists_747 h0
  · exact exists_748 h0
  · exact exists_749 h0
  · exact exists_750 h0
  · exact exists_751 h0
  · exact exists_752 h0

private theorem of_range (r : ℕ) (hlo : 603 ≤ r) (hN : r ≤ 752) (h0 : Nat.Prime r) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2 := by
  rcases Nat.lt_or_ge r 628 with h628 | h628
  · exact block_603_627 r hlo (Nat.lt_succ_iff.mp h628) h0
  rcases Nat.lt_or_ge r 653 with h653 | h653
  · exact block_628_652 r h628 (Nat.lt_succ_iff.mp h653) h0
  rcases Nat.lt_or_ge r 678 with h678 | h678
  · exact block_653_677 r h653 (Nat.lt_succ_iff.mp h678) h0
  rcases Nat.lt_or_ge r 703 with h703 | h703
  · exact block_678_702 r h678 (Nat.lt_succ_iff.mp h703) h0
  rcases Nat.lt_or_ge r 728 with h728 | h728
  · exact block_703_727 r h703 (Nat.lt_succ_iff.mp h728) h0
  exact block_728_752 r h728 hN h0

def H1 : Prop := ∀ r : ℕ, 602 < r → r ≤ 752 → Nat.Prime r → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2

def H2 : Prop := ∀ r : ℕ, 752 < r → Nat.Prime r → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2

theorem H1_holds : H1 := by
  intro r hlo hhi h0
  have hl : 603 ≤ r := by omega
  exact of_range r hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a387959_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 r hlo a0
  by_cases hle : r ≤ 752
  · exact h1 r hlo hle a0
  · exact h2 r (by omega) a0

end OMA.R_oeis_a387959_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
