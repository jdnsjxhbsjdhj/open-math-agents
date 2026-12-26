import OMAReductions.R_oeis_a387947_R3_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a387947.R3.H1.R1.H2.R1.H2.R1 at m = 800 (cases in [651, 800]). -/

namespace OMA.R_oeis_a387947_R3_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_651 (ho : Odd 651) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 651 ∧ 651 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 651 ∧ 651 ∣ a * (2 * b + a) :=
  ⟨21, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 (ho : Odd 652) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 652 ∧ 652 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 652 ∧ 652 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_653 (ho : Odd 653) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 653 ∧ 653 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 653 ∧ 653 ∣ a * (2 * b + a) :=
  absurd ⟨653, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_654 (ho : Odd 654) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 654 ∧ 654 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 654 ∧ 654 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_655 (ho : Odd 655) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 655 ∧ 655 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 655 ∧ 655 ∣ a * (2 * b + a) :=
  ⟨5, 63, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 (ho : Odd 656) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 656 ∧ 656 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 656 ∧ 656 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_657 (ho : Odd 657) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 657 ∧ 657 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 657 ∧ 657 ∣ a * (2 * b + a) :=
  ⟨9, 105, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 (ho : Odd 658) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 658 ∧ 658 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 658 ∧ 658 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_659 (ho : Odd 659) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 659 ∧ 659 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 659 ∧ 659 ∣ a * (2 * b + a) :=
  absurd ⟨659, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_660 (ho : Odd 660) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 660 ∧ 660 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 660 ∧ 660 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_661 (ho : Odd 661) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 661 ∧ 661 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 661 ∧ 661 ∣ a * (2 * b + a) :=
  absurd ⟨661, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_662 (ho : Odd 662) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 662 ∧ 662 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 662 ∧ 662 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_663 (ho : Odd 663) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 663 ∧ 663 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 663 ∧ 663 ∣ a * (2 * b + a) :=
  ⟨24, 209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 (ho : Odd 664) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 664 ∧ 664 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 664 ∧ 664 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_665 (ho : Odd 665) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 665 ∧ 665 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 665 ∧ 665 ∣ a * (2 * b + a) :=
  ⟨7, 44, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 (ho : Odd 666) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 666 ∧ 666 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 666 ∧ 666 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_667 (ho : Odd 667) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 667 ∧ 667 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 667 ∧ 667 ∣ a * (2 * b + a) :=
  ⟨23, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_668 (ho : Odd 668) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 668 ∧ 668 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 668 ∧ 668 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_669 (ho : Odd 669) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 669 ∧ 669 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 669 ∧ 669 ∣ a * (2 * b + a) :=
  ⟨27, 98, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 (ho : Odd 670) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 670 ∧ 670 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 670 ∧ 670 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_671 (ho : Odd 671) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 671 ∧ 671 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 671 ∧ 671 ∣ a * (2 * b + a) :=
  ⟨44, 39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 (ho : Odd 672) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 672 ∧ 672 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 672 ∧ 672 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_673 (ho : Odd 673) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 673 ∧ 673 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 673 ∧ 673 ∣ a * (2 * b + a) :=
  absurd ⟨673, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_674 (ho : Odd 674) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 674 ∧ 674 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 674 ∧ 674 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_675 (ho : Odd 675) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 675 ∧ 675 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 675 ∧ 675 ∣ a * (2 * b + a) :=
  ⟨3, 111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_676 (ho : Odd 676) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 676 ∧ 676 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 676 ∧ 676 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_677 (ho : Odd 677) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 677 ∧ 677 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 677 ∧ 677 ∣ a * (2 * b + a) :=
  absurd ⟨677, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_678 (ho : Odd 678) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 678 ∧ 678 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 678 ∧ 678 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_679 (ho : Odd 679) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 679 ∧ 679 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 679 ∧ 679 ∣ a * (2 * b + a) :=
  ⟨21, 135, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_680 (ho : Odd 680) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 680 ∧ 680 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 680 ∧ 680 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_681 (ho : Odd 681) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 681 ∧ 681 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 681 ∧ 681 ∣ a * (2 * b + a) :=
  absurd ⟨227, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_682 (ho : Odd 682) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 682 ∧ 682 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 682 ∧ 682 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_683 (ho : Odd 683) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 683 ∧ 683 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 683 ∧ 683 ∣ a * (2 * b + a) :=
  absurd ⟨683, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_684 (ho : Odd 684) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 684 ∧ 684 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 684 ∧ 684 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_685 (ho : Odd 685) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 685 ∧ 685 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 685 ∧ 685 ∣ a * (2 * b + a) :=
  absurd ⟨137, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_686 (ho : Odd 686) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 686 ∧ 686 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 686 ∧ 686 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_687 (ho : Odd 687) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 687 ∧ 687 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 687 ∧ 687 ∣ a * (2 * b + a) :=
  ⟨3, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_688 (ho : Odd 688) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 688 ∧ 688 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 688 ∧ 688 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_689 (ho : Odd 689) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 689 ∧ 689 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 689 ∧ 689 ∣ a * (2 * b + a) :=
  ⟨13, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 (ho : Odd 690) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 690 ∧ 690 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 690 ∧ 690 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_691 (ho : Odd 691) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 691 ∧ 691 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 691 ∧ 691 ∣ a * (2 * b + a) :=
  absurd ⟨691, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_692 (ho : Odd 692) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 692 ∧ 692 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 692 ∧ 692 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_693 (ho : Odd 693) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 693 ∧ 693 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 693 ∧ 693 ∣ a * (2 * b + a) :=
  ⟨9, 111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_694 (ho : Odd 694) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 694 ∧ 694 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 694 ∧ 694 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_695 (ho : Odd 695) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 695 ∧ 695 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 695 ∧ 695 ∣ a * (2 * b + a) :=
  ⟨45, 186, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_696 (ho : Odd 696) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 696 ∧ 696 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 696 ∧ 696 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_697 (ho : Odd 697) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 697 ∧ 697 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 697 ∧ 697 ∣ a * (2 * b + a) :=
  ⟨34, 65, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 (ho : Odd 698) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 698 ∧ 698 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 698 ∧ 698 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_699 (ho : Odd 699) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 699 ∧ 699 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 699 ∧ 699 ∣ a * (2 * b + a) :=
  absurd ⟨233, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_700 (ho : Odd 700) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 700 ∧ 700 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 700 ∧ 700 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_701 (ho : Odd 701) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 701 ∧ 701 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 701 ∧ 701 ∣ a * (2 * b + a) :=
  absurd ⟨701, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_702 (ho : Odd 702) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 702 ∧ 702 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 702 ∧ 702 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_703 (ho : Odd 703) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 703 ∧ 703 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 703 ∧ 703 ∣ a * (2 * b + a) :=
  ⟨38, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_704 (ho : Odd 704) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 704 ∧ 704 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 704 ∧ 704 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_705 (ho : Odd 705) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 705 ∧ 705 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 705 ∧ 705 ∣ a * (2 * b + a) :=
  absurd ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_706 (ho : Odd 706) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 706 ∧ 706 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 706 ∧ 706 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_707 (ho : Odd 707) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 707 ∧ 707 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 707 ∧ 707 ∣ a * (2 * b + a) :=
  ⟨35, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_708 (ho : Odd 708) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 708 ∧ 708 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 708 ∧ 708 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_709 (ho : Odd 709) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 709 ∧ 709 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 709 ∧ 709 ∣ a * (2 * b + a) :=
  absurd ⟨709, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_710 (ho : Odd 710) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 710 ∧ 710 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 710 ∧ 710 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_711 (ho : Odd 711) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 711 ∧ 711 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 711 ∧ 711 ∣ a * (2 * b + a) :=
  ⟨9, 35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_712 (ho : Odd 712) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 712 ∧ 712 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 712 ∧ 712 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_713 (ho : Odd 713) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 713 ∧ 713 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 713 ∧ 713 ∣ a * (2 * b + a) :=
  ⟨31, 65, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_714 (ho : Odd 714) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 714 ∧ 714 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 714 ∧ 714 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_715 (ho : Odd 715) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 715 ∧ 715 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 715 ∧ 715 ∣ a * (2 * b + a) :=
  ⟨5, 69, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_716 (ho : Odd 716) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 716 ∧ 716 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 716 ∧ 716 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_717 (ho : Odd 717) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 717 ∧ 717 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 717 ∧ 717 ∣ a * (2 * b + a) :=
  absurd ⟨239, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_718 (ho : Odd 718) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 718 ∧ 718 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 718 ∧ 718 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_719 (ho : Odd 719) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 719 ∧ 719 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 719 ∧ 719 ∣ a * (2 * b + a) :=
  absurd ⟨719, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_720 (ho : Odd 720) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 720 ∧ 720 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 720 ∧ 720 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_721 (ho : Odd 721) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 721 ∧ 721 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 721 ∧ 721 ∣ a * (2 * b + a) :=
  ⟨7, 254, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_722 (ho : Odd 722) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 722 ∧ 722 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 722 ∧ 722 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_723 (ho : Odd 723) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 723 ∧ 723 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 723 ∧ 723 ∣ a * (2 * b + a) :=
  ⟨9, 116, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_724 (ho : Odd 724) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 724 ∧ 724 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 724 ∧ 724 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_725 (ho : Odd 725) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 725 ∧ 725 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 725 ∧ 725 ∣ a * (2 * b + a) :=
  ⟨20, 135, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_726 (ho : Odd 726) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 726 ∧ 726 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 726 ∧ 726 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_727 (ho : Odd 727) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 727 ∧ 727 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 727 ∧ 727 ∣ a * (2 * b + a) :=
  absurd ⟨727, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_728 (ho : Odd 728) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 728 ∧ 728 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 728 ∧ 728 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_729 (ho : Odd 729) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 729 ∧ 729 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 729 ∧ 729 ∣ a * (2 * b + a) :=
  ⟨27, 54, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_730 (ho : Odd 730) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 730 ∧ 730 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 730 ∧ 730 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_731 (ho : Odd 731) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 731 ∧ 731 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 731 ∧ 731 ∣ a * (2 * b + a) :=
  ⟨17, 99, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_732 (ho : Odd 732) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 732 ∧ 732 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 732 ∧ 732 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_733 (ho : Odd 733) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 733 ∧ 733 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 733 ∧ 733 ∣ a * (2 * b + a) :=
  absurd ⟨733, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_734 (ho : Odd 734) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 734 ∧ 734 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 734 ∧ 734 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_735 (ho : Odd 735) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 735 ∧ 735 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 735 ∧ 735 ∣ a * (2 * b + a) :=
  ⟨12, 239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_736 (ho : Odd 736) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 736 ∧ 736 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 736 ∧ 736 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_737 (ho : Odd 737) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 737 ∧ 737 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 737 ∧ 737 ∣ a * (2 * b + a) :=
  ⟨22, 56, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_738 (ho : Odd 738) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 738 ∧ 738 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 738 ∧ 738 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_739 (ho : Odd 739) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 739 ∧ 739 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 739 ∧ 739 ∣ a * (2 * b + a) :=
  absurd ⟨739, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_740 (ho : Odd 740) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 740 ∧ 740 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 740 ∧ 740 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_741 (ho : Odd 741) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 741 ∧ 741 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 741 ∧ 741 ∣ a * (2 * b + a) :=
  ⟨9, 119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_742 (ho : Odd 742) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 742 ∧ 742 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 742 ∧ 742 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_743 (ho : Odd 743) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 743 ∧ 743 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 743 ∧ 743 ∣ a * (2 * b + a) :=
  absurd ⟨743, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_744 (ho : Odd 744) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 744 ∧ 744 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 744 ∧ 744 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_745 (ho : Odd 745) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 745 ∧ 745 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 745 ∧ 745 ∣ a * (2 * b + a) :=
  ⟨10, 293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_746 (ho : Odd 746) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 746 ∧ 746 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 746 ∧ 746 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_747 (ho : Odd 747) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 747 ∧ 747 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 747 ∧ 747 ∣ a * (2 * b + a) :=
  absurd ⟨83, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_748 (ho : Odd 748) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 748 ∧ 748 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 748 ∧ 748 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_749 (ho : Odd 749) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 749 ∧ 749 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 749 ∧ 749 ∣ a * (2 * b + a) :=
  absurd ⟨107, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_750 (ho : Odd 750) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 750 ∧ 750 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 750 ∧ 750 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_751 (ho : Odd 751) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 751 ∧ 751 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 751 ∧ 751 ∣ a * (2 * b + a) :=
  absurd ⟨751, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_752 (ho : Odd 752) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 752 ∧ 752 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 752 ∧ 752 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_753 (ho : Odd 753) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 753 ∧ 753 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 753 ∧ 753 ∣ a * (2 * b + a) :=
  absurd ⟨251, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_754 (ho : Odd 754) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 754 ∧ 754 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 754 ∧ 754 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_755 (ho : Odd 755) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 755 ∧ 755 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 755 ∧ 755 ∣ a * (2 * b + a) :=
  ⟨10, 146, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_756 (ho : Odd 756) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 756 ∧ 756 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 756 ∧ 756 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_757 (ho : Odd 757) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 757 ∧ 757 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 757 ∧ 757 ∣ a * (2 * b + a) :=
  absurd ⟨757, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_758 (ho : Odd 758) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 758 ∧ 758 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 758 ∧ 758 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_759 (ho : Odd 759) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 759 ∧ 759 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 759 ∧ 759 ∣ a * (2 * b + a) :=
  ⟨3, 125, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_760 (ho : Odd 760) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 760 ∧ 760 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 760 ∧ 760 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_761 (ho : Odd 761) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 761 ∧ 761 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 761 ∧ 761 ∣ a * (2 * b + a) :=
  absurd ⟨761, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_762 (ho : Odd 762) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 762 ∧ 762 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 762 ∧ 762 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_763 (ho : Odd 763) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 763 ∧ 763 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 763 ∧ 763 ∣ a * (2 * b + a) :=
  ⟨21, 44, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_764 (ho : Odd 764) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 764 ∧ 764 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 764 ∧ 764 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_765 (ho : Odd 765) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 765 ∧ 765 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 765 ∧ 765 ∣ a * (2 * b + a) :=
  ⟨12, 249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_766 (ho : Odd 766) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 766 ∧ 766 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 766 ∧ 766 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_767 (ho : Odd 767) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 767 ∧ 767 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 767 ∧ 767 ∣ a * (2 * b + a) :=
  ⟨13, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_768 (ho : Odd 768) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 768 ∧ 768 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 768 ∧ 768 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_769 (ho : Odd 769) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 769 ∧ 769 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 769 ∧ 769 ∣ a * (2 * b + a) :=
  absurd ⟨769, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_770 (ho : Odd 770) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 770 ∧ 770 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 770 ∧ 770 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_771 (ho : Odd 771) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 771 ∧ 771 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 771 ∧ 771 ∣ a * (2 * b + a) :=
  absurd ⟨257, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_772 (ho : Odd 772) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 772 ∧ 772 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 772 ∧ 772 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_773 (ho : Odd 773) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 773 ∧ 773 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 773 ∧ 773 ∣ a * (2 * b + a) :=
  absurd ⟨773, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_774 (ho : Odd 774) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 774 ∧ 774 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 774 ∧ 774 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_775 (ho : Odd 775) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 775 ∧ 775 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 775 ∧ 775 ∣ a * (2 * b + a) :=
  ⟨20, 300, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_776 (ho : Odd 776) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 776 ∧ 776 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 776 ∧ 776 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_777 (ho : Odd 777) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 777 ∧ 777 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 777 ∧ 777 ∣ a * (2 * b + a) :=
  ⟨3, 128, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_778 (ho : Odd 778) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 778 ∧ 778 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 778 ∧ 778 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_779 (ho : Odd 779) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 779 ∧ 779 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 779 ∧ 779 ∣ a * (2 * b + a) :=
  ⟨19, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_780 (ho : Odd 780) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 780 ∧ 780 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 780 ∧ 780 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_781 (ho : Odd 781) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 781 ∧ 781 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 781 ∧ 781 ∣ a * (2 * b + a) :=
  ⟨11, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_782 (ho : Odd 782) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 782 ∧ 782 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 782 ∧ 782 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_783 (ho : Odd 783) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 783 ∧ 783 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 783 ∧ 783 ∣ a * (2 * b + a) :=
  absurd ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_784 (ho : Odd 784) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 784 ∧ 784 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 784 ∧ 784 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_785 (ho : Odd 785) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 785 ∧ 785 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 785 ∧ 785 ∣ a * (2 * b + a) :=
  absurd ⟨157, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_786 (ho : Odd 786) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 786 ∧ 786 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 786 ∧ 786 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_787 (ho : Odd 787) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 787 ∧ 787 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 787 ∧ 787 ∣ a * (2 * b + a) :=
  absurd ⟨787, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_788 (ho : Odd 788) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 788 ∧ 788 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 788 ∧ 788 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_789 (ho : Odd 789) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 789 ∧ 789 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 789 ∧ 789 ∣ a * (2 * b + a) :=
  absurd ⟨263, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_790 (ho : Odd 790) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 790 ∧ 790 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 790 ∧ 790 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_791 (ho : Odd 791) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 791 ∧ 791 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 791 ∧ 791 ∣ a * (2 * b + a) :=
  ⟨14, 219, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_792 (ho : Odd 792) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 792 ∧ 792 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 792 ∧ 792 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_793 (ho : Odd 793) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 793 ∧ 793 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 793 ∧ 793 ∣ a * (2 * b + a) :=
  ⟨26, 48, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_794 (ho : Odd 794) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 794 ∧ 794 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 794 ∧ 794 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_795 (ho : Odd 795) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 795 ∧ 795 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 795 ∧ 795 ∣ a * (2 * b + a) :=
  ⟨3, 131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_796 (ho : Odd 796) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 796 ∧ 796 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 796 ∧ 796 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_797 (ho : Odd 797) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 797 ∧ 797 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 797 ∧ 797 ∣ a * (2 * b + a) :=
  absurd ⟨797, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_798 (ho : Odd 798) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 798 ∧ 798 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 798 ∧ 798 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_799 (ho : Odd 799) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 799 ∧ 799 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 799 ∧ 799 ∣ a * (2 * b + a) :=
  ⟨17, 156, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_800 (ho : Odd 800) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 800 ∧ 800 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 800 ∧ 800 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega

private theorem block_651_675 (m : ℕ) (hlo : 651 ≤ m) (hhi : m ≤ 675) (h0 : Odd m) (h1 : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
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
  · exact exists_671 h0 h1
  · exact exists_672 h0 h1
  · exact exists_673 h0 h1
  · exact exists_674 h0 h1
  · exact exists_675 h0 h1
private theorem block_676_700 (m : ℕ) (hlo : 676 ≤ m) (hhi : m ≤ 700) (h0 : Odd m) (h1 : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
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
  · exact exists_696 h0 h1
  · exact exists_697 h0 h1
  · exact exists_698 h0 h1
  · exact exists_699 h0 h1
  · exact exists_700 h0 h1
private theorem block_701_725 (m : ℕ) (hlo : 701 ≤ m) (hhi : m ≤ 725) (h0 : Odd m) (h1 : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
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
  · exact exists_721 h0 h1
  · exact exists_722 h0 h1
  · exact exists_723 h0 h1
  · exact exists_724 h0 h1
  · exact exists_725 h0 h1
private theorem block_726_750 (m : ℕ) (hlo : 726 ≤ m) (hhi : m ≤ 750) (h0 : Odd m) (h1 : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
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
  · exact exists_746 h0 h1
  · exact exists_747 h0 h1
  · exact exists_748 h0 h1
  · exact exists_749 h0 h1
  · exact exists_750 h0 h1
private theorem block_751_775 (m : ℕ) (hlo : 751 ≤ m) (hhi : m ≤ 775) (h0 : Odd m) (h1 : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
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
  · exact exists_771 h0 h1
  · exact exists_772 h0 h1
  · exact exists_773 h0 h1
  · exact exists_774 h0 h1
  · exact exists_775 h0 h1
private theorem block_776_800 (m : ℕ) (hlo : 776 ≤ m) (hhi : m ≤ 800) (h0 : Odd m) (h1 : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_776 h0 h1
  · exact exists_777 h0 h1
  · exact exists_778 h0 h1
  · exact exists_779 h0 h1
  · exact exists_780 h0 h1
  · exact exists_781 h0 h1
  · exact exists_782 h0 h1
  · exact exists_783 h0 h1
  · exact exists_784 h0 h1
  · exact exists_785 h0 h1
  · exact exists_786 h0 h1
  · exact exists_787 h0 h1
  · exact exists_788 h0 h1
  · exact exists_789 h0 h1
  · exact exists_790 h0 h1
  · exact exists_791 h0 h1
  · exact exists_792 h0 h1
  · exact exists_793 h0 h1
  · exact exists_794 h0 h1
  · exact exists_795 h0 h1
  · exact exists_796 h0 h1
  · exact exists_797 h0 h1
  · exact exists_798 h0 h1
  · exact exists_799 h0 h1
  · exact exists_800 h0 h1

private theorem of_range (m : ℕ) (hlo : 651 ≤ m) (hN : m ≤ 800) (h0 : Odd m) (h1 : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  rcases Nat.lt_or_ge m 676 with h676 | h676
  · exact block_651_675 m hlo (Nat.lt_succ_iff.mp h676) h0 h1
  rcases Nat.lt_or_ge m 701 with h701 | h701
  · exact block_676_700 m h676 (Nat.lt_succ_iff.mp h701) h0 h1
  rcases Nat.lt_or_ge m 726 with h726 | h726
  · exact block_701_725 m h701 (Nat.lt_succ_iff.mp h726) h0 h1
  rcases Nat.lt_or_ge m 751 with h751 | h751
  · exact block_726_750 m h726 (Nat.lt_succ_iff.mp h751) h0 h1
  rcases Nat.lt_or_ge m 776 with h776 | h776
  · exact block_751_775 m h751 (Nat.lt_succ_iff.mp h776) h0 h1
  exact block_776_800 m h776 hN h0 h1

def H1 : Prop := ∀ m : ℕ, 650 < m → m ≤ 800 → Odd m → (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) → ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a)

def H2 : Prop := ∀ m : ℕ, 800 < m → Odd m → (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) → ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a)

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1
  have hl : 651 ≤ m := by omega
  exact of_range m hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a387947_R3_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0 a1
  by_cases hle : m ≤ 800
  · exact h1 m hlo hle a0 a1
  · exact h2 m (by omega) a0 a1

end OMA.R_oeis_a387947_R3_H1_R1_H2_R1_H2_R1_H2_R1
