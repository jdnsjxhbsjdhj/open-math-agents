import OMAReductions.R_oeis_a387947_R3_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a387947.R3.H2.R1.H2.R1.H2.R1 at m = 800 (cases in [651, 800]). -/

namespace OMA.R_oeis_a387947_R3_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_651 (ho : Odd 651) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 651 ∧ 651 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 651 ∧ 651 ∣ a * (2 * b + a) :=
  ⟨9, 321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 (ho : Odd 652) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 652 ∧ 652 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 652 ∧ 652 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_653 (ho : Odd 653) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 653 ∧ 653 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 653 ∧ 653 ∣ a * (2 * b + a) :=
  ⟨7, 323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 (ho : Odd 654) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 654 ∧ 654 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 654 ∧ 654 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_655 (ho : Odd 655) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 655 ∧ 655 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 655 ∧ 655 ∣ a * (2 * b + a) :=
  ⟨3, 326, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 (ho : Odd 656) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 656 ∧ 656 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 656 ∧ 656 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_657 (ho : Odd 657) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 657 ∧ 657 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 657 ∧ 657 ∣ a * (2 * b + a) :=
  ⟨9, 105, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 (ho : Odd 658) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 658 ∧ 658 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 658 ∧ 658 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_659 (ho : Odd 659) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 659 ∧ 659 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 659 ∧ 659 ∣ a * (2 * b + a) :=
  ⟨1, 329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 (ho : Odd 660) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 660 ∧ 660 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 660 ∧ 660 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_661 (ho : Odd 661) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 661 ∧ 661 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 661 ∧ 661 ∣ a * (2 * b + a) :=
  ⟨15, 323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 (ho : Odd 662) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 662 ∧ 662 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 662 ∧ 662 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_663 (ho : Odd 663) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 663 ∧ 663 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 663 ∧ 663 ∣ a * (2 * b + a) :=
  ⟨3, 551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 (ho : Odd 664) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 664 ∧ 664 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 664 ∧ 664 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_665 (ho : Odd 665) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 665 ∧ 665 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 665 ∧ 665 ∣ a * (2 * b + a) :=
  ⟨7, 44, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 (ho : Odd 666) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 666 ∧ 666 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 666 ∧ 666 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_667 (ho : Odd 667) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 667 ∧ 667 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 667 ∧ 667 ∣ a * (2 * b + a) :=
  ⟨9, 329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_668 (ho : Odd 668) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 668 ∧ 668 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 668 ∧ 668 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_669 (ho : Odd 669) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 669 ∧ 669 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 669 ∧ 669 ∣ a * (2 * b + a) :=
  ⟨27, 98, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 (ho : Odd 670) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 670 ∧ 670 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 670 ∧ 670 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_671 (ho : Odd 671) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 671 ∧ 671 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 671 ∧ 671 ∣ a * (2 * b + a) :=
  ⟨11, 330, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 (ho : Odd 672) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 672 ∧ 672 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 672 ∧ 672 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_673 (ho : Odd 673) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 673 ∧ 673 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 673 ∧ 673 ∣ a * (2 * b + a) :=
  ⟨27, 323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 (ho : Odd 674) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 674 ∧ 674 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 674 ∧ 674 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_675 (ho : Odd 675) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 675 ∧ 675 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 675 ∧ 675 ∣ a * (2 * b + a) :=
  ⟨3, 111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_676 (ho : Odd 676) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 676 ∧ 676 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 676 ∧ 676 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_677 (ho : Odd 677) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 677 ∧ 677 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 677 ∧ 677 ∣ a * (2 * b + a) :=
  ⟨5, 336, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 (ho : Odd 678) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 678 ∧ 678 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 678 ∧ 678 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_679 (ho : Odd 679) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 679 ∧ 679 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 679 ∧ 679 ∣ a * (2 * b + a) :=
  ⟨3, 338, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_680 (ho : Odd 680) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 680 ∧ 680 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 680 ∧ 680 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_681 (ho : Odd 681) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 681 ∧ 681 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 681 ∧ 681 ∣ a * (2 * b + a) :=
  ⟨6, 224, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 (ho : Odd 682) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 682 ∧ 682 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 682 ∧ 682 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_683 (ho : Odd 683) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 683 ∧ 683 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 683 ∧ 683 ∣ a * (2 * b + a) :=
  ⟨7, 338, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 (ho : Odd 684) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 684 ∧ 684 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 684 ∧ 684 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_685 (ho : Odd 685) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 685 ∧ 685 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 685 ∧ 685 ∣ a * (2 * b + a) :=
  ⟨25, 56, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_686 (ho : Odd 686) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 686 ∧ 686 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 686 ∧ 686 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_687 (ho : Odd 687) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 687 ∧ 687 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 687 ∧ 687 ∣ a * (2 * b + a) :=
  ⟨3, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_688 (ho : Odd 688) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 688 ∧ 688 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 688 ∧ 688 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_689 (ho : Odd 689) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 689 ∧ 689 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 689 ∧ 689 ∣ a * (2 * b + a) :=
  ⟨13, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 (ho : Odd 690) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 690 ∧ 690 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 690 ∧ 690 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_691 (ho : Odd 691) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 691 ∧ 691 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 691 ∧ 691 ∣ a * (2 * b + a) :=
  ⟨9, 341, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 (ho : Odd 692) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 692 ∧ 692 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 692 ∧ 692 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_693 (ho : Odd 693) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 693 ∧ 693 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 693 ∧ 693 ∣ a * (2 * b + a) :=
  ⟨9, 111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_694 (ho : Odd 694) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 694 ∧ 694 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 694 ∧ 694 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_695 (ho : Odd 695) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 695 ∧ 695 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 695 ∧ 695 ∣ a * (2 * b + a) :=
  ⟨5, 345, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_696 (ho : Odd 696) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 696 ∧ 696 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 696 ∧ 696 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_697 (ho : Odd 697) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 697 ∧ 697 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 697 ∧ 697 ∣ a * (2 * b + a) :=
  ⟨21, 338, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 (ho : Odd 698) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 698 ∧ 698 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 698 ∧ 698 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_699 (ho : Odd 699) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 699 ∧ 699 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 699 ∧ 699 ∣ a * (2 * b + a) :=
  ⟨9, 345, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_700 (ho : Odd 700) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 700 ∧ 700 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 700 ∧ 700 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_701 (ho : Odd 701) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 701 ∧ 701 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 701 ∧ 701 ∣ a * (2 * b + a) :=
  ⟨25, 338, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 (ho : Odd 702) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 702 ∧ 702 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 702 ∧ 702 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_703 (ho : Odd 703) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 703 ∧ 703 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 703 ∧ 703 ∣ a * (2 * b + a) :=
  ⟨38, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_704 (ho : Odd 704) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 704 ∧ 704 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 704 ∧ 704 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_705 (ho : Odd 705) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 705 ∧ 705 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 705 ∧ 705 ∣ a * (2 * b + a) :=
  ⟨3, 116, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_706 (ho : Odd 706) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 706 ∧ 706 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 706 ∧ 706 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_707 (ho : Odd 707) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 707 ∧ 707 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 707 ∧ 707 ∣ a * (2 * b + a) :=
  ⟨7, 653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_708 (ho : Odd 708) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 708 ∧ 708 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 708 ∧ 708 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_709 (ho : Odd 709) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 709 ∧ 709 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 709 ∧ 709 ∣ a * (2 * b + a) :=
  ⟨9, 350, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_710 (ho : Odd 710) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 710 ∧ 710 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 710 ∧ 710 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_711 (ho : Odd 711) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 711 ∧ 711 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 711 ∧ 711 ∣ a * (2 * b + a) :=
  ⟨9, 35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_712 (ho : Odd 712) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 712 ∧ 712 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 712 ∧ 712 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_713 (ho : Odd 713) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 713 ∧ 713 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 713 ∧ 713 ∣ a * (2 * b + a) :=
  ⟨5, 354, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_714 (ho : Odd 714) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 714 ∧ 714 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 714 ∧ 714 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_715 (ho : Odd 715) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 715 ∧ 715 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 715 ∧ 715 ∣ a * (2 * b + a) :=
  ⟨5, 69, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_716 (ho : Odd 716) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 716 ∧ 716 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 716 ∧ 716 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_717 (ho : Odd 717) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 717 ∧ 717 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 717 ∧ 717 ∣ a * (2 * b + a) :=
  ⟨9, 354, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_718 (ho : Odd 718) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 718 ∧ 718 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 718 ∧ 718 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_719 (ho : Odd 719) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 719 ∧ 719 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 719 ∧ 719 ∣ a * (2 * b + a) :=
  ⟨19, 350, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 (ho : Odd 720) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 720 ∧ 720 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 720 ∧ 720 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_721 (ho : Odd 721) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 721 ∧ 721 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 721 ∧ 721 ∣ a * (2 * b + a) :=
  ⟨7, 254, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_722 (ho : Odd 722) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 722 ∧ 722 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 722 ∧ 722 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_723 (ho : Odd 723) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 723 ∧ 723 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 723 ∧ 723 ∣ a * (2 * b + a) :=
  ⟨9, 116, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_724 (ho : Odd 724) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 724 ∧ 724 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 724 ∧ 724 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_725 (ho : Odd 725) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 725 ∧ 725 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 725 ∧ 725 ∣ a * (2 * b + a) :=
  ⟨7, 359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_726 (ho : Odd 726) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 726 ∧ 726 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 726 ∧ 726 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_727 (ho : Odd 727) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 727 ∧ 727 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 727 ∧ 727 ∣ a * (2 * b + a) :=
  ⟨45, 341, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_728 (ho : Odd 728) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 728 ∧ 728 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 728 ∧ 728 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_729 (ho : Odd 729) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 729 ∧ 729 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 729 ∧ 729 ∣ a * (2 * b + a) :=
  ⟨3, 363, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_730 (ho : Odd 730) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 730 ∧ 730 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 730 ∧ 730 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_731 (ho : Odd 731) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 731 ∧ 731 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 731 ∧ 731 ∣ a * (2 * b + a) :=
  ⟨17, 99, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_732 (ho : Odd 732) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 732 ∧ 732 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 732 ∧ 732 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_733 (ho : Odd 733) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 733 ∧ 733 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 733 ∧ 733 ∣ a * (2 * b + a) :=
  ⟨75, 329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 (ho : Odd 734) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 734 ∧ 734 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 734 ∧ 734 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_735 (ho : Odd 735) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 735 ∧ 735 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 735 ∧ 735 ∣ a * (2 * b + a) :=
  ⟨3, 366, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_736 (ho : Odd 736) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 736 ∧ 736 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 736 ∧ 736 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_737 (ho : Odd 737) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 737 ∧ 737 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 737 ∧ 737 ∣ a * (2 * b + a) :=
  ⟨5, 366, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_738 (ho : Odd 738) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 738 ∧ 738 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 738 ∧ 738 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_739 (ho : Odd 739) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 739 ∧ 739 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 739 ∧ 739 ∣ a * (2 * b + a) :=
  ⟨21, 359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 (ho : Odd 740) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 740 ∧ 740 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 740 ∧ 740 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_741 (ho : Odd 741) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 741 ∧ 741 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 741 ∧ 741 ∣ a * (2 * b + a) :=
  ⟨9, 119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_742 (ho : Odd 742) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 742 ∧ 742 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 742 ∧ 742 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_743 (ho : Odd 743) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 743 ∧ 743 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 743 ∧ 743 ∣ a * (2 * b + a) :=
  ⟨17, 363, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 (ho : Odd 744) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 744 ∧ 744 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 744 ∧ 744 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_745 (ho : Odd 745) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 745 ∧ 745 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 745 ∧ 745 ∣ a * (2 * b + a) :=
  ⟨5, 519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_746 (ho : Odd 746) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 746 ∧ 746 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 746 ∧ 746 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_747 (ho : Odd 747) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 747 ∧ 747 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 747 ∧ 747 ∣ a * (2 * b + a) :=
  ⟨9, 369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_748 (ho : Odd 748) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 748 ∧ 748 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 748 ∧ 748 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_749 (ho : Odd 749) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 749 ∧ 749 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 749 ∧ 749 ∣ a * (2 * b + a) :=
  ⟨7, 371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_750 (ho : Odd 750) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 750 ∧ 750 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 750 ∧ 750 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_751 (ho : Odd 751) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 751 ∧ 751 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 751 ∧ 751 ∣ a * (2 * b + a) :=
  ⟨9, 371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_752 (ho : Odd 752) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 752 ∧ 752 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 752 ∧ 752 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_753 (ho : Odd 753) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 753 ∧ 753 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 753 ∧ 753 ∣ a * (2 * b + a) :=
  ⟨3, 375, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_754 (ho : Odd 754) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 754 ∧ 754 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 754 ∧ 754 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_755 (ho : Odd 755) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 755 ∧ 755 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 755 ∧ 755 ∣ a * (2 * b + a) :=
  ⟨5, 375, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_756 (ho : Odd 756) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 756 ∧ 756 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 756 ∧ 756 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_757 (ho : Odd 757) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 757 ∧ 757 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 757 ∧ 757 ∣ a * (2 * b + a) :=
  ⟨15, 371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_758 (ho : Odd 758) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 758 ∧ 758 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 758 ∧ 758 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_759 (ho : Odd 759) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 759 ∧ 759 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 759 ∧ 759 ∣ a * (2 * b + a) :=
  ⟨3, 125, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_760 (ho : Odd 760) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 760 ∧ 760 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 760 ∧ 760 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_761 (ho : Odd 761) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 761 ∧ 761 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 761 ∧ 761 ∣ a * (2 * b + a) :=
  ⟨11, 375, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 (ho : Odd 762) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 762 ∧ 762 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 762 ∧ 762 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_763 (ho : Odd 763) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 763 ∧ 763 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 763 ∧ 763 ∣ a * (2 * b + a) :=
  ⟨14, 429, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_764 (ho : Odd 764) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 764 ∧ 764 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 764 ∧ 764 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_765 (ho : Odd 765) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 765 ∧ 765 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 765 ∧ 765 ∣ a * (2 * b + a) :=
  ⟨12, 249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_766 (ho : Odd 766) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 766 ∧ 766 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 766 ∧ 766 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_767 (ho : Odd 767) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 767 ∧ 767 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 767 ∧ 767 ∣ a * (2 * b + a) :=
  ⟨13, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_768 (ho : Odd 768) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 768 ∧ 768 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 768 ∧ 768 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_769 (ho : Odd 769) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 769 ∧ 769 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 769 ∧ 769 ∣ a * (2 * b + a) :=
  ⟨27, 371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_770 (ho : Odd 770) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 770 ∧ 770 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 770 ∧ 770 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_771 (ho : Odd 771) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 771 ∧ 771 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 771 ∧ 771 ∣ a * (2 * b + a) :=
  ⟨3, 641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_772 (ho : Odd 772) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 772 ∧ 772 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 772 ∧ 772 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_773 (ho : Odd 773) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 773 ∧ 773 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 773 ∧ 773 ∣ a * (2 * b + a) :=
  ⟨13, 380, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_774 (ho : Odd 774) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 774 ∧ 774 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 774 ∧ 774 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_775 (ho : Odd 775) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 775 ∧ 775 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 775 ∧ 775 ∣ a * (2 * b + a) :=
  ⟨20, 300, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_776 (ho : Odd 776) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 776 ∧ 776 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 776 ∧ 776 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_777 (ho : Odd 777) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 777 ∧ 777 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 777 ∧ 777 ∣ a * (2 * b + a) :=
  ⟨3, 128, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_778 (ho : Odd 778) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 778 ∧ 778 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 778 ∧ 778 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_779 (ho : Odd 779) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 779 ∧ 779 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 779 ∧ 779 ∣ a * (2 * b + a) :=
  ⟨7, 386, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_780 (ho : Odd 780) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 780 ∧ 780 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 780 ∧ 780 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_781 (ho : Odd 781) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 781 ∧ 781 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 781 ∧ 781 ∣ a * (2 * b + a) :=
  ⟨11, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_782 (ho : Odd 782) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 782 ∧ 782 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 782 ∧ 782 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_783 (ho : Odd 783) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 783 ∧ 783 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 783 ∧ 783 ∣ a * (2 * b + a) :=
  ⟨6, 519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_784 (ho : Odd 784) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 784 ∧ 784 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 784 ∧ 784 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_785 (ho : Odd 785) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 785 ∧ 785 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 785 ∧ 785 ∣ a * (2 * b + a) :=
  ⟨15, 228, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_786 (ho : Odd 786) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 786 ∧ 786 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 786 ∧ 786 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_787 (ho : Odd 787) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 787 ∧ 787 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 787 ∧ 787 ∣ a * (2 * b + a) :=
  ⟨69, 359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_788 (ho : Odd 788) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 788 ∧ 788 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 788 ∧ 788 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_789 (ho : Odd 789) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 789 ∧ 789 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 789 ∧ 789 ∣ a * (2 * b + a) :=
  ⟨21, 384, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_790 (ho : Odd 790) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 790 ∧ 790 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 790 ∧ 790 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_791 (ho : Odd 791) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 791 ∧ 791 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 791 ∧ 791 ∣ a * (2 * b + a) :=
  ⟨5, 393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_792 (ho : Odd 792) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 792 ∧ 792 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 792 ∧ 792 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_793 (ho : Odd 793) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 793 ∧ 793 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 793 ∧ 793 ∣ a * (2 * b + a) :=
  ⟨26, 48, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_794 (ho : Odd 794) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 794 ∧ 794 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 794 ∧ 794 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_795 (ho : Odd 795) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 795 ∧ 795 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 795 ∧ 795 ∣ a * (2 * b + a) :=
  ⟨3, 131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_796 (ho : Odd 796) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 796 ∧ 796 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 796 ∧ 796 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_797 (ho : Odd 797) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 797 ∧ 797 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 797 ∧ 797 ∣ a * (2 * b + a) :=
  ⟨11, 393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_798 (ho : Odd 798) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 798 ∧ 798 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 798 ∧ 798 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_799 (ho : Odd 799) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 799 ∧ 799 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 799 ∧ 799 ∣ a * (2 * b + a) :=
  ⟨17, 156, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_800 (ho : Odd 800) (_hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 800 ∧ 800 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 800 ∧ 800 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega

private theorem block_651_675 (m : ℕ) (hlo : 651 ≤ m) (hhi : m ≤ 675) (h0 : Odd m) (h1 : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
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
private theorem block_676_700 (m : ℕ) (hlo : 676 ≤ m) (hhi : m ≤ 700) (h0 : Odd m) (h1 : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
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
private theorem block_701_725 (m : ℕ) (hlo : 701 ≤ m) (hhi : m ≤ 725) (h0 : Odd m) (h1 : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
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
private theorem block_726_750 (m : ℕ) (hlo : 726 ≤ m) (hhi : m ≤ 750) (h0 : Odd m) (h1 : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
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
private theorem block_751_775 (m : ℕ) (hlo : 751 ≤ m) (hhi : m ≤ 775) (h0 : Odd m) (h1 : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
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
private theorem block_776_800 (m : ℕ) (hlo : 776 ≤ m) (hhi : m ≤ 800) (h0 : Odd m) (h1 : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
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

private theorem of_range (m : ℕ) (hlo : 651 ≤ m) (hN : m ≤ 800) (h0 : Odd m) (h1 : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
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

def H1 : Prop := ∀ m : ℕ, 650 < m → m ≤ 800 → Odd m → (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) → ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a)

def H2 : Prop := ∀ m : ℕ, 800 < m → Odd m → (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) → ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a)

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1
  have hl : 651 ≤ m := by omega
  exact of_range m hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a387947_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0 a1
  by_cases hle : m ≤ 800
  · exact h1 m hlo hle a0 a1
  · exact h2 m (by omega) a0 a1

end OMA.R_oeis_a387947_R3_H2_R1_H2_R1_H2_R1_H2_R1
