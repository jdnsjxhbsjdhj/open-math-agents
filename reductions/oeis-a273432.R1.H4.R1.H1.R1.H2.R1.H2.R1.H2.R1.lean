import OMAReductions.R_oeis_a273432_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a273432.R1.H4.R1.H1.R1.H2.R1.H2.R1 at b = 855 (cases in [706, 855]). -/

namespace OMA.R_oeis_a273432_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1

private theorem ex_0_706 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 706 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 90, 40, by decide, by decide, by decide⟩
private theorem ex_0_707 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 707 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 39, 70, by decide, by decide, by decide⟩
private theorem ex_0_708 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 708 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 77, 52, by decide, by decide, by decide⟩
private theorem ex_0_709 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 709 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 101, 24, by decide, by decide, by decide⟩
private theorem ex_0_710 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 710 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 99, 28, by decide, by decide, by decide⟩
private theorem ex_0_711 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 711 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 99, 28, by decide, by decide, by decide⟩
private theorem ex_0_712 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 712 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 40, 70, by decide, by decide, by decide⟩
private theorem ex_0_713 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 713 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 105, 14, by decide, by decide, by decide⟩
private theorem ex_0_714 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 714 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 94, 36, by decide, by decide, by decide⟩
private theorem ex_0_715 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 715 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 89, 42, by decide, by decide, by decide⟩
private theorem ex_0_716 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 716 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 104, 18, by decide, by decide, by decide⟩
private theorem ex_0_717 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 717 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 23, 74, by decide, by decide, by decide⟩
private theorem ex_0_718 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 718 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 83, 48, by decide, by decide, by decide⟩
private theorem ex_0_719 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 719 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 83, 48, by decide, by decide, by decide⟩
private theorem ex_0_720 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 720 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 24, 74, by decide, by decide, by decide⟩
private theorem ex_0_721 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 721 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 69, 58, by decide, by decide, by decide⟩
private theorem ex_0_722 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 722 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 3, 76, by decide, by decide, by decide⟩
private theorem ex_0_723 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 723 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 5, 76, by decide, by decide, by decide⟩
private theorem ex_0_724 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 724 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 35, 72, by decide, by decide, by decide⟩
private theorem ex_0_725 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 725 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 76, 54, by decide, by decide, by decide⟩
private theorem ex_0_726 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 726 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 104, 18, by decide, by decide, by decide⟩
private theorem ex_0_727 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 727 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 76, 54, by decide, by decide, by decide⟩
private theorem ex_0_728 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 728 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 63, 62, by decide, by decide, by decide⟩
private theorem ex_0_729 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 729 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 11, 76, by decide, by decide, by decide⟩
private theorem ex_0_730 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 730 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 67, 60, by decide, by decide, by decide⟩
private theorem ex_0_731 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 731 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 67, 60, by decide, by decide, by decide⟩
private theorem ex_0_732 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 732 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 13, 76, by decide, by decide, by decide⟩
private theorem ex_0_733 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 733 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 37, 72, by decide, by decide, by decide⟩
private theorem ex_0_734 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 734 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 14, 76, by decide, by decide, by decide⟩
private theorem ex_0_735 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 735 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 71, 58, by decide, by decide, by decide⟩
private theorem ex_0_736 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 736 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 64, 62, by decide, by decide, by decide⟩
private theorem ex_0_737 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 737 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 87, 46, by decide, by decide, by decide⟩
private theorem ex_0_738 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 738 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 38, 72, by decide, by decide, by decide⟩
private theorem ex_0_739 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 739 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 85, 48, by decide, by decide, by decide⟩
private theorem ex_0_740 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 740 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 51, 68, by decide, by decide, by decide⟩
private theorem ex_0_741 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 741 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 108, 10, by decide, by decide, by decide⟩
private theorem ex_0_742 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 742 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 109, 0, by decide, by decide, by decide⟩
private theorem ex_0_743 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 743 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 75, 56, by decide, by decide, by decide⟩
private theorem ex_0_744 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 744 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 19, 76, by decide, by decide, by decide⟩
private theorem ex_0_745 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 745 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 19, 76, by decide, by decide, by decide⟩
private theorem ex_0_746 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 746 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 72, 58, by decide, by decide, by decide⟩
private theorem ex_0_747 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 747 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 57, 66, by decide, by decide, by decide⟩
private theorem ex_0_748 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 748 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 32, 74, by decide, by decide, by decide⟩
private theorem ex_0_749 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 749 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 21, 76, by decide, by decide, by decide⟩
private theorem ex_0_750 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 750 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 47, 70, by decide, by decide, by decide⟩
private theorem ex_0_751 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 751 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 47, 70, by decide, by decide, by decide⟩
private theorem ex_0_752 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 752 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 33, 74, by decide, by decide, by decide⟩
private theorem ex_0_753 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 753 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 53, 68, by decide, by decide, by decide⟩
private theorem ex_0_754 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 754 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 79, 54, by decide, by decide, by decide⟩
private theorem ex_0_755 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 755 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 79, 54, by decide, by decide, by decide⟩
private theorem ex_0_756 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 756 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 48, 70, by decide, by decide, by decide⟩
private theorem ex_0_757 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 757 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 22, 76, by decide, by decide, by decide⟩
private theorem ex_0_758 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 758 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 42, 72, by decide, by decide, by decide⟩
private theorem ex_0_759 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 759 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 89, 46, by decide, by decide, by decide⟩
private theorem ex_0_760 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 760 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 1, 78, by decide, by decide, by decide⟩
private theorem ex_0_761 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 761 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 4, 78, by decide, by decide, by decide⟩
private theorem ex_0_762 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 762 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 49, 70, by decide, by decide, by decide⟩
private theorem ex_0_763 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 763 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 7, 78, by decide, by decide, by decide⟩
private theorem ex_0_764 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 764 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 8, 78, by decide, by decide, by decide⟩
private theorem ex_0_765 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 765 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 9, 78, by decide, by decide, by decide⟩
private theorem ex_0_766 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 766 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 9, 78, by decide, by decide, by decide⟩
private theorem ex_0_767 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 767 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 27, 76, by decide, by decide, by decide⟩
private theorem ex_0_768 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 768 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 83, 52, by decide, by decide, by decide⟩
private theorem ex_0_769 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 769 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 12, 78, by decide, by decide, by decide⟩
private theorem ex_0_770 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 770 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 111, 2, by decide, by decide, by decide⟩
private theorem ex_0_771 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 771 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 111, 2, by decide, by decide, by decide⟩
private theorem ex_0_772 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 772 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 78, 56, by decide, by decide, by decide⟩
private theorem ex_0_773 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 773 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 105, 26, by decide, by decide, by decide⟩
private theorem ex_0_774 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 774 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 15, 78, by decide, by decide, by decide⟩
private theorem ex_0_775 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 775 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 103, 30, by decide, by decide, by decide⟩
private theorem ex_0_776 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 776 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 16, 78, by decide, by decide, by decide⟩
private theorem ex_0_777 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 777 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 78, 56, by decide, by decide, by decide⟩
private theorem ex_0_778 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 778 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 17, 78, by decide, by decide, by decide⟩
private theorem ex_0_779 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 779 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 39, 74, by decide, by decide, by decide⟩
private theorem ex_0_780 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 780 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 46, 72, by decide, by decide, by decide⟩
private theorem ex_0_781 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 781 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 52, 70, by decide, by decide, by decide⟩
private theorem ex_0_782 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 782 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 93, 44, by decide, by decide, by decide⟩
private theorem ex_0_783 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 783 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 93, 44, by decide, by decide, by decide⟩
private theorem ex_0_784 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 784 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 95, 42, by decide, by decide, by decide⟩
private theorem ex_0_785 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 785 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 87, 50, by decide, by decide, by decide⟩
private theorem ex_0_786 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 786 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 87, 50, by decide, by decide, by decide⟩
private theorem ex_0_787 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 787 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 107, 24, by decide, by decide, by decide⟩
private theorem ex_0_788 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 788 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 104, 30, by decide, by decide, by decide⟩
private theorem ex_0_789 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 789 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 41, 74, by decide, by decide, by decide⟩
private theorem ex_0_790 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 790 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 41, 74, by decide, by decide, by decide⟩
private theorem ex_0_791 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 791 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 108, 22, by decide, by decide, by decide⟩
private theorem ex_0_792 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 792 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 63, 66, by decide, by decide, by decide⟩
private theorem ex_0_793 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 793 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 23, 78, by decide, by decide, by decide⟩
private theorem ex_0_794 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 794 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 111, 14, by decide, by decide, by decide⟩
private theorem ex_0_795 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 795 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 59, 68, by decide, by decide, by decide⟩
private theorem ex_0_796 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 796 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 24, 78, by decide, by decide, by decide⟩
private theorem ex_0_797 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 797 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 74, 60, by decide, by decide, by decide⟩
private theorem ex_0_798 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 798 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 35, 76, by decide, by decide, by decide⟩
private theorem ex_0_799 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 799 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 25, 78, by decide, by decide, by decide⟩
private theorem ex_0_800 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 800 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 3, 80, by decide, by decide, by decide⟩
private theorem ex_0_801 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 801 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 5, 80, by decide, by decide, by decide⟩
private theorem ex_0_802 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 802 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 113, 6, by decide, by decide, by decide⟩
private theorem ex_0_803 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 803 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 113, 6, by decide, by decide, by decide⟩
private theorem ex_0_804 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 804 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 72, 62, by decide, by decide, by decide⟩
private theorem ex_0_805 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 805 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 91, 48, by decide, by decide, by decide⟩
private theorem ex_0_806 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 806 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 10, 80, by decide, by decide, by decide⟩
private theorem ex_0_807 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 807 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 11, 80, by decide, by decide, by decide⟩
private theorem ex_0_808 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 808 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 65, 66, by decide, by decide, by decide⟩
private theorem ex_0_809 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 809 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 69, 64, by decide, by decide, by decide⟩
private theorem ex_0_810 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 810 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 13, 80, by decide, by decide, by decide⟩
private theorem ex_0_811 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 811 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 13, 80, by decide, by decide, by decide⟩
private theorem ex_0_812 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 812 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 99, 40, by decide, by decide, by decide⟩
private theorem ex_0_813 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 813 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 73, 62, by decide, by decide, by decide⟩
private theorem ex_0_814 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 814 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 109, 24, by decide, by decide, by decide⟩
private theorem ex_0_815 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 815 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 57, 70, by decide, by decide, by decide⟩
private theorem ex_0_816 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 816 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 57, 70, by decide, by decide, by decide⟩
private theorem ex_0_817 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 817 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 15, 80, by decide, by decide, by decide⟩
private theorem ex_0_818 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 818 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 62, 68, by decide, by decide, by decide⟩
private theorem ex_0_819 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 819 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 85, 54, by decide, by decide, by decide⟩
private theorem ex_0_820 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 820 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 31, 78, by decide, by decide, by decide⟩
private theorem ex_0_821 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 821 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 31, 78, by decide, by decide, by decide⟩
private theorem ex_0_822 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 822 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 19, 80, by decide, by decide, by decide⟩
private theorem ex_0_823 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 823 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 53, 72, by decide, by decide, by decide⟩
private theorem ex_0_824 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 824 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 32, 78, by decide, by decide, by decide⟩
private theorem ex_0_825 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 825 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 18, 80, by decide, by decide, by decide⟩
private theorem ex_0_826 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 826 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 115, 0, by decide, by decide, by decide⟩
private theorem ex_0_827 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 827 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 21, 80, by decide, by decide, by decide⟩
private theorem ex_0_828 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 828 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 33, 78, by decide, by decide, by decide⟩
private theorem ex_0_829 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 829 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 33, 78, by decide, by decide, by decide⟩
private theorem ex_0_830 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 830 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 81, 58, by decide, by decide, by decide⟩
private theorem ex_0_831 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 831 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 81, 58, by decide, by decide, by decide⟩
private theorem ex_0_832 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 832 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 42, 76, by decide, by decide, by decide⟩
private theorem ex_0_833 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 833 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 105, 34, by decide, by decide, by decide⟩
private theorem ex_0_834 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 834 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 49, 74, by decide, by decide, by decide⟩
private theorem ex_0_835 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 835 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 49, 74, by decide, by decide, by decide⟩
private theorem ex_0_836 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 836 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 23, 80, by decide, by decide, by decide⟩
private theorem ex_0_837 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 837 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 43, 76, by decide, by decide, by decide⟩
private theorem ex_0_838 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 838 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 113, 18, by decide, by decide, by decide⟩
private theorem ex_0_839 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 839 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 113, 18, by decide, by decide, by decide⟩
private theorem ex_0_840 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 840 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 1, 82, by decide, by decide, by decide⟩
private theorem ex_0_841 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 841 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 4, 82, by decide, by decide, by decide⟩
private theorem ex_0_842 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 842 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 26, 80, by decide, by decide, by decide⟩
private theorem ex_0_843 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 843 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 7, 82, by decide, by decide, by decide⟩
private theorem ex_0_844 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 844 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 115, 12, by decide, by decide, by decide⟩
private theorem ex_0_845 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 845 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 9, 82, by decide, by decide, by decide⟩
private theorem ex_0_846 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 846 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 9, 82, by decide, by decide, by decide⟩
private theorem ex_0_847 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 847 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 100, 42, by decide, by decide, by decide⟩
private theorem ex_0_848 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 848 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 45, 76, by decide, by decide, by decide⟩
private theorem ex_0_849 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 849 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 12, 82, by decide, by decide, by decide⟩
private theorem ex_0_850 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 850 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 66, 68, by decide, by decide, by decide⟩
private theorem ex_0_851 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 851 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 12, 82, by decide, by decide, by decide⟩
private theorem ex_0_852 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 852 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 29, 80, by decide, by decide, by decide⟩
private theorem ex_0_853 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 853 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 52, 74, by decide, by decide, by decide⟩
private theorem ex_0_854 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 854 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 15, 82, by decide, by decide, by decide⟩
private theorem ex_0_855 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 855 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 39, 78, by decide, by decide, by decide⟩

private theorem blk_0_706_730 (b : ℕ) (hlo : 706 ≤ b) (hhi : b ≤ 730) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_706
  · exact ex_0_707
  · exact ex_0_708
  · exact ex_0_709
  · exact ex_0_710
  · exact ex_0_711
  · exact ex_0_712
  · exact ex_0_713
  · exact ex_0_714
  · exact ex_0_715
  · exact ex_0_716
  · exact ex_0_717
  · exact ex_0_718
  · exact ex_0_719
  · exact ex_0_720
  · exact ex_0_721
  · exact ex_0_722
  · exact ex_0_723
  · exact ex_0_724
  · exact ex_0_725
  · exact ex_0_726
  · exact ex_0_727
  · exact ex_0_728
  · exact ex_0_729
  · exact ex_0_730
private theorem blk_0_731_755 (b : ℕ) (hlo : 731 ≤ b) (hhi : b ≤ 755) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_731
  · exact ex_0_732
  · exact ex_0_733
  · exact ex_0_734
  · exact ex_0_735
  · exact ex_0_736
  · exact ex_0_737
  · exact ex_0_738
  · exact ex_0_739
  · exact ex_0_740
  · exact ex_0_741
  · exact ex_0_742
  · exact ex_0_743
  · exact ex_0_744
  · exact ex_0_745
  · exact ex_0_746
  · exact ex_0_747
  · exact ex_0_748
  · exact ex_0_749
  · exact ex_0_750
  · exact ex_0_751
  · exact ex_0_752
  · exact ex_0_753
  · exact ex_0_754
  · exact ex_0_755
private theorem blk_0_756_780 (b : ℕ) (hlo : 756 ≤ b) (hhi : b ≤ 780) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_756
  · exact ex_0_757
  · exact ex_0_758
  · exact ex_0_759
  · exact ex_0_760
  · exact ex_0_761
  · exact ex_0_762
  · exact ex_0_763
  · exact ex_0_764
  · exact ex_0_765
  · exact ex_0_766
  · exact ex_0_767
  · exact ex_0_768
  · exact ex_0_769
  · exact ex_0_770
  · exact ex_0_771
  · exact ex_0_772
  · exact ex_0_773
  · exact ex_0_774
  · exact ex_0_775
  · exact ex_0_776
  · exact ex_0_777
  · exact ex_0_778
  · exact ex_0_779
  · exact ex_0_780
private theorem blk_0_781_805 (b : ℕ) (hlo : 781 ≤ b) (hhi : b ≤ 805) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_781
  · exact ex_0_782
  · exact ex_0_783
  · exact ex_0_784
  · exact ex_0_785
  · exact ex_0_786
  · exact ex_0_787
  · exact ex_0_788
  · exact ex_0_789
  · exact ex_0_790
  · exact ex_0_791
  · exact ex_0_792
  · exact ex_0_793
  · exact ex_0_794
  · exact ex_0_795
  · exact ex_0_796
  · exact ex_0_797
  · exact ex_0_798
  · exact ex_0_799
  · exact ex_0_800
  · exact ex_0_801
  · exact ex_0_802
  · exact ex_0_803
  · exact ex_0_804
  · exact ex_0_805
private theorem blk_0_806_830 (b : ℕ) (hlo : 806 ≤ b) (hhi : b ≤ 830) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_806
  · exact ex_0_807
  · exact ex_0_808
  · exact ex_0_809
  · exact ex_0_810
  · exact ex_0_811
  · exact ex_0_812
  · exact ex_0_813
  · exact ex_0_814
  · exact ex_0_815
  · exact ex_0_816
  · exact ex_0_817
  · exact ex_0_818
  · exact ex_0_819
  · exact ex_0_820
  · exact ex_0_821
  · exact ex_0_822
  · exact ex_0_823
  · exact ex_0_824
  · exact ex_0_825
  · exact ex_0_826
  · exact ex_0_827
  · exact ex_0_828
  · exact ex_0_829
  · exact ex_0_830
private theorem blk_0_831_855 (b : ℕ) (hlo : 831 ≤ b) (hhi : b ≤ 855) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_831
  · exact ex_0_832
  · exact ex_0_833
  · exact ex_0_834
  · exact ex_0_835
  · exact ex_0_836
  · exact ex_0_837
  · exact ex_0_838
  · exact ex_0_839
  · exact ex_0_840
  · exact ex_0_841
  · exact ex_0_842
  · exact ex_0_843
  · exact ex_0_844
  · exact ex_0_845
  · exact ex_0_846
  · exact ex_0_847
  · exact ex_0_848
  · exact ex_0_849
  · exact ex_0_850
  · exact ex_0_851
  · exact ex_0_852
  · exact ex_0_853
  · exact ex_0_854
  · exact ex_0_855

private theorem rng_0 (b : ℕ) (hlo : 706 ≤ b) (hN : b ≤ 855) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  rcases Nat.lt_or_ge b 731 with h731 | h731
  · exact blk_0_706_730 b hlo (Nat.lt_succ_iff.mp h731)
  rcases Nat.lt_or_ge b 756 with h756 | h756
  · exact blk_0_731_755 b h731 (Nat.lt_succ_iff.mp h756)
  rcases Nat.lt_or_ge b 781 with h781 | h781
  · exact blk_0_756_780 b h756 (Nat.lt_succ_iff.mp h781)
  rcases Nat.lt_or_ge b 806 with h806 | h806
  · exact blk_0_781_805 b h781 (Nat.lt_succ_iff.mp h806)
  rcases Nat.lt_or_ge b 831 with h831 | h831
  · exact blk_0_806_830 b h806 (Nat.lt_succ_iff.mp h831)
  exact blk_0_831_855 b h831 hN

private theorem ex_1_706 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 706 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 130, 119, by decide, by decide, by decide⟩
private theorem ex_1_707 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 707 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 94, 135, by decide, by decide, by decide⟩
private theorem ex_1_708 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 708 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 210, 25, by decide, by decide, by decide⟩
private theorem ex_1_709 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 709 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 58, 145, by decide, by decide, by decide⟩
private theorem ex_1_710 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 710 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 206, 39, by decide, by decide, by decide⟩
private theorem ex_1_711 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 711 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 76, 141, by decide, by decide, by decide⟩
private theorem ex_1_712 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 712 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 2, 151, by decide, by decide, by decide⟩
private theorem ex_1_713 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 713 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 8, 151, by decide, by decide, by decide⟩
private theorem ex_1_714 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 714 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 10, 151, by decide, by decide, by decide⟩
private theorem ex_1_715 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 715 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 14, 151, by decide, by decide, by decide⟩
private theorem ex_1_716 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 716 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 16, 151, by decide, by decide, by decide⟩
private theorem ex_1_717 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 717 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 18, 151, by decide, by decide, by decide⟩
private theorem ex_1_718 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 718 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 108, 131, by decide, by decide, by decide⟩
private theorem ex_1_719 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 719 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 98, 135, by decide, by decide, by decide⟩
private theorem ex_1_720 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 720 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 174, 89, by decide, by decide, by decide⟩
private theorem ex_1_721 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 721 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 118, 127, by decide, by decide, by decide⟩
private theorem ex_1_722 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 722 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 182, 81, by decide, by decide, by decide⟩
private theorem ex_1_723 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 723 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 208, 39, by decide, by decide, by decide⟩
private theorem ex_1_724 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 724 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 74, 143, by decide, by decide, by decide⟩
private theorem ex_1_725 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 725 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 66, 145, by decide, by decide, by decide⟩
private theorem ex_1_726 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 726 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 30, 151, by decide, by decide, by decide⟩
private theorem ex_1_727 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 727 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 66, 145, by decide, by decide, by decide⟩
private theorem ex_1_728 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 728 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 32, 151, by decide, by decide, by decide⟩
private theorem ex_1_729 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 729 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨40, 80, 141, by decide, by decide, by decide⟩
private theorem ex_1_730 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 730 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 34, 151, by decide, by decide, by decide⟩
private theorem ex_1_731 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 731 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 2, 153, by decide, by decide, by decide⟩
private theorem ex_1_732 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 732 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 8, 153, by decide, by decide, by decide⟩
private theorem ex_1_733 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 733 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 70, 145, by decide, by decide, by decide⟩
private theorem ex_1_734 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 734 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 14, 153, by decide, by decide, by decide⟩
private theorem ex_1_735 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 735 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 186, 79, by decide, by decide, by decide⟩
private theorem ex_1_736 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 736 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 18, 153, by decide, by decide, by decide⟩
private theorem ex_1_737 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 737 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 118, 129, by decide, by decide, by decide⟩
private theorem ex_1_738 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 738 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 104, 135, by decide, by decide, by decide⟩
private theorem ex_1_739 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 739 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 22, 153, by decide, by decide, by decide⟩
private theorem ex_1_740 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 740 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 24, 153, by decide, by decide, by decide⟩
private theorem ex_1_741 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 741 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 162, 103, by decide, by decide, by decide⟩
private theorem ex_1_742 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 742 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 74, 145, by decide, by decide, by decide⟩
private theorem ex_1_743 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 743 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 88, 141, by decide, by decide, by decide⟩
private theorem ex_1_744 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 744 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 198, 65, by decide, by decide, by decide⟩
private theorem ex_1_745 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 745 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 30, 153, by decide, by decide, by decide⟩
private theorem ex_1_746 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 746 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 116, 131, by decide, by decide, by decide⟩
private theorem ex_1_747 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 747 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 32, 153, by decide, by decide, by decide⟩
private theorem ex_1_748 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 748 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 48, 151, by decide, by decide, by decide⟩
private theorem ex_1_749 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 749 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 34, 153, by decide, by decide, by decide⟩
private theorem ex_1_750 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 750 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 150, 113, by decide, by decide, by decide⟩
private theorem ex_1_751 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 751 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 50, 151, by decide, by decide, by decide⟩
private theorem ex_1_752 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 752 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 122, 129, by decide, by decide, by decide⟩
private theorem ex_1_753 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 753 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 92, 141, by decide, by decide, by decide⟩
private theorem ex_1_754 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 754 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 86, 143, by decide, by decide, by decide⟩
private theorem ex_1_755 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 755 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 154, 111, by decide, by decide, by decide⟩
private theorem ex_1_756 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 756 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 40, 153, by decide, by decide, by decide⟩
private theorem ex_1_757 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 757 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 142, 119, by decide, by decide, by decide⟩
private theorem ex_1_758 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 758 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 110, 135, by decide, by decide, by decide⟩
private theorem ex_1_759 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 759 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 42, 153, by decide, by decide, by decide⟩
private theorem ex_1_760 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 760 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 132, 125, by decide, by decide, by decide⟩
private theorem ex_1_761 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 761 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 202, 63, by decide, by decide, by decide⟩
private theorem ex_1_762 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 762 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 82, 145, by decide, by decide, by decide⟩
private theorem ex_1_763 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 763 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 214, 39, by decide, by decide, by decide⟩
private theorem ex_1_764 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 764 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 46, 153, by decide, by decide, by decide⟩
private theorem ex_1_765 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 765 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 90, 143, by decide, by decide, by decide⟩
private theorem ex_1_766 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 766 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 144, 119, by decide, by decide, by decide⟩
private theorem ex_1_767 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 767 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 48, 153, by decide, by decide, by decide⟩
private theorem ex_1_768 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 768 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 172, 99, by decide, by decide, by decide⟩
private theorem ex_1_769 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 769 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 154, 113, by decide, by decide, by decide⟩
private theorem ex_1_770 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 770 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 50, 153, by decide, by decide, by decide⟩
private theorem ex_1_771 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 771 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 222, 7, by decide, by decide, by decide⟩
private theorem ex_1_772 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 772 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 62, 151, by decide, by decide, by decide⟩
private theorem ex_1_773 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 773 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨40, 96, 141, by decide, by decide, by decide⟩
private theorem ex_1_774 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 774 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨28, 208, 55, by decide, by decide, by decide⟩
private theorem ex_1_775 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 775 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 110, 137, by decide, by decide, by decide⟩
private theorem ex_1_776 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 776 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 218, 33, by decide, by decide, by decide⟩
private theorem ex_1_777 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 777 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 100, 141, by decide, by decide, by decide⟩
private theorem ex_1_778 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 778 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 136, 125, by decide, by decide, by decide⟩
private theorem ex_1_779 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 779 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 198, 73, by decide, by decide, by decide⟩
private theorem ex_1_780 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 780 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 66, 151, by decide, by decide, by decide⟩
private theorem ex_1_781 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 781 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 144, 121, by decide, by decide, by decide⟩
private theorem ex_1_782 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 782 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 28, 157, by decide, by decide, by decide⟩
private theorem ex_1_783 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 783 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 90, 145, by decide, by decide, by decide⟩
private theorem ex_1_784 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 784 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 134, 127, by decide, by decide, by decide⟩
private theorem ex_1_785 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 785 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 84, 147, by decide, by decide, by decide⟩
private theorem ex_1_786 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 786 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 222, 23, by decide, by decide, by decide⟩
private theorem ex_1_787 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 787 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 118, 135, by decide, by decide, by decide⟩
private theorem ex_1_788 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 788 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 186, 89, by decide, by decide, by decide⟩
private theorem ex_1_789 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 789 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 114, 137, by decide, by decide, by decide⟩
private theorem ex_1_790 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 790 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 6, 159, by decide, by decide, by decide⟩
private theorem ex_1_791 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 791 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 10, 159, by decide, by decide, by decide⟩
private theorem ex_1_792 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 792 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 192, 83, by decide, by decide, by decide⟩
private theorem ex_1_793 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 793 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 72, 151, by decide, by decide, by decide⟩
private theorem ex_1_794 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 794 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 120, 135, by decide, by decide, by decide⟩
private theorem ex_1_795 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 795 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 64, 153, by decide, by decide, by decide⟩
private theorem ex_1_796 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 796 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 170, 105, by decide, by decide, by decide⟩
private theorem ex_1_797 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 797 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 22, 159, by decide, by decide, by decide⟩
private theorem ex_1_798 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 798 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 74, 151, by decide, by decide, by decide⟩
private theorem ex_1_799 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 799 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 66, 153, by decide, by decide, by decide⟩
private theorem ex_1_800 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 800 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 26, 159, by decide, by decide, by decide⟩
private theorem ex_1_801 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 801 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 102, 143, by decide, by decide, by decide⟩
private theorem ex_1_802 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 802 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 122, 135, by decide, by decide, by decide⟩
private theorem ex_1_803 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 803 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 108, 141, by decide, by decide, by decide⟩
private theorem ex_1_804 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 804 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 174, 103, by decide, by decide, by decide⟩
private theorem ex_1_805 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 805 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 226, 15, by decide, by decide, by decide⟩
private theorem ex_1_806 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 806 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 164, 111, by decide, by decide, by decide⟩
private theorem ex_1_807 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 807 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 78, 151, by decide, by decide, by decide⟩
private theorem ex_1_808 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 808 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 132, 131, by decide, by decide, by decide⟩
private theorem ex_1_809 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 809 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 150, 121, by decide, by decide, by decide⟩
private theorem ex_1_810 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 810 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 6, 161, by decide, by decide, by decide⟩
private theorem ex_1_811 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 811 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 10, 161, by decide, by decide, by decide⟩
private theorem ex_1_812 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 812 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 38, 159, by decide, by decide, by decide⟩
private theorem ex_1_813 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 813 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 14, 161, by decide, by decide, by decide⟩
private theorem ex_1_814 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 814 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 106, 143, by decide, by decide, by decide⟩
private theorem ex_1_815 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 815 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 166, 111, by decide, by decide, by decide⟩
private theorem ex_1_816 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 816 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨28, 52, 157, by decide, by decide, by decide⟩
private theorem ex_1_817 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 817 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 22, 161, by decide, by decide, by decide⟩
private theorem ex_1_818 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 818 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 152, 121, by decide, by decide, by decide⟩
private theorem ex_1_819 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 819 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 102, 145, by decide, by decide, by decide⟩
private theorem ex_1_820 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 820 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 26, 161, by decide, by decide, by decide⟩
private theorem ex_1_821 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 821 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 210, 65, by decide, by decide, by decide⟩
private theorem ex_1_822 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 822 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 186, 95, by decide, by decide, by decide⟩
private theorem ex_1_823 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 823 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 192, 89, by decide, by decide, by decide⟩
private theorem ex_1_824 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 824 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 194, 87, by decide, by decide, by decide⟩
private theorem ex_1_825 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 825 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 128, 135, by decide, by decide, by decide⟩
private theorem ex_1_826 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 826 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 78, 153, by decide, by decide, by decide⟩
private theorem ex_1_827 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 827 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 140, 129, by decide, by decide, by decide⟩
private theorem ex_1_828 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 828 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 176, 105, by decide, by decide, by decide⟩
private theorem ex_1_829 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 829 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 166, 113, by decide, by decide, by decide⟩
private theorem ex_1_830 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 830 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 4, 163, by decide, by decide, by decide⟩
private theorem ex_1_831 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 831 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 80, 153, by decide, by decide, by decide⟩
private theorem ex_1_832 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 832 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 38, 161, by decide, by decide, by decide⟩
private theorem ex_1_833 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 833 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 130, 135, by decide, by decide, by decide⟩
private theorem ex_1_834 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 834 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 126, 137, by decide, by decide, by decide⟩
private theorem ex_1_835 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 835 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 54, 159, by decide, by decide, by decide⟩
private theorem ex_1_836 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 836 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 82, 153, by decide, by decide, by decide⟩
private theorem ex_1_837 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 837 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 42, 161, by decide, by decide, by decide⟩
private theorem ex_1_838 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 838 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 228, 29, by decide, by decide, by decide⟩
private theorem ex_1_839 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 839 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 178, 105, by decide, by decide, by decide⟩
private theorem ex_1_840 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 840 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 24, 163, by decide, by decide, by decide⟩
private theorem ex_1_841 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 841 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 44, 161, by decide, by decide, by decide⟩
private theorem ex_1_842 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 842 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 58, 159, by decide, by decide, by decide⟩
private theorem ex_1_843 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 843 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 232, 9, by decide, by decide, by decide⟩
private theorem ex_1_844 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 844 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 218, 57, by decide, by decide, by decide⟩
private theorem ex_1_845 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 845 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 226, 39, by decide, by decide, by decide⟩
private theorem ex_1_846 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 846 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 210, 71, by decide, by decide, by decide⟩
private theorem ex_1_847 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 847 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 158, 121, by decide, by decide, by decide⟩
private theorem ex_1_848 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 848 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 172, 111, by decide, by decide, by decide⟩
private theorem ex_1_849 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 849 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 50, 161, by decide, by decide, by decide⟩
private theorem ex_1_850 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 850 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 94, 151, by decide, by decide, by decide⟩
private theorem ex_1_851 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 851 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 50, 161, by decide, by decide, by decide⟩
private theorem ex_1_852 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 852 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 162, 119, by decide, by decide, by decide⟩
private theorem ex_1_853 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 853 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 146, 129, by decide, by decide, by decide⟩
private theorem ex_1_854 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 854 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨28, 36, 163, by decide, by decide, by decide⟩
private theorem ex_1_855 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 855 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 54, 161, by decide, by decide, by decide⟩

private theorem blk_1_706_730 (b : ℕ) (hlo : 706 ≤ b) (hhi : b ≤ 730) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_706
  · exact ex_1_707
  · exact ex_1_708
  · exact ex_1_709
  · exact ex_1_710
  · exact ex_1_711
  · exact ex_1_712
  · exact ex_1_713
  · exact ex_1_714
  · exact ex_1_715
  · exact ex_1_716
  · exact ex_1_717
  · exact ex_1_718
  · exact ex_1_719
  · exact ex_1_720
  · exact ex_1_721
  · exact ex_1_722
  · exact ex_1_723
  · exact ex_1_724
  · exact ex_1_725
  · exact ex_1_726
  · exact ex_1_727
  · exact ex_1_728
  · exact ex_1_729
  · exact ex_1_730
private theorem blk_1_731_755 (b : ℕ) (hlo : 731 ≤ b) (hhi : b ≤ 755) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_731
  · exact ex_1_732
  · exact ex_1_733
  · exact ex_1_734
  · exact ex_1_735
  · exact ex_1_736
  · exact ex_1_737
  · exact ex_1_738
  · exact ex_1_739
  · exact ex_1_740
  · exact ex_1_741
  · exact ex_1_742
  · exact ex_1_743
  · exact ex_1_744
  · exact ex_1_745
  · exact ex_1_746
  · exact ex_1_747
  · exact ex_1_748
  · exact ex_1_749
  · exact ex_1_750
  · exact ex_1_751
  · exact ex_1_752
  · exact ex_1_753
  · exact ex_1_754
  · exact ex_1_755
private theorem blk_1_756_780 (b : ℕ) (hlo : 756 ≤ b) (hhi : b ≤ 780) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_756
  · exact ex_1_757
  · exact ex_1_758
  · exact ex_1_759
  · exact ex_1_760
  · exact ex_1_761
  · exact ex_1_762
  · exact ex_1_763
  · exact ex_1_764
  · exact ex_1_765
  · exact ex_1_766
  · exact ex_1_767
  · exact ex_1_768
  · exact ex_1_769
  · exact ex_1_770
  · exact ex_1_771
  · exact ex_1_772
  · exact ex_1_773
  · exact ex_1_774
  · exact ex_1_775
  · exact ex_1_776
  · exact ex_1_777
  · exact ex_1_778
  · exact ex_1_779
  · exact ex_1_780
private theorem blk_1_781_805 (b : ℕ) (hlo : 781 ≤ b) (hhi : b ≤ 805) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_781
  · exact ex_1_782
  · exact ex_1_783
  · exact ex_1_784
  · exact ex_1_785
  · exact ex_1_786
  · exact ex_1_787
  · exact ex_1_788
  · exact ex_1_789
  · exact ex_1_790
  · exact ex_1_791
  · exact ex_1_792
  · exact ex_1_793
  · exact ex_1_794
  · exact ex_1_795
  · exact ex_1_796
  · exact ex_1_797
  · exact ex_1_798
  · exact ex_1_799
  · exact ex_1_800
  · exact ex_1_801
  · exact ex_1_802
  · exact ex_1_803
  · exact ex_1_804
  · exact ex_1_805
private theorem blk_1_806_830 (b : ℕ) (hlo : 806 ≤ b) (hhi : b ≤ 830) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_806
  · exact ex_1_807
  · exact ex_1_808
  · exact ex_1_809
  · exact ex_1_810
  · exact ex_1_811
  · exact ex_1_812
  · exact ex_1_813
  · exact ex_1_814
  · exact ex_1_815
  · exact ex_1_816
  · exact ex_1_817
  · exact ex_1_818
  · exact ex_1_819
  · exact ex_1_820
  · exact ex_1_821
  · exact ex_1_822
  · exact ex_1_823
  · exact ex_1_824
  · exact ex_1_825
  · exact ex_1_826
  · exact ex_1_827
  · exact ex_1_828
  · exact ex_1_829
  · exact ex_1_830
private theorem blk_1_831_855 (b : ℕ) (hlo : 831 ≤ b) (hhi : b ≤ 855) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_831
  · exact ex_1_832
  · exact ex_1_833
  · exact ex_1_834
  · exact ex_1_835
  · exact ex_1_836
  · exact ex_1_837
  · exact ex_1_838
  · exact ex_1_839
  · exact ex_1_840
  · exact ex_1_841
  · exact ex_1_842
  · exact ex_1_843
  · exact ex_1_844
  · exact ex_1_845
  · exact ex_1_846
  · exact ex_1_847
  · exact ex_1_848
  · exact ex_1_849
  · exact ex_1_850
  · exact ex_1_851
  · exact ex_1_852
  · exact ex_1_853
  · exact ex_1_854
  · exact ex_1_855

private theorem rng_1 (b : ℕ) (hlo : 706 ≤ b) (hN : b ≤ 855) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  rcases Nat.lt_or_ge b 731 with h731 | h731
  · exact blk_1_706_730 b hlo (Nat.lt_succ_iff.mp h731)
  rcases Nat.lt_or_ge b 756 with h756 | h756
  · exact blk_1_731_755 b h731 (Nat.lt_succ_iff.mp h756)
  rcases Nat.lt_or_ge b 781 with h781 | h781
  · exact blk_1_756_780 b h756 (Nat.lt_succ_iff.mp h781)
  rcases Nat.lt_or_ge b 806 with h806 | h806
  · exact blk_1_781_805 b h781 (Nat.lt_succ_iff.mp h806)
  rcases Nat.lt_or_ge b 831 with h831 | h831
  · exact blk_1_806_830 b h806 (Nat.lt_succ_iff.mp h831)
  exact blk_1_831_855 b h831 hN

private theorem ex_2_706 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 706 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 58, 63, by decide, by decide, by decide⟩
private theorem ex_2_707 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 707 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 66, 59, by decide, by decide, by decide⟩
private theorem ex_2_708 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 708 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 26, 73, by decide, by decide, by decide⟩
private theorem ex_2_709 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 709 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 10, 75, by decide, by decide, by decide⟩
private theorem ex_2_710 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 710 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 54, 65, by decide, by decide, by decide⟩
private theorem ex_2_711 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 711 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 36, 71, by decide, by decide, by decide⟩
private theorem ex_2_712 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 712 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 70, 57, by decide, by decide, by decide⟩
private theorem ex_2_713 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 713 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 12, 75, by decide, by decide, by decide⟩
private theorem ex_2_714 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 714 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 54, 65, by decide, by decide, by decide⟩
private theorem ex_2_715 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 715 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 14, 75, by decide, by decide, by decide⟩
private theorem ex_2_716 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 716 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 90, 41, by decide, by decide, by decide⟩
private theorem ex_2_717 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 717 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 50, 67, by decide, by decide, by decide⟩
private theorem ex_2_718 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 718 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 84, 47, by decide, by decide, by decide⟩
private theorem ex_2_719 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 719 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 16, 75, by decide, by decide, by decide⟩
private theorem ex_2_720 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 720 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 38, 71, by decide, by decide, by decide⟩
private theorem ex_2_721 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 721 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 60, 63, by decide, by decide, by decide⟩
private theorem ex_2_722 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 722 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 30, 73, by decide, by decide, by decide⟩
private theorem ex_2_723 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 723 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 18, 75, by decide, by decide, by decide⟩
private theorem ex_2_724 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 724 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 56, 65, by decide, by decide, by decide⟩
private theorem ex_2_725 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 725 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 80, 51, by decide, by decide, by decide⟩
private theorem ex_2_726 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 726 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 80, 51, by decide, by decide, by decide⟩
private theorem ex_2_727 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 727 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 46, 69, by decide, by decide, by decide⟩
private theorem ex_2_728 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 728 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 102, 25, by decide, by decide, by decide⟩
private theorem ex_2_729 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 729 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 96, 35, by decide, by decide, by decide⟩
private theorem ex_2_730 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 730 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 106, 15, by decide, by decide, by decide⟩
private theorem ex_2_731 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 731 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 78, 53, by decide, by decide, by decide⟩
private theorem ex_2_732 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 732 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 108, 5, by decide, by decide, by decide⟩
private theorem ex_2_733 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 733 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 22, 75, by decide, by decide, by decide⟩
private theorem ex_2_734 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 734 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 106, 15, by decide, by decide, by decide⟩
private theorem ex_2_735 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 735 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 108, 7, by decide, by decide, by decide⟩
private theorem ex_2_736 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 736 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 62, 63, by decide, by decide, by decide⟩
private theorem ex_2_737 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 737 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 66, 61, by decide, by decide, by decide⟩
private theorem ex_2_738 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 738 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 34, 73, by decide, by decide, by decide⟩
private theorem ex_2_739 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 739 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 24, 75, by decide, by decide, by decide⟩
private theorem ex_2_740 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 740 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 42, 71, by decide, by decide, by decide⟩
private theorem ex_2_741 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 741 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 2, 77, by decide, by decide, by decide⟩
private theorem ex_2_742 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 742 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 94, 39, by decide, by decide, by decide⟩
private theorem ex_2_743 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 743 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 6, 77, by decide, by decide, by decide⟩
private theorem ex_2_744 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 744 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 108, 11, by decide, by decide, by decide⟩
private theorem ex_2_745 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 745 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 26, 75, by decide, by decide, by decide⟩
private theorem ex_2_746 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 746 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 8, 77, by decide, by decide, by decide⟩
private theorem ex_2_747 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 747 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 10, 77, by decide, by decide, by decide⟩
private theorem ex_2_748 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 748 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 74, 57, by decide, by decide, by decide⟩
private theorem ex_2_749 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 749 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 26, 75, by decide, by decide, by decide⟩
private theorem ex_2_750 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 750 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 12, 77, by decide, by decide, by decide⟩
private theorem ex_2_751 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 751 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 50, 69, by decide, by decide, by decide⟩
private theorem ex_2_752 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 752 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 28, 75, by decide, by decide, by decide⟩
private theorem ex_2_753 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 753 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 14, 77, by decide, by decide, by decide⟩
private theorem ex_2_754 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 754 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 68, 61, by decide, by decide, by decide⟩
private theorem ex_2_755 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 755 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 102, 29, by decide, by decide, by decide⟩
private theorem ex_2_756 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 756 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 38, 73, by decide, by decide, by decide⟩
private theorem ex_2_757 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 757 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 106, 21, by decide, by decide, by decide⟩
private theorem ex_2_758 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 758 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 78, 55, by decide, by decide, by decide⟩
private theorem ex_2_759 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 759 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 30, 75, by decide, by decide, by decide⟩
private theorem ex_2_760 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 760 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 88, 47, by decide, by decide, by decide⟩
private theorem ex_2_761 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 761 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 18, 77, by decide, by decide, by decide⟩
private theorem ex_2_762 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 762 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 46, 71, by decide, by decide, by decide⟩
private theorem ex_2_763 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 763 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 30, 75, by decide, by decide, by decide⟩
private theorem ex_2_764 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 764 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 52, 69, by decide, by decide, by decide⟩
private theorem ex_2_765 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 765 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 108, 17, by decide, by decide, by decide⟩
private theorem ex_2_766 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 766 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 110, 9, by decide, by decide, by decide⟩
private theorem ex_2_767 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 767 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 32, 75, by decide, by decide, by decide⟩
private theorem ex_2_768 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 768 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 62, 65, by decide, by decide, by decide⟩
private theorem ex_2_769 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 769 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨20, 100, 33, by decide, by decide, by decide⟩
private theorem ex_2_770 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 770 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 102, 31, by decide, by decide, by decide⟩
private theorem ex_2_771 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 771 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 22, 77, by decide, by decide, by decide⟩
private theorem ex_2_772 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 772 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 62, 65, by decide, by decide, by decide⟩
private theorem ex_2_773 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 773 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨20, 108, 17, by decide, by decide, by decide⟩
private theorem ex_2_774 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 774 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 48, 71, by decide, by decide, by decide⟩
private theorem ex_2_775 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 775 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 34, 75, by decide, by decide, by decide⟩
private theorem ex_2_776 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 776 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 42, 73, by decide, by decide, by decide⟩
private theorem ex_2_777 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 777 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 54, 69, by decide, by decide, by decide⟩
private theorem ex_2_778 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 778 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 80, 55, by decide, by decide, by decide⟩
private theorem ex_2_779 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 779 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 80, 55, by decide, by decide, by decide⟩
private theorem ex_2_780 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 780 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 2, 79, by decide, by decide, by decide⟩
private theorem ex_2_781 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 781 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 4, 79, by decide, by decide, by decide⟩
private theorem ex_2_782 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 782 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 6, 79, by decide, by decide, by decide⟩
private theorem ex_2_783 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 783 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 26, 77, by decide, by decide, by decide⟩
private theorem ex_2_784 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 784 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 110, 15, by decide, by decide, by decide⟩
private theorem ex_2_785 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 785 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 68, 63, by decide, by decide, by decide⟩
private theorem ex_2_786 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 786 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 10, 79, by decide, by decide, by decide⟩
private theorem ex_2_787 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 787 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 86, 51, by decide, by decide, by decide⟩
private theorem ex_2_788 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 788 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 44, 73, by decide, by decide, by decide⟩
private theorem ex_2_789 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 789 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 12, 79, by decide, by decide, by decide⟩
private theorem ex_2_790 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 790 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 98, 39, by decide, by decide, by decide⟩
private theorem ex_2_791 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 791 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 56, 69, by decide, by decide, by decide⟩
private theorem ex_2_792 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 792 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 14, 79, by decide, by decide, by decide⟩
private theorem ex_2_793 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 793 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 38, 75, by decide, by decide, by decide⟩
private theorem ex_2_794 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 794 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 112, 9, by decide, by decide, by decide⟩
private theorem ex_2_795 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 795 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 108, 23, by decide, by decide, by decide⟩
private theorem ex_2_796 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 796 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 16, 79, by decide, by decide, by decide⟩
private theorem ex_2_797 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 797 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 30, 77, by decide, by decide, by decide⟩
private theorem ex_2_798 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 798 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 46, 73, by decide, by decide, by decide⟩
private theorem ex_2_799 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 799 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 52, 71, by decide, by decide, by decide⟩
private theorem ex_2_800 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 800 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 18, 79, by decide, by decide, by decide⟩
private theorem ex_2_801 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 801 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 62, 67, by decide, by decide, by decide⟩
private theorem ex_2_802 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 802 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 70, 63, by decide, by decide, by decide⟩
private theorem ex_2_803 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 803 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 102, 35, by decide, by decide, by decide⟩
private theorem ex_2_804 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 804 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 40, 75, by decide, by decide, by decide⟩
private theorem ex_2_805 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 805 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 58, 69, by decide, by decide, by decide⟩
private theorem ex_2_806 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 806 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 90, 49, by decide, by decide, by decide⟩
private theorem ex_2_807 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 807 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 74, 61, by decide, by decide, by decide⟩
private theorem ex_2_808 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 808 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 96, 43, by decide, by decide, by decide⟩
private theorem ex_2_809 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 809 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 88, 51, by decide, by decide, by decide⟩
private theorem ex_2_810 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 810 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 22, 79, by decide, by decide, by decide⟩
private theorem ex_2_811 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 811 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 110, 21, by decide, by decide, by decide⟩
private theorem ex_2_812 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 812 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 54, 71, by decide, by decide, by decide⟩
private theorem ex_2_813 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 813 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 34, 77, by decide, by decide, by decide⟩
private theorem ex_2_814 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 814 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 22, 79, by decide, by decide, by decide⟩
private theorem ex_2_815 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 815 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 78, 59, by decide, by decide, by decide⟩
private theorem ex_2_816 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 816 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 24, 79, by decide, by decide, by decide⟩
private theorem ex_2_817 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 817 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 64, 67, by decide, by decide, by decide⟩
private theorem ex_2_818 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 818 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 114, 7, by decide, by decide, by decide⟩
private theorem ex_2_819 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 819 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 84, 55, by decide, by decide, by decide⟩
private theorem ex_2_820 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 820 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 2, 81, by decide, by decide, by decide⟩
private theorem ex_2_821 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 821 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 102, 37, by decide, by decide, by decide⟩
private theorem ex_2_822 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 822 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 6, 81, by decide, by decide, by decide⟩
private theorem ex_2_823 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 823 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 36, 77, by decide, by decide, by decide⟩
private theorem ex_2_824 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 824 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 8, 81, by decide, by decide, by decide⟩
private theorem ex_2_825 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 825 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 8, 81, by decide, by decide, by decide⟩
private theorem ex_2_826 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 826 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 10, 81, by decide, by decide, by decide⟩
private theorem ex_2_827 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 827 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 114, 11, by decide, by decide, by decide⟩
private theorem ex_2_828 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 828 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 94, 47, by decide, by decide, by decide⟩
private theorem ex_2_829 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 829 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 12, 81, by decide, by decide, by decide⟩
private theorem ex_2_830 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 830 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 12, 81, by decide, by decide, by decide⟩
private theorem ex_2_831 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 831 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 38, 77, by decide, by decide, by decide⟩
private theorem ex_2_832 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 832 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 14, 81, by decide, by decide, by decide⟩
private theorem ex_2_833 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 833 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 66, 67, by decide, by decide, by decide⟩
private theorem ex_2_834 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 834 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 70, 65, by decide, by decide, by decide⟩
private theorem ex_2_835 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 835 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 46, 75, by decide, by decide, by decide⟩
private theorem ex_2_836 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 836 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 30, 79, by decide, by decide, by decide⟩
private theorem ex_2_837 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 837 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 16, 81, by decide, by decide, by decide⟩
private theorem ex_2_838 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 838 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 74, 63, by decide, by decide, by decide⟩
private theorem ex_2_839 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 839 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 112, 21, by decide, by decide, by decide⟩
private theorem ex_2_840 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 840 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 18, 81, by decide, by decide, by decide⟩
private theorem ex_2_841 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 841 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 40, 77, by decide, by decide, by decide⟩
private theorem ex_2_842 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 842 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 116, 3, by decide, by decide, by decide⟩
private theorem ex_2_843 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 843 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 116, 3, by decide, by decide, by decide⟩
private theorem ex_2_844 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 844 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 32, 79, by decide, by decide, by decide⟩
private theorem ex_2_845 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 845 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 78, 61, by decide, by decide, by decide⟩
private theorem ex_2_846 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 846 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 20, 81, by decide, by decide, by decide⟩
private theorem ex_2_847 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 847 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 110, 27, by decide, by decide, by decide⟩
private theorem ex_2_848 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 848 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 54, 73, by decide, by decide, by decide⟩
private theorem ex_2_849 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 849 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 108, 31, by decide, by decide, by decide⟩
private theorem ex_2_850 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 850 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 22, 81, by decide, by decide, by decide⟩
private theorem ex_2_851 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 851 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 42, 77, by decide, by decide, by decide⟩
private theorem ex_2_852 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 852 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 34, 79, by decide, by decide, by decide⟩
private theorem ex_2_853 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 853 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 98, 45, by decide, by decide, by decide⟩
private theorem ex_2_854 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 854 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 92, 51, by decide, by decide, by decide⟩
private theorem ex_2_855 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 855 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 82, 59, by decide, by decide, by decide⟩

private theorem blk_2_706_730 (b : ℕ) (hlo : 706 ≤ b) (hhi : b ≤ 730) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_706
  · exact ex_2_707
  · exact ex_2_708
  · exact ex_2_709
  · exact ex_2_710
  · exact ex_2_711
  · exact ex_2_712
  · exact ex_2_713
  · exact ex_2_714
  · exact ex_2_715
  · exact ex_2_716
  · exact ex_2_717
  · exact ex_2_718
  · exact ex_2_719
  · exact ex_2_720
  · exact ex_2_721
  · exact ex_2_722
  · exact ex_2_723
  · exact ex_2_724
  · exact ex_2_725
  · exact ex_2_726
  · exact ex_2_727
  · exact ex_2_728
  · exact ex_2_729
  · exact ex_2_730
private theorem blk_2_731_755 (b : ℕ) (hlo : 731 ≤ b) (hhi : b ≤ 755) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_731
  · exact ex_2_732
  · exact ex_2_733
  · exact ex_2_734
  · exact ex_2_735
  · exact ex_2_736
  · exact ex_2_737
  · exact ex_2_738
  · exact ex_2_739
  · exact ex_2_740
  · exact ex_2_741
  · exact ex_2_742
  · exact ex_2_743
  · exact ex_2_744
  · exact ex_2_745
  · exact ex_2_746
  · exact ex_2_747
  · exact ex_2_748
  · exact ex_2_749
  · exact ex_2_750
  · exact ex_2_751
  · exact ex_2_752
  · exact ex_2_753
  · exact ex_2_754
  · exact ex_2_755
private theorem blk_2_756_780 (b : ℕ) (hlo : 756 ≤ b) (hhi : b ≤ 780) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_756
  · exact ex_2_757
  · exact ex_2_758
  · exact ex_2_759
  · exact ex_2_760
  · exact ex_2_761
  · exact ex_2_762
  · exact ex_2_763
  · exact ex_2_764
  · exact ex_2_765
  · exact ex_2_766
  · exact ex_2_767
  · exact ex_2_768
  · exact ex_2_769
  · exact ex_2_770
  · exact ex_2_771
  · exact ex_2_772
  · exact ex_2_773
  · exact ex_2_774
  · exact ex_2_775
  · exact ex_2_776
  · exact ex_2_777
  · exact ex_2_778
  · exact ex_2_779
  · exact ex_2_780
private theorem blk_2_781_805 (b : ℕ) (hlo : 781 ≤ b) (hhi : b ≤ 805) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_781
  · exact ex_2_782
  · exact ex_2_783
  · exact ex_2_784
  · exact ex_2_785
  · exact ex_2_786
  · exact ex_2_787
  · exact ex_2_788
  · exact ex_2_789
  · exact ex_2_790
  · exact ex_2_791
  · exact ex_2_792
  · exact ex_2_793
  · exact ex_2_794
  · exact ex_2_795
  · exact ex_2_796
  · exact ex_2_797
  · exact ex_2_798
  · exact ex_2_799
  · exact ex_2_800
  · exact ex_2_801
  · exact ex_2_802
  · exact ex_2_803
  · exact ex_2_804
  · exact ex_2_805
private theorem blk_2_806_830 (b : ℕ) (hlo : 806 ≤ b) (hhi : b ≤ 830) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_806
  · exact ex_2_807
  · exact ex_2_808
  · exact ex_2_809
  · exact ex_2_810
  · exact ex_2_811
  · exact ex_2_812
  · exact ex_2_813
  · exact ex_2_814
  · exact ex_2_815
  · exact ex_2_816
  · exact ex_2_817
  · exact ex_2_818
  · exact ex_2_819
  · exact ex_2_820
  · exact ex_2_821
  · exact ex_2_822
  · exact ex_2_823
  · exact ex_2_824
  · exact ex_2_825
  · exact ex_2_826
  · exact ex_2_827
  · exact ex_2_828
  · exact ex_2_829
  · exact ex_2_830
private theorem blk_2_831_855 (b : ℕ) (hlo : 831 ≤ b) (hhi : b ≤ 855) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_831
  · exact ex_2_832
  · exact ex_2_833
  · exact ex_2_834
  · exact ex_2_835
  · exact ex_2_836
  · exact ex_2_837
  · exact ex_2_838
  · exact ex_2_839
  · exact ex_2_840
  · exact ex_2_841
  · exact ex_2_842
  · exact ex_2_843
  · exact ex_2_844
  · exact ex_2_845
  · exact ex_2_846
  · exact ex_2_847
  · exact ex_2_848
  · exact ex_2_849
  · exact ex_2_850
  · exact ex_2_851
  · exact ex_2_852
  · exact ex_2_853
  · exact ex_2_854
  · exact ex_2_855

private theorem rng_2 (b : ℕ) (hlo : 706 ≤ b) (hN : b ≤ 855) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  rcases Nat.lt_or_ge b 731 with h731 | h731
  · exact blk_2_706_730 b hlo (Nat.lt_succ_iff.mp h731)
  rcases Nat.lt_or_ge b 756 with h756 | h756
  · exact blk_2_731_755 b h731 (Nat.lt_succ_iff.mp h756)
  rcases Nat.lt_or_ge b 781 with h781 | h781
  · exact blk_2_756_780 b h756 (Nat.lt_succ_iff.mp h781)
  rcases Nat.lt_or_ge b 806 with h806 | h806
  · exact blk_2_781_805 b h781 (Nat.lt_succ_iff.mp h806)
  rcases Nat.lt_or_ge b 831 with h831 | h831
  · exact blk_2_806_830 b h806 (Nat.lt_succ_iff.mp h831)
  exact blk_2_831_855 b h831 hN

def H1 : Prop :=
  ∀ b : ℕ, 705 < b → b ≤ 855 → ∀ a : ℕ, a < 3 →
    let n := if a = 1 then 4 * (8 * b + 5) else 8 * b + 5
    let s : ℕ := if a = 2 then 2 else 1
    ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * s ^ 2 = 6 * n ∧ A ≤ B ∧ (A % 3 = s % 3 ∨ A ≤ 2 * s)

def H2 : Prop :=
  ∀ b : ℕ, 855 < b → ∀ a : ℕ, a < 3 →
    let n := if a = 1 then 4 * (8 * b + 5) else 8 * b + 5
    let s : ℕ := if a = 2 then 2 else 1
    ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * s ^ 2 = 6 * n ∧ A ≤ B ∧ (A % 3 = s % 3 ∨ A ≤ 2 * s)

theorem H1_holds : H1 := by
  intro b hlo hN a ha
  have hl : 706 ≤ b := by omega
  interval_cases a
  · refine Eq.mpr ?_ (rng_0 b hl hN); dsimp only; norm_num; try ring_nf
  · refine Eq.mpr ?_ (rng_1 b hl hN); dsimp only; norm_num; try ring_nf
  · refine Eq.mpr ?_ (rng_2 b hl hN); dsimp only; norm_num; try ring_nf

theorem main : H1 → H2 → OMA.R_oeis_a273432_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 b hb a ha
  by_cases hle : b ≤ 855
  · exact h1 b hb hle a ha
  · exact h2 b (by omega) a ha

end OMA.R_oeis_a273432_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
