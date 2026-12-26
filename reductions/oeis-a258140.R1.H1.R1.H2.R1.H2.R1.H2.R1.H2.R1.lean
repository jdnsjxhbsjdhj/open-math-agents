import OMAReductions.R_oeis_a258140_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a258140.R1.H1.R1.H2.R1.H2.R1.H2.R1 at n = 870 (cases in [721, 870]). -/

namespace OMA.R_oeis_a258140_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_721 (hnex : 721 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 721 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 4159, by norm_num, by norm_num, by norm_num⟩
private theorem exists_722 (hnex : 722 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 722 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨31, 3373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 (hnex : 723 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 723 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 4219, by norm_num, by norm_num, by norm_num⟩
private theorem exists_724 (hnex : 724 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 724 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 (hnex : 725 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 725 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_726 (hnex : 726 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 726 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4349, by norm_num, by norm_num, by norm_num⟩
private theorem exists_727 (hnex : 727 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 727 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4339, by norm_num, by norm_num, by norm_num⟩
private theorem exists_728 (hnex : 728 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 728 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 4201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 (hnex : 729 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 729 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 4327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_730 (hnex : 730 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 730 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 (hnex : 731 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 731 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4363, by norm_num, by norm_num, by norm_num⟩
private theorem exists_732 (hnex : 732 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 732 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 4273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 (hnex : 733 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 733 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4391, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 (hnex : 734 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 734 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_735 (hnex : 735 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 735 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 4363, by norm_num, by norm_num, by norm_num⟩
private theorem exists_736 (hnex : 736 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 736 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_737 (hnex : 737 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 737 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨29, 3583, by norm_num, by norm_num, by norm_num⟩
private theorem exists_738 (hnex : 738 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 738 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 (hnex : 739 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 739 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨23, 3907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 (hnex : 740 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 740 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 4273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_741 (hnex : 741 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 741 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_742 (hnex : 742 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 742 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 4093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_743 (hnex : 743 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 743 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 (hnex : 744 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 744 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_745 (hnex : 745 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 745 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4463, by norm_num, by norm_num, by norm_num⟩
private theorem exists_746 (hnex : 746 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 746 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 4357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_747 (hnex : 747 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 747 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 4363, by norm_num, by norm_num, by norm_num⟩
private theorem exists_748 (hnex : 748 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 748 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4481, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 (hnex : 749 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 749 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 4447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_750 (hnex : 750 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 750 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_751 (hnex : 751 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 751 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4483, by norm_num, by norm_num, by norm_num⟩
private theorem exists_752 (hnex : 752 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 752 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 4153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_753 (hnex : 753 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 753 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨17, 4231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_754 (hnex : 754 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 754 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4517, by norm_num, by norm_num, by norm_num⟩
private theorem exists_755 (hnex : 755 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 755 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_756 (hnex : 756 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 756 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4513, by norm_num, by norm_num, by norm_num⟩
private theorem exists_757 (hnex : 757 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 757 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_758 (hnex : 758 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 758 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨17, 4261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_759 (hnex : 759 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 759 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_760 (hnex : 760 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 760 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 4513, by norm_num, by norm_num, by norm_num⟩
private theorem exists_761 (hnex : 761 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 761 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 4519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 (hnex : 762 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 762 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4549, by norm_num, by norm_num, by norm_num⟩
private theorem exists_763 (hnex : 763 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 763 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 4219, by norm_num, by norm_num, by norm_num⟩
private theorem exists_764 (hnex : 764 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 764 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4561, by norm_num, by norm_num, by norm_num⟩
private theorem exists_765 (hnex : 765 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 765 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4583, by norm_num, by norm_num, by norm_num⟩
private theorem exists_766 (hnex : 766 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 766 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 4549, by norm_num, by norm_num, by norm_num⟩
private theorem exists_767 (hnex : 767 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 767 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 4483, by norm_num, by norm_num, by norm_num⟩
private theorem exists_768 (hnex : 768 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 768 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 4561, by norm_num, by norm_num, by norm_num⟩
private theorem exists_769 (hnex : 769 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 769 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4591, by norm_num, by norm_num, by norm_num⟩
private theorem exists_770 (hnex : 770 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 770 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_771 (hnex : 771 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 771 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_772 (hnex : 772 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 772 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 4513, by norm_num, by norm_num, by norm_num⟩
private theorem exists_773 (hnex : 773 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 773 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 4591, by norm_num, by norm_num, by norm_num⟩
private theorem exists_774 (hnex : 774 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 774 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_775 (hnex : 775 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 775 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_776 (hnex : 776 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 776 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4649, by norm_num, by norm_num, by norm_num⟩
private theorem exists_777 (hnex : 777 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 777 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4639, by norm_num, by norm_num, by norm_num⟩
private theorem exists_778 (hnex : 778 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 778 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 4621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_779 (hnex : 779 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 779 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4651, by norm_num, by norm_num, by norm_num⟩
private theorem exists_780 (hnex : 780 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 780 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4673, by norm_num, by norm_num, by norm_num⟩
private theorem exists_781 (hnex : 781 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 781 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4679, by norm_num, by norm_num, by norm_num⟩
private theorem exists_782 (hnex : 782 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 782 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨29, 3853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_783 (hnex : 783 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 783 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_784 (hnex : 784 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 784 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 4657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_785 (hnex : 785 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 785 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4703, by norm_num, by norm_num, by norm_num⟩
private theorem exists_786 (hnex : 786 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 786 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 4597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_787 (hnex : 787 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 787 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 4603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_788 (hnex : 788 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 788 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4721, by norm_num, by norm_num, by norm_num⟩
private theorem exists_789 (hnex : 789 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 789 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 4567, by norm_num, by norm_num, by norm_num⟩
private theorem exists_790 (hnex : 790 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 790 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_791 (hnex : 791 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 791 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_792 (hnex : 792 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 792 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4729, by norm_num, by norm_num, by norm_num⟩
private theorem exists_793 (hnex : 793 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 793 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4751, by norm_num, by norm_num, by norm_num⟩
private theorem exists_794 (hnex : 794 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 794 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 4597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_795 (hnex : 795 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 795 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 4723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_796 (hnex : 796 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 796 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 4729, by norm_num, by norm_num, by norm_num⟩
private theorem exists_797 (hnex : 797 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 797 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4759, by norm_num, by norm_num, by norm_num⟩
private theorem exists_798 (hnex : 798 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 798 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 4621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_799 (hnex : 799 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 799 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4787, by norm_num, by norm_num, by norm_num⟩
private theorem exists_800 (hnex : 800 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 800 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4793, by norm_num, by norm_num, by norm_num⟩
private theorem exists_801 (hnex : 801 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 801 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4799, by norm_num, by norm_num, by norm_num⟩
private theorem exists_802 (hnex : 802 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 802 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4789, by norm_num, by norm_num, by norm_num⟩
private theorem exists_803 (hnex : 803 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 803 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 4651, by norm_num, by norm_num, by norm_num⟩
private theorem exists_804 (hnex : 804 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 804 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4817, by norm_num, by norm_num, by norm_num⟩
private theorem exists_805 (hnex : 805 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 805 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 4783, by norm_num, by norm_num, by norm_num⟩
private theorem exists_806 (hnex : 806 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 806 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_807 (hnex : 807 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 807 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 4723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_808 (hnex : 808 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 808 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 4801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_809 (hnex : 809 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 809 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4831, by norm_num, by norm_num, by norm_num⟩
private theorem exists_810 (hnex : 810 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 810 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 4813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_811 (hnex : 811 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 811 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 4507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_812 (hnex : 812 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 812 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 4513, by norm_num, by norm_num, by norm_num⟩
private theorem exists_813 (hnex : 813 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 813 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4871, by norm_num, by norm_num, by norm_num⟩
private theorem exists_814 (hnex : 814 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 814 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_815 (hnex : 815 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 815 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 4723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_816 (hnex : 816 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 816 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4889, by norm_num, by norm_num, by norm_num⟩
private theorem exists_817 (hnex : 817 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 817 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 4783, by norm_num, by norm_num, by norm_num⟩
private theorem exists_818 (hnex : 818 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 818 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 4861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_819 (hnex : 819 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 819 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨37, 3547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_820 (hnex : 820 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 820 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 4801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_821 (hnex : 821 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 821 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_822 (hnex : 822 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 822 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4909, by norm_num, by norm_num, by norm_num⟩
private theorem exists_823 (hnex : 823 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 823 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_824 (hnex : 824 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 824 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_825 (hnex : 825 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 825 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4943, by norm_num, by norm_num, by norm_num⟩
private theorem exists_826 (hnex : 826 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 826 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_827 (hnex : 827 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 827 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 4603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_828 (hnex : 828 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 828 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 4801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_829 (hnex : 829 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 829 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_830 (hnex : 830 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 830 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_831 (hnex : 831 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 831 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨31, 4027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_832 (hnex : 832 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 832 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4969, by norm_num, by norm_num, by norm_num⟩
private theorem exists_833 (hnex : 833 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 833 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 4951, by norm_num, by norm_num, by norm_num⟩
private theorem exists_834 (hnex : 834 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 834 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 4957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_835 (hnex : 835 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 835 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5003, by norm_num, by norm_num, by norm_num⟩
private theorem exists_836 (hnex : 836 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 836 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_837 (hnex : 837 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 837 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4999, by norm_num, by norm_num, by norm_num⟩
private theorem exists_838 (hnex : 838 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 838 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_839 (hnex : 839 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 839 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_840 (hnex : 840 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 840 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 4993, by norm_num, by norm_num, by norm_num⟩
private theorem exists_841 (hnex : 841 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 841 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_842 (hnex : 842 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 842 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 4933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_843 (hnex : 843 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 843 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_844 (hnex : 844 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 844 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨37, 3697, by norm_num, by norm_num, by norm_num⟩
private theorem exists_845 (hnex : 845 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 845 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_846 (hnex : 846 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 846 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 4957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_847 (hnex : 847 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 847 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5059, by norm_num, by norm_num, by norm_num⟩
private theorem exists_848 (hnex : 848 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 848 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5081, by norm_num, by norm_num, by norm_num⟩
private theorem exists_849 (hnex : 849 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 849 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_850 (hnex : 850 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 850 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5077, by norm_num, by norm_num, by norm_num⟩
private theorem exists_851 (hnex : 851 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 851 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_852 (hnex : 852 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 852 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 4993, by norm_num, by norm_num, by norm_num⟩
private theorem exists_853 (hnex : 853 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 853 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 4999, by norm_num, by norm_num, by norm_num⟩
private theorem exists_854 (hnex : 854 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 854 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_855 (hnex : 855 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 855 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_856 (hnex : 856 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 856 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_857 (hnex : 857 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 857 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5119, by norm_num, by norm_num, by norm_num⟩
private theorem exists_858 (hnex : 858 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 858 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_859 (hnex : 859 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 859 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_860 (hnex : 860 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 860 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_861 (hnex : 861 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 861 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5119, by norm_num, by norm_num, by norm_num⟩
private theorem exists_862 (hnex : 862 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 862 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 4813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_863 (hnex : 863 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 863 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_864 (hnex : 864 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 864 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨23, 4657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_865 (hnex : 865 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 865 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_866 (hnex : 866 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 866 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5189, by norm_num, by norm_num, by norm_num⟩
private theorem exists_867 (hnex : 867 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 867 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_868 (hnex : 868 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 868 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨41, 3529, by norm_num, by norm_num, by norm_num⟩
private theorem exists_869 (hnex : 869 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 869 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_870 (hnex : 870 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 870 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5197, by norm_num, by norm_num, by norm_num⟩

private theorem block_721_745 (n : ℕ) (hlo : 721 ≤ n) (hhi : n ≤ 745) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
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
private theorem block_746_770 (n : ℕ) (hlo : 746 ≤ n) (hhi : n ≤ 770) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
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
private theorem block_771_795 (n : ℕ) (hlo : 771 ≤ n) (hhi : n ≤ 795) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  interval_cases n
  · exact exists_771 h0
  · exact exists_772 h0
  · exact exists_773 h0
  · exact exists_774 h0
  · exact exists_775 h0
  · exact exists_776 h0
  · exact exists_777 h0
  · exact exists_778 h0
  · exact exists_779 h0
  · exact exists_780 h0
  · exact exists_781 h0
  · exact exists_782 h0
  · exact exists_783 h0
  · exact exists_784 h0
  · exact exists_785 h0
  · exact exists_786 h0
  · exact exists_787 h0
  · exact exists_788 h0
  · exact exists_789 h0
  · exact exists_790 h0
  · exact exists_791 h0
  · exact exists_792 h0
  · exact exists_793 h0
  · exact exists_794 h0
  · exact exists_795 h0
private theorem block_796_820 (n : ℕ) (hlo : 796 ≤ n) (hhi : n ≤ 820) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  interval_cases n
  · exact exists_796 h0
  · exact exists_797 h0
  · exact exists_798 h0
  · exact exists_799 h0
  · exact exists_800 h0
  · exact exists_801 h0
  · exact exists_802 h0
  · exact exists_803 h0
  · exact exists_804 h0
  · exact exists_805 h0
  · exact exists_806 h0
  · exact exists_807 h0
  · exact exists_808 h0
  · exact exists_809 h0
  · exact exists_810 h0
  · exact exists_811 h0
  · exact exists_812 h0
  · exact exists_813 h0
  · exact exists_814 h0
  · exact exists_815 h0
  · exact exists_816 h0
  · exact exists_817 h0
  · exact exists_818 h0
  · exact exists_819 h0
  · exact exists_820 h0
private theorem block_821_845 (n : ℕ) (hlo : 821 ≤ n) (hhi : n ≤ 845) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  interval_cases n
  · exact exists_821 h0
  · exact exists_822 h0
  · exact exists_823 h0
  · exact exists_824 h0
  · exact exists_825 h0
  · exact exists_826 h0
  · exact exists_827 h0
  · exact exists_828 h0
  · exact exists_829 h0
  · exact exists_830 h0
  · exact exists_831 h0
  · exact exists_832 h0
  · exact exists_833 h0
  · exact exists_834 h0
  · exact exists_835 h0
  · exact exists_836 h0
  · exact exists_837 h0
  · exact exists_838 h0
  · exact exists_839 h0
  · exact exists_840 h0
  · exact exists_841 h0
  · exact exists_842 h0
  · exact exists_843 h0
  · exact exists_844 h0
  · exact exists_845 h0
private theorem block_846_870 (n : ℕ) (hlo : 846 ≤ n) (hhi : n ≤ 870) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  interval_cases n
  · exact exists_846 h0
  · exact exists_847 h0
  · exact exists_848 h0
  · exact exists_849 h0
  · exact exists_850 h0
  · exact exists_851 h0
  · exact exists_852 h0
  · exact exists_853 h0
  · exact exists_854 h0
  · exact exists_855 h0
  · exact exists_856 h0
  · exact exists_857 h0
  · exact exists_858 h0
  · exact exists_859 h0
  · exact exists_860 h0
  · exact exists_861 h0
  · exact exists_862 h0
  · exact exists_863 h0
  · exact exists_864 h0
  · exact exists_865 h0
  · exact exists_866 h0
  · exact exists_867 h0
  · exact exists_868 h0
  · exact exists_869 h0
  · exact exists_870 h0

private theorem of_range (n : ℕ) (hlo : 721 ≤ n) (hN : n ≤ 870) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  rcases Nat.lt_or_ge n 746 with h746 | h746
  · exact block_721_745 n hlo (Nat.lt_succ_iff.mp h746) h0
  rcases Nat.lt_or_ge n 771 with h771 | h771
  · exact block_746_770 n h746 (Nat.lt_succ_iff.mp h771) h0
  rcases Nat.lt_or_ge n 796 with h796 | h796
  · exact block_771_795 n h771 (Nat.lt_succ_iff.mp h796) h0
  rcases Nat.lt_or_ge n 821 with h821 | h821
  · exact block_796_820 n h796 (Nat.lt_succ_iff.mp h821) h0
  rcases Nat.lt_or_ge n 846 with h846 | h846
  · exact block_821_845 n h821 (Nat.lt_succ_iff.mp h846) h0
  exact block_846_870 n h846 hN h0

def H1 : Prop := ∀ n : ℕ, 720 < n → n ≤ 870 → n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q

def H2 : Prop := ∀ n : ℕ, 870 < n → n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 721 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a258140_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 870
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a258140_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
