import OMAReductions.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of OeisA103151.conjecture.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1000900 (cases in [1000751, 1000900]). -/

namespace OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1000751 : ∃ u v : ℕ, u + v + 1 = 1000751 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨48, 1000702, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000752 : ∃ u v : ℕ, u + v + 1 = 1000752 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000738, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000753 : ∃ u v : ℕ, u + v + 1 = 1000753 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000752, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000754 : ∃ u v : ℕ, u + v + 1 = 1000754 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000755 : ∃ u v : ℕ, u + v + 1 = 1000755 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000756 : ∃ u v : ℕ, u + v + 1 = 1000756 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000757 : ∃ u v : ℕ, u + v + 1 = 1000757 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000758 : ∃ u v : ℕ, u + v + 1 = 1000758 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000759 : ∃ u v : ℕ, u + v + 1 = 1000759 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000760 : ∃ u v : ℕ, u + v + 1 = 1000760 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000761 : ∃ u v : ℕ, u + v + 1 = 1000761 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000762 : ∃ u v : ℕ, u + v + 1 = 1000762 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000763 : ∃ u v : ℕ, u + v + 1 = 1000763 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000764 : ∃ u v : ℕ, u + v + 1 = 1000764 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000765 : ∃ u v : ℕ, u + v + 1 = 1000765 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000766 : ∃ u v : ℕ, u + v + 1 = 1000766 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000767 : ∃ u v : ℕ, u + v + 1 = 1000767 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000766, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000768 : ∃ u v : ℕ, u + v + 1 = 1000768 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000766, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000769 : ∃ u v : ℕ, u + v + 1 = 1000769 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000768, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000770 : ∃ u v : ℕ, u + v + 1 = 1000770 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000768, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000771 : ∃ u v : ℕ, u + v + 1 = 1000771 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000768, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000772 : ∃ u v : ℕ, u + v + 1 = 1000772 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000768, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000773 : ∃ u v : ℕ, u + v + 1 = 1000773 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000768, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000774 : ∃ u v : ℕ, u + v + 1 = 1000774 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000766, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000775 : ∃ u v : ℕ, u + v + 1 = 1000775 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000768, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000776 : ∃ u v : ℕ, u + v + 1 = 1000776 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000768, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000777 : ∃ u v : ℕ, u + v + 1 = 1000777 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000768, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000778 : ∃ u v : ℕ, u + v + 1 = 1000778 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000779 : ∃ u v : ℕ, u + v + 1 = 1000779 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000780 : ∃ u v : ℕ, u + v + 1 = 1000780 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000781 : ∃ u v : ℕ, u + v + 1 = 1000781 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000780, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000782 : ∃ u v : ℕ, u + v + 1 = 1000782 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000783 : ∃ u v : ℕ, u + v + 1 = 1000783 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000784 : ∃ u v : ℕ, u + v + 1 = 1000784 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000785 : ∃ u v : ℕ, u + v + 1 = 1000785 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000786 : ∃ u v : ℕ, u + v + 1 = 1000786 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000787 : ∃ u v : ℕ, u + v + 1 = 1000787 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000780, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000788 : ∃ u v : ℕ, u + v + 1 = 1000788 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000789 : ∃ u v : ℕ, u + v + 1 = 1000789 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000790 : ∃ u v : ℕ, u + v + 1 = 1000790 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000791 : ∃ u v : ℕ, u + v + 1 = 1000791 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000792 : ∃ u v : ℕ, u + v + 1 = 1000792 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000793 : ∃ u v : ℕ, u + v + 1 = 1000793 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000794 : ∃ u v : ℕ, u + v + 1 = 1000794 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000793, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000795 : ∃ u v : ℕ, u + v + 1 = 1000795 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000793, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000796 : ∃ u v : ℕ, u + v + 1 = 1000796 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000793, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000797 : ∃ u v : ℕ, u + v + 1 = 1000797 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000796, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000798 : ∃ u v : ℕ, u + v + 1 = 1000798 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000796, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000799 : ∃ u v : ℕ, u + v + 1 = 1000799 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000798, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000800 : ∃ u v : ℕ, u + v + 1 = 1000800 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000798, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000801 : ∃ u v : ℕ, u + v + 1 = 1000801 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000798, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000802 : ∃ u v : ℕ, u + v + 1 = 1000802 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000798, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000803 : ∃ u v : ℕ, u + v + 1 = 1000803 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000798, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000804 : ∃ u v : ℕ, u + v + 1 = 1000804 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000805 : ∃ u v : ℕ, u + v + 1 = 1000805 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000806 : ∃ u v : ℕ, u + v + 1 = 1000806 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000807 : ∃ u v : ℕ, u + v + 1 = 1000807 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000808 : ∃ u v : ℕ, u + v + 1 = 1000808 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000809 : ∃ u v : ℕ, u + v + 1 = 1000809 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨17, 1000791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000810 : ∃ u v : ℕ, u + v + 1 = 1000810 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000811 : ∃ u v : ℕ, u + v + 1 = 1000811 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000810, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000812 : ∃ u v : ℕ, u + v + 1 = 1000812 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000810, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000813 : ∃ u v : ℕ, u + v + 1 = 1000813 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000810, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000814 : ∃ u v : ℕ, u + v + 1 = 1000814 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000815 : ∃ u v : ℕ, u + v + 1 = 1000815 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000816 : ∃ u v : ℕ, u + v + 1 = 1000816 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000817 : ∃ u v : ℕ, u + v + 1 = 1000817 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000818 : ∃ u v : ℕ, u + v + 1 = 1000818 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000819 : ∃ u v : ℕ, u + v + 1 = 1000819 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000810, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000820 : ∃ u v : ℕ, u + v + 1 = 1000820 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000821 : ∃ u v : ℕ, u + v + 1 = 1000821 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000822 : ∃ u v : ℕ, u + v + 1 = 1000822 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000823 : ∃ u v : ℕ, u + v + 1 = 1000823 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000824 : ∃ u v : ℕ, u + v + 1 = 1000824 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000825 : ∃ u v : ℕ, u + v + 1 = 1000825 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000826 : ∃ u v : ℕ, u + v + 1 = 1000826 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000827 : ∃ u v : ℕ, u + v + 1 = 1000827 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000828 : ∃ u v : ℕ, u + v + 1 = 1000828 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000829 : ∃ u v : ℕ, u + v + 1 = 1000829 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000830 : ∃ u v : ℕ, u + v + 1 = 1000830 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000831 : ∃ u v : ℕ, u + v + 1 = 1000831 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000832 : ∃ u v : ℕ, u + v + 1 = 1000832 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨18, 1000813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000833 : ∃ u v : ℕ, u + v + 1 = 1000833 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1000821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000834 : ∃ u v : ℕ, u + v + 1 = 1000834 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨37, 1000796, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000835 : ∃ u v : ℕ, u + v + 1 = 1000835 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000836 : ∃ u v : ℕ, u + v + 1 = 1000836 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000835, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000837 : ∃ u v : ℕ, u + v + 1 = 1000837 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000835, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000838 : ∃ u v : ℕ, u + v + 1 = 1000838 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000835, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000839 : ∃ u v : ℕ, u + v + 1 = 1000839 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000835, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000840 : ∃ u v : ℕ, u + v + 1 = 1000840 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000835, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000841 : ∃ u v : ℕ, u + v + 1 = 1000841 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨27, 1000813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000842 : ∃ u v : ℕ, u + v + 1 = 1000842 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000835, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000843 : ∃ u v : ℕ, u + v + 1 = 1000843 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000835, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000844 : ∃ u v : ℕ, u + v + 1 = 1000844 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000835, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000845 : ∃ u v : ℕ, u + v + 1 = 1000845 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000835, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000846 : ∃ u v : ℕ, u + v + 1 = 1000846 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨24, 1000821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000847 : ∃ u v : ℕ, u + v + 1 = 1000847 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1000835, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000848 : ∃ u v : ℕ, u + v + 1 = 1000848 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨37, 1000810, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000849 : ∃ u v : ℕ, u + v + 1 = 1000849 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000835, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000850 : ∃ u v : ℕ, u + v + 1 = 1000850 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨14, 1000835, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000851 : ∃ u v : ℕ, u + v + 1 = 1000851 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨29, 1000821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000852 : ∃ u v : ℕ, u + v + 1 = 1000852 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨16, 1000835, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000853 : ∃ u v : ℕ, u + v + 1 = 1000853 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨17, 1000835, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000854 : ∃ u v : ℕ, u + v + 1 = 1000854 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨18, 1000835, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000855 : ∃ u v : ℕ, u + v + 1 = 1000855 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨41, 1000813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000856 : ∃ u v : ℕ, u + v + 1 = 1000856 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨42, 1000813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000857 : ∃ u v : ℕ, u + v + 1 = 1000857 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨21, 1000835, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000858 : ∃ u v : ℕ, u + v + 1 = 1000858 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨22, 1000835, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000859 : ∃ u v : ℕ, u + v + 1 = 1000859 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000858, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000860 : ∃ u v : ℕ, u + v + 1 = 1000860 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000858, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000861 : ∃ u v : ℕ, u + v + 1 = 1000861 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000858, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000862 : ∃ u v : ℕ, u + v + 1 = 1000862 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000858, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000863 : ∃ u v : ℕ, u + v + 1 = 1000863 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000858, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000864 : ∃ u v : ℕ, u + v + 1 = 1000864 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨28, 1000835, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000865 : ∃ u v : ℕ, u + v + 1 = 1000865 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000858, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000866 : ∃ u v : ℕ, u + v + 1 = 1000866 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000865, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000867 : ∃ u v : ℕ, u + v + 1 = 1000867 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000866, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000868 : ∃ u v : ℕ, u + v + 1 = 1000868 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000866, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000869 : ∃ u v : ℕ, u + v + 1 = 1000869 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000866, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000870 : ∃ u v : ℕ, u + v + 1 = 1000870 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000866, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000871 : ∃ u v : ℕ, u + v + 1 = 1000871 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000870, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000872 : ∃ u v : ℕ, u + v + 1 = 1000872 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000870, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000873 : ∃ u v : ℕ, u + v + 1 = 1000873 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000870, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000874 : ∃ u v : ℕ, u + v + 1 = 1000874 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000870, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000875 : ∃ u v : ℕ, u + v + 1 = 1000875 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000870, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000876 : ∃ u v : ℕ, u + v + 1 = 1000876 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000875, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000877 : ∃ u v : ℕ, u + v + 1 = 1000877 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000876, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000878 : ∃ u v : ℕ, u + v + 1 = 1000878 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000876, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000879 : ∃ u v : ℕ, u + v + 1 = 1000879 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000878, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000880 : ∃ u v : ℕ, u + v + 1 = 1000880 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000878, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000881 : ∃ u v : ℕ, u + v + 1 = 1000881 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000878, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000882 : ∃ u v : ℕ, u + v + 1 = 1000882 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000878, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000883 : ∃ u v : ℕ, u + v + 1 = 1000883 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000878, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000884 : ∃ u v : ℕ, u + v + 1 = 1000884 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000876, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000885 : ∃ u v : ℕ, u + v + 1 = 1000885 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000878, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000886 : ∃ u v : ℕ, u + v + 1 = 1000886 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000885, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000887 : ∃ u v : ℕ, u + v + 1 = 1000887 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000885, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000888 : ∃ u v : ℕ, u + v + 1 = 1000888 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000889 : ∃ u v : ℕ, u + v + 1 = 1000889 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000890 : ∃ u v : ℕ, u + v + 1 = 1000890 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000891 : ∃ u v : ℕ, u + v + 1 = 1000891 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000892 : ∃ u v : ℕ, u + v + 1 = 1000892 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000891, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000893 : ∃ u v : ℕ, u + v + 1 = 1000893 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000891, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000894 : ∃ u v : ℕ, u + v + 1 = 1000894 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000893, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000895 : ∃ u v : ℕ, u + v + 1 = 1000895 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000893, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000896 : ∃ u v : ℕ, u + v + 1 = 1000896 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000893, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000897 : ∃ u v : ℕ, u + v + 1 = 1000897 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000896, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000898 : ∃ u v : ℕ, u + v + 1 = 1000898 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000896, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000899 : ∃ u v : ℕ, u + v + 1 = 1000899 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000896, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000900 : ∃ u v : ℕ, u + v + 1 = 1000900 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000896, by norm_num, by norm_num, by norm_num⟩

private theorem block_1000751_1000775 (k : ℕ) (hlo : 1000751 ≤ k) (hhi : k ≤ 1000775) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000751
  · exact exists_1000752
  · exact exists_1000753
  · exact exists_1000754
  · exact exists_1000755
  · exact exists_1000756
  · exact exists_1000757
  · exact exists_1000758
  · exact exists_1000759
  · exact exists_1000760
  · exact exists_1000761
  · exact exists_1000762
  · exact exists_1000763
  · exact exists_1000764
  · exact exists_1000765
  · exact exists_1000766
  · exact exists_1000767
  · exact exists_1000768
  · exact exists_1000769
  · exact exists_1000770
  · exact exists_1000771
  · exact exists_1000772
  · exact exists_1000773
  · exact exists_1000774
  · exact exists_1000775
private theorem block_1000776_1000800 (k : ℕ) (hlo : 1000776 ≤ k) (hhi : k ≤ 1000800) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000776
  · exact exists_1000777
  · exact exists_1000778
  · exact exists_1000779
  · exact exists_1000780
  · exact exists_1000781
  · exact exists_1000782
  · exact exists_1000783
  · exact exists_1000784
  · exact exists_1000785
  · exact exists_1000786
  · exact exists_1000787
  · exact exists_1000788
  · exact exists_1000789
  · exact exists_1000790
  · exact exists_1000791
  · exact exists_1000792
  · exact exists_1000793
  · exact exists_1000794
  · exact exists_1000795
  · exact exists_1000796
  · exact exists_1000797
  · exact exists_1000798
  · exact exists_1000799
  · exact exists_1000800
private theorem block_1000801_1000825 (k : ℕ) (hlo : 1000801 ≤ k) (hhi : k ≤ 1000825) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000801
  · exact exists_1000802
  · exact exists_1000803
  · exact exists_1000804
  · exact exists_1000805
  · exact exists_1000806
  · exact exists_1000807
  · exact exists_1000808
  · exact exists_1000809
  · exact exists_1000810
  · exact exists_1000811
  · exact exists_1000812
  · exact exists_1000813
  · exact exists_1000814
  · exact exists_1000815
  · exact exists_1000816
  · exact exists_1000817
  · exact exists_1000818
  · exact exists_1000819
  · exact exists_1000820
  · exact exists_1000821
  · exact exists_1000822
  · exact exists_1000823
  · exact exists_1000824
  · exact exists_1000825
private theorem block_1000826_1000850 (k : ℕ) (hlo : 1000826 ≤ k) (hhi : k ≤ 1000850) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000826
  · exact exists_1000827
  · exact exists_1000828
  · exact exists_1000829
  · exact exists_1000830
  · exact exists_1000831
  · exact exists_1000832
  · exact exists_1000833
  · exact exists_1000834
  · exact exists_1000835
  · exact exists_1000836
  · exact exists_1000837
  · exact exists_1000838
  · exact exists_1000839
  · exact exists_1000840
  · exact exists_1000841
  · exact exists_1000842
  · exact exists_1000843
  · exact exists_1000844
  · exact exists_1000845
  · exact exists_1000846
  · exact exists_1000847
  · exact exists_1000848
  · exact exists_1000849
  · exact exists_1000850
private theorem block_1000851_1000875 (k : ℕ) (hlo : 1000851 ≤ k) (hhi : k ≤ 1000875) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000851
  · exact exists_1000852
  · exact exists_1000853
  · exact exists_1000854
  · exact exists_1000855
  · exact exists_1000856
  · exact exists_1000857
  · exact exists_1000858
  · exact exists_1000859
  · exact exists_1000860
  · exact exists_1000861
  · exact exists_1000862
  · exact exists_1000863
  · exact exists_1000864
  · exact exists_1000865
  · exact exists_1000866
  · exact exists_1000867
  · exact exists_1000868
  · exact exists_1000869
  · exact exists_1000870
  · exact exists_1000871
  · exact exists_1000872
  · exact exists_1000873
  · exact exists_1000874
  · exact exists_1000875
private theorem block_1000876_1000900 (k : ℕ) (hlo : 1000876 ≤ k) (hhi : k ≤ 1000900) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000876
  · exact exists_1000877
  · exact exists_1000878
  · exact exists_1000879
  · exact exists_1000880
  · exact exists_1000881
  · exact exists_1000882
  · exact exists_1000883
  · exact exists_1000884
  · exact exists_1000885
  · exact exists_1000886
  · exact exists_1000887
  · exact exists_1000888
  · exact exists_1000889
  · exact exists_1000890
  · exact exists_1000891
  · exact exists_1000892
  · exact exists_1000893
  · exact exists_1000894
  · exact exists_1000895
  · exact exists_1000896
  · exact exists_1000897
  · exact exists_1000898
  · exact exists_1000899
  · exact exists_1000900

private theorem of_range (k : ℕ) (hlo : 1000751 ≤ k) (hN : k ≤ 1000900) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  rcases Nat.lt_or_ge k 1000776 with h1000776 | h1000776
  · exact block_1000751_1000775 k hlo (Nat.lt_succ_iff.mp h1000776)
  rcases Nat.lt_or_ge k 1000801 with h1000801 | h1000801
  · exact block_1000776_1000800 k h1000776 (Nat.lt_succ_iff.mp h1000801)
  rcases Nat.lt_or_ge k 1000826 with h1000826 | h1000826
  · exact block_1000801_1000825 k h1000801 (Nat.lt_succ_iff.mp h1000826)
  rcases Nat.lt_or_ge k 1000851 with h1000851 | h1000851
  · exact block_1000826_1000850 k h1000826 (Nat.lt_succ_iff.mp h1000851)
  rcases Nat.lt_or_ge k 1000876 with h1000876 | h1000876
  · exact block_1000851_1000875 k h1000851 (Nat.lt_succ_iff.mp h1000876)
  exact block_1000876_1000900 k h1000876 hN

def H1 : Prop := ∀ k : ℕ, 1000750 < k → k ≤ 1000900 → ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime

def H2 : Prop := ∀ k : ℕ, 1000900 < k → ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1000751 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1000900
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
