import OMAReductions.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a171751.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 4870 (cases in [4721, 4870]). -/

namespace OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_4721 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4721 ∧ (4721 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4722 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4722 ∧ (4722 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4723 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4723 ∧ (4723 * k + 1).Prime :=
  ⟨34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4724 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4724 ∧ (4724 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4725 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4725 ∧ (4725 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4726 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4726 ∧ (4726 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4727 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4727 ∧ (4727 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4728 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4728 ∧ (4728 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4729 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4729 ∧ (4729 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4730 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4730 ∧ (4730 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4731 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4731 ∧ (4731 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4732 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4732 ∧ (4732 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4733 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4733 ∧ (4733 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4734 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4734 ∧ (4734 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4735 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4735 ∧ (4735 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4736 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4736 ∧ (4736 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4737 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4737 ∧ (4737 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4738 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4738 ∧ (4738 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4739 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4739 ∧ (4739 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4740 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4740 ∧ (4740 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4741 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4741 ∧ (4741 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4742 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4742 ∧ (4742 * k + 1).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4743 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4743 ∧ (4743 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4744 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4744 ∧ (4744 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4745 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4745 ∧ (4745 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4746 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4746 ∧ (4746 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4747 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4747 ∧ (4747 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4748 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4748 ∧ (4748 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4749 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4749 ∧ (4749 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4750 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4750 ∧ (4750 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4751 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4751 ∧ (4751 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4752 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4752 ∧ (4752 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4753 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4753 ∧ (4753 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4754 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4754 ∧ (4754 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4755 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4755 ∧ (4755 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4756 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4756 ∧ (4756 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4757 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4757 ∧ (4757 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4758 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4758 ∧ (4758 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4759 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4759 ∧ (4759 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4760 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4760 ∧ (4760 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4761 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4761 ∧ (4761 * k + 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4762 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4762 ∧ (4762 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4763 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4763 ∧ (4763 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4764 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4764 ∧ (4764 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4765 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4765 ∧ (4765 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4766 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4766 ∧ (4766 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4767 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4767 ∧ (4767 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4768 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4768 ∧ (4768 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4769 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4769 ∧ (4769 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4770 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4770 ∧ (4770 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4771 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4771 ∧ (4771 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4772 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4772 ∧ (4772 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4773 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4773 ∧ (4773 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4774 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4774 ∧ (4774 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4775 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4775 ∧ (4775 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4776 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4776 ∧ (4776 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4777 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4777 ∧ (4777 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4778 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4778 ∧ (4778 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4779 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4779 ∧ (4779 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4780 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4780 ∧ (4780 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4781 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4781 ∧ (4781 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4782 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4782 ∧ (4782 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4783 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4783 ∧ (4783 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4784 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4784 ∧ (4784 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4785 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4785 ∧ (4785 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4786 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4786 ∧ (4786 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4787 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4787 ∧ (4787 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4788 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4788 ∧ (4788 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4789 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4789 ∧ (4789 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4790 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4790 ∧ (4790 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4791 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4791 ∧ (4791 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4792 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4792 ∧ (4792 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4793 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4793 ∧ (4793 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4794 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4794 ∧ (4794 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4795 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4795 ∧ (4795 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4796 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4796 ∧ (4796 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4797 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4797 ∧ (4797 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4798 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4798 ∧ (4798 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4799 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4799 ∧ (4799 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4800 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4800 ∧ (4800 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4801 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4801 ∧ (4801 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4802 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4802 ∧ (4802 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4803 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4803 ∧ (4803 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4804 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4804 ∧ (4804 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4805 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4805 ∧ (4805 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4806 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4806 ∧ (4806 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4807 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4807 ∧ (4807 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4808 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4808 ∧ (4808 * k + 1).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4809 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4809 ∧ (4809 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4810 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4810 ∧ (4810 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4811 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4811 ∧ (4811 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4812 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4812 ∧ (4812 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4813 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4813 ∧ (4813 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4814 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4814 ∧ (4814 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4815 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4815 ∧ (4815 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4816 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4816 ∧ (4816 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4817 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4817 ∧ (4817 * k + 1).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4818 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4818 ∧ (4818 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4819 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4819 ∧ (4819 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4820 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4820 ∧ (4820 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4821 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4821 ∧ (4821 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4822 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4822 ∧ (4822 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4823 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4823 ∧ (4823 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4824 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4824 ∧ (4824 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4825 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4825 ∧ (4825 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4826 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4826 ∧ (4826 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4827 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4827 ∧ (4827 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4828 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4828 ∧ (4828 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4829 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4829 ∧ (4829 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4830 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4830 ∧ (4830 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4831 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4831 ∧ (4831 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4832 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4832 ∧ (4832 * k + 1).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4833 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4833 ∧ (4833 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4834 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4834 ∧ (4834 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4835 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4835 ∧ (4835 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4836 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4836 ∧ (4836 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4837 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4837 ∧ (4837 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4838 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4838 ∧ (4838 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4839 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4839 ∧ (4839 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4840 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4840 ∧ (4840 * k + 1).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4841 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4841 ∧ (4841 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4842 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4842 ∧ (4842 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4843 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4843 ∧ (4843 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4844 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4844 ∧ (4844 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4845 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4845 ∧ (4845 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4846 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4846 ∧ (4846 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4847 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4847 ∧ (4847 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4848 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4848 ∧ (4848 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4849 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4849 ∧ (4849 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4850 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4850 ∧ (4850 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4851 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4851 ∧ (4851 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4852 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4852 ∧ (4852 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4853 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4853 ∧ (4853 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4854 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4854 ∧ (4854 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4855 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4855 ∧ (4855 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4856 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4856 ∧ (4856 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4857 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4857 ∧ (4857 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4858 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4858 ∧ (4858 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4859 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4859 ∧ (4859 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4860 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4860 ∧ (4860 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4861 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4861 ∧ (4861 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4862 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4862 ∧ (4862 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4863 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4863 ∧ (4863 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4864 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4864 ∧ (4864 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4865 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4865 ∧ (4865 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4866 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4866 ∧ (4866 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4867 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4867 ∧ (4867 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4868 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4868 ∧ (4868 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4869 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4869 ∧ (4869 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4870 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4870 ∧ (4870 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩

private theorem block_4721_4745 (n : ℕ) (hlo : 4721 ≤ n) (hhi : n ≤ 4745) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4721
  · exact exists_4722
  · exact exists_4723
  · exact exists_4724
  · exact exists_4725
  · exact exists_4726
  · exact exists_4727
  · exact exists_4728
  · exact exists_4729
  · exact exists_4730
  · exact exists_4731
  · exact exists_4732
  · exact exists_4733
  · exact exists_4734
  · exact exists_4735
  · exact exists_4736
  · exact exists_4737
  · exact exists_4738
  · exact exists_4739
  · exact exists_4740
  · exact exists_4741
  · exact exists_4742
  · exact exists_4743
  · exact exists_4744
  · exact exists_4745
private theorem block_4746_4770 (n : ℕ) (hlo : 4746 ≤ n) (hhi : n ≤ 4770) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4746
  · exact exists_4747
  · exact exists_4748
  · exact exists_4749
  · exact exists_4750
  · exact exists_4751
  · exact exists_4752
  · exact exists_4753
  · exact exists_4754
  · exact exists_4755
  · exact exists_4756
  · exact exists_4757
  · exact exists_4758
  · exact exists_4759
  · exact exists_4760
  · exact exists_4761
  · exact exists_4762
  · exact exists_4763
  · exact exists_4764
  · exact exists_4765
  · exact exists_4766
  · exact exists_4767
  · exact exists_4768
  · exact exists_4769
  · exact exists_4770
private theorem block_4771_4795 (n : ℕ) (hlo : 4771 ≤ n) (hhi : n ≤ 4795) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4771
  · exact exists_4772
  · exact exists_4773
  · exact exists_4774
  · exact exists_4775
  · exact exists_4776
  · exact exists_4777
  · exact exists_4778
  · exact exists_4779
  · exact exists_4780
  · exact exists_4781
  · exact exists_4782
  · exact exists_4783
  · exact exists_4784
  · exact exists_4785
  · exact exists_4786
  · exact exists_4787
  · exact exists_4788
  · exact exists_4789
  · exact exists_4790
  · exact exists_4791
  · exact exists_4792
  · exact exists_4793
  · exact exists_4794
  · exact exists_4795
private theorem block_4796_4820 (n : ℕ) (hlo : 4796 ≤ n) (hhi : n ≤ 4820) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4796
  · exact exists_4797
  · exact exists_4798
  · exact exists_4799
  · exact exists_4800
  · exact exists_4801
  · exact exists_4802
  · exact exists_4803
  · exact exists_4804
  · exact exists_4805
  · exact exists_4806
  · exact exists_4807
  · exact exists_4808
  · exact exists_4809
  · exact exists_4810
  · exact exists_4811
  · exact exists_4812
  · exact exists_4813
  · exact exists_4814
  · exact exists_4815
  · exact exists_4816
  · exact exists_4817
  · exact exists_4818
  · exact exists_4819
  · exact exists_4820
private theorem block_4821_4845 (n : ℕ) (hlo : 4821 ≤ n) (hhi : n ≤ 4845) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4821
  · exact exists_4822
  · exact exists_4823
  · exact exists_4824
  · exact exists_4825
  · exact exists_4826
  · exact exists_4827
  · exact exists_4828
  · exact exists_4829
  · exact exists_4830
  · exact exists_4831
  · exact exists_4832
  · exact exists_4833
  · exact exists_4834
  · exact exists_4835
  · exact exists_4836
  · exact exists_4837
  · exact exists_4838
  · exact exists_4839
  · exact exists_4840
  · exact exists_4841
  · exact exists_4842
  · exact exists_4843
  · exact exists_4844
  · exact exists_4845
private theorem block_4846_4870 (n : ℕ) (hlo : 4846 ≤ n) (hhi : n ≤ 4870) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4846
  · exact exists_4847
  · exact exists_4848
  · exact exists_4849
  · exact exists_4850
  · exact exists_4851
  · exact exists_4852
  · exact exists_4853
  · exact exists_4854
  · exact exists_4855
  · exact exists_4856
  · exact exists_4857
  · exact exists_4858
  · exact exists_4859
  · exact exists_4860
  · exact exists_4861
  · exact exists_4862
  · exact exists_4863
  · exact exists_4864
  · exact exists_4865
  · exact exists_4866
  · exact exists_4867
  · exact exists_4868
  · exact exists_4869
  · exact exists_4870

private theorem of_range (n : ℕ) (hlo : 4721 ≤ n) (hN : n ≤ 4870) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  rcases Nat.lt_or_ge n 4746 with h4746 | h4746
  · exact block_4721_4745 n hlo (Nat.lt_succ_iff.mp h4746)
  rcases Nat.lt_or_ge n 4771 with h4771 | h4771
  · exact block_4746_4770 n h4746 (Nat.lt_succ_iff.mp h4771)
  rcases Nat.lt_or_ge n 4796 with h4796 | h4796
  · exact block_4771_4795 n h4771 (Nat.lt_succ_iff.mp h4796)
  rcases Nat.lt_or_ge n 4821 with h4821 | h4821
  · exact block_4796_4820 n h4796 (Nat.lt_succ_iff.mp h4821)
  rcases Nat.lt_or_ge n 4846 with h4846 | h4846
  · exact block_4821_4845 n h4821 (Nat.lt_succ_iff.mp h4846)
  exact block_4846_4870 n h4846 hN

def H1 : Prop := ∀ n : ℕ, 4720 < n → n ≤ 4870 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

def H2 : Prop := ∀ n : ℕ, 4870 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 4721 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 4870
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
