import OMAReductions.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a187757.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 4900 (cases in [4751, 4900]). -/

namespace OMA.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_4751 (h1 : 1 < 4751) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4751 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 4713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4752 (h1 : 1 < 4752) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4752 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨95, 4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4753 (h1 : 1 < 4753) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4753 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4752, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4754 (h1 : 1 < 4754) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4754 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4752, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4755 (h1 : 1 < 4755) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4755 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4752, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4756 (h1 : 1 < 4756) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4756 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4738, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4757 (h1 : 1 < 4757) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4757 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4756, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4758 (h1 : 1 < 4758) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4758 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4756, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4759 (h1 : 1 < 4759) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4759 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4756, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4760 (h1 : 1 < 4760) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4760 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 4713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4761 (h1 : 1 < 4761) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4761 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4756, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4762 (h1 : 1 < 4762) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4762 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4752, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4763 (h1 : 1 < 4763) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4763 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4756, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4764 (h1 : 1 < 4764) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4764 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4752, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4765 (h1 : 1 < 4765) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4765 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 4713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4766 (h1 : 1 < 4766) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4766 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4756, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4767 (h1 : 1 < 4767) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4767 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨110, 4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4768 (h1 : 1 < 4768) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4768 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4769 (h1 : 1 < 4769) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4769 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4770 (h1 : 1 < 4770) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4770 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4771 (h1 : 1 < 4771) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4771 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4738, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4772 (h1 : 1 < 4772) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4772 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4773 (h1 : 1 < 4773) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4773 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4774 (h1 : 1 < 4774) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4774 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4775 (h1 : 1 < 4775) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4775 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4752, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4776 (h1 : 1 < 4776) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4776 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4777 (h1 : 1 < 4777) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4777 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4776, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4778 (h1 : 1 < 4778) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4778 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4776, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4779 (h1 : 1 < 4779) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4779 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4776, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4780 (h1 : 1 < 4780) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4780 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨143, 4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4781 (h1 : 1 < 4781) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4781 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4776, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4782 (h1 : 1 < 4782) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4782 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4752, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4783 (h1 : 1 < 4783) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4783 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4776, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4784 (h1 : 1 < 4784) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4784 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4785 (h1 : 1 < 4785) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4785 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4786 (h1 : 1 < 4786) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4786 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4776, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4787 (h1 : 1 < 4787) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4787 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨270, 4517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4788 (h1 : 1 < 4788) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4788 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4776, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4789 (h1 : 1 < 4789) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4789 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4790 (h1 : 1 < 4790) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4790 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4791 (h1 : 1 < 4791) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4791 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨175, 4616, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4792 (h1 : 1 < 4792) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4792 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4793 (h1 : 1 < 4793) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4793 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4776, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4794 (h1 : 1 < 4794) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4794 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4776, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4795 (h1 : 1 < 4795) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4795 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨138, 4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4796 (h1 : 1 < 4796) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4796 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4797 (h1 : 1 < 4797) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4797 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4798 (h1 : 1 < 4798) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4798 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨175, 4623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4799 (h1 : 1 < 4799) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4799 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4798, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4800 (h1 : 1 < 4800) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4800 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4798, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4801 (h1 : 1 < 4801) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4801 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4798, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4802 (h1 : 1 < 4802) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4802 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨175, 4627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4803 (h1 : 1 < 4803) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4803 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4802, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4804 (h1 : 1 < 4804) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4804 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4802, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4805 (h1 : 1 < 4805) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4805 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4802, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4806 (h1 : 1 < 4806) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4806 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4776, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4807 (h1 : 1 < 4807) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4807 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4802, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4808 (h1 : 1 < 4808) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4808 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4798, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4809 (h1 : 1 < 4809) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4809 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4802, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4810 (h1 : 1 < 4810) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4810 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4798, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4811 (h1 : 1 < 4811) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4811 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4812 (h1 : 1 < 4812) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4812 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4813 (h1 : 1 < 4813) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4813 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4814 (h1 : 1 < 4814) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4814 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4815 (h1 : 1 < 4815) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4815 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4798, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4816 (h1 : 1 < 4816) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4816 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4817 (h1 : 1 < 4817) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4817 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨800, 4017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4818 (h1 : 1 < 4818) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4818 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4819 (h1 : 1 < 4819) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4819 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4802, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4820 (h1 : 1 < 4820) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4820 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4802, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4821 (h1 : 1 < 4821) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4821 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4822 (h1 : 1 < 4822) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4822 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 4752, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4823 (h1 : 1 < 4823) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4823 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4824 (h1 : 1 < 4824) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4824 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨72, 4752, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4825 (h1 : 1 < 4825) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4825 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4802, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4826 (h1 : 1 < 4826) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4826 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 4756, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4827 (h1 : 1 < 4827) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4827 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4802, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4828 (h1 : 1 < 4828) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4828 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4829 (h1 : 1 < 4829) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4829 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4830 (h1 : 1 < 4830) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4830 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4798, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4831 (h1 : 1 < 4831) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4831 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4798, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4832 (h1 : 1 < 4832) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4832 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4802, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4833 (h1 : 1 < 4833) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4833 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨77, 4756, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4834 (h1 : 1 < 4834) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4834 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4835 (h1 : 1 < 4835) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4835 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4802, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4836 (h1 : 1 < 4836) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4836 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4837 (h1 : 1 < 4837) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4837 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4836, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4838 (h1 : 1 < 4838) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4838 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4839 (h1 : 1 < 4839) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4839 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4840 (h1 : 1 < 4840) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4840 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4841 (h1 : 1 < 4841) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4841 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4836, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4842 (h1 : 1 < 4842) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4842 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4843 (h1 : 1 < 4843) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4843 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4836, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4844 (h1 : 1 < 4844) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4844 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4845 (h1 : 1 < 4845) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4845 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4846 (h1 : 1 < 4846) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4846 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4847 (h1 : 1 < 4847) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4847 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4848 (h1 : 1 < 4848) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4848 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4849 (h1 : 1 < 4849) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4849 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4850 (h1 : 1 < 4850) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4850 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4851 (h1 : 1 < 4851) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4851 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4852 (h1 : 1 < 4852) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4852 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨100, 4752, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4853 (h1 : 1 < 4853) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4853 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4854 (h1 : 1 < 4854) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4854 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4855 (h1 : 1 < 4855) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4855 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4856 (h1 : 1 < 4856) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4856 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 4811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4857 (h1 : 1 < 4857) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4857 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨220, 4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4858 (h1 : 1 < 4858) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4858 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 4811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4859 (h1 : 1 < 4859) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4859 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4836, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4860 (h1 : 1 < 4860) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4860 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4861 (h1 : 1 < 4861) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4861 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4862 (h1 : 1 < 4862) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4862 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4863 (h1 : 1 < 4863) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4863 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 4811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4864 (h1 : 1 < 4864) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4864 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨242, 4622, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4865 (h1 : 1 < 4865) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4865 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨238, 4627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4866 (h1 : 1 < 4866) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4866 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4867 (h1 : 1 < 4867) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4867 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4868 (h1 : 1 < 4868) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4868 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4869 (h1 : 1 < 4869) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4869 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4870 (h1 : 1 < 4870) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4870 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4871 (h1 : 1 < 4871) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4871 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨95, 4776, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4872 (h1 : 1 < 4872) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4872 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 4802, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4873 (h1 : 1 < 4873) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4873 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4874 (h1 : 1 < 4874) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4874 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 4836, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4875 (h1 : 1 < 4875) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4875 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4876 (h1 : 1 < 4876) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4876 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4877 (h1 : 1 < 4877) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4877 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4878 (h1 : 1 < 4878) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4878 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨107, 4771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4879 (h1 : 1 < 4879) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4879 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨77, 4802, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4880 (h1 : 1 < 4880) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4880 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨247, 4633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4881 (h1 : 1 < 4881) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4881 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 4843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4882 (h1 : 1 < 4882) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4882 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 4837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4883 (h1 : 1 < 4883) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4883 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4884 (h1 : 1 < 4884) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4884 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 4837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4885 (h1 : 1 < 4885) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4885 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨87, 4798, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4886 (h1 : 1 < 4886) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4886 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨110, 4776, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4887 (h1 : 1 < 4887) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4887 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨135, 4752, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4888 (h1 : 1 < 4888) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4888 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 4843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4889 (h1 : 1 < 4889) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4889 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 4837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4890 (h1 : 1 < 4890) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4890 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 4843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4891 (h1 : 1 < 4891) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4891 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨135, 4756, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4892 (h1 : 1 < 4892) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4892 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨270, 4622, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4893 (h1 : 1 < 4893) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4893 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨95, 4798, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4894 (h1 : 1 < 4894) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4894 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨58, 4836, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4895 (h1 : 1 < 4895) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4895 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 4843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4896 (h1 : 1 < 4896) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4896 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨325, 4571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4897 (h1 : 1 < 4897) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4897 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨95, 4802, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4898 (h1 : 1 < 4898) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4898 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4899 (h1 : 1 < 4899) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4899 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4900 (h1 : 1 < 4900) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4900 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_4751_4775 (n : ℕ) (hlo : 4751 ≤ n) (hhi : n ≤ 4775) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4751 h0
  · exact exists_4752 h0
  · exact exists_4753 h0
  · exact exists_4754 h0
  · exact exists_4755 h0
  · exact exists_4756 h0
  · exact exists_4757 h0
  · exact exists_4758 h0
  · exact exists_4759 h0
  · exact exists_4760 h0
  · exact exists_4761 h0
  · exact exists_4762 h0
  · exact exists_4763 h0
  · exact exists_4764 h0
  · exact exists_4765 h0
  · exact exists_4766 h0
  · exact exists_4767 h0
  · exact exists_4768 h0
  · exact exists_4769 h0
  · exact exists_4770 h0
  · exact exists_4771 h0
  · exact exists_4772 h0
  · exact exists_4773 h0
  · exact exists_4774 h0
  · exact exists_4775 h0
private theorem block_4776_4800 (n : ℕ) (hlo : 4776 ≤ n) (hhi : n ≤ 4800) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4776 h0
  · exact exists_4777 h0
  · exact exists_4778 h0
  · exact exists_4779 h0
  · exact exists_4780 h0
  · exact exists_4781 h0
  · exact exists_4782 h0
  · exact exists_4783 h0
  · exact exists_4784 h0
  · exact exists_4785 h0
  · exact exists_4786 h0
  · exact exists_4787 h0
  · exact exists_4788 h0
  · exact exists_4789 h0
  · exact exists_4790 h0
  · exact exists_4791 h0
  · exact exists_4792 h0
  · exact exists_4793 h0
  · exact exists_4794 h0
  · exact exists_4795 h0
  · exact exists_4796 h0
  · exact exists_4797 h0
  · exact exists_4798 h0
  · exact exists_4799 h0
  · exact exists_4800 h0
private theorem block_4801_4825 (n : ℕ) (hlo : 4801 ≤ n) (hhi : n ≤ 4825) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4801 h0
  · exact exists_4802 h0
  · exact exists_4803 h0
  · exact exists_4804 h0
  · exact exists_4805 h0
  · exact exists_4806 h0
  · exact exists_4807 h0
  · exact exists_4808 h0
  · exact exists_4809 h0
  · exact exists_4810 h0
  · exact exists_4811 h0
  · exact exists_4812 h0
  · exact exists_4813 h0
  · exact exists_4814 h0
  · exact exists_4815 h0
  · exact exists_4816 h0
  · exact exists_4817 h0
  · exact exists_4818 h0
  · exact exists_4819 h0
  · exact exists_4820 h0
  · exact exists_4821 h0
  · exact exists_4822 h0
  · exact exists_4823 h0
  · exact exists_4824 h0
  · exact exists_4825 h0
private theorem block_4826_4850 (n : ℕ) (hlo : 4826 ≤ n) (hhi : n ≤ 4850) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4826 h0
  · exact exists_4827 h0
  · exact exists_4828 h0
  · exact exists_4829 h0
  · exact exists_4830 h0
  · exact exists_4831 h0
  · exact exists_4832 h0
  · exact exists_4833 h0
  · exact exists_4834 h0
  · exact exists_4835 h0
  · exact exists_4836 h0
  · exact exists_4837 h0
  · exact exists_4838 h0
  · exact exists_4839 h0
  · exact exists_4840 h0
  · exact exists_4841 h0
  · exact exists_4842 h0
  · exact exists_4843 h0
  · exact exists_4844 h0
  · exact exists_4845 h0
  · exact exists_4846 h0
  · exact exists_4847 h0
  · exact exists_4848 h0
  · exact exists_4849 h0
  · exact exists_4850 h0
private theorem block_4851_4875 (n : ℕ) (hlo : 4851 ≤ n) (hhi : n ≤ 4875) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4851 h0
  · exact exists_4852 h0
  · exact exists_4853 h0
  · exact exists_4854 h0
  · exact exists_4855 h0
  · exact exists_4856 h0
  · exact exists_4857 h0
  · exact exists_4858 h0
  · exact exists_4859 h0
  · exact exists_4860 h0
  · exact exists_4861 h0
  · exact exists_4862 h0
  · exact exists_4863 h0
  · exact exists_4864 h0
  · exact exists_4865 h0
  · exact exists_4866 h0
  · exact exists_4867 h0
  · exact exists_4868 h0
  · exact exists_4869 h0
  · exact exists_4870 h0
  · exact exists_4871 h0
  · exact exists_4872 h0
  · exact exists_4873 h0
  · exact exists_4874 h0
  · exact exists_4875 h0
private theorem block_4876_4900 (n : ℕ) (hlo : 4876 ≤ n) (hhi : n ≤ 4900) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4876 h0
  · exact exists_4877 h0
  · exact exists_4878 h0
  · exact exists_4879 h0
  · exact exists_4880 h0
  · exact exists_4881 h0
  · exact exists_4882 h0
  · exact exists_4883 h0
  · exact exists_4884 h0
  · exact exists_4885 h0
  · exact exists_4886 h0
  · exact exists_4887 h0
  · exact exists_4888 h0
  · exact exists_4889 h0
  · exact exists_4890 h0
  · exact exists_4891 h0
  · exact exists_4892 h0
  · exact exists_4893 h0
  · exact exists_4894 h0
  · exact exists_4895 h0
  · exact exists_4896 h0
  · exact exists_4897 h0
  · exact exists_4898 h0
  · exact exists_4899 h0
  · exact exists_4900 h0

private theorem of_range (n : ℕ) (hlo : 4751 ≤ n) (hN : n ≤ 4900) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  rcases Nat.lt_or_ge n 4776 with h4776 | h4776
  · exact block_4751_4775 n hlo (Nat.lt_succ_iff.mp h4776) h0
  rcases Nat.lt_or_ge n 4801 with h4801 | h4801
  · exact block_4776_4800 n h4776 (Nat.lt_succ_iff.mp h4801) h0
  rcases Nat.lt_or_ge n 4826 with h4826 | h4826
  · exact block_4801_4825 n h4801 (Nat.lt_succ_iff.mp h4826) h0
  rcases Nat.lt_or_ge n 4851 with h4851 | h4851
  · exact block_4826_4850 n h4826 (Nat.lt_succ_iff.mp h4851) h0
  rcases Nat.lt_or_ge n 4876 with h4876 | h4876
  · exact block_4851_4875 n h4851 (Nat.lt_succ_iff.mp h4876) h0
  exact block_4876_4900 n h4876 hN h0

def H1 : Prop := ∀ n : ℕ, 4750 < n → n ≤ 4900 → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

def H2 : Prop := ∀ n : ℕ, 4900 < n → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 4751 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 4900
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
