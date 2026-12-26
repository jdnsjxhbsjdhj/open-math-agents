import OMAReductions.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a232109.R1.H2.R1.H1.R1.H2.R1.H2.R1 at m = 933 (cases in [784, 933]). -/

namespace OMA.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_784 (hnp : ¬ (3 * 784 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 784 ∧ (6 * k + 5).Prime ∧ (3 * 784 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_785 (hnp : ¬ (3 * 785 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 785 ∧ (6 * k + 5).Prime ∧ (3 * 785 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_786 (hnp : ¬ (3 * 786 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 786 ∧ (6 * k + 5).Prime ∧ (3 * 786 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_787 (hnp : ¬ (3 * 787 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 787 ∧ (6 * k + 5).Prime ∧ (3 * 787 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_788 (hnp : ¬ (3 * 788 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 788 ∧ (6 * k + 5).Prime ∧ (3 * 788 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_789 (hnp : ¬ (3 * 789 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 789 ∧ (6 * k + 5).Prime ∧ (3 * 789 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_790 (hnp : ¬ (3 * 790 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 790 ∧ (6 * k + 5).Prime ∧ (3 * 790 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_791 (hnp : ¬ (3 * 791 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 791 ∧ (6 * k + 5).Prime ∧ (3 * 791 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_792 (hnp : ¬ (3 * 792 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 792 ∧ (6 * k + 5).Prime ∧ (3 * 792 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_793 (hnp : ¬ (3 * 793 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 793 ∧ (6 * k + 5).Prime ∧ (3 * 793 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_794 (hnp : ¬ (3 * 794 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 794 ∧ (6 * k + 5).Prime ∧ (3 * 794 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_795 (hnp : ¬ (3 * 795 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 795 ∧ (6 * k + 5).Prime ∧ (3 * 795 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_796 (hnp : ¬ (3 * 796 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 796 ∧ (6 * k + 5).Prime ∧ (3 * 796 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_797 (hnp : ¬ (3 * 797 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 797 ∧ (6 * k + 5).Prime ∧ (3 * 797 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_798 (hnp : ¬ (3 * 798 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 798 ∧ (6 * k + 5).Prime ∧ (3 * 798 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_799 (hnp : ¬ (3 * 799 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 799 ∧ (6 * k + 5).Prime ∧ (3 * 799 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_800 (hnp : ¬ (3 * 800 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 800 ∧ (6 * k + 5).Prime ∧ (3 * 800 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_801 (hnp : ¬ (3 * 801 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 801 ∧ (6 * k + 5).Prime ∧ (3 * 801 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_802 (hnp : ¬ (3 * 802 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 802 ∧ (6 * k + 5).Prime ∧ (3 * 802 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_803 (hnp : ¬ (3 * 803 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 803 ∧ (6 * k + 5).Prime ∧ (3 * 803 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_804 (hnp : ¬ (3 * 804 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 804 ∧ (6 * k + 5).Prime ∧ (3 * 804 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_805 (hnp : ¬ (3 * 805 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 805 ∧ (6 * k + 5).Prime ∧ (3 * 805 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_806 (hnp : ¬ (3 * 806 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 806 ∧ (6 * k + 5).Prime ∧ (3 * 806 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_807 (hnp : ¬ (3 * 807 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 807 ∧ (6 * k + 5).Prime ∧ (3 * 807 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_808 (hnp : ¬ (3 * 808 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 808 ∧ (6 * k + 5).Prime ∧ (3 * 808 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_809 (hnp : ¬ (3 * 809 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 809 ∧ (6 * k + 5).Prime ∧ (3 * 809 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_810 (hnp : ¬ (3 * 810 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 810 ∧ (6 * k + 5).Prime ∧ (3 * 810 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_811 (hnp : ¬ (3 * 811 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 811 ∧ (6 * k + 5).Prime ∧ (3 * 811 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_812 (hnp : ¬ (3 * 812 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 812 ∧ (6 * k + 5).Prime ∧ (3 * 812 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_813 (hnp : ¬ (3 * 813 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 813 ∧ (6 * k + 5).Prime ∧ (3 * 813 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_814 (hnp : ¬ (3 * 814 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 814 ∧ (6 * k + 5).Prime ∧ (3 * 814 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_815 (hnp : ¬ (3 * 815 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 815 ∧ (6 * k + 5).Prime ∧ (3 * 815 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_816 (hnp : ¬ (3 * 816 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 816 ∧ (6 * k + 5).Prime ∧ (3 * 816 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_817 (hnp : ¬ (3 * 817 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 817 ∧ (6 * k + 5).Prime ∧ (3 * 817 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_818 (hnp : ¬ (3 * 818 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 818 ∧ (6 * k + 5).Prime ∧ (3 * 818 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_819 (hnp : ¬ (3 * 819 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 819 ∧ (6 * k + 5).Prime ∧ (3 * 819 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_820 (hnp : ¬ (3 * 820 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 820 ∧ (6 * k + 5).Prime ∧ (3 * 820 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_821 (hnp : ¬ (3 * 821 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 821 ∧ (6 * k + 5).Prime ∧ (3 * 821 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_822 (hnp : ¬ (3 * 822 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 822 ∧ (6 * k + 5).Prime ∧ (3 * 822 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_823 (hnp : ¬ (3 * 823 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 823 ∧ (6 * k + 5).Prime ∧ (3 * 823 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_824 (hnp : ¬ (3 * 824 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 824 ∧ (6 * k + 5).Prime ∧ (3 * 824 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_825 (hnp : ¬ (3 * 825 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 825 ∧ (6 * k + 5).Prime ∧ (3 * 825 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_826 (hnp : ¬ (3 * 826 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 826 ∧ (6 * k + 5).Prime ∧ (3 * 826 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_827 (hnp : ¬ (3 * 827 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 827 ∧ (6 * k + 5).Prime ∧ (3 * 827 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_828 (hnp : ¬ (3 * 828 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 828 ∧ (6 * k + 5).Prime ∧ (3 * 828 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_829 (hnp : ¬ (3 * 829 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 829 ∧ (6 * k + 5).Prime ∧ (3 * 829 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_830 (hnp : ¬ (3 * 830 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 830 ∧ (6 * k + 5).Prime ∧ (3 * 830 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_831 (hnp : ¬ (3 * 831 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 831 ∧ (6 * k + 5).Prime ∧ (3 * 831 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_832 (hnp : ¬ (3 * 832 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 832 ∧ (6 * k + 5).Prime ∧ (3 * 832 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_833 (hnp : ¬ (3 * 833 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 833 ∧ (6 * k + 5).Prime ∧ (3 * 833 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_834 (hnp : ¬ (3 * 834 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 834 ∧ (6 * k + 5).Prime ∧ (3 * 834 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_835 (hnp : ¬ (3 * 835 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 835 ∧ (6 * k + 5).Prime ∧ (3 * 835 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_836 (hnp : ¬ (3 * 836 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 836 ∧ (6 * k + 5).Prime ∧ (3 * 836 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_837 (hnp : ¬ (3 * 837 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 837 ∧ (6 * k + 5).Prime ∧ (3 * 837 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_838 (hnp : ¬ (3 * 838 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 838 ∧ (6 * k + 5).Prime ∧ (3 * 838 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_839 (hnp : ¬ (3 * 839 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 839 ∧ (6 * k + 5).Prime ∧ (3 * 839 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_840 (hnp : ¬ (3 * 840 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 840 ∧ (6 * k + 5).Prime ∧ (3 * 840 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_841 (hnp : ¬ (3 * 841 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 841 ∧ (6 * k + 5).Prime ∧ (3 * 841 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_842 (hnp : ¬ (3 * 842 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 842 ∧ (6 * k + 5).Prime ∧ (3 * 842 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_843 (hnp : ¬ (3 * 843 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 843 ∧ (6 * k + 5).Prime ∧ (3 * 843 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_844 (hnp : ¬ (3 * 844 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 844 ∧ (6 * k + 5).Prime ∧ (3 * 844 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_845 (hnp : ¬ (3 * 845 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 845 ∧ (6 * k + 5).Prime ∧ (3 * 845 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_846 (hnp : ¬ (3 * 846 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 846 ∧ (6 * k + 5).Prime ∧ (3 * 846 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_847 (hnp : ¬ (3 * 847 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 847 ∧ (6 * k + 5).Prime ∧ (3 * 847 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_848 (hnp : ¬ (3 * 848 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 848 ∧ (6 * k + 5).Prime ∧ (3 * 848 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_849 (hnp : ¬ (3 * 849 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 849 ∧ (6 * k + 5).Prime ∧ (3 * 849 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_850 (hnp : ¬ (3 * 850 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 850 ∧ (6 * k + 5).Prime ∧ (3 * 850 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_851 (hnp : ¬ (3 * 851 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 851 ∧ (6 * k + 5).Prime ∧ (3 * 851 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_852 (hnp : ¬ (3 * 852 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 852 ∧ (6 * k + 5).Prime ∧ (3 * 852 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_853 (hnp : ¬ (3 * 853 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 853 ∧ (6 * k + 5).Prime ∧ (3 * 853 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_854 (hnp : ¬ (3 * 854 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 854 ∧ (6 * k + 5).Prime ∧ (3 * 854 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_855 (hnp : ¬ (3 * 855 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 855 ∧ (6 * k + 5).Prime ∧ (3 * 855 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_856 (hnp : ¬ (3 * 856 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 856 ∧ (6 * k + 5).Prime ∧ (3 * 856 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_857 (hnp : ¬ (3 * 857 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 857 ∧ (6 * k + 5).Prime ∧ (3 * 857 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_858 (hnp : ¬ (3 * 858 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 858 ∧ (6 * k + 5).Prime ∧ (3 * 858 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_859 (hnp : ¬ (3 * 859 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 859 ∧ (6 * k + 5).Prime ∧ (3 * 859 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_860 (hnp : ¬ (3 * 860 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 860 ∧ (6 * k + 5).Prime ∧ (3 * 860 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_861 (hnp : ¬ (3 * 861 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 861 ∧ (6 * k + 5).Prime ∧ (3 * 861 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_862 (hnp : ¬ (3 * 862 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 862 ∧ (6 * k + 5).Prime ∧ (3 * 862 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_863 (hnp : ¬ (3 * 863 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 863 ∧ (6 * k + 5).Prime ∧ (3 * 863 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_864 (hnp : ¬ (3 * 864 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 864 ∧ (6 * k + 5).Prime ∧ (3 * 864 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_865 (hnp : ¬ (3 * 865 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 865 ∧ (6 * k + 5).Prime ∧ (3 * 865 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_866 (hnp : ¬ (3 * 866 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 866 ∧ (6 * k + 5).Prime ∧ (3 * 866 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_867 (hnp : ¬ (3 * 867 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 867 ∧ (6 * k + 5).Prime ∧ (3 * 867 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_868 (hnp : ¬ (3 * 868 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 868 ∧ (6 * k + 5).Prime ∧ (3 * 868 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_869 (hnp : ¬ (3 * 869 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 869 ∧ (6 * k + 5).Prime ∧ (3 * 869 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_870 (hnp : ¬ (3 * 870 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 870 ∧ (6 * k + 5).Prime ∧ (3 * 870 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_871 (hnp : ¬ (3 * 871 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 871 ∧ (6 * k + 5).Prime ∧ (3 * 871 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_872 (hnp : ¬ (3 * 872 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 872 ∧ (6 * k + 5).Prime ∧ (3 * 872 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_873 (hnp : ¬ (3 * 873 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 873 ∧ (6 * k + 5).Prime ∧ (3 * 873 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_874 (hnp : ¬ (3 * 874 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 874 ∧ (6 * k + 5).Prime ∧ (3 * 874 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_875 (hnp : ¬ (3 * 875 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 875 ∧ (6 * k + 5).Prime ∧ (3 * 875 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_876 (hnp : ¬ (3 * 876 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 876 ∧ (6 * k + 5).Prime ∧ (3 * 876 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_877 (hnp : ¬ (3 * 877 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 877 ∧ (6 * k + 5).Prime ∧ (3 * 877 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_878 (hnp : ¬ (3 * 878 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 878 ∧ (6 * k + 5).Prime ∧ (3 * 878 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_879 (hnp : ¬ (3 * 879 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 879 ∧ (6 * k + 5).Prime ∧ (3 * 879 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_880 (hnp : ¬ (3 * 880 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 880 ∧ (6 * k + 5).Prime ∧ (3 * 880 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_881 (hnp : ¬ (3 * 881 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 881 ∧ (6 * k + 5).Prime ∧ (3 * 881 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_882 (hnp : ¬ (3 * 882 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 882 ∧ (6 * k + 5).Prime ∧ (3 * 882 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_883 (hnp : ¬ (3 * 883 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 883 ∧ (6 * k + 5).Prime ∧ (3 * 883 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_884 (hnp : ¬ (3 * 884 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 884 ∧ (6 * k + 5).Prime ∧ (3 * 884 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_885 (hnp : ¬ (3 * 885 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 885 ∧ (6 * k + 5).Prime ∧ (3 * 885 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_886 (hnp : ¬ (3 * 886 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 886 ∧ (6 * k + 5).Prime ∧ (3 * 886 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_887 (hnp : ¬ (3 * 887 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 887 ∧ (6 * k + 5).Prime ∧ (3 * 887 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_888 (hnp : ¬ (3 * 888 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 888 ∧ (6 * k + 5).Prime ∧ (3 * 888 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_889 (hnp : ¬ (3 * 889 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 889 ∧ (6 * k + 5).Prime ∧ (3 * 889 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_890 (hnp : ¬ (3 * 890 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 890 ∧ (6 * k + 5).Prime ∧ (3 * 890 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_891 (hnp : ¬ (3 * 891 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 891 ∧ (6 * k + 5).Prime ∧ (3 * 891 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_892 (hnp : ¬ (3 * 892 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 892 ∧ (6 * k + 5).Prime ∧ (3 * 892 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_893 (hnp : ¬ (3 * 893 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 893 ∧ (6 * k + 5).Prime ∧ (3 * 893 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_894 (hnp : ¬ (3 * 894 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 894 ∧ (6 * k + 5).Prime ∧ (3 * 894 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_895 (hnp : ¬ (3 * 895 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 895 ∧ (6 * k + 5).Prime ∧ (3 * 895 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_896 (hnp : ¬ (3 * 896 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 896 ∧ (6 * k + 5).Prime ∧ (3 * 896 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_897 (hnp : ¬ (3 * 897 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 897 ∧ (6 * k + 5).Prime ∧ (3 * 897 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_898 (hnp : ¬ (3 * 898 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 898 ∧ (6 * k + 5).Prime ∧ (3 * 898 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_899 (hnp : ¬ (3 * 899 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 899 ∧ (6 * k + 5).Prime ∧ (3 * 899 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_900 (hnp : ¬ (3 * 900 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 900 ∧ (6 * k + 5).Prime ∧ (3 * 900 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_901 (hnp : ¬ (3 * 901 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 901 ∧ (6 * k + 5).Prime ∧ (3 * 901 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_902 (hnp : ¬ (3 * 902 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 902 ∧ (6 * k + 5).Prime ∧ (3 * 902 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_903 (hnp : ¬ (3 * 903 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 903 ∧ (6 * k + 5).Prime ∧ (3 * 903 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_904 (hnp : ¬ (3 * 904 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 904 ∧ (6 * k + 5).Prime ∧ (3 * 904 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_905 (hnp : ¬ (3 * 905 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 905 ∧ (6 * k + 5).Prime ∧ (3 * 905 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_906 (hnp : ¬ (3 * 906 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 906 ∧ (6 * k + 5).Prime ∧ (3 * 906 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_907 (hnp : ¬ (3 * 907 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 907 ∧ (6 * k + 5).Prime ∧ (3 * 907 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_908 (hnp : ¬ (3 * 908 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 908 ∧ (6 * k + 5).Prime ∧ (3 * 908 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 (hnp : ¬ (3 * 909 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 909 ∧ (6 * k + 5).Prime ∧ (3 * 909 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_910 (hnp : ¬ (3 * 910 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 910 ∧ (6 * k + 5).Prime ∧ (3 * 910 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_911 (hnp : ¬ (3 * 911 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 911 ∧ (6 * k + 5).Prime ∧ (3 * 911 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_912 (hnp : ¬ (3 * 912 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 912 ∧ (6 * k + 5).Prime ∧ (3 * 912 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_913 (hnp : ¬ (3 * 913 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 913 ∧ (6 * k + 5).Prime ∧ (3 * 913 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_914 (hnp : ¬ (3 * 914 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 914 ∧ (6 * k + 5).Prime ∧ (3 * 914 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 (hnp : ¬ (3 * 915 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 915 ∧ (6 * k + 5).Prime ∧ (3 * 915 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_916 (hnp : ¬ (3 * 916 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 916 ∧ (6 * k + 5).Prime ∧ (3 * 916 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_917 (hnp : ¬ (3 * 917 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 917 ∧ (6 * k + 5).Prime ∧ (3 * 917 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_918 (hnp : ¬ (3 * 918 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 918 ∧ (6 * k + 5).Prime ∧ (3 * 918 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 (hnp : ¬ (3 * 919 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 919 ∧ (6 * k + 5).Prime ∧ (3 * 919 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_920 (hnp : ¬ (3 * 920 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 920 ∧ (6 * k + 5).Prime ∧ (3 * 920 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_921 (hnp : ¬ (3 * 921 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 921 ∧ (6 * k + 5).Prime ∧ (3 * 921 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_922 (hnp : ¬ (3 * 922 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 922 ∧ (6 * k + 5).Prime ∧ (3 * 922 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_923 (hnp : ¬ (3 * 923 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 923 ∧ (6 * k + 5).Prime ∧ (3 * 923 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_924 (hnp : ¬ (3 * 924 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 924 ∧ (6 * k + 5).Prime ∧ (3 * 924 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_925 (hnp : ¬ (3 * 925 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 925 ∧ (6 * k + 5).Prime ∧ (3 * 925 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_926 (hnp : ¬ (3 * 926 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 926 ∧ (6 * k + 5).Prime ∧ (3 * 926 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 (hnp : ¬ (3 * 927 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 927 ∧ (6 * k + 5).Prime ∧ (3 * 927 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_928 (hnp : ¬ (3 * 928 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 928 ∧ (6 * k + 5).Prime ∧ (3 * 928 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_929 (hnp : ¬ (3 * 929 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 929 ∧ (6 * k + 5).Prime ∧ (3 * 929 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_930 (hnp : ¬ (3 * 930 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 930 ∧ (6 * k + 5).Prime ∧ (3 * 930 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_931 (hnp : ¬ (3 * 931 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 931 ∧ (6 * k + 5).Prime ∧ (3 * 931 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_932 (hnp : ¬ (3 * 932 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 932 ∧ (6 * k + 5).Prime ∧ (3 * 932 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_933 (hnp : ¬ (3 * 933 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 933 ∧ (6 * k + 5).Prime ∧ (3 * 933 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_784_808 (m : ℕ) (hlo : 784 ≤ m) (hhi : m ≤ 808) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
private theorem block_809_833 (m : ℕ) (hlo : 809 ≤ m) (hhi : m ≤ 833) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
private theorem block_834_858 (m : ℕ) (hlo : 834 ≤ m) (hhi : m ≤ 858) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
private theorem block_859_883 (m : ℕ) (hlo : 859 ≤ m) (hhi : m ≤ 883) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
  · exact exists_871 h0
  · exact exists_872 h0
  · exact exists_873 h0
  · exact exists_874 h0
  · exact exists_875 h0
  · exact exists_876 h0
  · exact exists_877 h0
  · exact exists_878 h0
  · exact exists_879 h0
  · exact exists_880 h0
  · exact exists_881 h0
  · exact exists_882 h0
  · exact exists_883 h0
private theorem block_884_908 (m : ℕ) (hlo : 884 ≤ m) (hhi : m ≤ 908) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
  · exact exists_884 h0
  · exact exists_885 h0
  · exact exists_886 h0
  · exact exists_887 h0
  · exact exists_888 h0
  · exact exists_889 h0
  · exact exists_890 h0
  · exact exists_891 h0
  · exact exists_892 h0
  · exact exists_893 h0
  · exact exists_894 h0
  · exact exists_895 h0
  · exact exists_896 h0
  · exact exists_897 h0
  · exact exists_898 h0
  · exact exists_899 h0
  · exact exists_900 h0
  · exact exists_901 h0
  · exact exists_902 h0
  · exact exists_903 h0
  · exact exists_904 h0
  · exact exists_905 h0
  · exact exists_906 h0
  · exact exists_907 h0
  · exact exists_908 h0
private theorem block_909_933 (m : ℕ) (hlo : 909 ≤ m) (hhi : m ≤ 933) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
  · exact exists_909 h0
  · exact exists_910 h0
  · exact exists_911 h0
  · exact exists_912 h0
  · exact exists_913 h0
  · exact exists_914 h0
  · exact exists_915 h0
  · exact exists_916 h0
  · exact exists_917 h0
  · exact exists_918 h0
  · exact exists_919 h0
  · exact exists_920 h0
  · exact exists_921 h0
  · exact exists_922 h0
  · exact exists_923 h0
  · exact exists_924 h0
  · exact exists_925 h0
  · exact exists_926 h0
  · exact exists_927 h0
  · exact exists_928 h0
  · exact exists_929 h0
  · exact exists_930 h0
  · exact exists_931 h0
  · exact exists_932 h0
  · exact exists_933 h0

private theorem of_range (m : ℕ) (hlo : 784 ≤ m) (hN : m ≤ 933) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  rcases Nat.lt_or_ge m 809 with h809 | h809
  · exact block_784_808 m hlo (Nat.lt_succ_iff.mp h809) h0
  rcases Nat.lt_or_ge m 834 with h834 | h834
  · exact block_809_833 m h809 (Nat.lt_succ_iff.mp h834) h0
  rcases Nat.lt_or_ge m 859 with h859 | h859
  · exact block_834_858 m h834 (Nat.lt_succ_iff.mp h859) h0
  rcases Nat.lt_or_ge m 884 with h884 | h884
  · exact block_859_883 m h859 (Nat.lt_succ_iff.mp h884) h0
  rcases Nat.lt_or_ge m 909 with h909 | h909
  · exact block_884_908 m h884 (Nat.lt_succ_iff.mp h909) h0
  exact block_909_933 m h909 hN h0

def H1 : Prop := ∀ m : ℕ, 783 < m → m ≤ 933 → ¬ (3 * m + 1).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime

def H2 : Prop := ∀ m : ℕ, 933 < m → ¬ (3 * m + 1).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 784 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 933
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
