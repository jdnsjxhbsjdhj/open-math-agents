import OMAReductions.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a232109.R1.H2.R1.H3.R1.H2.R1.H2.R1 at m = 932 (cases in [783, 932]). -/

namespace OMA.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

private theorem exists_783 (h1 : ¬ (3 * 783 + 2).Prime) (h2 : ¬ (3 * 783 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 783 ∧ (6 * k + 7).Prime ∧ (3 * 783 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_784 (h1 : ¬ (3 * 784 + 2).Prime) (h2 : ¬ (3 * 784 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 784 ∧ (6 * k + 7).Prime ∧ (3 * 784 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_785 (h1 : ¬ (3 * 785 + 2).Prime) (h2 : ¬ (3 * 785 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 785 ∧ (6 * k + 7).Prime ∧ (3 * 785 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_786 (h1 : ¬ (3 * 786 + 2).Prime) (h2 : ¬ (3 * 786 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 786 ∧ (6 * k + 7).Prime ∧ (3 * 786 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_787 (h1 : ¬ (3 * 787 + 2).Prime) (h2 : ¬ (3 * 787 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 787 ∧ (6 * k + 7).Prime ∧ (3 * 787 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_788 (h1 : ¬ (3 * 788 + 2).Prime) (h2 : ¬ (3 * 788 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 788 ∧ (6 * k + 7).Prime ∧ (3 * 788 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_789 (h1 : ¬ (3 * 789 + 2).Prime) (h2 : ¬ (3 * 789 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 789 ∧ (6 * k + 7).Prime ∧ (3 * 789 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_790 (h1 : ¬ (3 * 790 + 2).Prime) (h2 : ¬ (3 * 790 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 790 ∧ (6 * k + 7).Prime ∧ (3 * 790 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_791 (h1 : ¬ (3 * 791 + 2).Prime) (h2 : ¬ (3 * 791 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 791 ∧ (6 * k + 7).Prime ∧ (3 * 791 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_792 (h1 : ¬ (3 * 792 + 2).Prime) (h2 : ¬ (3 * 792 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 792 ∧ (6 * k + 7).Prime ∧ (3 * 792 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_793 (h1 : ¬ (3 * 793 + 2).Prime) (h2 : ¬ (3 * 793 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 793 ∧ (6 * k + 7).Prime ∧ (3 * 793 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_794 (h1 : ¬ (3 * 794 + 2).Prime) (h2 : ¬ (3 * 794 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 794 ∧ (6 * k + 7).Prime ∧ (3 * 794 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_795 (h1 : ¬ (3 * 795 + 2).Prime) (h2 : ¬ (3 * 795 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 795 ∧ (6 * k + 7).Prime ∧ (3 * 795 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_796 (h1 : ¬ (3 * 796 + 2).Prime) (h2 : ¬ (3 * 796 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 796 ∧ (6 * k + 7).Prime ∧ (3 * 796 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_797 (h1 : ¬ (3 * 797 + 2).Prime) (h2 : ¬ (3 * 797 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 797 ∧ (6 * k + 7).Prime ∧ (3 * 797 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_798 (h1 : ¬ (3 * 798 + 2).Prime) (h2 : ¬ (3 * 798 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 798 ∧ (6 * k + 7).Prime ∧ (3 * 798 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_799 (h1 : ¬ (3 * 799 + 2).Prime) (h2 : ¬ (3 * 799 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 799 ∧ (6 * k + 7).Prime ∧ (3 * 799 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_800 (h1 : ¬ (3 * 800 + 2).Prime) (h2 : ¬ (3 * 800 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 800 ∧ (6 * k + 7).Prime ∧ (3 * 800 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_801 (h1 : ¬ (3 * 801 + 2).Prime) (h2 : ¬ (3 * 801 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 801 ∧ (6 * k + 7).Prime ∧ (3 * 801 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_802 (h1 : ¬ (3 * 802 + 2).Prime) (h2 : ¬ (3 * 802 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 802 ∧ (6 * k + 7).Prime ∧ (3 * 802 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_803 (h1 : ¬ (3 * 803 + 2).Prime) (h2 : ¬ (3 * 803 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 803 ∧ (6 * k + 7).Prime ∧ (3 * 803 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_804 (h1 : ¬ (3 * 804 + 2).Prime) (h2 : ¬ (3 * 804 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 804 ∧ (6 * k + 7).Prime ∧ (3 * 804 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_805 (h1 : ¬ (3 * 805 + 2).Prime) (h2 : ¬ (3 * 805 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 805 ∧ (6 * k + 7).Prime ∧ (3 * 805 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_806 (h1 : ¬ (3 * 806 + 2).Prime) (h2 : ¬ (3 * 806 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 806 ∧ (6 * k + 7).Prime ∧ (3 * 806 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_807 (h1 : ¬ (3 * 807 + 2).Prime) (h2 : ¬ (3 * 807 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 807 ∧ (6 * k + 7).Prime ∧ (3 * 807 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_808 (h1 : ¬ (3 * 808 + 2).Prime) (h2 : ¬ (3 * 808 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 808 ∧ (6 * k + 7).Prime ∧ (3 * 808 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_809 (h1 : ¬ (3 * 809 + 2).Prime) (h2 : ¬ (3 * 809 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 809 ∧ (6 * k + 7).Prime ∧ (3 * 809 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_810 (h1 : ¬ (3 * 810 + 2).Prime) (h2 : ¬ (3 * 810 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 810 ∧ (6 * k + 7).Prime ∧ (3 * 810 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_811 (h1 : ¬ (3 * 811 + 2).Prime) (h2 : ¬ (3 * 811 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 811 ∧ (6 * k + 7).Prime ∧ (3 * 811 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_812 (h1 : ¬ (3 * 812 + 2).Prime) (h2 : ¬ (3 * 812 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 812 ∧ (6 * k + 7).Prime ∧ (3 * 812 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_813 (h1 : ¬ (3 * 813 + 2).Prime) (h2 : ¬ (3 * 813 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 813 ∧ (6 * k + 7).Prime ∧ (3 * 813 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_814 (h1 : ¬ (3 * 814 + 2).Prime) (h2 : ¬ (3 * 814 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 814 ∧ (6 * k + 7).Prime ∧ (3 * 814 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_815 (h1 : ¬ (3 * 815 + 2).Prime) (h2 : ¬ (3 * 815 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 815 ∧ (6 * k + 7).Prime ∧ (3 * 815 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_816 (h1 : ¬ (3 * 816 + 2).Prime) (h2 : ¬ (3 * 816 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 816 ∧ (6 * k + 7).Prime ∧ (3 * 816 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_817 (h1 : ¬ (3 * 817 + 2).Prime) (h2 : ¬ (3 * 817 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 817 ∧ (6 * k + 7).Prime ∧ (3 * 817 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_818 (h1 : ¬ (3 * 818 + 2).Prime) (h2 : ¬ (3 * 818 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 818 ∧ (6 * k + 7).Prime ∧ (3 * 818 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_819 (h1 : ¬ (3 * 819 + 2).Prime) (h2 : ¬ (3 * 819 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 819 ∧ (6 * k + 7).Prime ∧ (3 * 819 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_820 (h1 : ¬ (3 * 820 + 2).Prime) (h2 : ¬ (3 * 820 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 820 ∧ (6 * k + 7).Prime ∧ (3 * 820 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_821 (h1 : ¬ (3 * 821 + 2).Prime) (h2 : ¬ (3 * 821 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 821 ∧ (6 * k + 7).Prime ∧ (3 * 821 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_822 (h1 : ¬ (3 * 822 + 2).Prime) (h2 : ¬ (3 * 822 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 822 ∧ (6 * k + 7).Prime ∧ (3 * 822 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_823 (h1 : ¬ (3 * 823 + 2).Prime) (h2 : ¬ (3 * 823 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 823 ∧ (6 * k + 7).Prime ∧ (3 * 823 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_824 (h1 : ¬ (3 * 824 + 2).Prime) (h2 : ¬ (3 * 824 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 824 ∧ (6 * k + 7).Prime ∧ (3 * 824 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_825 (h1 : ¬ (3 * 825 + 2).Prime) (h2 : ¬ (3 * 825 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 825 ∧ (6 * k + 7).Prime ∧ (3 * 825 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_826 (h1 : ¬ (3 * 826 + 2).Prime) (h2 : ¬ (3 * 826 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 826 ∧ (6 * k + 7).Prime ∧ (3 * 826 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_827 (h1 : ¬ (3 * 827 + 2).Prime) (h2 : ¬ (3 * 827 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 827 ∧ (6 * k + 7).Prime ∧ (3 * 827 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_828 (h1 : ¬ (3 * 828 + 2).Prime) (h2 : ¬ (3 * 828 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 828 ∧ (6 * k + 7).Prime ∧ (3 * 828 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_829 (h1 : ¬ (3 * 829 + 2).Prime) (h2 : ¬ (3 * 829 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 829 ∧ (6 * k + 7).Prime ∧ (3 * 829 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_830 (h1 : ¬ (3 * 830 + 2).Prime) (h2 : ¬ (3 * 830 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 830 ∧ (6 * k + 7).Prime ∧ (3 * 830 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_831 (h1 : ¬ (3 * 831 + 2).Prime) (h2 : ¬ (3 * 831 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 831 ∧ (6 * k + 7).Prime ∧ (3 * 831 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_832 (h1 : ¬ (3 * 832 + 2).Prime) (h2 : ¬ (3 * 832 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 832 ∧ (6 * k + 7).Prime ∧ (3 * 832 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_833 (h1 : ¬ (3 * 833 + 2).Prime) (h2 : ¬ (3 * 833 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 833 ∧ (6 * k + 7).Prime ∧ (3 * 833 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_834 (h1 : ¬ (3 * 834 + 2).Prime) (h2 : ¬ (3 * 834 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 834 ∧ (6 * k + 7).Prime ∧ (3 * 834 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_835 (h1 : ¬ (3 * 835 + 2).Prime) (h2 : ¬ (3 * 835 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 835 ∧ (6 * k + 7).Prime ∧ (3 * 835 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_836 (h1 : ¬ (3 * 836 + 2).Prime) (h2 : ¬ (3 * 836 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 836 ∧ (6 * k + 7).Prime ∧ (3 * 836 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_837 (h1 : ¬ (3 * 837 + 2).Prime) (h2 : ¬ (3 * 837 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 837 ∧ (6 * k + 7).Prime ∧ (3 * 837 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_838 (h1 : ¬ (3 * 838 + 2).Prime) (h2 : ¬ (3 * 838 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 838 ∧ (6 * k + 7).Prime ∧ (3 * 838 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_839 (h1 : ¬ (3 * 839 + 2).Prime) (h2 : ¬ (3 * 839 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 839 ∧ (6 * k + 7).Prime ∧ (3 * 839 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_840 (h1 : ¬ (3 * 840 + 2).Prime) (h2 : ¬ (3 * 840 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 840 ∧ (6 * k + 7).Prime ∧ (3 * 840 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_841 (h1 : ¬ (3 * 841 + 2).Prime) (h2 : ¬ (3 * 841 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 841 ∧ (6 * k + 7).Prime ∧ (3 * 841 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_842 (h1 : ¬ (3 * 842 + 2).Prime) (h2 : ¬ (3 * 842 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 842 ∧ (6 * k + 7).Prime ∧ (3 * 842 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_843 (h1 : ¬ (3 * 843 + 2).Prime) (h2 : ¬ (3 * 843 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 843 ∧ (6 * k + 7).Prime ∧ (3 * 843 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_844 (h1 : ¬ (3 * 844 + 2).Prime) (h2 : ¬ (3 * 844 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 844 ∧ (6 * k + 7).Prime ∧ (3 * 844 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_845 (h1 : ¬ (3 * 845 + 2).Prime) (h2 : ¬ (3 * 845 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 845 ∧ (6 * k + 7).Prime ∧ (3 * 845 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_846 (h1 : ¬ (3 * 846 + 2).Prime) (h2 : ¬ (3 * 846 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 846 ∧ (6 * k + 7).Prime ∧ (3 * 846 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_847 (h1 : ¬ (3 * 847 + 2).Prime) (h2 : ¬ (3 * 847 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 847 ∧ (6 * k + 7).Prime ∧ (3 * 847 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_848 (h1 : ¬ (3 * 848 + 2).Prime) (h2 : ¬ (3 * 848 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 848 ∧ (6 * k + 7).Prime ∧ (3 * 848 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_849 (h1 : ¬ (3 * 849 + 2).Prime) (h2 : ¬ (3 * 849 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 849 ∧ (6 * k + 7).Prime ∧ (3 * 849 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_850 (h1 : ¬ (3 * 850 + 2).Prime) (h2 : ¬ (3 * 850 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 850 ∧ (6 * k + 7).Prime ∧ (3 * 850 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_851 (h1 : ¬ (3 * 851 + 2).Prime) (h2 : ¬ (3 * 851 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 851 ∧ (6 * k + 7).Prime ∧ (3 * 851 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_852 (h1 : ¬ (3 * 852 + 2).Prime) (h2 : ¬ (3 * 852 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 852 ∧ (6 * k + 7).Prime ∧ (3 * 852 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_853 (h1 : ¬ (3 * 853 + 2).Prime) (h2 : ¬ (3 * 853 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 853 ∧ (6 * k + 7).Prime ∧ (3 * 853 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_854 (h1 : ¬ (3 * 854 + 2).Prime) (h2 : ¬ (3 * 854 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 854 ∧ (6 * k + 7).Prime ∧ (3 * 854 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_855 (h1 : ¬ (3 * 855 + 2).Prime) (h2 : ¬ (3 * 855 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 855 ∧ (6 * k + 7).Prime ∧ (3 * 855 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_856 (h1 : ¬ (3 * 856 + 2).Prime) (h2 : ¬ (3 * 856 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 856 ∧ (6 * k + 7).Prime ∧ (3 * 856 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_857 (h1 : ¬ (3 * 857 + 2).Prime) (h2 : ¬ (3 * 857 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 857 ∧ (6 * k + 7).Prime ∧ (3 * 857 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_858 (h1 : ¬ (3 * 858 + 2).Prime) (h2 : ¬ (3 * 858 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 858 ∧ (6 * k + 7).Prime ∧ (3 * 858 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_859 (h1 : ¬ (3 * 859 + 2).Prime) (h2 : ¬ (3 * 859 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 859 ∧ (6 * k + 7).Prime ∧ (3 * 859 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_860 (h1 : ¬ (3 * 860 + 2).Prime) (h2 : ¬ (3 * 860 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 860 ∧ (6 * k + 7).Prime ∧ (3 * 860 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_861 (h1 : ¬ (3 * 861 + 2).Prime) (h2 : ¬ (3 * 861 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 861 ∧ (6 * k + 7).Prime ∧ (3 * 861 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_862 (h1 : ¬ (3 * 862 + 2).Prime) (h2 : ¬ (3 * 862 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 862 ∧ (6 * k + 7).Prime ∧ (3 * 862 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_863 (h1 : ¬ (3 * 863 + 2).Prime) (h2 : ¬ (3 * 863 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 863 ∧ (6 * k + 7).Prime ∧ (3 * 863 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_864 (h1 : ¬ (3 * 864 + 2).Prime) (h2 : ¬ (3 * 864 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 864 ∧ (6 * k + 7).Prime ∧ (3 * 864 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_865 (h1 : ¬ (3 * 865 + 2).Prime) (h2 : ¬ (3 * 865 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 865 ∧ (6 * k + 7).Prime ∧ (3 * 865 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_866 (h1 : ¬ (3 * 866 + 2).Prime) (h2 : ¬ (3 * 866 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 866 ∧ (6 * k + 7).Prime ∧ (3 * 866 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_867 (h1 : ¬ (3 * 867 + 2).Prime) (h2 : ¬ (3 * 867 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 867 ∧ (6 * k + 7).Prime ∧ (3 * 867 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_868 (h1 : ¬ (3 * 868 + 2).Prime) (h2 : ¬ (3 * 868 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 868 ∧ (6 * k + 7).Prime ∧ (3 * 868 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_869 (h1 : ¬ (3 * 869 + 2).Prime) (h2 : ¬ (3 * 869 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 869 ∧ (6 * k + 7).Prime ∧ (3 * 869 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_870 (h1 : ¬ (3 * 870 + 2).Prime) (h2 : ¬ (3 * 870 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 870 ∧ (6 * k + 7).Prime ∧ (3 * 870 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_871 (h1 : ¬ (3 * 871 + 2).Prime) (h2 : ¬ (3 * 871 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 871 ∧ (6 * k + 7).Prime ∧ (3 * 871 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_872 (h1 : ¬ (3 * 872 + 2).Prime) (h2 : ¬ (3 * 872 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 872 ∧ (6 * k + 7).Prime ∧ (3 * 872 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_873 (h1 : ¬ (3 * 873 + 2).Prime) (h2 : ¬ (3 * 873 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 873 ∧ (6 * k + 7).Prime ∧ (3 * 873 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_874 (h1 : ¬ (3 * 874 + 2).Prime) (h2 : ¬ (3 * 874 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 874 ∧ (6 * k + 7).Prime ∧ (3 * 874 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_875 (h1 : ¬ (3 * 875 + 2).Prime) (h2 : ¬ (3 * 875 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 875 ∧ (6 * k + 7).Prime ∧ (3 * 875 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_876 (h1 : ¬ (3 * 876 + 2).Prime) (h2 : ¬ (3 * 876 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 876 ∧ (6 * k + 7).Prime ∧ (3 * 876 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_877 (h1 : ¬ (3 * 877 + 2).Prime) (h2 : ¬ (3 * 877 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 877 ∧ (6 * k + 7).Prime ∧ (3 * 877 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_878 (h1 : ¬ (3 * 878 + 2).Prime) (h2 : ¬ (3 * 878 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 878 ∧ (6 * k + 7).Prime ∧ (3 * 878 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_879 (h1 : ¬ (3 * 879 + 2).Prime) (h2 : ¬ (3 * 879 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 879 ∧ (6 * k + 7).Prime ∧ (3 * 879 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_880 (h1 : ¬ (3 * 880 + 2).Prime) (h2 : ¬ (3 * 880 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 880 ∧ (6 * k + 7).Prime ∧ (3 * 880 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_881 (h1 : ¬ (3 * 881 + 2).Prime) (h2 : ¬ (3 * 881 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 881 ∧ (6 * k + 7).Prime ∧ (3 * 881 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨55, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_882 (h1 : ¬ (3 * 882 + 2).Prime) (h2 : ¬ (3 * 882 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 882 ∧ (6 * k + 7).Prime ∧ (3 * 882 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_883 (h1 : ¬ (3 * 883 + 2).Prime) (h2 : ¬ (3 * 883 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 883 ∧ (6 * k + 7).Prime ∧ (3 * 883 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_884 (h1 : ¬ (3 * 884 + 2).Prime) (h2 : ¬ (3 * 884 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 884 ∧ (6 * k + 7).Prime ∧ (3 * 884 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_885 (h1 : ¬ (3 * 885 + 2).Prime) (h2 : ¬ (3 * 885 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 885 ∧ (6 * k + 7).Prime ∧ (3 * 885 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_886 (h1 : ¬ (3 * 886 + 2).Prime) (h2 : ¬ (3 * 886 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 886 ∧ (6 * k + 7).Prime ∧ (3 * 886 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_887 (h1 : ¬ (3 * 887 + 2).Prime) (h2 : ¬ (3 * 887 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 887 ∧ (6 * k + 7).Prime ∧ (3 * 887 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_888 (h1 : ¬ (3 * 888 + 2).Prime) (h2 : ¬ (3 * 888 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 888 ∧ (6 * k + 7).Prime ∧ (3 * 888 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_889 (h1 : ¬ (3 * 889 + 2).Prime) (h2 : ¬ (3 * 889 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 889 ∧ (6 * k + 7).Prime ∧ (3 * 889 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_890 (h1 : ¬ (3 * 890 + 2).Prime) (h2 : ¬ (3 * 890 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 890 ∧ (6 * k + 7).Prime ∧ (3 * 890 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_891 (h1 : ¬ (3 * 891 + 2).Prime) (h2 : ¬ (3 * 891 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 891 ∧ (6 * k + 7).Prime ∧ (3 * 891 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_892 (h1 : ¬ (3 * 892 + 2).Prime) (h2 : ¬ (3 * 892 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 892 ∧ (6 * k + 7).Prime ∧ (3 * 892 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_893 (h1 : ¬ (3 * 893 + 2).Prime) (h2 : ¬ (3 * 893 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 893 ∧ (6 * k + 7).Prime ∧ (3 * 893 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_894 (h1 : ¬ (3 * 894 + 2).Prime) (h2 : ¬ (3 * 894 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 894 ∧ (6 * k + 7).Prime ∧ (3 * 894 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_895 (h1 : ¬ (3 * 895 + 2).Prime) (h2 : ¬ (3 * 895 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 895 ∧ (6 * k + 7).Prime ∧ (3 * 895 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_896 (h1 : ¬ (3 * 896 + 2).Prime) (h2 : ¬ (3 * 896 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 896 ∧ (6 * k + 7).Prime ∧ (3 * 896 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_897 (h1 : ¬ (3 * 897 + 2).Prime) (h2 : ¬ (3 * 897 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 897 ∧ (6 * k + 7).Prime ∧ (3 * 897 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_898 (h1 : ¬ (3 * 898 + 2).Prime) (h2 : ¬ (3 * 898 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 898 ∧ (6 * k + 7).Prime ∧ (3 * 898 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_899 (h1 : ¬ (3 * 899 + 2).Prime) (h2 : ¬ (3 * 899 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 899 ∧ (6 * k + 7).Prime ∧ (3 * 899 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_900 (h1 : ¬ (3 * 900 + 2).Prime) (h2 : ¬ (3 * 900 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 900 ∧ (6 * k + 7).Prime ∧ (3 * 900 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_901 (h1 : ¬ (3 * 901 + 2).Prime) (h2 : ¬ (3 * 901 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 901 ∧ (6 * k + 7).Prime ∧ (3 * 901 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_902 (h1 : ¬ (3 * 902 + 2).Prime) (h2 : ¬ (3 * 902 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 902 ∧ (6 * k + 7).Prime ∧ (3 * 902 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_903 (h1 : ¬ (3 * 903 + 2).Prime) (h2 : ¬ (3 * 903 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 903 ∧ (6 * k + 7).Prime ∧ (3 * 903 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_904 (h1 : ¬ (3 * 904 + 2).Prime) (h2 : ¬ (3 * 904 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 904 ∧ (6 * k + 7).Prime ∧ (3 * 904 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_905 (h1 : ¬ (3 * 905 + 2).Prime) (h2 : ¬ (3 * 905 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 905 ∧ (6 * k + 7).Prime ∧ (3 * 905 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_906 (h1 : ¬ (3 * 906 + 2).Prime) (h2 : ¬ (3 * 906 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 906 ∧ (6 * k + 7).Prime ∧ (3 * 906 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_907 (h1 : ¬ (3 * 907 + 2).Prime) (h2 : ¬ (3 * 907 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 907 ∧ (6 * k + 7).Prime ∧ (3 * 907 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_908 (h1 : ¬ (3 * 908 + 2).Prime) (h2 : ¬ (3 * 908 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 908 ∧ (6 * k + 7).Prime ∧ (3 * 908 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_909 (h1 : ¬ (3 * 909 + 2).Prime) (h2 : ¬ (3 * 909 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 909 ∧ (6 * k + 7).Prime ∧ (3 * 909 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_910 (h1 : ¬ (3 * 910 + 2).Prime) (h2 : ¬ (3 * 910 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 910 ∧ (6 * k + 7).Prime ∧ (3 * 910 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 (h1 : ¬ (3 * 911 + 2).Prime) (h2 : ¬ (3 * 911 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 911 ∧ (6 * k + 7).Prime ∧ (3 * 911 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_912 (h1 : ¬ (3 * 912 + 2).Prime) (h2 : ¬ (3 * 912 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 912 ∧ (6 * k + 7).Prime ∧ (3 * 912 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_913 (h1 : ¬ (3 * 913 + 2).Prime) (h2 : ¬ (3 * 913 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 913 ∧ (6 * k + 7).Prime ∧ (3 * 913 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_914 (h1 : ¬ (3 * 914 + 2).Prime) (h2 : ¬ (3 * 914 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 914 ∧ (6 * k + 7).Prime ∧ (3 * 914 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 (h1 : ¬ (3 * 915 + 2).Prime) (h2 : ¬ (3 * 915 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 915 ∧ (6 * k + 7).Prime ∧ (3 * 915 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_916 (h1 : ¬ (3 * 916 + 2).Prime) (h2 : ¬ (3 * 916 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 916 ∧ (6 * k + 7).Prime ∧ (3 * 916 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_917 (h1 : ¬ (3 * 917 + 2).Prime) (h2 : ¬ (3 * 917 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 917 ∧ (6 * k + 7).Prime ∧ (3 * 917 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_918 (h1 : ¬ (3 * 918 + 2).Prime) (h2 : ¬ (3 * 918 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 918 ∧ (6 * k + 7).Prime ∧ (3 * 918 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 (h1 : ¬ (3 * 919 + 2).Prime) (h2 : ¬ (3 * 919 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 919 ∧ (6 * k + 7).Prime ∧ (3 * 919 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_920 (h1 : ¬ (3 * 920 + 2).Prime) (h2 : ¬ (3 * 920 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 920 ∧ (6 * k + 7).Prime ∧ (3 * 920 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_921 (h1 : ¬ (3 * 921 + 2).Prime) (h2 : ¬ (3 * 921 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 921 ∧ (6 * k + 7).Prime ∧ (3 * 921 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_922 (h1 : ¬ (3 * 922 + 2).Prime) (h2 : ¬ (3 * 922 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 922 ∧ (6 * k + 7).Prime ∧ (3 * 922 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 (h1 : ¬ (3 * 923 + 2).Prime) (h2 : ¬ (3 * 923 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 923 ∧ (6 * k + 7).Prime ∧ (3 * 923 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_924 (h1 : ¬ (3 * 924 + 2).Prime) (h2 : ¬ (3 * 924 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 924 ∧ (6 * k + 7).Prime ∧ (3 * 924 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_925 (h1 : ¬ (3 * 925 + 2).Prime) (h2 : ¬ (3 * 925 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 925 ∧ (6 * k + 7).Prime ∧ (3 * 925 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_926 (h1 : ¬ (3 * 926 + 2).Prime) (h2 : ¬ (3 * 926 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 926 ∧ (6 * k + 7).Prime ∧ (3 * 926 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 (h1 : ¬ (3 * 927 + 2).Prime) (h2 : ¬ (3 * 927 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 927 ∧ (6 * k + 7).Prime ∧ (3 * 927 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_928 (h1 : ¬ (3 * 928 + 2).Prime) (h2 : ¬ (3 * 928 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 928 ∧ (6 * k + 7).Prime ∧ (3 * 928 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_929 (h1 : ¬ (3 * 929 + 2).Prime) (h2 : ¬ (3 * 929 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 929 ∧ (6 * k + 7).Prime ∧ (3 * 929 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_930 (h1 : ¬ (3 * 930 + 2).Prime) (h2 : ¬ (3 * 930 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 930 ∧ (6 * k + 7).Prime ∧ (3 * 930 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_931 (h1 : ¬ (3 * 931 + 2).Prime) (h2 : ¬ (3 * 931 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 931 ∧ (6 * k + 7).Prime ∧ (3 * 931 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_932 (h1 : ¬ (3 * 932 + 2).Prime) (h2 : ¬ (3 * 932 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 932 ∧ (6 * k + 7).Prime ∧ (3 * 932 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2

private theorem block_783_807 (m : ℕ) (hlo : 783 ≤ m) (hhi : m ≤ 807) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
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
  · exact exists_801 h0 h1
  · exact exists_802 h0 h1
  · exact exists_803 h0 h1
  · exact exists_804 h0 h1
  · exact exists_805 h0 h1
  · exact exists_806 h0 h1
  · exact exists_807 h0 h1
private theorem block_808_832 (m : ℕ) (hlo : 808 ≤ m) (hhi : m ≤ 832) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_808 h0 h1
  · exact exists_809 h0 h1
  · exact exists_810 h0 h1
  · exact exists_811 h0 h1
  · exact exists_812 h0 h1
  · exact exists_813 h0 h1
  · exact exists_814 h0 h1
  · exact exists_815 h0 h1
  · exact exists_816 h0 h1
  · exact exists_817 h0 h1
  · exact exists_818 h0 h1
  · exact exists_819 h0 h1
  · exact exists_820 h0 h1
  · exact exists_821 h0 h1
  · exact exists_822 h0 h1
  · exact exists_823 h0 h1
  · exact exists_824 h0 h1
  · exact exists_825 h0 h1
  · exact exists_826 h0 h1
  · exact exists_827 h0 h1
  · exact exists_828 h0 h1
  · exact exists_829 h0 h1
  · exact exists_830 h0 h1
  · exact exists_831 h0 h1
  · exact exists_832 h0 h1
private theorem block_833_857 (m : ℕ) (hlo : 833 ≤ m) (hhi : m ≤ 857) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_833 h0 h1
  · exact exists_834 h0 h1
  · exact exists_835 h0 h1
  · exact exists_836 h0 h1
  · exact exists_837 h0 h1
  · exact exists_838 h0 h1
  · exact exists_839 h0 h1
  · exact exists_840 h0 h1
  · exact exists_841 h0 h1
  · exact exists_842 h0 h1
  · exact exists_843 h0 h1
  · exact exists_844 h0 h1
  · exact exists_845 h0 h1
  · exact exists_846 h0 h1
  · exact exists_847 h0 h1
  · exact exists_848 h0 h1
  · exact exists_849 h0 h1
  · exact exists_850 h0 h1
  · exact exists_851 h0 h1
  · exact exists_852 h0 h1
  · exact exists_853 h0 h1
  · exact exists_854 h0 h1
  · exact exists_855 h0 h1
  · exact exists_856 h0 h1
  · exact exists_857 h0 h1
private theorem block_858_882 (m : ℕ) (hlo : 858 ≤ m) (hhi : m ≤ 882) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_858 h0 h1
  · exact exists_859 h0 h1
  · exact exists_860 h0 h1
  · exact exists_861 h0 h1
  · exact exists_862 h0 h1
  · exact exists_863 h0 h1
  · exact exists_864 h0 h1
  · exact exists_865 h0 h1
  · exact exists_866 h0 h1
  · exact exists_867 h0 h1
  · exact exists_868 h0 h1
  · exact exists_869 h0 h1
  · exact exists_870 h0 h1
  · exact exists_871 h0 h1
  · exact exists_872 h0 h1
  · exact exists_873 h0 h1
  · exact exists_874 h0 h1
  · exact exists_875 h0 h1
  · exact exists_876 h0 h1
  · exact exists_877 h0 h1
  · exact exists_878 h0 h1
  · exact exists_879 h0 h1
  · exact exists_880 h0 h1
  · exact exists_881 h0 h1
  · exact exists_882 h0 h1
private theorem block_883_907 (m : ℕ) (hlo : 883 ≤ m) (hhi : m ≤ 907) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_883 h0 h1
  · exact exists_884 h0 h1
  · exact exists_885 h0 h1
  · exact exists_886 h0 h1
  · exact exists_887 h0 h1
  · exact exists_888 h0 h1
  · exact exists_889 h0 h1
  · exact exists_890 h0 h1
  · exact exists_891 h0 h1
  · exact exists_892 h0 h1
  · exact exists_893 h0 h1
  · exact exists_894 h0 h1
  · exact exists_895 h0 h1
  · exact exists_896 h0 h1
  · exact exists_897 h0 h1
  · exact exists_898 h0 h1
  · exact exists_899 h0 h1
  · exact exists_900 h0 h1
  · exact exists_901 h0 h1
  · exact exists_902 h0 h1
  · exact exists_903 h0 h1
  · exact exists_904 h0 h1
  · exact exists_905 h0 h1
  · exact exists_906 h0 h1
  · exact exists_907 h0 h1
private theorem block_908_932 (m : ℕ) (hlo : 908 ≤ m) (hhi : m ≤ 932) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_908 h0 h1
  · exact exists_909 h0 h1
  · exact exists_910 h0 h1
  · exact exists_911 h0 h1
  · exact exists_912 h0 h1
  · exact exists_913 h0 h1
  · exact exists_914 h0 h1
  · exact exists_915 h0 h1
  · exact exists_916 h0 h1
  · exact exists_917 h0 h1
  · exact exists_918 h0 h1
  · exact exists_919 h0 h1
  · exact exists_920 h0 h1
  · exact exists_921 h0 h1
  · exact exists_922 h0 h1
  · exact exists_923 h0 h1
  · exact exists_924 h0 h1
  · exact exists_925 h0 h1
  · exact exists_926 h0 h1
  · exact exists_927 h0 h1
  · exact exists_928 h0 h1
  · exact exists_929 h0 h1
  · exact exists_930 h0 h1
  · exact exists_931 h0 h1
  · exact exists_932 h0 h1

private theorem of_range (m : ℕ) (hlo : 783 ≤ m) (hN : m ≤ 932) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  rcases Nat.lt_or_ge m 808 with h808 | h808
  · exact block_783_807 m hlo (Nat.lt_succ_iff.mp h808) h0 h1
  rcases Nat.lt_or_ge m 833 with h833 | h833
  · exact block_808_832 m h808 (Nat.lt_succ_iff.mp h833) h0 h1
  rcases Nat.lt_or_ge m 858 with h858 | h858
  · exact block_833_857 m h833 (Nat.lt_succ_iff.mp h858) h0 h1
  rcases Nat.lt_or_ge m 883 with h883 | h883
  · exact block_858_882 m h858 (Nat.lt_succ_iff.mp h883) h0 h1
  rcases Nat.lt_or_ge m 908 with h908 | h908
  · exact block_883_907 m h883 (Nat.lt_succ_iff.mp h908) h0 h1
  exact block_908_932 m h908 hN h0 h1

def H1 : Prop := ∀ m : ℕ, 782 < m → m ≤ 932 → ¬ (3 * m + 2).Prime → ¬ (3 * m + 5).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime

def H2 : Prop := ∀ m : ℕ, 932 < m → ¬ (3 * m + 2).Prime → ¬ (3 * m + 5).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1
  have hl : 783 ≤ m := by omega
  exact of_range m hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0 a1
  by_cases hle : m ≤ 932
  · exact h1 m hlo hle a0 a1
  · exact h2 m (by omega) a0 a1

end OMA.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
