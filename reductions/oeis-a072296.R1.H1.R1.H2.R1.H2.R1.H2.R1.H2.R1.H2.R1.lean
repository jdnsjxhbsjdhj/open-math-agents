import OMAReductions.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a072296.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 960 (cases in [811, 960]). -/

namespace OMA.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_811 (hm : (811 % 6 = 2 ∨ 811 % 6 = 4)) (_h1 : ¬ (811 / 2).Prime) (_h2 : ¬ (811 - 3).Prime) (_h3 : ¬ (811 - 5).Prime) (_h4 : ¬ (811 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 811 :=
  absurd hm (by decide)
private theorem exists_812 (hm : (812 % 6 = 2 ∨ 812 % 6 = 4)) (_h1 : ¬ (812 / 2).Prime) (_h2 : ¬ (812 - 3).Prime) (_h3 : ¬ (812 - 5).Prime) (_h4 : ¬ (812 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 812 :=
  ⟨3, 809, by norm_num, by norm_num, by norm_num⟩
private theorem exists_813 (hm : (813 % 6 = 2 ∨ 813 % 6 = 4)) (_h1 : ¬ (813 / 2).Prime) (_h2 : ¬ (813 - 3).Prime) (_h3 : ¬ (813 - 5).Prime) (_h4 : ¬ (813 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 813 :=
  absurd hm (by decide)
private theorem exists_814 (hm : (814 % 6 = 2 ∨ 814 % 6 = 4)) (_h1 : ¬ (814 / 2).Prime) (_h2 : ¬ (814 - 3).Prime) (_h3 : ¬ (814 - 5).Prime) (_h4 : ¬ (814 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 814 :=
  ⟨3, 811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_815 (hm : (815 % 6 = 2 ∨ 815 % 6 = 4)) (_h1 : ¬ (815 / 2).Prime) (_h2 : ¬ (815 - 3).Prime) (_h3 : ¬ (815 - 5).Prime) (_h4 : ¬ (815 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 815 :=
  absurd hm (by decide)
private theorem exists_816 (hm : (816 % 6 = 2 ∨ 816 % 6 = 4)) (_h1 : ¬ (816 / 2).Prime) (_h2 : ¬ (816 - 3).Prime) (_h3 : ¬ (816 - 5).Prime) (_h4 : ¬ (816 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 816 :=
  absurd hm (by decide)
private theorem exists_817 (hm : (817 % 6 = 2 ∨ 817 % 6 = 4)) (_h1 : ¬ (817 / 2).Prime) (_h2 : ¬ (817 - 3).Prime) (_h3 : ¬ (817 - 5).Prime) (_h4 : ¬ (817 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 817 :=
  absurd hm (by decide)
private theorem exists_818 (hm : (818 % 6 = 2 ∨ 818 % 6 = 4)) (_h1 : ¬ (818 / 2).Prime) (_h2 : ¬ (818 - 3).Prime) (_h3 : ¬ (818 - 5).Prime) (_h4 : ¬ (818 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 818 :=
  ⟨7, 811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_819 (hm : (819 % 6 = 2 ∨ 819 % 6 = 4)) (_h1 : ¬ (819 / 2).Prime) (_h2 : ¬ (819 - 3).Prime) (_h3 : ¬ (819 - 5).Prime) (_h4 : ¬ (819 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 819 :=
  absurd hm (by decide)
private theorem exists_820 (hm : (820 % 6 = 2 ∨ 820 % 6 = 4)) (_h1 : ¬ (820 / 2).Prime) (_h2 : ¬ (820 - 3).Prime) (_h3 : ¬ (820 - 5).Prime) (_h4 : ¬ (820 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 820 :=
  ⟨11, 809, by norm_num, by norm_num, by norm_num⟩
private theorem exists_821 (hm : (821 % 6 = 2 ∨ 821 % 6 = 4)) (_h1 : ¬ (821 / 2).Prime) (_h2 : ¬ (821 - 3).Prime) (_h3 : ¬ (821 - 5).Prime) (_h4 : ¬ (821 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 821 :=
  absurd hm (by decide)
private theorem exists_822 (hm : (822 % 6 = 2 ∨ 822 % 6 = 4)) (_h1 : ¬ (822 / 2).Prime) (_h2 : ¬ (822 - 3).Prime) (_h3 : ¬ (822 - 5).Prime) (_h4 : ¬ (822 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 822 :=
  absurd hm (by decide)
private theorem exists_823 (hm : (823 % 6 = 2 ∨ 823 % 6 = 4)) (_h1 : ¬ (823 / 2).Prime) (_h2 : ¬ (823 - 3).Prime) (_h3 : ¬ (823 - 5).Prime) (_h4 : ¬ (823 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 823 :=
  absurd hm (by decide)
private theorem exists_824 (hm : (824 % 6 = 2 ∨ 824 % 6 = 4)) (_h1 : ¬ (824 / 2).Prime) (_h2 : ¬ (824 - 3).Prime) (_h3 : ¬ (824 - 5).Prime) (_h4 : ¬ (824 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 824 :=
  ⟨3, 821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_825 (hm : (825 % 6 = 2 ∨ 825 % 6 = 4)) (_h1 : ¬ (825 / 2).Prime) (_h2 : ¬ (825 - 3).Prime) (_h3 : ¬ (825 - 5).Prime) (_h4 : ¬ (825 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 825 :=
  absurd hm (by decide)
private theorem exists_826 (hm : (826 % 6 = 2 ∨ 826 % 6 = 4)) (_h1 : ¬ (826 / 2).Prime) (_h2 : ¬ (826 - 3).Prime) (_h3 : ¬ (826 - 5).Prime) (_h4 : ¬ (826 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 826 :=
  ⟨3, 823, by norm_num, by norm_num, by norm_num⟩
private theorem exists_827 (hm : (827 % 6 = 2 ∨ 827 % 6 = 4)) (_h1 : ¬ (827 / 2).Prime) (_h2 : ¬ (827 - 3).Prime) (_h3 : ¬ (827 - 5).Prime) (_h4 : ¬ (827 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 827 :=
  absurd hm (by decide)
private theorem exists_828 (hm : (828 % 6 = 2 ∨ 828 % 6 = 4)) (_h1 : ¬ (828 / 2).Prime) (_h2 : ¬ (828 - 3).Prime) (_h3 : ¬ (828 - 5).Prime) (_h4 : ¬ (828 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 828 :=
  absurd hm (by decide)
private theorem exists_829 (hm : (829 % 6 = 2 ∨ 829 % 6 = 4)) (_h1 : ¬ (829 / 2).Prime) (_h2 : ¬ (829 - 3).Prime) (_h3 : ¬ (829 - 5).Prime) (_h4 : ¬ (829 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 829 :=
  absurd hm (by decide)
private theorem exists_830 (hm : (830 % 6 = 2 ∨ 830 % 6 = 4)) (_h1 : ¬ (830 / 2).Prime) (_h2 : ¬ (830 - 3).Prime) (_h3 : ¬ (830 - 5).Prime) (_h4 : ¬ (830 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 830 :=
  ⟨3, 827, by norm_num, by norm_num, by norm_num⟩
private theorem exists_831 (hm : (831 % 6 = 2 ∨ 831 % 6 = 4)) (_h1 : ¬ (831 / 2).Prime) (_h2 : ¬ (831 - 3).Prime) (_h3 : ¬ (831 - 5).Prime) (_h4 : ¬ (831 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 831 :=
  absurd hm (by decide)
private theorem exists_832 (hm : (832 % 6 = 2 ∨ 832 % 6 = 4)) (_h1 : ¬ (832 / 2).Prime) (_h2 : ¬ (832 - 3).Prime) (_h3 : ¬ (832 - 5).Prime) (_h4 : ¬ (832 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 832 :=
  ⟨3, 829, by norm_num, by norm_num, by norm_num⟩
private theorem exists_833 (hm : (833 % 6 = 2 ∨ 833 % 6 = 4)) (_h1 : ¬ (833 / 2).Prime) (_h2 : ¬ (833 - 3).Prime) (_h3 : ¬ (833 - 5).Prime) (_h4 : ¬ (833 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 833 :=
  absurd hm (by decide)
private theorem exists_834 (hm : (834 % 6 = 2 ∨ 834 % 6 = 4)) (_h1 : ¬ (834 / 2).Prime) (_h2 : ¬ (834 - 3).Prime) (_h3 : ¬ (834 - 5).Prime) (_h4 : ¬ (834 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 834 :=
  absurd hm (by decide)
private theorem exists_835 (hm : (835 % 6 = 2 ∨ 835 % 6 = 4)) (_h1 : ¬ (835 / 2).Prime) (_h2 : ¬ (835 - 3).Prime) (_h3 : ¬ (835 - 5).Prime) (_h4 : ¬ (835 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 835 :=
  absurd hm (by decide)
private theorem exists_836 (hm : (836 % 6 = 2 ∨ 836 % 6 = 4)) (_h1 : ¬ (836 / 2).Prime) (_h2 : ¬ (836 - 3).Prime) (_h3 : ¬ (836 - 5).Prime) (_h4 : ¬ (836 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 836 :=
  ⟨7, 829, by norm_num, by norm_num, by norm_num⟩
private theorem exists_837 (hm : (837 % 6 = 2 ∨ 837 % 6 = 4)) (_h1 : ¬ (837 / 2).Prime) (_h2 : ¬ (837 - 3).Prime) (_h3 : ¬ (837 - 5).Prime) (_h4 : ¬ (837 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 837 :=
  absurd hm (by decide)
private theorem exists_838 (hm : (838 % 6 = 2 ∨ 838 % 6 = 4)) (_h1 : ¬ (838 / 2).Prime) (_h2 : ¬ (838 - 3).Prime) (_h3 : ¬ (838 - 5).Prime) (_h4 : ¬ (838 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 838 :=
  ⟨11, 827, by norm_num, by norm_num, by norm_num⟩
private theorem exists_839 (hm : (839 % 6 = 2 ∨ 839 % 6 = 4)) (_h1 : ¬ (839 / 2).Prime) (_h2 : ¬ (839 - 3).Prime) (_h3 : ¬ (839 - 5).Prime) (_h4 : ¬ (839 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 839 :=
  absurd hm (by decide)
private theorem exists_840 (hm : (840 % 6 = 2 ∨ 840 % 6 = 4)) (_h1 : ¬ (840 / 2).Prime) (_h2 : ¬ (840 - 3).Prime) (_h3 : ¬ (840 - 5).Prime) (_h4 : ¬ (840 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 840 :=
  absurd hm (by decide)
private theorem exists_841 (hm : (841 % 6 = 2 ∨ 841 % 6 = 4)) (_h1 : ¬ (841 / 2).Prime) (_h2 : ¬ (841 - 3).Prime) (_h3 : ¬ (841 - 5).Prime) (_h4 : ¬ (841 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 841 :=
  absurd hm (by decide)
private theorem exists_842 (hm : (842 % 6 = 2 ∨ 842 % 6 = 4)) (_h1 : ¬ (842 / 2).Prime) (_h2 : ¬ (842 - 3).Prime) (_h3 : ¬ (842 - 5).Prime) (_h4 : ¬ (842 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 842 :=
  ⟨3, 839, by norm_num, by norm_num, by norm_num⟩
private theorem exists_843 (hm : (843 % 6 = 2 ∨ 843 % 6 = 4)) (_h1 : ¬ (843 / 2).Prime) (_h2 : ¬ (843 - 3).Prime) (_h3 : ¬ (843 - 5).Prime) (_h4 : ¬ (843 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 843 :=
  absurd hm (by decide)
private theorem exists_844 (hm : (844 % 6 = 2 ∨ 844 % 6 = 4)) (_h1 : ¬ (844 / 2).Prime) (_h2 : ¬ (844 - 3).Prime) (_h3 : ¬ (844 - 5).Prime) (_h4 : ¬ (844 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 844 :=
  ⟨5, 839, by norm_num, by norm_num, by norm_num⟩
private theorem exists_845 (hm : (845 % 6 = 2 ∨ 845 % 6 = 4)) (_h1 : ¬ (845 / 2).Prime) (_h2 : ¬ (845 - 3).Prime) (_h3 : ¬ (845 - 5).Prime) (_h4 : ¬ (845 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 845 :=
  absurd hm (by decide)
private theorem exists_846 (hm : (846 % 6 = 2 ∨ 846 % 6 = 4)) (_h1 : ¬ (846 / 2).Prime) (_h2 : ¬ (846 - 3).Prime) (_h3 : ¬ (846 - 5).Prime) (_h4 : ¬ (846 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 846 :=
  absurd hm (by decide)
private theorem exists_847 (hm : (847 % 6 = 2 ∨ 847 % 6 = 4)) (_h1 : ¬ (847 / 2).Prime) (_h2 : ¬ (847 - 3).Prime) (_h3 : ¬ (847 - 5).Prime) (_h4 : ¬ (847 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 847 :=
  absurd hm (by decide)
private theorem exists_848 (hm : (848 % 6 = 2 ∨ 848 % 6 = 4)) (_h1 : ¬ (848 / 2).Prime) (_h2 : ¬ (848 - 3).Prime) (_h3 : ¬ (848 - 5).Prime) (_h4 : ¬ (848 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 848 :=
  ⟨19, 829, by norm_num, by norm_num, by norm_num⟩
private theorem exists_849 (hm : (849 % 6 = 2 ∨ 849 % 6 = 4)) (_h1 : ¬ (849 / 2).Prime) (_h2 : ¬ (849 - 3).Prime) (_h3 : ¬ (849 - 5).Prime) (_h4 : ¬ (849 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 849 :=
  absurd hm (by decide)
private theorem exists_850 (hm : (850 % 6 = 2 ∨ 850 % 6 = 4)) (_h1 : ¬ (850 / 2).Prime) (_h2 : ¬ (850 - 3).Prime) (_h3 : ¬ (850 - 5).Prime) (_h4 : ¬ (850 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 850 :=
  ⟨11, 839, by norm_num, by norm_num, by norm_num⟩
private theorem exists_851 (hm : (851 % 6 = 2 ∨ 851 % 6 = 4)) (_h1 : ¬ (851 / 2).Prime) (_h2 : ¬ (851 - 3).Prime) (_h3 : ¬ (851 - 5).Prime) (_h4 : ¬ (851 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 851 :=
  absurd hm (by decide)
private theorem exists_852 (hm : (852 % 6 = 2 ∨ 852 % 6 = 4)) (_h1 : ¬ (852 / 2).Prime) (_h2 : ¬ (852 - 3).Prime) (_h3 : ¬ (852 - 5).Prime) (_h4 : ¬ (852 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 852 :=
  absurd hm (by decide)
private theorem exists_853 (hm : (853 % 6 = 2 ∨ 853 % 6 = 4)) (_h1 : ¬ (853 / 2).Prime) (_h2 : ¬ (853 - 3).Prime) (_h3 : ¬ (853 - 5).Prime) (_h4 : ¬ (853 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 853 :=
  absurd hm (by decide)
private theorem exists_854 (hm : (854 % 6 = 2 ∨ 854 % 6 = 4)) (_h1 : ¬ (854 / 2).Prime) (_h2 : ¬ (854 - 3).Prime) (_h3 : ¬ (854 - 5).Prime) (_h4 : ¬ (854 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 854 :=
  ⟨31, 823, by norm_num, by norm_num, by norm_num⟩
private theorem exists_855 (hm : (855 % 6 = 2 ∨ 855 % 6 = 4)) (_h1 : ¬ (855 / 2).Prime) (_h2 : ¬ (855 - 3).Prime) (_h3 : ¬ (855 - 5).Prime) (_h4 : ¬ (855 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 855 :=
  absurd hm (by decide)
private theorem exists_856 (hm : (856 % 6 = 2 ∨ 856 % 6 = 4)) (_h1 : ¬ (856 / 2).Prime) (_h2 : ¬ (856 - 3).Prime) (_h3 : ¬ (856 - 5).Prime) (_h4 : ¬ (856 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 856 :=
  ⟨3, 853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_857 (hm : (857 % 6 = 2 ∨ 857 % 6 = 4)) (_h1 : ¬ (857 / 2).Prime) (_h2 : ¬ (857 - 3).Prime) (_h3 : ¬ (857 - 5).Prime) (_h4 : ¬ (857 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 857 :=
  absurd hm (by decide)
private theorem exists_858 (hm : (858 % 6 = 2 ∨ 858 % 6 = 4)) (_h1 : ¬ (858 / 2).Prime) (_h2 : ¬ (858 - 3).Prime) (_h3 : ¬ (858 - 5).Prime) (_h4 : ¬ (858 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 858 :=
  absurd hm (by decide)
private theorem exists_859 (hm : (859 % 6 = 2 ∨ 859 % 6 = 4)) (_h1 : ¬ (859 / 2).Prime) (_h2 : ¬ (859 - 3).Prime) (_h3 : ¬ (859 - 5).Prime) (_h4 : ¬ (859 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 859 :=
  absurd hm (by decide)
private theorem exists_860 (hm : (860 % 6 = 2 ∨ 860 % 6 = 4)) (_h1 : ¬ (860 / 2).Prime) (_h2 : ¬ (860 - 3).Prime) (_h3 : ¬ (860 - 5).Prime) (_h4 : ¬ (860 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 860 :=
  ⟨3, 857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_861 (hm : (861 % 6 = 2 ∨ 861 % 6 = 4)) (_h1 : ¬ (861 / 2).Prime) (_h2 : ¬ (861 - 3).Prime) (_h3 : ¬ (861 - 5).Prime) (_h4 : ¬ (861 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 861 :=
  absurd hm (by decide)
private theorem exists_862 (hm : (862 % 6 = 2 ∨ 862 % 6 = 4)) (_h1 : ¬ (862 / 2).Prime) (_h2 : ¬ (862 - 3).Prime) (_h3 : ¬ (862 - 5).Prime) (_h4 : ¬ (862 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 862 :=
  ⟨3, 859, by norm_num, by norm_num, by norm_num⟩
private theorem exists_863 (hm : (863 % 6 = 2 ∨ 863 % 6 = 4)) (_h1 : ¬ (863 / 2).Prime) (_h2 : ¬ (863 - 3).Prime) (_h3 : ¬ (863 - 5).Prime) (_h4 : ¬ (863 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 863 :=
  absurd hm (by decide)
private theorem exists_864 (hm : (864 % 6 = 2 ∨ 864 % 6 = 4)) (_h1 : ¬ (864 / 2).Prime) (_h2 : ¬ (864 - 3).Prime) (_h3 : ¬ (864 - 5).Prime) (_h4 : ¬ (864 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 864 :=
  absurd hm (by decide)
private theorem exists_865 (hm : (865 % 6 = 2 ∨ 865 % 6 = 4)) (_h1 : ¬ (865 / 2).Prime) (_h2 : ¬ (865 - 3).Prime) (_h3 : ¬ (865 - 5).Prime) (_h4 : ¬ (865 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 865 :=
  absurd hm (by decide)
private theorem exists_866 (hm : (866 % 6 = 2 ∨ 866 % 6 = 4)) (_h1 : ¬ (866 / 2).Prime) (_h2 : ¬ (866 - 3).Prime) (_h3 : ¬ (866 - 5).Prime) (_h4 : ¬ (866 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 866 :=
  ⟨3, 863, by norm_num, by norm_num, by norm_num⟩
private theorem exists_867 (hm : (867 % 6 = 2 ∨ 867 % 6 = 4)) (_h1 : ¬ (867 / 2).Prime) (_h2 : ¬ (867 - 3).Prime) (_h3 : ¬ (867 - 5).Prime) (_h4 : ¬ (867 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 867 :=
  absurd hm (by decide)
private theorem exists_868 (hm : (868 % 6 = 2 ∨ 868 % 6 = 4)) (_h1 : ¬ (868 / 2).Prime) (_h2 : ¬ (868 - 3).Prime) (_h3 : ¬ (868 - 5).Prime) (_h4 : ¬ (868 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 868 :=
  ⟨5, 863, by norm_num, by norm_num, by norm_num⟩
private theorem exists_869 (hm : (869 % 6 = 2 ∨ 869 % 6 = 4)) (_h1 : ¬ (869 / 2).Prime) (_h2 : ¬ (869 - 3).Prime) (_h3 : ¬ (869 - 5).Prime) (_h4 : ¬ (869 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 869 :=
  absurd hm (by decide)
private theorem exists_870 (hm : (870 % 6 = 2 ∨ 870 % 6 = 4)) (_h1 : ¬ (870 / 2).Prime) (_h2 : ¬ (870 - 3).Prime) (_h3 : ¬ (870 - 5).Prime) (_h4 : ¬ (870 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 870 :=
  absurd hm (by decide)
private theorem exists_871 (hm : (871 % 6 = 2 ∨ 871 % 6 = 4)) (_h1 : ¬ (871 / 2).Prime) (_h2 : ¬ (871 - 3).Prime) (_h3 : ¬ (871 - 5).Prime) (_h4 : ¬ (871 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 871 :=
  absurd hm (by decide)
private theorem exists_872 (hm : (872 % 6 = 2 ∨ 872 % 6 = 4)) (_h1 : ¬ (872 / 2).Prime) (_h2 : ¬ (872 - 3).Prime) (_h3 : ¬ (872 - 5).Prime) (_h4 : ¬ (872 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 872 :=
  ⟨13, 859, by norm_num, by norm_num, by norm_num⟩
private theorem exists_873 (hm : (873 % 6 = 2 ∨ 873 % 6 = 4)) (_h1 : ¬ (873 / 2).Prime) (_h2 : ¬ (873 - 3).Prime) (_h3 : ¬ (873 - 5).Prime) (_h4 : ¬ (873 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 873 :=
  absurd hm (by decide)
private theorem exists_874 (hm : (874 % 6 = 2 ∨ 874 % 6 = 4)) (_h1 : ¬ (874 / 2).Prime) (_h2 : ¬ (874 - 3).Prime) (_h3 : ¬ (874 - 5).Prime) (_h4 : ¬ (874 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 874 :=
  ⟨11, 863, by norm_num, by norm_num, by norm_num⟩
private theorem exists_875 (hm : (875 % 6 = 2 ∨ 875 % 6 = 4)) (_h1 : ¬ (875 / 2).Prime) (_h2 : ¬ (875 - 3).Prime) (_h3 : ¬ (875 - 5).Prime) (_h4 : ¬ (875 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 875 :=
  absurd hm (by decide)
private theorem exists_876 (hm : (876 % 6 = 2 ∨ 876 % 6 = 4)) (_h1 : ¬ (876 / 2).Prime) (_h2 : ¬ (876 - 3).Prime) (_h3 : ¬ (876 - 5).Prime) (_h4 : ¬ (876 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 876 :=
  absurd hm (by decide)
private theorem exists_877 (hm : (877 % 6 = 2 ∨ 877 % 6 = 4)) (_h1 : ¬ (877 / 2).Prime) (_h2 : ¬ (877 - 3).Prime) (_h3 : ¬ (877 - 5).Prime) (_h4 : ¬ (877 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 877 :=
  absurd hm (by decide)
private theorem exists_878 (hm : (878 % 6 = 2 ∨ 878 % 6 = 4)) (_h1 : ¬ (878 / 2).Prime) (_h2 : ¬ (878 - 3).Prime) (_h3 : ¬ (878 - 5).Prime) (_h4 : ¬ (878 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 878 :=
  ⟨19, 859, by norm_num, by norm_num, by norm_num⟩
private theorem exists_879 (hm : (879 % 6 = 2 ∨ 879 % 6 = 4)) (_h1 : ¬ (879 / 2).Prime) (_h2 : ¬ (879 - 3).Prime) (_h3 : ¬ (879 - 5).Prime) (_h4 : ¬ (879 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 879 :=
  absurd hm (by decide)
private theorem exists_880 (hm : (880 % 6 = 2 ∨ 880 % 6 = 4)) (_h1 : ¬ (880 / 2).Prime) (_h2 : ¬ (880 - 3).Prime) (_h3 : ¬ (880 - 5).Prime) (_h4 : ¬ (880 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 880 :=
  ⟨3, 877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_881 (hm : (881 % 6 = 2 ∨ 881 % 6 = 4)) (_h1 : ¬ (881 / 2).Prime) (_h2 : ¬ (881 - 3).Prime) (_h3 : ¬ (881 - 5).Prime) (_h4 : ¬ (881 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 881 :=
  absurd hm (by decide)
private theorem exists_882 (hm : (882 % 6 = 2 ∨ 882 % 6 = 4)) (_h1 : ¬ (882 / 2).Prime) (_h2 : ¬ (882 - 3).Prime) (_h3 : ¬ (882 - 5).Prime) (_h4 : ¬ (882 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 882 :=
  absurd hm (by decide)
private theorem exists_883 (hm : (883 % 6 = 2 ∨ 883 % 6 = 4)) (_h1 : ¬ (883 / 2).Prime) (_h2 : ¬ (883 - 3).Prime) (_h3 : ¬ (883 - 5).Prime) (_h4 : ¬ (883 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 883 :=
  absurd hm (by decide)
private theorem exists_884 (hm : (884 % 6 = 2 ∨ 884 % 6 = 4)) (_h1 : ¬ (884 / 2).Prime) (_h2 : ¬ (884 - 3).Prime) (_h3 : ¬ (884 - 5).Prime) (_h4 : ¬ (884 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 884 :=
  ⟨3, 881, by norm_num, by norm_num, by norm_num⟩
private theorem exists_885 (hm : (885 % 6 = 2 ∨ 885 % 6 = 4)) (_h1 : ¬ (885 / 2).Prime) (_h2 : ¬ (885 - 3).Prime) (_h3 : ¬ (885 - 5).Prime) (_h4 : ¬ (885 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 885 :=
  absurd hm (by decide)
private theorem exists_886 (hm : (886 % 6 = 2 ∨ 886 % 6 = 4)) (_h1 : ¬ (886 / 2).Prime) (_h2 : ¬ (886 - 3).Prime) (_h3 : ¬ (886 - 5).Prime) (_h4 : ¬ (886 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 886 :=
  ⟨3, 883, by norm_num, by norm_num, by norm_num⟩
private theorem exists_887 (hm : (887 % 6 = 2 ∨ 887 % 6 = 4)) (_h1 : ¬ (887 / 2).Prime) (_h2 : ¬ (887 - 3).Prime) (_h3 : ¬ (887 - 5).Prime) (_h4 : ¬ (887 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 887 :=
  absurd hm (by decide)
private theorem exists_888 (hm : (888 % 6 = 2 ∨ 888 % 6 = 4)) (_h1 : ¬ (888 / 2).Prime) (_h2 : ¬ (888 - 3).Prime) (_h3 : ¬ (888 - 5).Prime) (_h4 : ¬ (888 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 888 :=
  absurd hm (by decide)
private theorem exists_889 (hm : (889 % 6 = 2 ∨ 889 % 6 = 4)) (_h1 : ¬ (889 / 2).Prime) (_h2 : ¬ (889 - 3).Prime) (_h3 : ¬ (889 - 5).Prime) (_h4 : ¬ (889 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 889 :=
  absurd hm (by decide)
private theorem exists_890 (hm : (890 % 6 = 2 ∨ 890 % 6 = 4)) (_h1 : ¬ (890 / 2).Prime) (_h2 : ¬ (890 - 3).Prime) (_h3 : ¬ (890 - 5).Prime) (_h4 : ¬ (890 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 890 :=
  ⟨3, 887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_891 (hm : (891 % 6 = 2 ∨ 891 % 6 = 4)) (_h1 : ¬ (891 / 2).Prime) (_h2 : ¬ (891 - 3).Prime) (_h3 : ¬ (891 - 5).Prime) (_h4 : ¬ (891 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 891 :=
  absurd hm (by decide)
private theorem exists_892 (hm : (892 % 6 = 2 ∨ 892 % 6 = 4)) (_h1 : ¬ (892 / 2).Prime) (_h2 : ¬ (892 - 3).Prime) (_h3 : ¬ (892 - 5).Prime) (_h4 : ¬ (892 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 892 :=
  ⟨5, 887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_893 (hm : (893 % 6 = 2 ∨ 893 % 6 = 4)) (_h1 : ¬ (893 / 2).Prime) (_h2 : ¬ (893 - 3).Prime) (_h3 : ¬ (893 - 5).Prime) (_h4 : ¬ (893 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 893 :=
  absurd hm (by decide)
private theorem exists_894 (hm : (894 % 6 = 2 ∨ 894 % 6 = 4)) (_h1 : ¬ (894 / 2).Prime) (_h2 : ¬ (894 - 3).Prime) (_h3 : ¬ (894 - 5).Prime) (_h4 : ¬ (894 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 894 :=
  absurd hm (by decide)
private theorem exists_895 (hm : (895 % 6 = 2 ∨ 895 % 6 = 4)) (_h1 : ¬ (895 / 2).Prime) (_h2 : ¬ (895 - 3).Prime) (_h3 : ¬ (895 - 5).Prime) (_h4 : ¬ (895 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 895 :=
  absurd hm (by decide)
private theorem exists_896 (hm : (896 % 6 = 2 ∨ 896 % 6 = 4)) (_h1 : ¬ (896 / 2).Prime) (_h2 : ¬ (896 - 3).Prime) (_h3 : ¬ (896 - 5).Prime) (_h4 : ¬ (896 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 896 :=
  ⟨13, 883, by norm_num, by norm_num, by norm_num⟩
private theorem exists_897 (hm : (897 % 6 = 2 ∨ 897 % 6 = 4)) (_h1 : ¬ (897 / 2).Prime) (_h2 : ¬ (897 - 3).Prime) (_h3 : ¬ (897 - 5).Prime) (_h4 : ¬ (897 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 897 :=
  absurd hm (by decide)
private theorem exists_898 (hm : (898 % 6 = 2 ∨ 898 % 6 = 4)) (_h1 : ¬ (898 / 2).Prime) (_h2 : ¬ (898 - 3).Prime) (_h3 : ¬ (898 - 5).Prime) (_h4 : ¬ (898 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 898 :=
  ⟨11, 887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_899 (hm : (899 % 6 = 2 ∨ 899 % 6 = 4)) (_h1 : ¬ (899 / 2).Prime) (_h2 : ¬ (899 - 3).Prime) (_h3 : ¬ (899 - 5).Prime) (_h4 : ¬ (899 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 899 :=
  absurd hm (by decide)
private theorem exists_900 (hm : (900 % 6 = 2 ∨ 900 % 6 = 4)) (_h1 : ¬ (900 / 2).Prime) (_h2 : ¬ (900 - 3).Prime) (_h3 : ¬ (900 - 5).Prime) (_h4 : ¬ (900 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 900 :=
  absurd hm (by decide)
private theorem exists_901 (hm : (901 % 6 = 2 ∨ 901 % 6 = 4)) (_h1 : ¬ (901 / 2).Prime) (_h2 : ¬ (901 - 3).Prime) (_h3 : ¬ (901 - 5).Prime) (_h4 : ¬ (901 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 901 :=
  absurd hm (by decide)
private theorem exists_902 (hm : (902 % 6 = 2 ∨ 902 % 6 = 4)) (_h1 : ¬ (902 / 2).Prime) (_h2 : ¬ (902 - 3).Prime) (_h3 : ¬ (902 - 5).Prime) (_h4 : ¬ (902 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 902 :=
  ⟨19, 883, by norm_num, by norm_num, by norm_num⟩
private theorem exists_903 (hm : (903 % 6 = 2 ∨ 903 % 6 = 4)) (_h1 : ¬ (903 / 2).Prime) (_h2 : ¬ (903 - 3).Prime) (_h3 : ¬ (903 - 5).Prime) (_h4 : ¬ (903 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 903 :=
  absurd hm (by decide)
private theorem exists_904 (hm : (904 % 6 = 2 ∨ 904 % 6 = 4)) (_h1 : ¬ (904 / 2).Prime) (_h2 : ¬ (904 - 3).Prime) (_h3 : ¬ (904 - 5).Prime) (_h4 : ¬ (904 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 904 :=
  ⟨17, 887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_905 (hm : (905 % 6 = 2 ∨ 905 % 6 = 4)) (_h1 : ¬ (905 / 2).Prime) (_h2 : ¬ (905 - 3).Prime) (_h3 : ¬ (905 - 5).Prime) (_h4 : ¬ (905 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 905 :=
  absurd hm (by decide)
private theorem exists_906 (hm : (906 % 6 = 2 ∨ 906 % 6 = 4)) (_h1 : ¬ (906 / 2).Prime) (_h2 : ¬ (906 - 3).Prime) (_h3 : ¬ (906 - 5).Prime) (_h4 : ¬ (906 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 906 :=
  absurd hm (by decide)
private theorem exists_907 (hm : (907 % 6 = 2 ∨ 907 % 6 = 4)) (_h1 : ¬ (907 / 2).Prime) (_h2 : ¬ (907 - 3).Prime) (_h3 : ¬ (907 - 5).Prime) (_h4 : ¬ (907 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 907 :=
  absurd hm (by decide)
private theorem exists_908 (hm : (908 % 6 = 2 ∨ 908 % 6 = 4)) (_h1 : ¬ (908 / 2).Prime) (_h2 : ¬ (908 - 3).Prime) (_h3 : ¬ (908 - 5).Prime) (_h4 : ¬ (908 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 908 :=
  ⟨31, 877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 (hm : (909 % 6 = 2 ∨ 909 % 6 = 4)) (_h1 : ¬ (909 / 2).Prime) (_h2 : ¬ (909 - 3).Prime) (_h3 : ¬ (909 - 5).Prime) (_h4 : ¬ (909 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 909 :=
  absurd hm (by decide)
private theorem exists_910 (hm : (910 % 6 = 2 ∨ 910 % 6 = 4)) (_h1 : ¬ (910 / 2).Prime) (_h2 : ¬ (910 - 3).Prime) (_h3 : ¬ (910 - 5).Prime) (_h4 : ¬ (910 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 910 :=
  ⟨3, 907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 (hm : (911 % 6 = 2 ∨ 911 % 6 = 4)) (_h1 : ¬ (911 / 2).Prime) (_h2 : ¬ (911 - 3).Prime) (_h3 : ¬ (911 - 5).Prime) (_h4 : ¬ (911 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 911 :=
  absurd hm (by decide)
private theorem exists_912 (hm : (912 % 6 = 2 ∨ 912 % 6 = 4)) (_h1 : ¬ (912 / 2).Prime) (_h2 : ¬ (912 - 3).Prime) (_h3 : ¬ (912 - 5).Prime) (_h4 : ¬ (912 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 912 :=
  absurd hm (by decide)
private theorem exists_913 (hm : (913 % 6 = 2 ∨ 913 % 6 = 4)) (_h1 : ¬ (913 / 2).Prime) (_h2 : ¬ (913 - 3).Prime) (_h3 : ¬ (913 - 5).Prime) (_h4 : ¬ (913 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 913 :=
  absurd hm (by decide)
private theorem exists_914 (hm : (914 % 6 = 2 ∨ 914 % 6 = 4)) (_h1 : ¬ (914 / 2).Prime) (_h2 : ¬ (914 - 3).Prime) (_h3 : ¬ (914 - 5).Prime) (_h4 : ¬ (914 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 914 :=
  ⟨3, 911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 (hm : (915 % 6 = 2 ∨ 915 % 6 = 4)) (_h1 : ¬ (915 / 2).Prime) (_h2 : ¬ (915 - 3).Prime) (_h3 : ¬ (915 - 5).Prime) (_h4 : ¬ (915 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 915 :=
  absurd hm (by decide)
private theorem exists_916 (hm : (916 % 6 = 2 ∨ 916 % 6 = 4)) (_h1 : ¬ (916 / 2).Prime) (_h2 : ¬ (916 - 3).Prime) (_h3 : ¬ (916 - 5).Prime) (_h4 : ¬ (916 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 916 :=
  ⟨5, 911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_917 (hm : (917 % 6 = 2 ∨ 917 % 6 = 4)) (_h1 : ¬ (917 / 2).Prime) (_h2 : ¬ (917 - 3).Prime) (_h3 : ¬ (917 - 5).Prime) (_h4 : ¬ (917 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 917 :=
  absurd hm (by decide)
private theorem exists_918 (hm : (918 % 6 = 2 ∨ 918 % 6 = 4)) (_h1 : ¬ (918 / 2).Prime) (_h2 : ¬ (918 - 3).Prime) (_h3 : ¬ (918 - 5).Prime) (_h4 : ¬ (918 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 918 :=
  absurd hm (by decide)
private theorem exists_919 (hm : (919 % 6 = 2 ∨ 919 % 6 = 4)) (_h1 : ¬ (919 / 2).Prime) (_h2 : ¬ (919 - 3).Prime) (_h3 : ¬ (919 - 5).Prime) (_h4 : ¬ (919 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 919 :=
  absurd hm (by decide)
private theorem exists_920 (hm : (920 % 6 = 2 ∨ 920 % 6 = 4)) (_h1 : ¬ (920 / 2).Prime) (_h2 : ¬ (920 - 3).Prime) (_h3 : ¬ (920 - 5).Prime) (_h4 : ¬ (920 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 920 :=
  ⟨13, 907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_921 (hm : (921 % 6 = 2 ∨ 921 % 6 = 4)) (_h1 : ¬ (921 / 2).Prime) (_h2 : ¬ (921 - 3).Prime) (_h3 : ¬ (921 - 5).Prime) (_h4 : ¬ (921 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 921 :=
  absurd hm (by decide)
private theorem exists_922 (hm : (922 % 6 = 2 ∨ 922 % 6 = 4)) (_h1 : ¬ (922 / 2).Prime) (_h2 : ¬ (922 - 3).Prime) (_h3 : ¬ (922 - 5).Prime) (_h4 : ¬ (922 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 922 :=
  ⟨3, 919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 (hm : (923 % 6 = 2 ∨ 923 % 6 = 4)) (_h1 : ¬ (923 / 2).Prime) (_h2 : ¬ (923 - 3).Prime) (_h3 : ¬ (923 - 5).Prime) (_h4 : ¬ (923 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 923 :=
  absurd hm (by decide)
private theorem exists_924 (hm : (924 % 6 = 2 ∨ 924 % 6 = 4)) (_h1 : ¬ (924 / 2).Prime) (_h2 : ¬ (924 - 3).Prime) (_h3 : ¬ (924 - 5).Prime) (_h4 : ¬ (924 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 924 :=
  absurd hm (by decide)
private theorem exists_925 (hm : (925 % 6 = 2 ∨ 925 % 6 = 4)) (_h1 : ¬ (925 / 2).Prime) (_h2 : ¬ (925 - 3).Prime) (_h3 : ¬ (925 - 5).Prime) (_h4 : ¬ (925 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 925 :=
  absurd hm (by decide)
private theorem exists_926 (hm : (926 % 6 = 2 ∨ 926 % 6 = 4)) (_h1 : ¬ (926 / 2).Prime) (_h2 : ¬ (926 - 3).Prime) (_h3 : ¬ (926 - 5).Prime) (_h4 : ¬ (926 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 926 :=
  ⟨7, 919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 (hm : (927 % 6 = 2 ∨ 927 % 6 = 4)) (_h1 : ¬ (927 / 2).Prime) (_h2 : ¬ (927 - 3).Prime) (_h3 : ¬ (927 - 5).Prime) (_h4 : ¬ (927 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 927 :=
  absurd hm (by decide)
private theorem exists_928 (hm : (928 % 6 = 2 ∨ 928 % 6 = 4)) (_h1 : ¬ (928 / 2).Prime) (_h2 : ¬ (928 - 3).Prime) (_h3 : ¬ (928 - 5).Prime) (_h4 : ¬ (928 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 928 :=
  ⟨17, 911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_929 (hm : (929 % 6 = 2 ∨ 929 % 6 = 4)) (_h1 : ¬ (929 / 2).Prime) (_h2 : ¬ (929 - 3).Prime) (_h3 : ¬ (929 - 5).Prime) (_h4 : ¬ (929 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 929 :=
  absurd hm (by decide)
private theorem exists_930 (hm : (930 % 6 = 2 ∨ 930 % 6 = 4)) (_h1 : ¬ (930 / 2).Prime) (_h2 : ¬ (930 - 3).Prime) (_h3 : ¬ (930 - 5).Prime) (_h4 : ¬ (930 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 930 :=
  absurd hm (by decide)
private theorem exists_931 (hm : (931 % 6 = 2 ∨ 931 % 6 = 4)) (_h1 : ¬ (931 / 2).Prime) (_h2 : ¬ (931 - 3).Prime) (_h3 : ¬ (931 - 5).Prime) (_h4 : ¬ (931 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 931 :=
  absurd hm (by decide)
private theorem exists_932 (hm : (932 % 6 = 2 ∨ 932 % 6 = 4)) (_h1 : ¬ (932 / 2).Prime) (_h2 : ¬ (932 - 3).Prime) (_h3 : ¬ (932 - 5).Prime) (_h4 : ¬ (932 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 932 :=
  ⟨3, 929, by norm_num, by norm_num, by norm_num⟩
private theorem exists_933 (hm : (933 % 6 = 2 ∨ 933 % 6 = 4)) (_h1 : ¬ (933 / 2).Prime) (_h2 : ¬ (933 - 3).Prime) (_h3 : ¬ (933 - 5).Prime) (_h4 : ¬ (933 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 933 :=
  absurd hm (by decide)
private theorem exists_934 (hm : (934 % 6 = 2 ∨ 934 % 6 = 4)) (_h1 : ¬ (934 / 2).Prime) (_h2 : ¬ (934 - 3).Prime) (_h3 : ¬ (934 - 5).Prime) (_h4 : ¬ (934 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 934 :=
  ⟨5, 929, by norm_num, by norm_num, by norm_num⟩
private theorem exists_935 (hm : (935 % 6 = 2 ∨ 935 % 6 = 4)) (_h1 : ¬ (935 / 2).Prime) (_h2 : ¬ (935 - 3).Prime) (_h3 : ¬ (935 - 5).Prime) (_h4 : ¬ (935 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 935 :=
  absurd hm (by decide)
private theorem exists_936 (hm : (936 % 6 = 2 ∨ 936 % 6 = 4)) (_h1 : ¬ (936 / 2).Prime) (_h2 : ¬ (936 - 3).Prime) (_h3 : ¬ (936 - 5).Prime) (_h4 : ¬ (936 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 936 :=
  absurd hm (by decide)
private theorem exists_937 (hm : (937 % 6 = 2 ∨ 937 % 6 = 4)) (_h1 : ¬ (937 / 2).Prime) (_h2 : ¬ (937 - 3).Prime) (_h3 : ¬ (937 - 5).Prime) (_h4 : ¬ (937 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 937 :=
  absurd hm (by decide)
private theorem exists_938 (hm : (938 % 6 = 2 ∨ 938 % 6 = 4)) (_h1 : ¬ (938 / 2).Prime) (_h2 : ¬ (938 - 3).Prime) (_h3 : ¬ (938 - 5).Prime) (_h4 : ¬ (938 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 938 :=
  ⟨19, 919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 (hm : (939 % 6 = 2 ∨ 939 % 6 = 4)) (_h1 : ¬ (939 / 2).Prime) (_h2 : ¬ (939 - 3).Prime) (_h3 : ¬ (939 - 5).Prime) (_h4 : ¬ (939 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 939 :=
  absurd hm (by decide)
private theorem exists_940 (hm : (940 % 6 = 2 ∨ 940 % 6 = 4)) (_h1 : ¬ (940 / 2).Prime) (_h2 : ¬ (940 - 3).Prime) (_h3 : ¬ (940 - 5).Prime) (_h4 : ¬ (940 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 940 :=
  ⟨3, 937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_941 (hm : (941 % 6 = 2 ∨ 941 % 6 = 4)) (_h1 : ¬ (941 / 2).Prime) (_h2 : ¬ (941 - 3).Prime) (_h3 : ¬ (941 - 5).Prime) (_h4 : ¬ (941 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 941 :=
  absurd hm (by decide)
private theorem exists_942 (hm : (942 % 6 = 2 ∨ 942 % 6 = 4)) (_h1 : ¬ (942 / 2).Prime) (_h2 : ¬ (942 - 3).Prime) (_h3 : ¬ (942 - 5).Prime) (_h4 : ¬ (942 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 942 :=
  absurd hm (by decide)
private theorem exists_943 (hm : (943 % 6 = 2 ∨ 943 % 6 = 4)) (_h1 : ¬ (943 / 2).Prime) (_h2 : ¬ (943 - 3).Prime) (_h3 : ¬ (943 - 5).Prime) (_h4 : ¬ (943 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 943 :=
  absurd hm (by decide)
private theorem exists_944 (hm : (944 % 6 = 2 ∨ 944 % 6 = 4)) (_h1 : ¬ (944 / 2).Prime) (_h2 : ¬ (944 - 3).Prime) (_h3 : ¬ (944 - 5).Prime) (_h4 : ¬ (944 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 944 :=
  ⟨3, 941, by norm_num, by norm_num, by norm_num⟩
private theorem exists_945 (hm : (945 % 6 = 2 ∨ 945 % 6 = 4)) (_h1 : ¬ (945 / 2).Prime) (_h2 : ¬ (945 - 3).Prime) (_h3 : ¬ (945 - 5).Prime) (_h4 : ¬ (945 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 945 :=
  absurd hm (by decide)
private theorem exists_946 (hm : (946 % 6 = 2 ∨ 946 % 6 = 4)) (_h1 : ¬ (946 / 2).Prime) (_h2 : ¬ (946 - 3).Prime) (_h3 : ¬ (946 - 5).Prime) (_h4 : ¬ (946 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 946 :=
  ⟨5, 941, by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 (hm : (947 % 6 = 2 ∨ 947 % 6 = 4)) (_h1 : ¬ (947 / 2).Prime) (_h2 : ¬ (947 - 3).Prime) (_h3 : ¬ (947 - 5).Prime) (_h4 : ¬ (947 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 947 :=
  absurd hm (by decide)
private theorem exists_948 (hm : (948 % 6 = 2 ∨ 948 % 6 = 4)) (_h1 : ¬ (948 / 2).Prime) (_h2 : ¬ (948 - 3).Prime) (_h3 : ¬ (948 - 5).Prime) (_h4 : ¬ (948 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 948 :=
  absurd hm (by decide)
private theorem exists_949 (hm : (949 % 6 = 2 ∨ 949 % 6 = 4)) (_h1 : ¬ (949 / 2).Prime) (_h2 : ¬ (949 - 3).Prime) (_h3 : ¬ (949 - 5).Prime) (_h4 : ¬ (949 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 949 :=
  absurd hm (by decide)
private theorem exists_950 (hm : (950 % 6 = 2 ∨ 950 % 6 = 4)) (_h1 : ¬ (950 / 2).Prime) (_h2 : ¬ (950 - 3).Prime) (_h3 : ¬ (950 - 5).Prime) (_h4 : ¬ (950 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 950 :=
  ⟨3, 947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_951 (hm : (951 % 6 = 2 ∨ 951 % 6 = 4)) (_h1 : ¬ (951 / 2).Prime) (_h2 : ¬ (951 - 3).Prime) (_h3 : ¬ (951 - 5).Prime) (_h4 : ¬ (951 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 951 :=
  absurd hm (by decide)
private theorem exists_952 (hm : (952 % 6 = 2 ∨ 952 % 6 = 4)) (_h1 : ¬ (952 / 2).Prime) (_h2 : ¬ (952 - 3).Prime) (_h3 : ¬ (952 - 5).Prime) (_h4 : ¬ (952 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 952 :=
  ⟨5, 947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_953 (hm : (953 % 6 = 2 ∨ 953 % 6 = 4)) (_h1 : ¬ (953 / 2).Prime) (_h2 : ¬ (953 - 3).Prime) (_h3 : ¬ (953 - 5).Prime) (_h4 : ¬ (953 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 953 :=
  absurd hm (by decide)
private theorem exists_954 (hm : (954 % 6 = 2 ∨ 954 % 6 = 4)) (_h1 : ¬ (954 / 2).Prime) (_h2 : ¬ (954 - 3).Prime) (_h3 : ¬ (954 - 5).Prime) (_h4 : ¬ (954 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 954 :=
  absurd hm (by decide)
private theorem exists_955 (hm : (955 % 6 = 2 ∨ 955 % 6 = 4)) (_h1 : ¬ (955 / 2).Prime) (_h2 : ¬ (955 - 3).Prime) (_h3 : ¬ (955 - 5).Prime) (_h4 : ¬ (955 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 955 :=
  absurd hm (by decide)
private theorem exists_956 (hm : (956 % 6 = 2 ∨ 956 % 6 = 4)) (_h1 : ¬ (956 / 2).Prime) (_h2 : ¬ (956 - 3).Prime) (_h3 : ¬ (956 - 5).Prime) (_h4 : ¬ (956 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 956 :=
  ⟨3, 953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 (hm : (957 % 6 = 2 ∨ 957 % 6 = 4)) (_h1 : ¬ (957 / 2).Prime) (_h2 : ¬ (957 - 3).Prime) (_h3 : ¬ (957 - 5).Prime) (_h4 : ¬ (957 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 957 :=
  absurd hm (by decide)
private theorem exists_958 (hm : (958 % 6 = 2 ∨ 958 % 6 = 4)) (_h1 : ¬ (958 / 2).Prime) (_h2 : ¬ (958 - 3).Prime) (_h3 : ¬ (958 - 5).Prime) (_h4 : ¬ (958 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 958 :=
  ⟨5, 953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 (hm : (959 % 6 = 2 ∨ 959 % 6 = 4)) (_h1 : ¬ (959 / 2).Prime) (_h2 : ¬ (959 - 3).Prime) (_h3 : ¬ (959 - 5).Prime) (_h4 : ¬ (959 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 959 :=
  absurd hm (by decide)
private theorem exists_960 (hm : (960 % 6 = 2 ∨ 960 % 6 = 4)) (_h1 : ¬ (960 / 2).Prime) (_h2 : ¬ (960 - 3).Prime) (_h3 : ¬ (960 - 5).Prime) (_h4 : ¬ (960 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 960 :=
  absurd hm (by decide)

private theorem block_811_835 (m : ℕ) (hlo : 811 ≤ m) (hhi : m ≤ 835) (h0 : (m % 6 = 2 ∨ m % 6 = 4)) (h1 : ¬ (m / 2).Prime) (h2 : ¬ (m - 3).Prime) (h3 : ¬ (m - 5).Prime) (h4 : ¬ (m - 7).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_811 h0 h1 h2 h3 h4
  · exact exists_812 h0 h1 h2 h3 h4
  · exact exists_813 h0 h1 h2 h3 h4
  · exact exists_814 h0 h1 h2 h3 h4
  · exact exists_815 h0 h1 h2 h3 h4
  · exact exists_816 h0 h1 h2 h3 h4
  · exact exists_817 h0 h1 h2 h3 h4
  · exact exists_818 h0 h1 h2 h3 h4
  · exact exists_819 h0 h1 h2 h3 h4
  · exact exists_820 h0 h1 h2 h3 h4
  · exact exists_821 h0 h1 h2 h3 h4
  · exact exists_822 h0 h1 h2 h3 h4
  · exact exists_823 h0 h1 h2 h3 h4
  · exact exists_824 h0 h1 h2 h3 h4
  · exact exists_825 h0 h1 h2 h3 h4
  · exact exists_826 h0 h1 h2 h3 h4
  · exact exists_827 h0 h1 h2 h3 h4
  · exact exists_828 h0 h1 h2 h3 h4
  · exact exists_829 h0 h1 h2 h3 h4
  · exact exists_830 h0 h1 h2 h3 h4
  · exact exists_831 h0 h1 h2 h3 h4
  · exact exists_832 h0 h1 h2 h3 h4
  · exact exists_833 h0 h1 h2 h3 h4
  · exact exists_834 h0 h1 h2 h3 h4
  · exact exists_835 h0 h1 h2 h3 h4
private theorem block_836_860 (m : ℕ) (hlo : 836 ≤ m) (hhi : m ≤ 860) (h0 : (m % 6 = 2 ∨ m % 6 = 4)) (h1 : ¬ (m / 2).Prime) (h2 : ¬ (m - 3).Prime) (h3 : ¬ (m - 5).Prime) (h4 : ¬ (m - 7).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_836 h0 h1 h2 h3 h4
  · exact exists_837 h0 h1 h2 h3 h4
  · exact exists_838 h0 h1 h2 h3 h4
  · exact exists_839 h0 h1 h2 h3 h4
  · exact exists_840 h0 h1 h2 h3 h4
  · exact exists_841 h0 h1 h2 h3 h4
  · exact exists_842 h0 h1 h2 h3 h4
  · exact exists_843 h0 h1 h2 h3 h4
  · exact exists_844 h0 h1 h2 h3 h4
  · exact exists_845 h0 h1 h2 h3 h4
  · exact exists_846 h0 h1 h2 h3 h4
  · exact exists_847 h0 h1 h2 h3 h4
  · exact exists_848 h0 h1 h2 h3 h4
  · exact exists_849 h0 h1 h2 h3 h4
  · exact exists_850 h0 h1 h2 h3 h4
  · exact exists_851 h0 h1 h2 h3 h4
  · exact exists_852 h0 h1 h2 h3 h4
  · exact exists_853 h0 h1 h2 h3 h4
  · exact exists_854 h0 h1 h2 h3 h4
  · exact exists_855 h0 h1 h2 h3 h4
  · exact exists_856 h0 h1 h2 h3 h4
  · exact exists_857 h0 h1 h2 h3 h4
  · exact exists_858 h0 h1 h2 h3 h4
  · exact exists_859 h0 h1 h2 h3 h4
  · exact exists_860 h0 h1 h2 h3 h4
private theorem block_861_885 (m : ℕ) (hlo : 861 ≤ m) (hhi : m ≤ 885) (h0 : (m % 6 = 2 ∨ m % 6 = 4)) (h1 : ¬ (m / 2).Prime) (h2 : ¬ (m - 3).Prime) (h3 : ¬ (m - 5).Prime) (h4 : ¬ (m - 7).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_861 h0 h1 h2 h3 h4
  · exact exists_862 h0 h1 h2 h3 h4
  · exact exists_863 h0 h1 h2 h3 h4
  · exact exists_864 h0 h1 h2 h3 h4
  · exact exists_865 h0 h1 h2 h3 h4
  · exact exists_866 h0 h1 h2 h3 h4
  · exact exists_867 h0 h1 h2 h3 h4
  · exact exists_868 h0 h1 h2 h3 h4
  · exact exists_869 h0 h1 h2 h3 h4
  · exact exists_870 h0 h1 h2 h3 h4
  · exact exists_871 h0 h1 h2 h3 h4
  · exact exists_872 h0 h1 h2 h3 h4
  · exact exists_873 h0 h1 h2 h3 h4
  · exact exists_874 h0 h1 h2 h3 h4
  · exact exists_875 h0 h1 h2 h3 h4
  · exact exists_876 h0 h1 h2 h3 h4
  · exact exists_877 h0 h1 h2 h3 h4
  · exact exists_878 h0 h1 h2 h3 h4
  · exact exists_879 h0 h1 h2 h3 h4
  · exact exists_880 h0 h1 h2 h3 h4
  · exact exists_881 h0 h1 h2 h3 h4
  · exact exists_882 h0 h1 h2 h3 h4
  · exact exists_883 h0 h1 h2 h3 h4
  · exact exists_884 h0 h1 h2 h3 h4
  · exact exists_885 h0 h1 h2 h3 h4
private theorem block_886_910 (m : ℕ) (hlo : 886 ≤ m) (hhi : m ≤ 910) (h0 : (m % 6 = 2 ∨ m % 6 = 4)) (h1 : ¬ (m / 2).Prime) (h2 : ¬ (m - 3).Prime) (h3 : ¬ (m - 5).Prime) (h4 : ¬ (m - 7).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_886 h0 h1 h2 h3 h4
  · exact exists_887 h0 h1 h2 h3 h4
  · exact exists_888 h0 h1 h2 h3 h4
  · exact exists_889 h0 h1 h2 h3 h4
  · exact exists_890 h0 h1 h2 h3 h4
  · exact exists_891 h0 h1 h2 h3 h4
  · exact exists_892 h0 h1 h2 h3 h4
  · exact exists_893 h0 h1 h2 h3 h4
  · exact exists_894 h0 h1 h2 h3 h4
  · exact exists_895 h0 h1 h2 h3 h4
  · exact exists_896 h0 h1 h2 h3 h4
  · exact exists_897 h0 h1 h2 h3 h4
  · exact exists_898 h0 h1 h2 h3 h4
  · exact exists_899 h0 h1 h2 h3 h4
  · exact exists_900 h0 h1 h2 h3 h4
  · exact exists_901 h0 h1 h2 h3 h4
  · exact exists_902 h0 h1 h2 h3 h4
  · exact exists_903 h0 h1 h2 h3 h4
  · exact exists_904 h0 h1 h2 h3 h4
  · exact exists_905 h0 h1 h2 h3 h4
  · exact exists_906 h0 h1 h2 h3 h4
  · exact exists_907 h0 h1 h2 h3 h4
  · exact exists_908 h0 h1 h2 h3 h4
  · exact exists_909 h0 h1 h2 h3 h4
  · exact exists_910 h0 h1 h2 h3 h4
private theorem block_911_935 (m : ℕ) (hlo : 911 ≤ m) (hhi : m ≤ 935) (h0 : (m % 6 = 2 ∨ m % 6 = 4)) (h1 : ¬ (m / 2).Prime) (h2 : ¬ (m - 3).Prime) (h3 : ¬ (m - 5).Prime) (h4 : ¬ (m - 7).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_911 h0 h1 h2 h3 h4
  · exact exists_912 h0 h1 h2 h3 h4
  · exact exists_913 h0 h1 h2 h3 h4
  · exact exists_914 h0 h1 h2 h3 h4
  · exact exists_915 h0 h1 h2 h3 h4
  · exact exists_916 h0 h1 h2 h3 h4
  · exact exists_917 h0 h1 h2 h3 h4
  · exact exists_918 h0 h1 h2 h3 h4
  · exact exists_919 h0 h1 h2 h3 h4
  · exact exists_920 h0 h1 h2 h3 h4
  · exact exists_921 h0 h1 h2 h3 h4
  · exact exists_922 h0 h1 h2 h3 h4
  · exact exists_923 h0 h1 h2 h3 h4
  · exact exists_924 h0 h1 h2 h3 h4
  · exact exists_925 h0 h1 h2 h3 h4
  · exact exists_926 h0 h1 h2 h3 h4
  · exact exists_927 h0 h1 h2 h3 h4
  · exact exists_928 h0 h1 h2 h3 h4
  · exact exists_929 h0 h1 h2 h3 h4
  · exact exists_930 h0 h1 h2 h3 h4
  · exact exists_931 h0 h1 h2 h3 h4
  · exact exists_932 h0 h1 h2 h3 h4
  · exact exists_933 h0 h1 h2 h3 h4
  · exact exists_934 h0 h1 h2 h3 h4
  · exact exists_935 h0 h1 h2 h3 h4
private theorem block_936_960 (m : ℕ) (hlo : 936 ≤ m) (hhi : m ≤ 960) (h0 : (m % 6 = 2 ∨ m % 6 = 4)) (h1 : ¬ (m / 2).Prime) (h2 : ¬ (m - 3).Prime) (h3 : ¬ (m - 5).Prime) (h4 : ¬ (m - 7).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_936 h0 h1 h2 h3 h4
  · exact exists_937 h0 h1 h2 h3 h4
  · exact exists_938 h0 h1 h2 h3 h4
  · exact exists_939 h0 h1 h2 h3 h4
  · exact exists_940 h0 h1 h2 h3 h4
  · exact exists_941 h0 h1 h2 h3 h4
  · exact exists_942 h0 h1 h2 h3 h4
  · exact exists_943 h0 h1 h2 h3 h4
  · exact exists_944 h0 h1 h2 h3 h4
  · exact exists_945 h0 h1 h2 h3 h4
  · exact exists_946 h0 h1 h2 h3 h4
  · exact exists_947 h0 h1 h2 h3 h4
  · exact exists_948 h0 h1 h2 h3 h4
  · exact exists_949 h0 h1 h2 h3 h4
  · exact exists_950 h0 h1 h2 h3 h4
  · exact exists_951 h0 h1 h2 h3 h4
  · exact exists_952 h0 h1 h2 h3 h4
  · exact exists_953 h0 h1 h2 h3 h4
  · exact exists_954 h0 h1 h2 h3 h4
  · exact exists_955 h0 h1 h2 h3 h4
  · exact exists_956 h0 h1 h2 h3 h4
  · exact exists_957 h0 h1 h2 h3 h4
  · exact exists_958 h0 h1 h2 h3 h4
  · exact exists_959 h0 h1 h2 h3 h4
  · exact exists_960 h0 h1 h2 h3 h4

private theorem of_range (m : ℕ) (hlo : 811 ≤ m) (hN : m ≤ 960) (h0 : (m % 6 = 2 ∨ m % 6 = 4)) (h1 : ¬ (m / 2).Prime) (h2 : ¬ (m - 3).Prime) (h3 : ¬ (m - 5).Prime) (h4 : ¬ (m - 7).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  rcases Nat.lt_or_ge m 836 with h836 | h836
  · exact block_811_835 m hlo (Nat.lt_succ_iff.mp h836) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge m 861 with h861 | h861
  · exact block_836_860 m h836 (Nat.lt_succ_iff.mp h861) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge m 886 with h886 | h886
  · exact block_861_885 m h861 (Nat.lt_succ_iff.mp h886) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge m 911 with h911 | h911
  · exact block_886_910 m h886 (Nat.lt_succ_iff.mp h911) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge m 936 with h936 | h936
  · exact block_911_935 m h911 (Nat.lt_succ_iff.mp h936) h0 h1 h2 h3 h4
  exact block_936_960 m h936 hN h0 h1 h2 h3 h4

def H1 : Prop := ∀ m : ℕ, 810 < m → m ≤ 960 → (m % 6 = 2 ∨ m % 6 = 4) → ¬ (m / 2).Prime → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 7).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

def H2 : Prop := ∀ m : ℕ, 960 < m → (m % 6 = 2 ∨ m % 6 = 4) → ¬ (m / 2).Prime → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 7).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1 h2 h3 h4
  have hl : 811 ≤ m := by omega
  exact of_range m hl hhi h0 h1 h2 h3 h4

theorem main : H1 → H2 → OMA.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0 a1 a2 a3 a4
  by_cases hle : m ≤ 960
  · exact h1 m hlo hle a0 a1 a2 a3 a4
  · exact h2 m (by omega) a0 a1 a2 a3 a4

end OMA.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
