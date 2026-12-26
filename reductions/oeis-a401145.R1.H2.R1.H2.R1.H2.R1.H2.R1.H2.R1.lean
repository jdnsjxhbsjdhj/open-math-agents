import OMAReductions.R_oeis_a401145_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401145.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 950 (cases in [801, 950]). -/

namespace OMA.R_oeis_a401145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_801 (he : Even 801) (h1 : ¬ Nat.Prime (2 * 801 - 1)) (h2 : ¬ Nat.Prime (3 * 801 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 801 ∧ Nat.Prime (801 + a * (801 - a)) :=
  absurd he (by decide)
private theorem exists_802 (he : Even 802) (h1 : ¬ Nat.Prime (2 * 802 - 1)) (h2 : ¬ Nat.Prime (3 * 802 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 802 ∧ Nat.Prime (802 + a * (802 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_803 (he : Even 803) (h1 : ¬ Nat.Prime (2 * 803 - 1)) (h2 : ¬ Nat.Prime (3 * 803 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 803 ∧ Nat.Prime (803 + a * (803 - a)) :=
  absurd he (by decide)
private theorem exists_804 (he : Even 804) (h1 : ¬ Nat.Prime (2 * 804 - 1)) (h2 : ¬ Nat.Prime (3 * 804 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 804 ∧ Nat.Prime (804 + a * (804 - a)) :=
  absurd (by norm_num) h1
private theorem exists_805 (he : Even 805) (h1 : ¬ Nat.Prime (2 * 805 - 1)) (h2 : ¬ Nat.Prime (3 * 805 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 805 ∧ Nat.Prime (805 + a * (805 - a)) :=
  absurd he (by decide)
private theorem exists_806 (he : Even 806) (h1 : ¬ Nat.Prime (2 * 806 - 1)) (h2 : ¬ Nat.Prime (3 * 806 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 806 ∧ Nat.Prime (806 + a * (806 - a)) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_807 (he : Even 807) (h1 : ¬ Nat.Prime (2 * 807 - 1)) (h2 : ¬ Nat.Prime (3 * 807 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 807 ∧ Nat.Prime (807 + a * (807 - a)) :=
  absurd he (by decide)
private theorem exists_808 (he : Even 808) (h1 : ¬ Nat.Prime (2 * 808 - 1)) (h2 : ¬ Nat.Prime (3 * 808 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 808 ∧ Nat.Prime (808 + a * (808 - a)) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_809 (he : Even 809) (h1 : ¬ Nat.Prime (2 * 809 - 1)) (h2 : ¬ Nat.Prime (3 * 809 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 809 ∧ Nat.Prime (809 + a * (809 - a)) :=
  absurd he (by decide)
private theorem exists_810 (he : Even 810) (h1 : ¬ Nat.Prime (2 * 810 - 1)) (h2 : ¬ Nat.Prime (3 * 810 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 810 ∧ Nat.Prime (810 + a * (810 - a)) :=
  absurd (by norm_num) h1
private theorem exists_811 (he : Even 811) (h1 : ¬ Nat.Prime (2 * 811 - 1)) (h2 : ¬ Nat.Prime (3 * 811 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 811 ∧ Nat.Prime (811 + a * (811 - a)) :=
  absurd he (by decide)
private theorem exists_812 (he : Even 812) (h1 : ¬ Nat.Prime (2 * 812 - 1)) (h2 : ¬ Nat.Prime (3 * 812 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 812 ∧ Nat.Prime (812 + a * (812 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_813 (he : Even 813) (h1 : ¬ Nat.Prime (2 * 813 - 1)) (h2 : ¬ Nat.Prime (3 * 813 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 813 ∧ Nat.Prime (813 + a * (813 - a)) :=
  absurd he (by decide)
private theorem exists_814 (he : Even 814) (h1 : ¬ Nat.Prime (2 * 814 - 1)) (h2 : ¬ Nat.Prime (3 * 814 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 814 ∧ Nat.Prime (814 + a * (814 - a)) :=
  absurd (by norm_num) h1
private theorem exists_815 (he : Even 815) (h1 : ¬ Nat.Prime (2 * 815 - 1)) (h2 : ¬ Nat.Prime (3 * 815 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 815 ∧ Nat.Prime (815 + a * (815 - a)) :=
  absurd he (by decide)
private theorem exists_816 (he : Even 816) (h1 : ¬ Nat.Prime (2 * 816 - 1)) (h2 : ¬ Nat.Prime (3 * 816 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 816 ∧ Nat.Prime (816 + a * (816 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_817 (he : Even 817) (h1 : ¬ Nat.Prime (2 * 817 - 1)) (h2 : ¬ Nat.Prime (3 * 817 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 817 ∧ Nat.Prime (817 + a * (817 - a)) :=
  absurd he (by decide)
private theorem exists_818 (he : Even 818) (h1 : ¬ Nat.Prime (2 * 818 - 1)) (h2 : ¬ Nat.Prime (3 * 818 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 818 ∧ Nat.Prime (818 + a * (818 - a)) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_819 (he : Even 819) (h1 : ¬ Nat.Prime (2 * 819 - 1)) (h2 : ¬ Nat.Prime (3 * 819 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 819 ∧ Nat.Prime (819 + a * (819 - a)) :=
  absurd he (by decide)
private theorem exists_820 (he : Even 820) (h1 : ¬ Nat.Prime (2 * 820 - 1)) (h2 : ¬ Nat.Prime (3 * 820 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 820 ∧ Nat.Prime (820 + a * (820 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_821 (he : Even 821) (h1 : ¬ Nat.Prime (2 * 821 - 1)) (h2 : ¬ Nat.Prime (3 * 821 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 821 ∧ Nat.Prime (821 + a * (821 - a)) :=
  absurd he (by decide)
private theorem exists_822 (he : Even 822) (h1 : ¬ Nat.Prime (2 * 822 - 1)) (h2 : ¬ Nat.Prime (3 * 822 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 822 ∧ Nat.Prime (822 + a * (822 - a)) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_823 (he : Even 823) (h1 : ¬ Nat.Prime (2 * 823 - 1)) (h2 : ¬ Nat.Prime (3 * 823 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 823 ∧ Nat.Prime (823 + a * (823 - a)) :=
  absurd he (by decide)
private theorem exists_824 (he : Even 824) (h1 : ¬ Nat.Prime (2 * 824 - 1)) (h2 : ¬ Nat.Prime (3 * 824 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 824 ∧ Nat.Prime (824 + a * (824 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_825 (he : Even 825) (h1 : ¬ Nat.Prime (2 * 825 - 1)) (h2 : ¬ Nat.Prime (3 * 825 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 825 ∧ Nat.Prime (825 + a * (825 - a)) :=
  absurd he (by decide)
private theorem exists_826 (he : Even 826) (h1 : ¬ Nat.Prime (2 * 826 - 1)) (h2 : ¬ Nat.Prime (3 * 826 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 826 ∧ Nat.Prime (826 + a * (826 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_827 (he : Even 827) (h1 : ¬ Nat.Prime (2 * 827 - 1)) (h2 : ¬ Nat.Prime (3 * 827 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 827 ∧ Nat.Prime (827 + a * (827 - a)) :=
  absurd he (by decide)
private theorem exists_828 (he : Even 828) (h1 : ¬ Nat.Prime (2 * 828 - 1)) (h2 : ¬ Nat.Prime (3 * 828 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 828 ∧ Nat.Prime (828 + a * (828 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_829 (he : Even 829) (h1 : ¬ Nat.Prime (2 * 829 - 1)) (h2 : ¬ Nat.Prime (3 * 829 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 829 ∧ Nat.Prime (829 + a * (829 - a)) :=
  absurd he (by decide)
private theorem exists_830 (he : Even 830) (h1 : ¬ Nat.Prime (2 * 830 - 1)) (h2 : ¬ Nat.Prime (3 * 830 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 830 ∧ Nat.Prime (830 + a * (830 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_831 (he : Even 831) (h1 : ¬ Nat.Prime (2 * 831 - 1)) (h2 : ¬ Nat.Prime (3 * 831 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 831 ∧ Nat.Prime (831 + a * (831 - a)) :=
  absurd he (by decide)
private theorem exists_832 (he : Even 832) (h1 : ¬ Nat.Prime (2 * 832 - 1)) (h2 : ¬ Nat.Prime (3 * 832 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 832 ∧ Nat.Prime (832 + a * (832 - a)) :=
  absurd (by norm_num) h1
private theorem exists_833 (he : Even 833) (h1 : ¬ Nat.Prime (2 * 833 - 1)) (h2 : ¬ Nat.Prime (3 * 833 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 833 ∧ Nat.Prime (833 + a * (833 - a)) :=
  absurd he (by decide)
private theorem exists_834 (he : Even 834) (h1 : ¬ Nat.Prime (2 * 834 - 1)) (h2 : ¬ Nat.Prime (3 * 834 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 834 ∧ Nat.Prime (834 + a * (834 - a)) :=
  absurd (by norm_num) h1
private theorem exists_835 (he : Even 835) (h1 : ¬ Nat.Prime (2 * 835 - 1)) (h2 : ¬ Nat.Prime (3 * 835 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 835 ∧ Nat.Prime (835 + a * (835 - a)) :=
  absurd he (by decide)
private theorem exists_836 (he : Even 836) (h1 : ¬ Nat.Prime (2 * 836 - 1)) (h2 : ¬ Nat.Prime (3 * 836 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 836 ∧ Nat.Prime (836 + a * (836 - a)) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_837 (he : Even 837) (h1 : ¬ Nat.Prime (2 * 837 - 1)) (h2 : ¬ Nat.Prime (3 * 837 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 837 ∧ Nat.Prime (837 + a * (837 - a)) :=
  absurd he (by decide)
private theorem exists_838 (he : Even 838) (h1 : ¬ Nat.Prime (2 * 838 - 1)) (h2 : ¬ Nat.Prime (3 * 838 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 838 ∧ Nat.Prime (838 + a * (838 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_839 (he : Even 839) (h1 : ¬ Nat.Prime (2 * 839 - 1)) (h2 : ¬ Nat.Prime (3 * 839 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 839 ∧ Nat.Prime (839 + a * (839 - a)) :=
  absurd he (by decide)
private theorem exists_840 (he : Even 840) (h1 : ¬ Nat.Prime (2 * 840 - 1)) (h2 : ¬ Nat.Prime (3 * 840 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 840 ∧ Nat.Prime (840 + a * (840 - a)) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_841 (he : Even 841) (h1 : ¬ Nat.Prime (2 * 841 - 1)) (h2 : ¬ Nat.Prime (3 * 841 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 841 ∧ Nat.Prime (841 + a * (841 - a)) :=
  absurd he (by decide)
private theorem exists_842 (he : Even 842) (h1 : ¬ Nat.Prime (2 * 842 - 1)) (h2 : ¬ Nat.Prime (3 * 842 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 842 ∧ Nat.Prime (842 + a * (842 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_843 (he : Even 843) (h1 : ¬ Nat.Prime (2 * 843 - 1)) (h2 : ¬ Nat.Prime (3 * 843 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 843 ∧ Nat.Prime (843 + a * (843 - a)) :=
  absurd he (by decide)
private theorem exists_844 (he : Even 844) (h1 : ¬ Nat.Prime (2 * 844 - 1)) (h2 : ¬ Nat.Prime (3 * 844 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 844 ∧ Nat.Prime (844 + a * (844 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_845 (he : Even 845) (h1 : ¬ Nat.Prime (2 * 845 - 1)) (h2 : ¬ Nat.Prime (3 * 845 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 845 ∧ Nat.Prime (845 + a * (845 - a)) :=
  absurd he (by decide)
private theorem exists_846 (he : Even 846) (h1 : ¬ Nat.Prime (2 * 846 - 1)) (h2 : ¬ Nat.Prime (3 * 846 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 846 ∧ Nat.Prime (846 + a * (846 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_847 (he : Even 847) (h1 : ¬ Nat.Prime (2 * 847 - 1)) (h2 : ¬ Nat.Prime (3 * 847 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 847 ∧ Nat.Prime (847 + a * (847 - a)) :=
  absurd he (by decide)
private theorem exists_848 (he : Even 848) (h1 : ¬ Nat.Prime (2 * 848 - 1)) (h2 : ¬ Nat.Prime (3 * 848 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 848 ∧ Nat.Prime (848 + a * (848 - a)) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_849 (he : Even 849) (h1 : ¬ Nat.Prime (2 * 849 - 1)) (h2 : ¬ Nat.Prime (3 * 849 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 849 ∧ Nat.Prime (849 + a * (849 - a)) :=
  absurd he (by decide)
private theorem exists_850 (he : Even 850) (h1 : ¬ Nat.Prime (2 * 850 - 1)) (h2 : ¬ Nat.Prime (3 * 850 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 850 ∧ Nat.Prime (850 + a * (850 - a)) :=
  absurd (by norm_num) h1
private theorem exists_851 (he : Even 851) (h1 : ¬ Nat.Prime (2 * 851 - 1)) (h2 : ¬ Nat.Prime (3 * 851 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 851 ∧ Nat.Prime (851 + a * (851 - a)) :=
  absurd he (by decide)
private theorem exists_852 (he : Even 852) (h1 : ¬ Nat.Prime (2 * 852 - 1)) (h2 : ¬ Nat.Prime (3 * 852 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 852 ∧ Nat.Prime (852 + a * (852 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_853 (he : Even 853) (h1 : ¬ Nat.Prime (2 * 853 - 1)) (h2 : ¬ Nat.Prime (3 * 853 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 853 ∧ Nat.Prime (853 + a * (853 - a)) :=
  absurd he (by decide)
private theorem exists_854 (he : Even 854) (h1 : ¬ Nat.Prime (2 * 854 - 1)) (h2 : ¬ Nat.Prime (3 * 854 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 854 ∧ Nat.Prime (854 + a * (854 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_855 (he : Even 855) (h1 : ¬ Nat.Prime (2 * 855 - 1)) (h2 : ¬ Nat.Prime (3 * 855 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 855 ∧ Nat.Prime (855 + a * (855 - a)) :=
  absurd he (by decide)
private theorem exists_856 (he : Even 856) (h1 : ¬ Nat.Prime (2 * 856 - 1)) (h2 : ¬ Nat.Prime (3 * 856 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 856 ∧ Nat.Prime (856 + a * (856 - a)) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_857 (he : Even 857) (h1 : ¬ Nat.Prime (2 * 857 - 1)) (h2 : ¬ Nat.Prime (3 * 857 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 857 ∧ Nat.Prime (857 + a * (857 - a)) :=
  absurd he (by decide)
private theorem exists_858 (he : Even 858) (h1 : ¬ Nat.Prime (2 * 858 - 1)) (h2 : ¬ Nat.Prime (3 * 858 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 858 ∧ Nat.Prime (858 + a * (858 - a)) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_859 (he : Even 859) (h1 : ¬ Nat.Prime (2 * 859 - 1)) (h2 : ¬ Nat.Prime (3 * 859 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 859 ∧ Nat.Prime (859 + a * (859 - a)) :=
  absurd he (by decide)
private theorem exists_860 (he : Even 860) (h1 : ¬ Nat.Prime (2 * 860 - 1)) (h2 : ¬ Nat.Prime (3 * 860 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 860 ∧ Nat.Prime (860 + a * (860 - a)) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_861 (he : Even 861) (h1 : ¬ Nat.Prime (2 * 861 - 1)) (h2 : ¬ Nat.Prime (3 * 861 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 861 ∧ Nat.Prime (861 + a * (861 - a)) :=
  absurd he (by decide)
private theorem exists_862 (he : Even 862) (h1 : ¬ Nat.Prime (2 * 862 - 1)) (h2 : ¬ Nat.Prime (3 * 862 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 862 ∧ Nat.Prime (862 + a * (862 - a)) :=
  absurd (by norm_num) h1
private theorem exists_863 (he : Even 863) (h1 : ¬ Nat.Prime (2 * 863 - 1)) (h2 : ¬ Nat.Prime (3 * 863 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 863 ∧ Nat.Prime (863 + a * (863 - a)) :=
  absurd he (by decide)
private theorem exists_864 (he : Even 864) (h1 : ¬ Nat.Prime (2 * 864 - 1)) (h2 : ¬ Nat.Prime (3 * 864 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 864 ∧ Nat.Prime (864 + a * (864 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_865 (he : Even 865) (h1 : ¬ Nat.Prime (2 * 865 - 1)) (h2 : ¬ Nat.Prime (3 * 865 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 865 ∧ Nat.Prime (865 + a * (865 - a)) :=
  absurd he (by decide)
private theorem exists_866 (he : Even 866) (h1 : ¬ Nat.Prime (2 * 866 - 1)) (h2 : ¬ Nat.Prime (3 * 866 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 866 ∧ Nat.Prime (866 + a * (866 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_867 (he : Even 867) (h1 : ¬ Nat.Prime (2 * 867 - 1)) (h2 : ¬ Nat.Prime (3 * 867 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 867 ∧ Nat.Prime (867 + a * (867 - a)) :=
  absurd he (by decide)
private theorem exists_868 (he : Even 868) (h1 : ¬ Nat.Prime (2 * 868 - 1)) (h2 : ¬ Nat.Prime (3 * 868 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 868 ∧ Nat.Prime (868 + a * (868 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_869 (he : Even 869) (h1 : ¬ Nat.Prime (2 * 869 - 1)) (h2 : ¬ Nat.Prime (3 * 869 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 869 ∧ Nat.Prime (869 + a * (869 - a)) :=
  absurd he (by decide)
private theorem exists_870 (he : Even 870) (h1 : ¬ Nat.Prime (2 * 870 - 1)) (h2 : ¬ Nat.Prime (3 * 870 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 870 ∧ Nat.Prime (870 + a * (870 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_871 (he : Even 871) (h1 : ¬ Nat.Prime (2 * 871 - 1)) (h2 : ¬ Nat.Prime (3 * 871 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 871 ∧ Nat.Prime (871 + a * (871 - a)) :=
  absurd he (by decide)
private theorem exists_872 (he : Even 872) (h1 : ¬ Nat.Prime (2 * 872 - 1)) (h2 : ¬ Nat.Prime (3 * 872 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 872 ∧ Nat.Prime (872 + a * (872 - a)) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_873 (he : Even 873) (h1 : ¬ Nat.Prime (2 * 873 - 1)) (h2 : ¬ Nat.Prime (3 * 873 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 873 ∧ Nat.Prime (873 + a * (873 - a)) :=
  absurd he (by decide)
private theorem exists_874 (he : Even 874) (h1 : ¬ Nat.Prime (2 * 874 - 1)) (h2 : ¬ Nat.Prime (3 * 874 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 874 ∧ Nat.Prime (874 + a * (874 - a)) :=
  absurd (by norm_num) h1
private theorem exists_875 (he : Even 875) (h1 : ¬ Nat.Prime (2 * 875 - 1)) (h2 : ¬ Nat.Prime (3 * 875 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 875 ∧ Nat.Prime (875 + a * (875 - a)) :=
  absurd he (by decide)
private theorem exists_876 (he : Even 876) (h1 : ¬ Nat.Prime (2 * 876 - 1)) (h2 : ¬ Nat.Prime (3 * 876 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 876 ∧ Nat.Prime (876 + a * (876 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_877 (he : Even 877) (h1 : ¬ Nat.Prime (2 * 877 - 1)) (h2 : ¬ Nat.Prime (3 * 877 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 877 ∧ Nat.Prime (877 + a * (877 - a)) :=
  absurd he (by decide)
private theorem exists_878 (he : Even 878) (h1 : ¬ Nat.Prime (2 * 878 - 1)) (h2 : ¬ Nat.Prime (3 * 878 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 878 ∧ Nat.Prime (878 + a * (878 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_879 (he : Even 879) (h1 : ¬ Nat.Prime (2 * 879 - 1)) (h2 : ¬ Nat.Prime (3 * 879 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 879 ∧ Nat.Prime (879 + a * (879 - a)) :=
  absurd he (by decide)
private theorem exists_880 (he : Even 880) (h1 : ¬ Nat.Prime (2 * 880 - 1)) (h2 : ¬ Nat.Prime (3 * 880 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 880 ∧ Nat.Prime (880 + a * (880 - a)) :=
  absurd (by norm_num) h1
private theorem exists_881 (he : Even 881) (h1 : ¬ Nat.Prime (2 * 881 - 1)) (h2 : ¬ Nat.Prime (3 * 881 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 881 ∧ Nat.Prime (881 + a * (881 - a)) :=
  absurd he (by decide)
private theorem exists_882 (he : Even 882) (h1 : ¬ Nat.Prime (2 * 882 - 1)) (h2 : ¬ Nat.Prime (3 * 882 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 882 ∧ Nat.Prime (882 + a * (882 - a)) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_883 (he : Even 883) (h1 : ¬ Nat.Prime (2 * 883 - 1)) (h2 : ¬ Nat.Prime (3 * 883 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 883 ∧ Nat.Prime (883 + a * (883 - a)) :=
  absurd he (by decide)
private theorem exists_884 (he : Even 884) (h1 : ¬ Nat.Prime (2 * 884 - 1)) (h2 : ¬ Nat.Prime (3 * 884 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 884 ∧ Nat.Prime (884 + a * (884 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_885 (he : Even 885) (h1 : ¬ Nat.Prime (2 * 885 - 1)) (h2 : ¬ Nat.Prime (3 * 885 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 885 ∧ Nat.Prime (885 + a * (885 - a)) :=
  absurd he (by decide)
private theorem exists_886 (he : Even 886) (h1 : ¬ Nat.Prime (2 * 886 - 1)) (h2 : ¬ Nat.Prime (3 * 886 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 886 ∧ Nat.Prime (886 + a * (886 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_887 (he : Even 887) (h1 : ¬ Nat.Prime (2 * 887 - 1)) (h2 : ¬ Nat.Prime (3 * 887 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 887 ∧ Nat.Prime (887 + a * (887 - a)) :=
  absurd he (by decide)
private theorem exists_888 (he : Even 888) (h1 : ¬ Nat.Prime (2 * 888 - 1)) (h2 : ¬ Nat.Prime (3 * 888 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 888 ∧ Nat.Prime (888 + a * (888 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_889 (he : Even 889) (h1 : ¬ Nat.Prime (2 * 889 - 1)) (h2 : ¬ Nat.Prime (3 * 889 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 889 ∧ Nat.Prime (889 + a * (889 - a)) :=
  absurd he (by decide)
private theorem exists_890 (he : Even 890) (h1 : ¬ Nat.Prime (2 * 890 - 1)) (h2 : ¬ Nat.Prime (3 * 890 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 890 ∧ Nat.Prime (890 + a * (890 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_891 (he : Even 891) (h1 : ¬ Nat.Prime (2 * 891 - 1)) (h2 : ¬ Nat.Prime (3 * 891 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 891 ∧ Nat.Prime (891 + a * (891 - a)) :=
  absurd he (by decide)
private theorem exists_892 (he : Even 892) (h1 : ¬ Nat.Prime (2 * 892 - 1)) (h2 : ¬ Nat.Prime (3 * 892 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 892 ∧ Nat.Prime (892 + a * (892 - a)) :=
  absurd (by norm_num) h1
private theorem exists_893 (he : Even 893) (h1 : ¬ Nat.Prime (2 * 893 - 1)) (h2 : ¬ Nat.Prime (3 * 893 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 893 ∧ Nat.Prime (893 + a * (893 - a)) :=
  absurd he (by decide)
private theorem exists_894 (he : Even 894) (h1 : ¬ Nat.Prime (2 * 894 - 1)) (h2 : ¬ Nat.Prime (3 * 894 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 894 ∧ Nat.Prime (894 + a * (894 - a)) :=
  absurd (by norm_num) h1
private theorem exists_895 (he : Even 895) (h1 : ¬ Nat.Prime (2 * 895 - 1)) (h2 : ¬ Nat.Prime (3 * 895 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 895 ∧ Nat.Prime (895 + a * (895 - a)) :=
  absurd he (by decide)
private theorem exists_896 (he : Even 896) (h1 : ¬ Nat.Prime (2 * 896 - 1)) (h2 : ¬ Nat.Prime (3 * 896 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 896 ∧ Nat.Prime (896 + a * (896 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_897 (he : Even 897) (h1 : ¬ Nat.Prime (2 * 897 - 1)) (h2 : ¬ Nat.Prime (3 * 897 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 897 ∧ Nat.Prime (897 + a * (897 - a)) :=
  absurd he (by decide)
private theorem exists_898 (he : Even 898) (h1 : ¬ Nat.Prime (2 * 898 - 1)) (h2 : ¬ Nat.Prime (3 * 898 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 898 ∧ Nat.Prime (898 + a * (898 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_899 (he : Even 899) (h1 : ¬ Nat.Prime (2 * 899 - 1)) (h2 : ¬ Nat.Prime (3 * 899 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 899 ∧ Nat.Prime (899 + a * (899 - a)) :=
  absurd he (by decide)
private theorem exists_900 (he : Even 900) (h1 : ¬ Nat.Prime (2 * 900 - 1)) (h2 : ¬ Nat.Prime (3 * 900 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 900 ∧ Nat.Prime (900 + a * (900 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_901 (he : Even 901) (h1 : ¬ Nat.Prime (2 * 901 - 1)) (h2 : ¬ Nat.Prime (3 * 901 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 901 ∧ Nat.Prime (901 + a * (901 - a)) :=
  absurd he (by decide)
private theorem exists_902 (he : Even 902) (h1 : ¬ Nat.Prime (2 * 902 - 1)) (h2 : ¬ Nat.Prime (3 * 902 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 902 ∧ Nat.Prime (902 + a * (902 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_903 (he : Even 903) (h1 : ¬ Nat.Prime (2 * 903 - 1)) (h2 : ¬ Nat.Prime (3 * 903 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 903 ∧ Nat.Prime (903 + a * (903 - a)) :=
  absurd he (by decide)
private theorem exists_904 (he : Even 904) (h1 : ¬ Nat.Prime (2 * 904 - 1)) (h2 : ¬ Nat.Prime (3 * 904 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 904 ∧ Nat.Prime (904 + a * (904 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_905 (he : Even 905) (h1 : ¬ Nat.Prime (2 * 905 - 1)) (h2 : ¬ Nat.Prime (3 * 905 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 905 ∧ Nat.Prime (905 + a * (905 - a)) :=
  absurd he (by decide)
private theorem exists_906 (he : Even 906) (h1 : ¬ Nat.Prime (2 * 906 - 1)) (h2 : ¬ Nat.Prime (3 * 906 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 906 ∧ Nat.Prime (906 + a * (906 - a)) :=
  absurd (by norm_num) h1
private theorem exists_907 (he : Even 907) (h1 : ¬ Nat.Prime (2 * 907 - 1)) (h2 : ¬ Nat.Prime (3 * 907 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 907 ∧ Nat.Prime (907 + a * (907 - a)) :=
  absurd he (by decide)
private theorem exists_908 (he : Even 908) (h1 : ¬ Nat.Prime (2 * 908 - 1)) (h2 : ¬ Nat.Prime (3 * 908 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 908 ∧ Nat.Prime (908 + a * (908 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 (he : Even 909) (h1 : ¬ Nat.Prime (2 * 909 - 1)) (h2 : ¬ Nat.Prime (3 * 909 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 909 ∧ Nat.Prime (909 + a * (909 - a)) :=
  absurd he (by decide)
private theorem exists_910 (he : Even 910) (h1 : ¬ Nat.Prime (2 * 910 - 1)) (h2 : ¬ Nat.Prime (3 * 910 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 910 ∧ Nat.Prime (910 + a * (910 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 (he : Even 911) (h1 : ¬ Nat.Prime (2 * 911 - 1)) (h2 : ¬ Nat.Prime (3 * 911 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 911 ∧ Nat.Prime (911 + a * (911 - a)) :=
  absurd he (by decide)
private theorem exists_912 (he : Even 912) (h1 : ¬ Nat.Prime (2 * 912 - 1)) (h2 : ¬ Nat.Prime (3 * 912 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 912 ∧ Nat.Prime (912 + a * (912 - a)) :=
  absurd (by norm_num) h1
private theorem exists_913 (he : Even 913) (h1 : ¬ Nat.Prime (2 * 913 - 1)) (h2 : ¬ Nat.Prime (3 * 913 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 913 ∧ Nat.Prime (913 + a * (913 - a)) :=
  absurd he (by decide)
private theorem exists_914 (he : Even 914) (h1 : ¬ Nat.Prime (2 * 914 - 1)) (h2 : ¬ Nat.Prime (3 * 914 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 914 ∧ Nat.Prime (914 + a * (914 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 (he : Even 915) (h1 : ¬ Nat.Prime (2 * 915 - 1)) (h2 : ¬ Nat.Prime (3 * 915 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 915 ∧ Nat.Prime (915 + a * (915 - a)) :=
  absurd he (by decide)
private theorem exists_916 (he : Even 916) (h1 : ¬ Nat.Prime (2 * 916 - 1)) (h2 : ¬ Nat.Prime (3 * 916 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 916 ∧ Nat.Prime (916 + a * (916 - a)) :=
  absurd (by norm_num) h1
private theorem exists_917 (he : Even 917) (h1 : ¬ Nat.Prime (2 * 917 - 1)) (h2 : ¬ Nat.Prime (3 * 917 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 917 ∧ Nat.Prime (917 + a * (917 - a)) :=
  absurd he (by decide)
private theorem exists_918 (he : Even 918) (h1 : ¬ Nat.Prime (2 * 918 - 1)) (h2 : ¬ Nat.Prime (3 * 918 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 918 ∧ Nat.Prime (918 + a * (918 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 (he : Even 919) (h1 : ¬ Nat.Prime (2 * 919 - 1)) (h2 : ¬ Nat.Prime (3 * 919 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 919 ∧ Nat.Prime (919 + a * (919 - a)) :=
  absurd he (by decide)
private theorem exists_920 (he : Even 920) (h1 : ¬ Nat.Prime (2 * 920 - 1)) (h2 : ¬ Nat.Prime (3 * 920 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 920 ∧ Nat.Prime (920 + a * (920 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_921 (he : Even 921) (h1 : ¬ Nat.Prime (2 * 921 - 1)) (h2 : ¬ Nat.Prime (3 * 921 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 921 ∧ Nat.Prime (921 + a * (921 - a)) :=
  absurd he (by decide)
private theorem exists_922 (he : Even 922) (h1 : ¬ Nat.Prime (2 * 922 - 1)) (h2 : ¬ Nat.Prime (3 * 922 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 922 ∧ Nat.Prime (922 + a * (922 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 (he : Even 923) (h1 : ¬ Nat.Prime (2 * 923 - 1)) (h2 : ¬ Nat.Prime (3 * 923 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 923 ∧ Nat.Prime (923 + a * (923 - a)) :=
  absurd he (by decide)
private theorem exists_924 (he : Even 924) (h1 : ¬ Nat.Prime (2 * 924 - 1)) (h2 : ¬ Nat.Prime (3 * 924 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 924 ∧ Nat.Prime (924 + a * (924 - a)) :=
  absurd (by norm_num) h1
private theorem exists_925 (he : Even 925) (h1 : ¬ Nat.Prime (2 * 925 - 1)) (h2 : ¬ Nat.Prime (3 * 925 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 925 ∧ Nat.Prime (925 + a * (925 - a)) :=
  absurd he (by decide)
private theorem exists_926 (he : Even 926) (h1 : ¬ Nat.Prime (2 * 926 - 1)) (h2 : ¬ Nat.Prime (3 * 926 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 926 ∧ Nat.Prime (926 + a * (926 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 (he : Even 927) (h1 : ¬ Nat.Prime (2 * 927 - 1)) (h2 : ¬ Nat.Prime (3 * 927 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 927 ∧ Nat.Prime (927 + a * (927 - a)) :=
  absurd he (by decide)
private theorem exists_928 (he : Even 928) (h1 : ¬ Nat.Prime (2 * 928 - 1)) (h2 : ¬ Nat.Prime (3 * 928 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 928 ∧ Nat.Prime (928 + a * (928 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_929 (he : Even 929) (h1 : ¬ Nat.Prime (2 * 929 - 1)) (h2 : ¬ Nat.Prime (3 * 929 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 929 ∧ Nat.Prime (929 + a * (929 - a)) :=
  absurd he (by decide)
private theorem exists_930 (he : Even 930) (h1 : ¬ Nat.Prime (2 * 930 - 1)) (h2 : ¬ Nat.Prime (3 * 930 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 930 ∧ Nat.Prime (930 + a * (930 - a)) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_931 (he : Even 931) (h1 : ¬ Nat.Prime (2 * 931 - 1)) (h2 : ¬ Nat.Prime (3 * 931 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 931 ∧ Nat.Prime (931 + a * (931 - a)) :=
  absurd he (by decide)
private theorem exists_932 (he : Even 932) (h1 : ¬ Nat.Prime (2 * 932 - 1)) (h2 : ¬ Nat.Prime (3 * 932 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 932 ∧ Nat.Prime (932 + a * (932 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_933 (he : Even 933) (h1 : ¬ Nat.Prime (2 * 933 - 1)) (h2 : ¬ Nat.Prime (3 * 933 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 933 ∧ Nat.Prime (933 + a * (933 - a)) :=
  absurd he (by decide)
private theorem exists_934 (he : Even 934) (h1 : ¬ Nat.Prime (2 * 934 - 1)) (h2 : ¬ Nat.Prime (3 * 934 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 934 ∧ Nat.Prime (934 + a * (934 - a)) :=
  absurd (by norm_num) h1
private theorem exists_935 (he : Even 935) (h1 : ¬ Nat.Prime (2 * 935 - 1)) (h2 : ¬ Nat.Prime (3 * 935 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 935 ∧ Nat.Prime (935 + a * (935 - a)) :=
  absurd he (by decide)
private theorem exists_936 (he : Even 936) (h1 : ¬ Nat.Prime (2 * 936 - 1)) (h2 : ¬ Nat.Prime (3 * 936 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 936 ∧ Nat.Prime (936 + a * (936 - a)) :=
  absurd (by norm_num) h1
private theorem exists_937 (he : Even 937) (h1 : ¬ Nat.Prime (2 * 937 - 1)) (h2 : ¬ Nat.Prime (3 * 937 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 937 ∧ Nat.Prime (937 + a * (937 - a)) :=
  absurd he (by decide)
private theorem exists_938 (he : Even 938) (h1 : ¬ Nat.Prime (2 * 938 - 1)) (h2 : ¬ Nat.Prime (3 * 938 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 938 ∧ Nat.Prime (938 + a * (938 - a)) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 (he : Even 939) (h1 : ¬ Nat.Prime (2 * 939 - 1)) (h2 : ¬ Nat.Prime (3 * 939 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 939 ∧ Nat.Prime (939 + a * (939 - a)) :=
  absurd he (by decide)
private theorem exists_940 (he : Even 940) (h1 : ¬ Nat.Prime (2 * 940 - 1)) (h2 : ¬ Nat.Prime (3 * 940 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 940 ∧ Nat.Prime (940 + a * (940 - a)) :=
  absurd (by norm_num) h1
private theorem exists_941 (he : Even 941) (h1 : ¬ Nat.Prime (2 * 941 - 1)) (h2 : ¬ Nat.Prime (3 * 941 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 941 ∧ Nat.Prime (941 + a * (941 - a)) :=
  absurd he (by decide)
private theorem exists_942 (he : Even 942) (h1 : ¬ Nat.Prime (2 * 942 - 1)) (h2 : ¬ Nat.Prime (3 * 942 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 942 ∧ Nat.Prime (942 + a * (942 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_943 (he : Even 943) (h1 : ¬ Nat.Prime (2 * 943 - 1)) (h2 : ¬ Nat.Prime (3 * 943 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 943 ∧ Nat.Prime (943 + a * (943 - a)) :=
  absurd he (by decide)
private theorem exists_944 (he : Even 944) (h1 : ¬ Nat.Prime (2 * 944 - 1)) (h2 : ¬ Nat.Prime (3 * 944 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 944 ∧ Nat.Prime (944 + a * (944 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_945 (he : Even 945) (h1 : ¬ Nat.Prime (2 * 945 - 1)) (h2 : ¬ Nat.Prime (3 * 945 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 945 ∧ Nat.Prime (945 + a * (945 - a)) :=
  absurd he (by decide)
private theorem exists_946 (he : Even 946) (h1 : ¬ Nat.Prime (2 * 946 - 1)) (h2 : ¬ Nat.Prime (3 * 946 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 946 ∧ Nat.Prime (946 + a * (946 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 (he : Even 947) (h1 : ¬ Nat.Prime (2 * 947 - 1)) (h2 : ¬ Nat.Prime (3 * 947 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 947 ∧ Nat.Prime (947 + a * (947 - a)) :=
  absurd he (by decide)
private theorem exists_948 (he : Even 948) (h1 : ¬ Nat.Prime (2 * 948 - 1)) (h2 : ¬ Nat.Prime (3 * 948 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 948 ∧ Nat.Prime (948 + a * (948 - a)) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 (he : Even 949) (h1 : ¬ Nat.Prime (2 * 949 - 1)) (h2 : ¬ Nat.Prime (3 * 949 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 949 ∧ Nat.Prime (949 + a * (949 - a)) :=
  absurd he (by decide)
private theorem exists_950 (he : Even 950) (h1 : ¬ Nat.Prime (2 * 950 - 1)) (h2 : ¬ Nat.Prime (3 * 950 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 950 ∧ Nat.Prime (950 + a * (950 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩

private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_801 h0 h1 h2
  · exact exists_802 h0 h1 h2
  · exact exists_803 h0 h1 h2
  · exact exists_804 h0 h1 h2
  · exact exists_805 h0 h1 h2
  · exact exists_806 h0 h1 h2
  · exact exists_807 h0 h1 h2
  · exact exists_808 h0 h1 h2
  · exact exists_809 h0 h1 h2
  · exact exists_810 h0 h1 h2
  · exact exists_811 h0 h1 h2
  · exact exists_812 h0 h1 h2
  · exact exists_813 h0 h1 h2
  · exact exists_814 h0 h1 h2
  · exact exists_815 h0 h1 h2
  · exact exists_816 h0 h1 h2
  · exact exists_817 h0 h1 h2
  · exact exists_818 h0 h1 h2
  · exact exists_819 h0 h1 h2
  · exact exists_820 h0 h1 h2
  · exact exists_821 h0 h1 h2
  · exact exists_822 h0 h1 h2
  · exact exists_823 h0 h1 h2
  · exact exists_824 h0 h1 h2
  · exact exists_825 h0 h1 h2
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_826 h0 h1 h2
  · exact exists_827 h0 h1 h2
  · exact exists_828 h0 h1 h2
  · exact exists_829 h0 h1 h2
  · exact exists_830 h0 h1 h2
  · exact exists_831 h0 h1 h2
  · exact exists_832 h0 h1 h2
  · exact exists_833 h0 h1 h2
  · exact exists_834 h0 h1 h2
  · exact exists_835 h0 h1 h2
  · exact exists_836 h0 h1 h2
  · exact exists_837 h0 h1 h2
  · exact exists_838 h0 h1 h2
  · exact exists_839 h0 h1 h2
  · exact exists_840 h0 h1 h2
  · exact exists_841 h0 h1 h2
  · exact exists_842 h0 h1 h2
  · exact exists_843 h0 h1 h2
  · exact exists_844 h0 h1 h2
  · exact exists_845 h0 h1 h2
  · exact exists_846 h0 h1 h2
  · exact exists_847 h0 h1 h2
  · exact exists_848 h0 h1 h2
  · exact exists_849 h0 h1 h2
  · exact exists_850 h0 h1 h2
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_851 h0 h1 h2
  · exact exists_852 h0 h1 h2
  · exact exists_853 h0 h1 h2
  · exact exists_854 h0 h1 h2
  · exact exists_855 h0 h1 h2
  · exact exists_856 h0 h1 h2
  · exact exists_857 h0 h1 h2
  · exact exists_858 h0 h1 h2
  · exact exists_859 h0 h1 h2
  · exact exists_860 h0 h1 h2
  · exact exists_861 h0 h1 h2
  · exact exists_862 h0 h1 h2
  · exact exists_863 h0 h1 h2
  · exact exists_864 h0 h1 h2
  · exact exists_865 h0 h1 h2
  · exact exists_866 h0 h1 h2
  · exact exists_867 h0 h1 h2
  · exact exists_868 h0 h1 h2
  · exact exists_869 h0 h1 h2
  · exact exists_870 h0 h1 h2
  · exact exists_871 h0 h1 h2
  · exact exists_872 h0 h1 h2
  · exact exists_873 h0 h1 h2
  · exact exists_874 h0 h1 h2
  · exact exists_875 h0 h1 h2
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_876 h0 h1 h2
  · exact exists_877 h0 h1 h2
  · exact exists_878 h0 h1 h2
  · exact exists_879 h0 h1 h2
  · exact exists_880 h0 h1 h2
  · exact exists_881 h0 h1 h2
  · exact exists_882 h0 h1 h2
  · exact exists_883 h0 h1 h2
  · exact exists_884 h0 h1 h2
  · exact exists_885 h0 h1 h2
  · exact exists_886 h0 h1 h2
  · exact exists_887 h0 h1 h2
  · exact exists_888 h0 h1 h2
  · exact exists_889 h0 h1 h2
  · exact exists_890 h0 h1 h2
  · exact exists_891 h0 h1 h2
  · exact exists_892 h0 h1 h2
  · exact exists_893 h0 h1 h2
  · exact exists_894 h0 h1 h2
  · exact exists_895 h0 h1 h2
  · exact exists_896 h0 h1 h2
  · exact exists_897 h0 h1 h2
  · exact exists_898 h0 h1 h2
  · exact exists_899 h0 h1 h2
  · exact exists_900 h0 h1 h2
private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_901 h0 h1 h2
  · exact exists_902 h0 h1 h2
  · exact exists_903 h0 h1 h2
  · exact exists_904 h0 h1 h2
  · exact exists_905 h0 h1 h2
  · exact exists_906 h0 h1 h2
  · exact exists_907 h0 h1 h2
  · exact exists_908 h0 h1 h2
  · exact exists_909 h0 h1 h2
  · exact exists_910 h0 h1 h2
  · exact exists_911 h0 h1 h2
  · exact exists_912 h0 h1 h2
  · exact exists_913 h0 h1 h2
  · exact exists_914 h0 h1 h2
  · exact exists_915 h0 h1 h2
  · exact exists_916 h0 h1 h2
  · exact exists_917 h0 h1 h2
  · exact exists_918 h0 h1 h2
  · exact exists_919 h0 h1 h2
  · exact exists_920 h0 h1 h2
  · exact exists_921 h0 h1 h2
  · exact exists_922 h0 h1 h2
  · exact exists_923 h0 h1 h2
  · exact exists_924 h0 h1 h2
  · exact exists_925 h0 h1 h2
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_926 h0 h1 h2
  · exact exists_927 h0 h1 h2
  · exact exists_928 h0 h1 h2
  · exact exists_929 h0 h1 h2
  · exact exists_930 h0 h1 h2
  · exact exists_931 h0 h1 h2
  · exact exists_932 h0 h1 h2
  · exact exists_933 h0 h1 h2
  · exact exists_934 h0 h1 h2
  · exact exists_935 h0 h1 h2
  · exact exists_936 h0 h1 h2
  · exact exists_937 h0 h1 h2
  · exact exists_938 h0 h1 h2
  · exact exists_939 h0 h1 h2
  · exact exists_940 h0 h1 h2
  · exact exists_941 h0 h1 h2
  · exact exists_942 h0 h1 h2
  · exact exists_943 h0 h1 h2
  · exact exists_944 h0 h1 h2
  · exact exists_945 h0 h1 h2
  · exact exists_946 h0 h1 h2
  · exact exists_947 h0 h1 h2
  · exact exists_948 h0 h1 h2
  · exact exists_949 h0 h1 h2
  · exact exists_950 h0 h1 h2

private theorem of_range (n : ℕ) (hlo : 801 ≤ n) (hN : n ≤ 950) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n hlo (Nat.lt_succ_iff.mp h826) h0 h1 h2
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851) h0 h1 h2
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876) h0 h1 h2
  rcases Nat.lt_or_ge n 901 with h901 | h901
  · exact block_876_900 n h876 (Nat.lt_succ_iff.mp h901) h0 h1 h2
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n h901 (Nat.lt_succ_iff.mp h926) h0 h1 h2
  exact block_926_950 n h926 hN h0 h1 h2

def H1 : Prop := ∀ n : ℕ, 800 < n → n ≤ 950 → Even n → ¬ Nat.Prime (2 * n - 1) → ¬ Nat.Prime (3 * n - 4) → ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a))

def H2 : Prop := ∀ n : ℕ, 950 < n → Even n → ¬ Nat.Prime (2 * n - 1) → ¬ Nat.Prime (3 * n - 4) → ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a))

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  have hl : 801 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a401145_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2
  by_cases hle : n ≤ 950
  · exact h1 n hlo hle a0 a1 a2
  · exact h2 n (by omega) a0 a1 a2

end OMA.R_oeis_a401145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
