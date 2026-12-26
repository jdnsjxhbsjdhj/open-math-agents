import OMAReductions.R_oeis_a243374_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a243374.R1.H2.R1.H2.R1.H2.R1 at n = 950 (cases in [801, 950]). -/

namespace OMA.R_oeis_a243374_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a243374

private theorem exists_801 (_hpos : 0 < 801) (hd : 801 % 10 = 1 ∨ 801 % 10 = 3 ∨ 801 % 10 = 7 ∨ 801 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 801 k).Prime ∧ (cat k 801).Prime :=
  ⟨1, by norm_num, by rw [show cat 801 1 = 8011 by decide]; norm_num, by rw [show cat 1 801 = 1801 by decide]; norm_num⟩
private theorem exists_802 (_hpos : 0 < 802) (hd : 802 % 10 = 1 ∨ 802 % 10 = 3 ∨ 802 % 10 = 7 ∨ 802 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 802 k).Prime ∧ (cat k 802).Prime :=
  by omega
private theorem exists_803 (_hpos : 0 < 803) (hd : 803 % 10 = 1 ∨ 803 % 10 = 3 ∨ 803 % 10 = 7 ∨ 803 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 803 k).Prime ∧ (cat k 803).Prime :=
  ⟨9, by norm_num, by rw [show cat 803 9 = 8039 by decide]; norm_num, by rw [show cat 9 803 = 9803 by decide]; norm_num⟩
private theorem exists_804 (_hpos : 0 < 804) (hd : 804 % 10 = 1 ∨ 804 % 10 = 3 ∨ 804 % 10 = 7 ∨ 804 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 804 k).Prime ∧ (cat k 804).Prime :=
  by omega
private theorem exists_805 (_hpos : 0 < 805) (hd : 805 % 10 = 1 ∨ 805 % 10 = 3 ∨ 805 % 10 = 7 ∨ 805 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 805 k).Prime ∧ (cat k 805).Prime :=
  by omega
private theorem exists_806 (_hpos : 0 < 806) (hd : 806 % 10 = 1 ∨ 806 % 10 = 3 ∨ 806 % 10 = 7 ∨ 806 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 806 k).Prime ∧ (cat k 806).Prime :=
  by omega
private theorem exists_807 (_hpos : 0 < 807) (hd : 807 % 10 = 1 ∨ 807 % 10 = 3 ∨ 807 % 10 = 7 ∨ 807 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 807 k).Prime ∧ (cat k 807).Prime :=
  ⟨13, by norm_num, by rw [show cat 807 13 = 80713 by decide]; norm_num, by rw [show cat 13 807 = 13807 by decide]; norm_num⟩
private theorem exists_808 (_hpos : 0 < 808) (hd : 808 % 10 = 1 ∨ 808 % 10 = 3 ∨ 808 % 10 = 7 ∨ 808 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 808 k).Prime ∧ (cat k 808).Prime :=
  by omega
private theorem exists_809 (_hpos : 0 < 809) (hd : 809 % 10 = 1 ∨ 809 % 10 = 3 ∨ 809 % 10 = 7 ∨ 809 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 809 k).Prime ∧ (cat k 809).Prime :=
  ⟨33, by norm_num, by rw [show cat 809 33 = 80933 by decide]; norm_num, by rw [show cat 33 809 = 33809 by decide]; norm_num⟩
private theorem exists_810 (_hpos : 0 < 810) (hd : 810 % 10 = 1 ∨ 810 % 10 = 3 ∨ 810 % 10 = 7 ∨ 810 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 810 k).Prime ∧ (cat k 810).Prime :=
  by omega
private theorem exists_811 (_hpos : 0 < 811) (hd : 811 % 10 = 1 ∨ 811 % 10 = 3 ∨ 811 % 10 = 7 ∨ 811 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 811 k).Prime ∧ (cat k 811).Prime :=
  ⟨1, by norm_num, by rw [show cat 811 1 = 8111 by decide]; norm_num, by rw [show cat 1 811 = 1811 by decide]; norm_num⟩
private theorem exists_812 (_hpos : 0 < 812) (hd : 812 % 10 = 1 ∨ 812 % 10 = 3 ∨ 812 % 10 = 7 ∨ 812 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 812 k).Prime ∧ (cat k 812).Prime :=
  by omega
private theorem exists_813 (_hpos : 0 < 813) (hd : 813 % 10 = 1 ∨ 813 % 10 = 3 ∨ 813 % 10 = 7 ∨ 813 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 813 k).Prime ∧ (cat k 813).Prime :=
  ⟨53, by norm_num, by rw [show cat 813 53 = 81353 by decide]; norm_num, by rw [show cat 53 813 = 53813 by decide]; norm_num⟩
private theorem exists_814 (_hpos : 0 < 814) (hd : 814 % 10 = 1 ∨ 814 % 10 = 3 ∨ 814 % 10 = 7 ∨ 814 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 814 k).Prime ∧ (cat k 814).Prime :=
  by omega
private theorem exists_815 (_hpos : 0 < 815) (hd : 815 % 10 = 1 ∨ 815 % 10 = 3 ∨ 815 % 10 = 7 ∨ 815 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 815 k).Prime ∧ (cat k 815).Prime :=
  by omega
private theorem exists_816 (_hpos : 0 < 816) (hd : 816 % 10 = 1 ∨ 816 % 10 = 3 ∨ 816 % 10 = 7 ∨ 816 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 816 k).Prime ∧ (cat k 816).Prime :=
  by omega
private theorem exists_817 (_hpos : 0 < 817) (hd : 817 % 10 = 1 ∨ 817 % 10 = 3 ∨ 817 % 10 = 7 ∨ 817 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 817 k).Prime ∧ (cat k 817).Prime :=
  ⟨9, by norm_num, by rw [show cat 817 9 = 8179 by decide]; norm_num, by rw [show cat 9 817 = 9817 by decide]; norm_num⟩
private theorem exists_818 (_hpos : 0 < 818) (hd : 818 % 10 = 1 ∨ 818 % 10 = 3 ∨ 818 % 10 = 7 ∨ 818 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 818 k).Prime ∧ (cat k 818).Prime :=
  by omega
private theorem exists_819 (_hpos : 0 < 819) (hd : 819 % 10 = 1 ∨ 819 % 10 = 3 ∨ 819 % 10 = 7 ∨ 819 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 819 k).Prime ∧ (cat k 819).Prime :=
  ⟨19, by norm_num, by rw [show cat 819 19 = 81919 by decide]; norm_num, by rw [show cat 19 819 = 19819 by decide]; norm_num⟩
private theorem exists_820 (_hpos : 0 < 820) (hd : 820 % 10 = 1 ∨ 820 % 10 = 3 ∨ 820 % 10 = 7 ∨ 820 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 820 k).Prime ∧ (cat k 820).Prime :=
  by omega
private theorem exists_821 (_hpos : 0 < 821) (hd : 821 % 10 = 1 ∨ 821 % 10 = 3 ∨ 821 % 10 = 7 ∨ 821 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 821 k).Prime ∧ (cat k 821).Prime :=
  ⟨39, by norm_num, by rw [show cat 821 39 = 82139 by decide]; norm_num, by rw [show cat 39 821 = 39821 by decide]; norm_num⟩
private theorem exists_822 (_hpos : 0 < 822) (hd : 822 % 10 = 1 ∨ 822 % 10 = 3 ∨ 822 % 10 = 7 ∨ 822 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 822 k).Prime ∧ (cat k 822).Prime :=
  by omega
private theorem exists_823 (_hpos : 0 < 823) (hd : 823 % 10 = 1 ∨ 823 % 10 = 3 ∨ 823 % 10 = 7 ∨ 823 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 823 k).Prime ∧ (cat k 823).Prime :=
  ⟨1, by norm_num, by rw [show cat 823 1 = 8231 by decide]; norm_num, by rw [show cat 1 823 = 1823 by decide]; norm_num⟩
private theorem exists_824 (_hpos : 0 < 824) (hd : 824 % 10 = 1 ∨ 824 % 10 = 3 ∨ 824 % 10 = 7 ∨ 824 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 824 k).Prime ∧ (cat k 824).Prime :=
  by omega
private theorem exists_825 (_hpos : 0 < 825) (hd : 825 % 10 = 1 ∨ 825 % 10 = 3 ∨ 825 % 10 = 7 ∨ 825 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 825 k).Prime ∧ (cat k 825).Prime :=
  by omega
private theorem exists_826 (_hpos : 0 < 826) (hd : 826 % 10 = 1 ∨ 826 % 10 = 3 ∨ 826 % 10 = 7 ∨ 826 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 826 k).Prime ∧ (cat k 826).Prime :=
  by omega
private theorem exists_827 (_hpos : 0 < 827) (hd : 827 % 10 = 1 ∨ 827 % 10 = 3 ∨ 827 % 10 = 7 ∨ 827 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 827 k).Prime ∧ (cat k 827).Prime :=
  ⟨23, by norm_num, by rw [show cat 827 23 = 82723 by decide]; norm_num, by rw [show cat 23 827 = 23827 by decide]; norm_num⟩
private theorem exists_828 (_hpos : 0 < 828) (hd : 828 % 10 = 1 ∨ 828 % 10 = 3 ∨ 828 % 10 = 7 ∨ 828 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 828 k).Prime ∧ (cat k 828).Prime :=
  by omega
private theorem exists_829 (_hpos : 0 < 829) (hd : 829 % 10 = 1 ∨ 829 % 10 = 3 ∨ 829 % 10 = 7 ∨ 829 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 829 k).Prime ∧ (cat k 829).Prime :=
  ⟨7, by norm_num, by rw [show cat 829 7 = 8297 by decide]; norm_num, by rw [show cat 7 829 = 7829 by decide]; norm_num⟩
private theorem exists_830 (_hpos : 0 < 830) (hd : 830 % 10 = 1 ∨ 830 % 10 = 3 ∨ 830 % 10 = 7 ∨ 830 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 830 k).Prime ∧ (cat k 830).Prime :=
  by omega
private theorem exists_831 (_hpos : 0 < 831) (hd : 831 % 10 = 1 ∨ 831 % 10 = 3 ∨ 831 % 10 = 7 ∨ 831 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 831 k).Prime ∧ (cat k 831).Prime :=
  ⟨1, by norm_num, by rw [show cat 831 1 = 8311 by decide]; norm_num, by rw [show cat 1 831 = 1831 by decide]; norm_num⟩
private theorem exists_832 (_hpos : 0 < 832) (hd : 832 % 10 = 1 ∨ 832 % 10 = 3 ∨ 832 % 10 = 7 ∨ 832 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 832 k).Prime ∧ (cat k 832).Prime :=
  by omega
private theorem exists_833 (_hpos : 0 < 833) (hd : 833 % 10 = 1 ∨ 833 % 10 = 3 ∨ 833 % 10 = 7 ∨ 833 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 833 k).Prime ∧ (cat k 833).Prime :=
  ⟨11, by norm_num, by rw [show cat 833 11 = 83311 by decide]; norm_num, by rw [show cat 11 833 = 11833 by decide]; norm_num⟩
private theorem exists_834 (_hpos : 0 < 834) (hd : 834 % 10 = 1 ∨ 834 % 10 = 3 ∨ 834 % 10 = 7 ∨ 834 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 834 k).Prime ∧ (cat k 834).Prime :=
  by omega
private theorem exists_835 (_hpos : 0 < 835) (hd : 835 % 10 = 1 ∨ 835 % 10 = 3 ∨ 835 % 10 = 7 ∨ 835 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 835 k).Prime ∧ (cat k 835).Prime :=
  by omega
private theorem exists_836 (_hpos : 0 < 836) (hd : 836 % 10 = 1 ∨ 836 % 10 = 3 ∨ 836 % 10 = 7 ∨ 836 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 836 k).Prime ∧ (cat k 836).Prime :=
  by omega
private theorem exists_837 (_hpos : 0 < 837) (hd : 837 % 10 = 1 ∨ 837 % 10 = 3 ∨ 837 % 10 = 7 ∨ 837 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 837 k).Prime ∧ (cat k 837).Prime :=
  ⟨17, by norm_num, by rw [show cat 837 17 = 83717 by decide]; norm_num, by rw [show cat 17 837 = 17837 by decide]; norm_num⟩
private theorem exists_838 (_hpos : 0 < 838) (hd : 838 % 10 = 1 ∨ 838 % 10 = 3 ∨ 838 % 10 = 7 ∨ 838 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 838 k).Prime ∧ (cat k 838).Prime :=
  by omega
private theorem exists_839 (_hpos : 0 < 839) (hd : 839 % 10 = 1 ∨ 839 % 10 = 3 ∨ 839 % 10 = 7 ∨ 839 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 839 k).Prime ∧ (cat k 839).Prime :=
  ⟨11, by norm_num, by rw [show cat 839 11 = 83911 by decide]; norm_num, by rw [show cat 11 839 = 11839 by decide]; norm_num⟩
private theorem exists_840 (_hpos : 0 < 840) (hd : 840 % 10 = 1 ∨ 840 % 10 = 3 ∨ 840 % 10 = 7 ∨ 840 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 840 k).Prime ∧ (cat k 840).Prime :=
  by omega
private theorem exists_841 (_hpos : 0 < 841) (hd : 841 % 10 = 1 ∨ 841 % 10 = 3 ∨ 841 % 10 = 7 ∨ 841 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 841 k).Prime ∧ (cat k 841).Prime :=
  ⟨21, by norm_num, by rw [show cat 841 21 = 84121 by decide]; norm_num, by rw [show cat 21 841 = 21841 by decide]; norm_num⟩
private theorem exists_842 (_hpos : 0 < 842) (hd : 842 % 10 = 1 ∨ 842 % 10 = 3 ∨ 842 % 10 = 7 ∨ 842 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 842 k).Prime ∧ (cat k 842).Prime :=
  by omega
private theorem exists_843 (_hpos : 0 < 843) (hd : 843 % 10 = 1 ∨ 843 % 10 = 3 ∨ 843 % 10 = 7 ∨ 843 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 843 k).Prime ∧ (cat k 843).Prime :=
  ⟨19, by norm_num, by rw [show cat 843 19 = 84319 by decide]; norm_num, by rw [show cat 19 843 = 19843 by decide]; norm_num⟩
private theorem exists_844 (_hpos : 0 < 844) (hd : 844 % 10 = 1 ∨ 844 % 10 = 3 ∨ 844 % 10 = 7 ∨ 844 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 844 k).Prime ∧ (cat k 844).Prime :=
  by omega
private theorem exists_845 (_hpos : 0 < 845) (hd : 845 % 10 = 1 ∨ 845 % 10 = 3 ∨ 845 % 10 = 7 ∨ 845 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 845 k).Prime ∧ (cat k 845).Prime :=
  by omega
private theorem exists_846 (_hpos : 0 < 846) (hd : 846 % 10 = 1 ∨ 846 % 10 = 3 ∨ 846 % 10 = 7 ∨ 846 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 846 k).Prime ∧ (cat k 846).Prime :=
  by omega
private theorem exists_847 (_hpos : 0 < 847) (hd : 847 % 10 = 1 ∨ 847 % 10 = 3 ∨ 847 % 10 = 7 ∨ 847 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 847 k).Prime ∧ (cat k 847).Prime :=
  ⟨31, by norm_num, by rw [show cat 847 31 = 84731 by decide]; norm_num, by rw [show cat 31 847 = 31847 by decide]; norm_num⟩
private theorem exists_848 (_hpos : 0 < 848) (hd : 848 % 10 = 1 ∨ 848 % 10 = 3 ∨ 848 % 10 = 7 ∨ 848 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 848 k).Prime ∧ (cat k 848).Prime :=
  by omega
private theorem exists_849 (_hpos : 0 < 849) (hd : 849 % 10 = 1 ∨ 849 % 10 = 3 ∨ 849 % 10 = 7 ∨ 849 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 849 k).Prime ∧ (cat k 849).Prime :=
  ⟨77, by norm_num, by rw [show cat 849 77 = 84977 by decide]; norm_num, by rw [show cat 77 849 = 77849 by decide]; norm_num⟩
private theorem exists_850 (_hpos : 0 < 850) (hd : 850 % 10 = 1 ∨ 850 % 10 = 3 ∨ 850 % 10 = 7 ∨ 850 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 850 k).Prime ∧ (cat k 850).Prime :=
  by omega
private theorem exists_851 (_hpos : 0 < 851) (hd : 851 % 10 = 1 ∨ 851 % 10 = 3 ∨ 851 % 10 = 7 ∨ 851 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 851 k).Prime ∧ (cat k 851).Prime :=
  ⟨3, by norm_num, by rw [show cat 851 3 = 8513 by decide]; norm_num, by rw [show cat 3 851 = 3851 by decide]; norm_num⟩
private theorem exists_852 (_hpos : 0 < 852) (hd : 852 % 10 = 1 ∨ 852 % 10 = 3 ∨ 852 % 10 = 7 ∨ 852 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 852 k).Prime ∧ (cat k 852).Prime :=
  by omega
private theorem exists_853 (_hpos : 0 < 853) (hd : 853 % 10 = 1 ∨ 853 % 10 = 3 ∨ 853 % 10 = 7 ∨ 853 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 853 k).Prime ∧ (cat k 853).Prime :=
  ⟨7, by norm_num, by rw [show cat 853 7 = 8537 by decide]; norm_num, by rw [show cat 7 853 = 7853 by decide]; norm_num⟩
private theorem exists_854 (_hpos : 0 < 854) (hd : 854 % 10 = 1 ∨ 854 % 10 = 3 ∨ 854 % 10 = 7 ∨ 854 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 854 k).Prime ∧ (cat k 854).Prime :=
  by omega
private theorem exists_855 (_hpos : 0 < 855) (hd : 855 % 10 = 1 ∨ 855 % 10 = 3 ∨ 855 % 10 = 7 ∨ 855 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 855 k).Prime ∧ (cat k 855).Prime :=
  by omega
private theorem exists_856 (_hpos : 0 < 856) (hd : 856 % 10 = 1 ∨ 856 % 10 = 3 ∨ 856 % 10 = 7 ∨ 856 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 856 k).Prime ∧ (cat k 856).Prime :=
  by omega
private theorem exists_857 (_hpos : 0 < 857) (hd : 857 % 10 = 1 ∨ 857 % 10 = 3 ∨ 857 % 10 = 7 ∨ 857 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 857 k).Prime ∧ (cat k 857).Prime :=
  ⟨33, by norm_num, by rw [show cat 857 33 = 85733 by decide]; norm_num, by rw [show cat 33 857 = 33857 by decide]; norm_num⟩
private theorem exists_858 (_hpos : 0 < 858) (hd : 858 % 10 = 1 ∨ 858 % 10 = 3 ∨ 858 % 10 = 7 ∨ 858 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 858 k).Prime ∧ (cat k 858).Prime :=
  by omega
private theorem exists_859 (_hpos : 0 < 859) (hd : 859 % 10 = 1 ∨ 859 % 10 = 3 ∨ 859 % 10 = 7 ∨ 859 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 859 k).Prime ∧ (cat k 859).Prime :=
  ⟨9, by norm_num, by rw [show cat 859 9 = 8599 by decide]; norm_num, by rw [show cat 9 859 = 9859 by decide]; norm_num⟩
private theorem exists_860 (_hpos : 0 < 860) (hd : 860 % 10 = 1 ∨ 860 % 10 = 3 ∨ 860 % 10 = 7 ∨ 860 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 860 k).Prime ∧ (cat k 860).Prime :=
  by omega
private theorem exists_861 (_hpos : 0 < 861) (hd : 861 % 10 = 1 ∨ 861 % 10 = 3 ∨ 861 % 10 = 7 ∨ 861 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 861 k).Prime ∧ (cat k 861).Prime :=
  ⟨37, by norm_num, by rw [show cat 861 37 = 86137 by decide]; norm_num, by rw [show cat 37 861 = 37861 by decide]; norm_num⟩
private theorem exists_862 (_hpos : 0 < 862) (hd : 862 % 10 = 1 ∨ 862 % 10 = 3 ∨ 862 % 10 = 7 ∨ 862 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 862 k).Prime ∧ (cat k 862).Prime :=
  by omega
private theorem exists_863 (_hpos : 0 < 863) (hd : 863 % 10 = 1 ∨ 863 % 10 = 3 ∨ 863 % 10 = 7 ∨ 863 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 863 k).Prime ∧ (cat k 863).Prime :=
  ⟨11, by norm_num, by rw [show cat 863 11 = 86311 by decide]; norm_num, by rw [show cat 11 863 = 11863 by decide]; norm_num⟩
private theorem exists_864 (_hpos : 0 < 864) (hd : 864 % 10 = 1 ∨ 864 % 10 = 3 ∨ 864 % 10 = 7 ∨ 864 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 864 k).Prime ∧ (cat k 864).Prime :=
  by omega
private theorem exists_865 (_hpos : 0 < 865) (hd : 865 % 10 = 1 ∨ 865 % 10 = 3 ∨ 865 % 10 = 7 ∨ 865 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 865 k).Prime ∧ (cat k 865).Prime :=
  by omega
private theorem exists_866 (_hpos : 0 < 866) (hd : 866 % 10 = 1 ∨ 866 % 10 = 3 ∨ 866 % 10 = 7 ∨ 866 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 866 k).Prime ∧ (cat k 866).Prime :=
  by omega
private theorem exists_867 (_hpos : 0 < 867) (hd : 867 % 10 = 1 ∨ 867 % 10 = 3 ∨ 867 % 10 = 7 ∨ 867 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 867 k).Prime ∧ (cat k 867).Prime :=
  ⟨7, by norm_num, by rw [show cat 867 7 = 8677 by decide]; norm_num, by rw [show cat 7 867 = 7867 by decide]; norm_num⟩
private theorem exists_868 (_hpos : 0 < 868) (hd : 868 % 10 = 1 ∨ 868 % 10 = 3 ∨ 868 % 10 = 7 ∨ 868 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 868 k).Prime ∧ (cat k 868).Prime :=
  by omega
private theorem exists_869 (_hpos : 0 < 869) (hd : 869 % 10 = 1 ∨ 869 % 10 = 3 ∨ 869 % 10 = 7 ∨ 869 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 869 k).Prime ∧ (cat k 869).Prime :=
  ⟨23, by norm_num, by rw [show cat 869 23 = 86923 by decide]; norm_num, by rw [show cat 23 869 = 23869 by decide]; norm_num⟩
private theorem exists_870 (_hpos : 0 < 870) (hd : 870 % 10 = 1 ∨ 870 % 10 = 3 ∨ 870 % 10 = 7 ∨ 870 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 870 k).Prime ∧ (cat k 870).Prime :=
  by omega
private theorem exists_871 (_hpos : 0 < 871) (hd : 871 % 10 = 1 ∨ 871 % 10 = 3 ∨ 871 % 10 = 7 ∨ 871 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 871 k).Prime ∧ (cat k 871).Prime :=
  ⟨9, by norm_num, by rw [show cat 871 9 = 8719 by decide]; norm_num, by rw [show cat 9 871 = 9871 by decide]; norm_num⟩
private theorem exists_872 (_hpos : 0 < 872) (hd : 872 % 10 = 1 ∨ 872 % 10 = 3 ∨ 872 % 10 = 7 ∨ 872 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 872 k).Prime ∧ (cat k 872).Prime :=
  by omega
private theorem exists_873 (_hpos : 0 < 873) (hd : 873 % 10 = 1 ∨ 873 % 10 = 3 ∨ 873 % 10 = 7 ∨ 873 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 873 k).Prime ∧ (cat k 873).Prime :=
  ⟨1, by norm_num, by rw [show cat 873 1 = 8731 by decide]; norm_num, by rw [show cat 1 873 = 1873 by decide]; norm_num⟩
private theorem exists_874 (_hpos : 0 < 874) (hd : 874 % 10 = 1 ∨ 874 % 10 = 3 ∨ 874 % 10 = 7 ∨ 874 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 874 k).Prime ∧ (cat k 874).Prime :=
  by omega
private theorem exists_875 (_hpos : 0 < 875) (hd : 875 % 10 = 1 ∨ 875 % 10 = 3 ∨ 875 % 10 = 7 ∨ 875 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 875 k).Prime ∧ (cat k 875).Prime :=
  by omega
private theorem exists_876 (_hpos : 0 < 876) (hd : 876 % 10 = 1 ∨ 876 % 10 = 3 ∨ 876 % 10 = 7 ∨ 876 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 876 k).Prime ∧ (cat k 876).Prime :=
  by omega
private theorem exists_877 (_hpos : 0 < 877) (hd : 877 % 10 = 1 ∨ 877 % 10 = 3 ∨ 877 % 10 = 7 ∨ 877 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 877 k).Prime ∧ (cat k 877).Prime :=
  ⟨39, by norm_num, by rw [show cat 877 39 = 87739 by decide]; norm_num, by rw [show cat 39 877 = 39877 by decide]; norm_num⟩
private theorem exists_878 (_hpos : 0 < 878) (hd : 878 % 10 = 1 ∨ 878 % 10 = 3 ∨ 878 % 10 = 7 ∨ 878 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 878 k).Prime ∧ (cat k 878).Prime :=
  by omega
private theorem exists_879 (_hpos : 0 < 879) (hd : 879 % 10 = 1 ∨ 879 % 10 = 3 ∨ 879 % 10 = 7 ∨ 879 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 879 k).Prime ∧ (cat k 879).Prime :=
  ⟨59, by norm_num, by rw [show cat 879 59 = 87959 by decide]; norm_num, by rw [show cat 59 879 = 59879 by decide]; norm_num⟩
private theorem exists_880 (_hpos : 0 < 880) (hd : 880 % 10 = 1 ∨ 880 % 10 = 3 ∨ 880 % 10 = 7 ∨ 880 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 880 k).Prime ∧ (cat k 880).Prime :=
  by omega
private theorem exists_881 (_hpos : 0 < 881) (hd : 881 % 10 = 1 ∨ 881 % 10 = 3 ∨ 881 % 10 = 7 ∨ 881 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 881 k).Prime ∧ (cat k 881).Prime :=
  ⟨17, by norm_num, by rw [show cat 881 17 = 88117 by decide]; norm_num, by rw [show cat 17 881 = 17881 by decide]; norm_num⟩
private theorem exists_882 (_hpos : 0 < 882) (hd : 882 % 10 = 1 ∨ 882 % 10 = 3 ∨ 882 % 10 = 7 ∨ 882 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 882 k).Prime ∧ (cat k 882).Prime :=
  by omega
private theorem exists_883 (_hpos : 0 < 883) (hd : 883 % 10 = 1 ∨ 883 % 10 = 3 ∨ 883 % 10 = 7 ∨ 883 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 883 k).Prime ∧ (cat k 883).Prime :=
  ⟨7, by norm_num, by rw [show cat 883 7 = 8837 by decide]; norm_num, by rw [show cat 7 883 = 7883 by decide]; norm_num⟩
private theorem exists_884 (_hpos : 0 < 884) (hd : 884 % 10 = 1 ∨ 884 % 10 = 3 ∨ 884 % 10 = 7 ∨ 884 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 884 k).Prime ∧ (cat k 884).Prime :=
  by omega
private theorem exists_885 (_hpos : 0 < 885) (hd : 885 % 10 = 1 ∨ 885 % 10 = 3 ∨ 885 % 10 = 7 ∨ 885 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 885 k).Prime ∧ (cat k 885).Prime :=
  by omega
private theorem exists_886 (_hpos : 0 < 886) (hd : 886 % 10 = 1 ∨ 886 % 10 = 3 ∨ 886 % 10 = 7 ∨ 886 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 886 k).Prime ∧ (cat k 886).Prime :=
  by omega
private theorem exists_887 (_hpos : 0 < 887) (hd : 887 % 10 = 1 ∨ 887 % 10 = 3 ∨ 887 % 10 = 7 ∨ 887 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 887 k).Prime ∧ (cat k 887).Prime :=
  ⟨41, by norm_num, by rw [show cat 887 41 = 88741 by decide]; norm_num, by rw [show cat 41 887 = 41887 by decide]; norm_num⟩
private theorem exists_888 (_hpos : 0 < 888) (hd : 888 % 10 = 1 ∨ 888 % 10 = 3 ∨ 888 % 10 = 7 ∨ 888 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 888 k).Prime ∧ (cat k 888).Prime :=
  by omega
private theorem exists_889 (_hpos : 0 < 889) (hd : 889 % 10 = 1 ∨ 889 % 10 = 3 ∨ 889 % 10 = 7 ∨ 889 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 889 k).Prime ∧ (cat k 889).Prime :=
  ⟨3, by norm_num, by rw [show cat 889 3 = 8893 by decide]; norm_num, by rw [show cat 3 889 = 3889 by decide]; norm_num⟩
private theorem exists_890 (_hpos : 0 < 890) (hd : 890 % 10 = 1 ∨ 890 % 10 = 3 ∨ 890 % 10 = 7 ∨ 890 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 890 k).Prime ∧ (cat k 890).Prime :=
  by omega
private theorem exists_891 (_hpos : 0 < 891) (hd : 891 % 10 = 1 ∨ 891 % 10 = 3 ∨ 891 % 10 = 7 ∨ 891 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 891 k).Prime ∧ (cat k 891).Prime :=
  ⟨19, by norm_num, by rw [show cat 891 19 = 89119 by decide]; norm_num, by rw [show cat 19 891 = 19891 by decide]; norm_num⟩
private theorem exists_892 (_hpos : 0 < 892) (hd : 892 % 10 = 1 ∨ 892 % 10 = 3 ∨ 892 % 10 = 7 ∨ 892 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 892 k).Prime ∧ (cat k 892).Prime :=
  by omega
private theorem exists_893 (_hpos : 0 < 893) (hd : 893 % 10 = 1 ∨ 893 % 10 = 3 ∨ 893 % 10 = 7 ∨ 893 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 893 k).Prime ∧ (cat k 893).Prime :=
  ⟨93, by norm_num, by rw [show cat 893 93 = 89393 by decide]; norm_num, by rw [show cat 93 893 = 93893 by decide]; norm_num⟩
private theorem exists_894 (_hpos : 0 < 894) (hd : 894 % 10 = 1 ∨ 894 % 10 = 3 ∨ 894 % 10 = 7 ∨ 894 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 894 k).Prime ∧ (cat k 894).Prime :=
  by omega
private theorem exists_895 (_hpos : 0 < 895) (hd : 895 % 10 = 1 ∨ 895 % 10 = 3 ∨ 895 % 10 = 7 ∨ 895 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 895 k).Prime ∧ (cat k 895).Prime :=
  by omega
private theorem exists_896 (_hpos : 0 < 896) (hd : 896 % 10 = 1 ∨ 896 % 10 = 3 ∨ 896 % 10 = 7 ∨ 896 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 896 k).Prime ∧ (cat k 896).Prime :=
  by omega
private theorem exists_897 (_hpos : 0 < 897) (hd : 897 % 10 = 1 ∨ 897 % 10 = 3 ∨ 897 % 10 = 7 ∨ 897 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 897 k).Prime ∧ (cat k 897).Prime :=
  ⟨53, by norm_num, by rw [show cat 897 53 = 89753 by decide]; norm_num, by rw [show cat 53 897 = 53897 by decide]; norm_num⟩
private theorem exists_898 (_hpos : 0 < 898) (hd : 898 % 10 = 1 ∨ 898 % 10 = 3 ∨ 898 % 10 = 7 ∨ 898 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 898 k).Prime ∧ (cat k 898).Prime :=
  by omega
private theorem exists_899 (_hpos : 0 < 899) (hd : 899 % 10 = 1 ∨ 899 % 10 = 3 ∨ 899 % 10 = 7 ∨ 899 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 899 k).Prime ∧ (cat k 899).Prime :=
  ⟨23, by norm_num, by rw [show cat 899 23 = 89923 by decide]; norm_num, by rw [show cat 23 899 = 23899 by decide]; norm_num⟩
private theorem exists_900 (_hpos : 0 < 900) (hd : 900 % 10 = 1 ∨ 900 % 10 = 3 ∨ 900 % 10 = 7 ∨ 900 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 900 k).Prime ∧ (cat k 900).Prime :=
  by omega
private theorem exists_901 (_hpos : 0 < 901) (hd : 901 % 10 = 1 ∨ 901 % 10 = 3 ∨ 901 % 10 = 7 ∨ 901 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 901 k).Prime ∧ (cat k 901).Prime :=
  ⟨1, by norm_num, by rw [show cat 901 1 = 9011 by decide]; norm_num, by rw [show cat 1 901 = 1901 by decide]; norm_num⟩
private theorem exists_902 (_hpos : 0 < 902) (hd : 902 % 10 = 1 ∨ 902 % 10 = 3 ∨ 902 % 10 = 7 ∨ 902 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 902 k).Prime ∧ (cat k 902).Prime :=
  by omega
private theorem exists_903 (_hpos : 0 < 903) (hd : 903 % 10 = 1 ∨ 903 % 10 = 3 ∨ 903 % 10 = 7 ∨ 903 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 903 k).Prime ∧ (cat k 903).Prime :=
  ⟨13, by norm_num, by rw [show cat 903 13 = 90313 by decide]; norm_num, by rw [show cat 13 903 = 13903 by decide]; norm_num⟩
private theorem exists_904 (_hpos : 0 < 904) (hd : 904 % 10 = 1 ∨ 904 % 10 = 3 ∨ 904 % 10 = 7 ∨ 904 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 904 k).Prime ∧ (cat k 904).Prime :=
  by omega
private theorem exists_905 (_hpos : 0 < 905) (hd : 905 % 10 = 1 ∨ 905 % 10 = 3 ∨ 905 % 10 = 7 ∨ 905 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 905 k).Prime ∧ (cat k 905).Prime :=
  by omega
private theorem exists_906 (_hpos : 0 < 906) (hd : 906 % 10 = 1 ∨ 906 % 10 = 3 ∨ 906 % 10 = 7 ∨ 906 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 906 k).Prime ∧ (cat k 906).Prime :=
  by omega
private theorem exists_907 (_hpos : 0 < 907) (hd : 907 % 10 = 1 ∨ 907 % 10 = 3 ∨ 907 % 10 = 7 ∨ 907 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 907 k).Prime ∧ (cat k 907).Prime :=
  ⟨31, by norm_num, by rw [show cat 907 31 = 90731 by decide]; norm_num, by rw [show cat 31 907 = 31907 by decide]; norm_num⟩
private theorem exists_908 (_hpos : 0 < 908) (hd : 908 % 10 = 1 ∨ 908 % 10 = 3 ∨ 908 % 10 = 7 ∨ 908 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 908 k).Prime ∧ (cat k 908).Prime :=
  by omega
private theorem exists_909 (_hpos : 0 < 909) (hd : 909 % 10 = 1 ∨ 909 % 10 = 3 ∨ 909 % 10 = 7 ∨ 909 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 909 k).Prime ∧ (cat k 909).Prime :=
  ⟨11, by norm_num, by rw [show cat 909 11 = 90911 by decide]; norm_num, by rw [show cat 11 909 = 11909 by decide]; norm_num⟩
private theorem exists_910 (_hpos : 0 < 910) (hd : 910 % 10 = 1 ∨ 910 % 10 = 3 ∨ 910 % 10 = 7 ∨ 910 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 910 k).Prime ∧ (cat k 910).Prime :=
  by omega
private theorem exists_911 (_hpos : 0 < 911) (hd : 911 % 10 = 1 ∨ 911 % 10 = 3 ∨ 911 % 10 = 7 ∨ 911 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 911 k).Prime ∧ (cat k 911).Prime :=
  ⟨21, by norm_num, by rw [show cat 911 21 = 91121 by decide]; norm_num, by rw [show cat 21 911 = 21911 by decide]; norm_num⟩
private theorem exists_912 (_hpos : 0 < 912) (hd : 912 % 10 = 1 ∨ 912 % 10 = 3 ∨ 912 % 10 = 7 ∨ 912 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 912 k).Prime ∧ (cat k 912).Prime :=
  by omega
private theorem exists_913 (_hpos : 0 < 913) (hd : 913 % 10 = 1 ∨ 913 % 10 = 3 ∨ 913 % 10 = 7 ∨ 913 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 913 k).Prime ∧ (cat k 913).Prime :=
  ⟨93, by norm_num, by rw [show cat 913 93 = 91393 by decide]; norm_num, by rw [show cat 93 913 = 93913 by decide]; norm_num⟩
private theorem exists_914 (_hpos : 0 < 914) (hd : 914 % 10 = 1 ∨ 914 % 10 = 3 ∨ 914 % 10 = 7 ∨ 914 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 914 k).Prime ∧ (cat k 914).Prime :=
  by omega
private theorem exists_915 (_hpos : 0 < 915) (hd : 915 % 10 = 1 ∨ 915 % 10 = 3 ∨ 915 % 10 = 7 ∨ 915 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 915 k).Prime ∧ (cat k 915).Prime :=
  by omega
private theorem exists_916 (_hpos : 0 < 916) (hd : 916 % 10 = 1 ∨ 916 % 10 = 3 ∨ 916 % 10 = 7 ∨ 916 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 916 k).Prime ∧ (cat k 916).Prime :=
  by omega
private theorem exists_917 (_hpos : 0 < 917) (hd : 917 % 10 = 1 ∨ 917 % 10 = 3 ∨ 917 % 10 = 7 ∨ 917 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 917 k).Prime ∧ (cat k 917).Prime :=
  ⟨3, by norm_num, by rw [show cat 917 3 = 9173 by decide]; norm_num, by rw [show cat 3 917 = 3917 by decide]; norm_num⟩
private theorem exists_918 (_hpos : 0 < 918) (hd : 918 % 10 = 1 ∨ 918 % 10 = 3 ∨ 918 % 10 = 7 ∨ 918 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 918 k).Prime ∧ (cat k 918).Prime :=
  by omega
private theorem exists_919 (_hpos : 0 < 919) (hd : 919 % 10 = 1 ∨ 919 % 10 = 3 ∨ 919 % 10 = 7 ∨ 919 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 919 k).Prime ∧ (cat k 919).Prime :=
  ⟨97, by norm_num, by rw [show cat 919 97 = 91997 by decide]; norm_num, by rw [show cat 97 919 = 97919 by decide]; norm_num⟩
private theorem exists_920 (_hpos : 0 < 920) (hd : 920 % 10 = 1 ∨ 920 % 10 = 3 ∨ 920 % 10 = 7 ∨ 920 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 920 k).Prime ∧ (cat k 920).Prime :=
  by omega
private theorem exists_921 (_hpos : 0 < 921) (hd : 921 % 10 = 1 ∨ 921 % 10 = 3 ∨ 921 % 10 = 7 ∨ 921 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 921 k).Prime ∧ (cat k 921).Prime :=
  ⟨121, by norm_num, by rw [show cat 921 121 = 921121 by decide]; norm_num, by rw [show cat 121 921 = 121921 by decide]; norm_num⟩
private theorem exists_922 (_hpos : 0 < 922) (hd : 922 % 10 = 1 ∨ 922 % 10 = 3 ∨ 922 % 10 = 7 ∨ 922 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 922 k).Prime ∧ (cat k 922).Prime :=
  by omega
private theorem exists_923 (_hpos : 0 < 923) (hd : 923 % 10 = 1 ∨ 923 % 10 = 3 ∨ 923 % 10 = 7 ∨ 923 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 923 k).Prime ∧ (cat k 923).Prime :=
  ⟨9, by norm_num, by rw [show cat 923 9 = 9239 by decide]; norm_num, by rw [show cat 9 923 = 9923 by decide]; norm_num⟩
private theorem exists_924 (_hpos : 0 < 924) (hd : 924 % 10 = 1 ∨ 924 % 10 = 3 ∨ 924 % 10 = 7 ∨ 924 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 924 k).Prime ∧ (cat k 924).Prime :=
  by omega
private theorem exists_925 (_hpos : 0 < 925) (hd : 925 % 10 = 1 ∨ 925 % 10 = 3 ∨ 925 % 10 = 7 ∨ 925 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 925 k).Prime ∧ (cat k 925).Prime :=
  by omega
private theorem exists_926 (_hpos : 0 < 926) (hd : 926 % 10 = 1 ∨ 926 % 10 = 3 ∨ 926 % 10 = 7 ∨ 926 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 926 k).Prime ∧ (cat k 926).Prime :=
  by omega
private theorem exists_927 (_hpos : 0 < 927) (hd : 927 % 10 = 1 ∨ 927 % 10 = 3 ∨ 927 % 10 = 7 ∨ 927 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 927 k).Prime ∧ (cat k 927).Prime :=
  ⟨7, by norm_num, by rw [show cat 927 7 = 9277 by decide]; norm_num, by rw [show cat 7 927 = 7927 by decide]; norm_num⟩
private theorem exists_928 (_hpos : 0 < 928) (hd : 928 % 10 = 1 ∨ 928 % 10 = 3 ∨ 928 % 10 = 7 ∨ 928 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 928 k).Prime ∧ (cat k 928).Prime :=
  by omega
private theorem exists_929 (_hpos : 0 < 929) (hd : 929 % 10 = 1 ∨ 929 % 10 = 3 ∨ 929 % 10 = 7 ∨ 929 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 929 k).Prime ∧ (cat k 929).Prime :=
  ⟨3, by norm_num, by rw [show cat 929 3 = 9293 by decide]; norm_num, by rw [show cat 3 929 = 3929 by decide]; norm_num⟩
private theorem exists_930 (_hpos : 0 < 930) (hd : 930 % 10 = 1 ∨ 930 % 10 = 3 ∨ 930 % 10 = 7 ∨ 930 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 930 k).Prime ∧ (cat k 930).Prime :=
  by omega
private theorem exists_931 (_hpos : 0 < 931) (hd : 931 % 10 = 1 ∨ 931 % 10 = 3 ∨ 931 % 10 = 7 ∨ 931 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 931 k).Prime ∧ (cat k 931).Prime :=
  ⟨1, by norm_num, by rw [show cat 931 1 = 9311 by decide]; norm_num, by rw [show cat 1 931 = 1931 by decide]; norm_num⟩
private theorem exists_932 (_hpos : 0 < 932) (hd : 932 % 10 = 1 ∨ 932 % 10 = 3 ∨ 932 % 10 = 7 ∨ 932 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 932 k).Prime ∧ (cat k 932).Prime :=
  by omega
private theorem exists_933 (_hpos : 0 < 933) (hd : 933 % 10 = 1 ∨ 933 % 10 = 3 ∨ 933 % 10 = 7 ∨ 933 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 933 k).Prime ∧ (cat k 933).Prime :=
  ⟨7, by norm_num, by rw [show cat 933 7 = 9337 by decide]; norm_num, by rw [show cat 7 933 = 7933 by decide]; norm_num⟩
private theorem exists_934 (_hpos : 0 < 934) (hd : 934 % 10 = 1 ∨ 934 % 10 = 3 ∨ 934 % 10 = 7 ∨ 934 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 934 k).Prime ∧ (cat k 934).Prime :=
  by omega
private theorem exists_935 (_hpos : 0 < 935) (hd : 935 % 10 = 1 ∨ 935 % 10 = 3 ∨ 935 % 10 = 7 ∨ 935 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 935 k).Prime ∧ (cat k 935).Prime :=
  by omega
private theorem exists_936 (_hpos : 0 < 936) (hd : 936 % 10 = 1 ∨ 936 % 10 = 3 ∨ 936 % 10 = 7 ∨ 936 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 936 k).Prime ∧ (cat k 936).Prime :=
  by omega
private theorem exists_937 (_hpos : 0 < 937) (hd : 937 % 10 = 1 ∨ 937 % 10 = 3 ∨ 937 % 10 = 7 ∨ 937 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 937 k).Prime ∧ (cat k 937).Prime :=
  ⟨7, by norm_num, by rw [show cat 937 7 = 9377 by decide]; norm_num, by rw [show cat 7 937 = 7937 by decide]; norm_num⟩
private theorem exists_938 (_hpos : 0 < 938) (hd : 938 % 10 = 1 ∨ 938 % 10 = 3 ∨ 938 % 10 = 7 ∨ 938 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 938 k).Prime ∧ (cat k 938).Prime :=
  by omega
private theorem exists_939 (_hpos : 0 < 939) (hd : 939 % 10 = 1 ∨ 939 % 10 = 3 ∨ 939 % 10 = 7 ∨ 939 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 939 k).Prime ∧ (cat k 939).Prime :=
  ⟨11, by norm_num, by rw [show cat 939 11 = 93911 by decide]; norm_num, by rw [show cat 11 939 = 11939 by decide]; norm_num⟩
private theorem exists_940 (_hpos : 0 < 940) (hd : 940 % 10 = 1 ∨ 940 % 10 = 3 ∨ 940 % 10 = 7 ∨ 940 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 940 k).Prime ∧ (cat k 940).Prime :=
  by omega
private theorem exists_941 (_hpos : 0 < 941) (hd : 941 % 10 = 1 ∨ 941 % 10 = 3 ∨ 941 % 10 = 7 ∨ 941 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 941 k).Prime ∧ (cat k 941).Prime :=
  ⟨9, by norm_num, by rw [show cat 941 9 = 9419 by decide]; norm_num, by rw [show cat 9 941 = 9941 by decide]; norm_num⟩
private theorem exists_942 (_hpos : 0 < 942) (hd : 942 % 10 = 1 ∨ 942 % 10 = 3 ∨ 942 % 10 = 7 ∨ 942 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 942 k).Prime ∧ (cat k 942).Prime :=
  by omega
private theorem exists_943 (_hpos : 0 < 943) (hd : 943 % 10 = 1 ∨ 943 % 10 = 3 ∨ 943 % 10 = 7 ∨ 943 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 943 k).Prime ∧ (cat k 943).Prime :=
  ⟨3, by norm_num, by rw [show cat 943 3 = 9433 by decide]; norm_num, by rw [show cat 3 943 = 3943 by decide]; norm_num⟩
private theorem exists_944 (_hpos : 0 < 944) (hd : 944 % 10 = 1 ∨ 944 % 10 = 3 ∨ 944 % 10 = 7 ∨ 944 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 944 k).Prime ∧ (cat k 944).Prime :=
  by omega
private theorem exists_945 (_hpos : 0 < 945) (hd : 945 % 10 = 1 ∨ 945 % 10 = 3 ∨ 945 % 10 = 7 ∨ 945 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 945 k).Prime ∧ (cat k 945).Prime :=
  by omega
private theorem exists_946 (_hpos : 0 < 946) (hd : 946 % 10 = 1 ∨ 946 % 10 = 3 ∨ 946 % 10 = 7 ∨ 946 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 946 k).Prime ∧ (cat k 946).Prime :=
  by omega
private theorem exists_947 (_hpos : 0 < 947) (hd : 947 % 10 = 1 ∨ 947 % 10 = 3 ∨ 947 % 10 = 7 ∨ 947 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 947 k).Prime ∧ (cat k 947).Prime :=
  ⟨3, by norm_num, by rw [show cat 947 3 = 9473 by decide]; norm_num, by rw [show cat 3 947 = 3947 by decide]; norm_num⟩
private theorem exists_948 (_hpos : 0 < 948) (hd : 948 % 10 = 1 ∨ 948 % 10 = 3 ∨ 948 % 10 = 7 ∨ 948 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 948 k).Prime ∧ (cat k 948).Prime :=
  by omega
private theorem exists_949 (_hpos : 0 < 949) (hd : 949 % 10 = 1 ∨ 949 % 10 = 3 ∨ 949 % 10 = 7 ∨ 949 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 949 k).Prime ∧ (cat k 949).Prime :=
  ⟨1, by norm_num, by rw [show cat 949 1 = 9491 by decide]; norm_num, by rw [show cat 1 949 = 1949 by decide]; norm_num⟩
private theorem exists_950 (_hpos : 0 < 950) (hd : 950 % 10 = 1 ∨ 950 % 10 = 3 ∨ 950 % 10 = 7 ∨ 950 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 950 k).Prime ∧ (cat k 950).Prime :=
  by omega

private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_801 h0 h1
  · exact exists_802 h0 h1
  · exact exists_803 h0 h1
  · exact exists_804 h0 h1
  · exact exists_805 h0 h1
  · exact exists_806 h0 h1
  · exact exists_807 h0 h1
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
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_826 h0 h1
  · exact exists_827 h0 h1
  · exact exists_828 h0 h1
  · exact exists_829 h0 h1
  · exact exists_830 h0 h1
  · exact exists_831 h0 h1
  · exact exists_832 h0 h1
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
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_851 h0 h1
  · exact exists_852 h0 h1
  · exact exists_853 h0 h1
  · exact exists_854 h0 h1
  · exact exists_855 h0 h1
  · exact exists_856 h0 h1
  · exact exists_857 h0 h1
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
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_876 h0 h1
  · exact exists_877 h0 h1
  · exact exists_878 h0 h1
  · exact exists_879 h0 h1
  · exact exists_880 h0 h1
  · exact exists_881 h0 h1
  · exact exists_882 h0 h1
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
private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_901 h0 h1
  · exact exists_902 h0 h1
  · exact exists_903 h0 h1
  · exact exists_904 h0 h1
  · exact exists_905 h0 h1
  · exact exists_906 h0 h1
  · exact exists_907 h0 h1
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
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_926 h0 h1
  · exact exists_927 h0 h1
  · exact exists_928 h0 h1
  · exact exists_929 h0 h1
  · exact exists_930 h0 h1
  · exact exists_931 h0 h1
  · exact exists_932 h0 h1
  · exact exists_933 h0 h1
  · exact exists_934 h0 h1
  · exact exists_935 h0 h1
  · exact exists_936 h0 h1
  · exact exists_937 h0 h1
  · exact exists_938 h0 h1
  · exact exists_939 h0 h1
  · exact exists_940 h0 h1
  · exact exists_941 h0 h1
  · exact exists_942 h0 h1
  · exact exists_943 h0 h1
  · exact exists_944 h0 h1
  · exact exists_945 h0 h1
  · exact exists_946 h0 h1
  · exact exists_947 h0 h1
  · exact exists_948 h0 h1
  · exact exists_949 h0 h1
  · exact exists_950 h0 h1

private theorem of_range (n : ℕ) (hlo : 801 ≤ n) (hN : n ≤ 950) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n hlo (Nat.lt_succ_iff.mp h826) h0 h1
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851) h0 h1
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876) h0 h1
  rcases Nat.lt_or_ge n 901 with h901 | h901
  · exact block_876_900 n h876 (Nat.lt_succ_iff.mp h901) h0 h1
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n h901 (Nat.lt_succ_iff.mp h926) h0 h1
  exact block_926_950 n h926 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 800 < n → n ≤ 950 → 0 < n → n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9 → ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime

def H2 : Prop := ∀ n : ℕ, 950 < n → 0 < n → n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9 → ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 801 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a243374_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 950
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a243374_R1_H2_R1_H2_R1_H2_R1_H2_R1
