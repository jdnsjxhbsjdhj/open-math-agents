import OMAReductions.R_oeis_a258140_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a258140.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1020 (cases in [871, 1020]). -/

namespace OMA.R_oeis_a258140_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_871 (hnex : 871 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 871 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_872 (hnex : 872 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 872 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5209, by norm_num, by norm_num, by norm_num⟩
private theorem exists_873 (hnex : 873 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 873 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_874 (hnex : 874 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 874 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_875 (hnex : 875 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 875 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_876 (hnex : 876 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 876 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_877 (hnex : 877 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 877 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 4903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_878 (hnex : 878 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 878 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_879 (hnex : 879 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 879 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_880 (hnex : 880 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 880 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_881 (hnex : 881 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 881 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5279, by norm_num, by norm_num, by norm_num⟩
private theorem exists_882 (hnex : 882 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 882 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 4933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_883 (hnex : 883 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 883 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 5179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_884 (hnex : 884 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 884 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_885 (hnex : 885 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 885 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_886 (hnex : 886 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 886 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5309, by norm_num, by norm_num, by norm_num⟩
private theorem exists_887 (hnex : 887 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 887 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨29, 4483, by norm_num, by norm_num, by norm_num⟩
private theorem exists_888 (hnex : 888 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 888 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_889 (hnex : 889 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 889 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 5167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_890 (hnex : 890 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 890 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_891 (hnex : 891 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 891 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5323, by norm_num, by norm_num, by norm_num⟩
private theorem exists_892 (hnex : 892 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 892 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 5233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_893 (hnex : 893 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 893 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5351, by norm_num, by norm_num, by norm_num⟩
private theorem exists_894 (hnex : 894 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 894 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 5197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_895 (hnex : 895 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 895 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_896 (hnex : 896 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 896 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 5209, by norm_num, by norm_num, by norm_num⟩
private theorem exists_897 (hnex : 897 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 897 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 5023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_898 (hnex : 898 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 898 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_899 (hnex : 899 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 899 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5387, by norm_num, by norm_num, by norm_num⟩
private theorem exists_900 (hnex : 900 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 900 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5393, by norm_num, by norm_num, by norm_num⟩
private theorem exists_901 (hnex : 901 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 901 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5399, by norm_num, by norm_num, by norm_num⟩
private theorem exists_902 (hnex : 902 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 902 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨41, 3733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_903 (hnex : 903 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 903 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 5059, by norm_num, by norm_num, by norm_num⟩
private theorem exists_904 (hnex : 904 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 904 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5417, by norm_num, by norm_num, by norm_num⟩
private theorem exists_905 (hnex : 905 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 905 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_906 (hnex : 906 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 906 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_907 (hnex : 907 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 907 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5419, by norm_num, by norm_num, by norm_num⟩
private theorem exists_908 (hnex : 908 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 908 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5441, by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 (hnex : 909 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 909 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5431, by norm_num, by norm_num, by norm_num⟩
private theorem exists_910 (hnex : 910 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 910 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 (hnex : 911 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 911 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5443, by norm_num, by norm_num, by norm_num⟩
private theorem exists_912 (hnex : 912 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 912 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_913 (hnex : 913 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 913 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5471, by norm_num, by norm_num, by norm_num⟩
private theorem exists_914 (hnex : 914 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 914 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 (hnex : 915 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 915 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5483, by norm_num, by norm_num, by norm_num⟩
private theorem exists_916 (hnex : 916 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 916 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_917 (hnex : 917 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 917 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5479, by norm_num, by norm_num, by norm_num⟩
private theorem exists_918 (hnex : 918 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 918 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 (hnex : 919 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 919 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_920 (hnex : 920 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 920 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨17, 5233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_921 (hnex : 921 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 921 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_922 (hnex : 922 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 922 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 5413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 (hnex : 923 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 923 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_924 (hnex : 924 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 924 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_925 (hnex : 925 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 925 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_926 (hnex : 926 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 926 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 5437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 (hnex : 927 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 927 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 5443, by norm_num, by norm_num, by norm_num⟩
private theorem exists_928 (hnex : 928 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 928 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_929 (hnex : 929 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 929 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_930 (hnex : 930 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 930 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5573, by norm_num, by norm_num, by norm_num⟩
private theorem exists_931 (hnex : 931 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 931 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_932 (hnex : 932 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 932 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5569, by norm_num, by norm_num, by norm_num⟩
private theorem exists_933 (hnex : 933 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 933 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5591, by norm_num, by norm_num, by norm_num⟩
private theorem exists_934 (hnex : 934 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 934 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_935 (hnex : 935 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 935 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_936 (hnex : 936 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 936 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5569, by norm_num, by norm_num, by norm_num⟩
private theorem exists_937 (hnex : 937 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 937 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 5503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_938 (hnex : 938 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 938 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 (hnex : 939 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 939 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨17, 5347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_940 (hnex : 940 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 940 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 5521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_941 (hnex : 941 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 941 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5639, by norm_num, by norm_num, by norm_num⟩
private theorem exists_942 (hnex : 942 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 942 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨29, 4813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_943 (hnex : 943 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 943 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5651, by norm_num, by norm_num, by norm_num⟩
private theorem exists_944 (hnex : 944 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 944 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_945 (hnex : 945 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 945 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_946 (hnex : 946 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 946 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5669, by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 (hnex : 947 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 947 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_948 (hnex : 948 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 948 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5641, by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 (hnex : 949 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 949 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_950 (hnex : 950 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 950 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_951 (hnex : 951 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 951 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_952 (hnex : 952 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 952 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5689, by norm_num, by norm_num, by norm_num⟩
private theorem exists_953 (hnex : 953 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 953 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5711, by norm_num, by norm_num, by norm_num⟩
private theorem exists_954 (hnex : 954 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 954 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5717, by norm_num, by norm_num, by norm_num⟩
private theorem exists_955 (hnex : 955 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 955 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_956 (hnex : 956 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 956 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5689, by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 (hnex : 957 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 957 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 5623, by norm_num, by norm_num, by norm_num⟩
private theorem exists_958 (hnex : 958 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 958 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5741, by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 (hnex : 959 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 959 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨23, 5227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_960 (hnex : 960 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 960 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_961 (hnex : 961 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 961 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_962 (hnex : 962 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 962 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5749, by norm_num, by norm_num, by norm_num⟩
private theorem exists_963 (hnex : 963 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 963 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 5659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_964 (hnex : 964 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 964 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_965 (hnex : 965 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 965 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5783, by norm_num, by norm_num, by norm_num⟩
private theorem exists_966 (hnex : 966 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 966 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5749, by norm_num, by norm_num, by norm_num⟩
private theorem exists_967 (hnex : 967 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 967 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5779, by norm_num, by norm_num, by norm_num⟩
private theorem exists_968 (hnex : 968 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 968 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_969 (hnex : 969 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 969 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5807, by norm_num, by norm_num, by norm_num⟩
private theorem exists_970 (hnex : 970 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 970 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 (hnex : 971 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 971 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5779, by norm_num, by norm_num, by norm_num⟩
private theorem exists_972 (hnex : 972 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 972 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨29, 4993, by norm_num, by norm_num, by norm_num⟩
private theorem exists_973 (hnex : 973 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 973 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_974 (hnex : 974 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 974 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_975 (hnex : 975 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 975 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5843, by norm_num, by norm_num, by norm_num⟩
private theorem exists_976 (hnex : 976 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 976 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5849, by norm_num, by norm_num, by norm_num⟩
private theorem exists_977 (hnex : 977 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 977 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5839, by norm_num, by norm_num, by norm_num⟩
private theorem exists_978 (hnex : 978 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 978 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_979 (hnex : 979 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 979 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5867, by norm_num, by norm_num, by norm_num⟩
private theorem exists_980 (hnex : 980 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 980 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 (hnex : 981 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 981 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5879, by norm_num, by norm_num, by norm_num⟩
private theorem exists_982 (hnex : 982 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 982 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5869, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 (hnex : 983 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 983 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5851, by norm_num, by norm_num, by norm_num⟩
private theorem exists_984 (hnex : 984 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 984 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5897, by norm_num, by norm_num, by norm_num⟩
private theorem exists_985 (hnex : 985 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 985 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_986 (hnex : 986 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 986 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5869, by norm_num, by norm_num, by norm_num⟩
private theorem exists_987 (hnex : 987 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 987 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 5563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_988 (hnex : 988 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 988 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5881, by norm_num, by norm_num, by norm_num⟩
private theorem exists_989 (hnex : 989 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 989 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5927, by norm_num, by norm_num, by norm_num⟩
private theorem exists_990 (hnex : 990 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 990 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 5821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_991 (hnex : 991 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 991 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5939, by norm_num, by norm_num, by norm_num⟩
private theorem exists_992 (hnex : 992 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 992 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨29, 5113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_993 (hnex : 993 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 993 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 5839, by norm_num, by norm_num, by norm_num⟩
private theorem exists_994 (hnex : 994 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 994 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨23, 5437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 (hnex : 995 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 995 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5923, by norm_num, by norm_num, by norm_num⟩
private theorem exists_996 (hnex : 996 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 996 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 5953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_997 (hnex : 997 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 997 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 5623, by norm_num, by norm_num, by norm_num⟩
private theorem exists_998 (hnex : 998 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 998 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5981, by norm_num, by norm_num, by norm_num⟩
private theorem exists_999 (hnex : 999 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 999 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 5987, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000 (hnex : 1000 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1000 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 5953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001 (hnex : 1001 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1001 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 5839, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 (hnex : 1002 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1002 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 5653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 (hnex : 1003 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1003 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 (hnex : 1004 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1004 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 5857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 (hnex : 1005 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1005 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 (hnex : 1006 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1006 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 (hnex : 1007 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1007 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 5923, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 (hnex : 1008 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1008 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 5881, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 (hnex : 1009 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1009 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6047, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 (hnex : 1010 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1010 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 (hnex : 1011 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1011 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 (hnex : 1012 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1012 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 5953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 (hnex : 1013 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1013 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨17, 5791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 (hnex : 1014 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1014 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 6037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 (hnex : 1015 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1015 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6067, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 (hnex : 1016 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1016 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 (hnex : 1017 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1017 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6079, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 (hnex : 1018 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1018 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 (hnex : 1019 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1019 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 (hnex : 1020 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1020 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6113, by norm_num, by norm_num, by norm_num⟩

private theorem block_871_895 (n : ℕ) (hlo : 871 ≤ n) (hhi : n ≤ 895) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  interval_cases n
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
private theorem block_896_920 (n : ℕ) (hlo : 896 ≤ n) (hhi : n ≤ 920) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  interval_cases n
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
private theorem block_921_945 (n : ℕ) (hlo : 921 ≤ n) (hhi : n ≤ 945) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  interval_cases n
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
  · exact exists_934 h0
  · exact exists_935 h0
  · exact exists_936 h0
  · exact exists_937 h0
  · exact exists_938 h0
  · exact exists_939 h0
  · exact exists_940 h0
  · exact exists_941 h0
  · exact exists_942 h0
  · exact exists_943 h0
  · exact exists_944 h0
  · exact exists_945 h0
private theorem block_946_970 (n : ℕ) (hlo : 946 ≤ n) (hhi : n ≤ 970) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  interval_cases n
  · exact exists_946 h0
  · exact exists_947 h0
  · exact exists_948 h0
  · exact exists_949 h0
  · exact exists_950 h0
  · exact exists_951 h0
  · exact exists_952 h0
  · exact exists_953 h0
  · exact exists_954 h0
  · exact exists_955 h0
  · exact exists_956 h0
  · exact exists_957 h0
  · exact exists_958 h0
  · exact exists_959 h0
  · exact exists_960 h0
  · exact exists_961 h0
  · exact exists_962 h0
  · exact exists_963 h0
  · exact exists_964 h0
  · exact exists_965 h0
  · exact exists_966 h0
  · exact exists_967 h0
  · exact exists_968 h0
  · exact exists_969 h0
  · exact exists_970 h0
private theorem block_971_995 (n : ℕ) (hlo : 971 ≤ n) (hhi : n ≤ 995) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  interval_cases n
  · exact exists_971 h0
  · exact exists_972 h0
  · exact exists_973 h0
  · exact exists_974 h0
  · exact exists_975 h0
  · exact exists_976 h0
  · exact exists_977 h0
  · exact exists_978 h0
  · exact exists_979 h0
  · exact exists_980 h0
  · exact exists_981 h0
  · exact exists_982 h0
  · exact exists_983 h0
  · exact exists_984 h0
  · exact exists_985 h0
  · exact exists_986 h0
  · exact exists_987 h0
  · exact exists_988 h0
  · exact exists_989 h0
  · exact exists_990 h0
  · exact exists_991 h0
  · exact exists_992 h0
  · exact exists_993 h0
  · exact exists_994 h0
  · exact exists_995 h0
private theorem block_996_1020 (n : ℕ) (hlo : 996 ≤ n) (hhi : n ≤ 1020) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  interval_cases n
  · exact exists_996 h0
  · exact exists_997 h0
  · exact exists_998 h0
  · exact exists_999 h0
  · exact exists_1000 h0
  · exact exists_1001 h0
  · exact exists_1002 h0
  · exact exists_1003 h0
  · exact exists_1004 h0
  · exact exists_1005 h0
  · exact exists_1006 h0
  · exact exists_1007 h0
  · exact exists_1008 h0
  · exact exists_1009 h0
  · exact exists_1010 h0
  · exact exists_1011 h0
  · exact exists_1012 h0
  · exact exists_1013 h0
  · exact exists_1014 h0
  · exact exists_1015 h0
  · exact exists_1016 h0
  · exact exists_1017 h0
  · exact exists_1018 h0
  · exact exists_1019 h0
  · exact exists_1020 h0

private theorem of_range (n : ℕ) (hlo : 871 ≤ n) (hN : n ≤ 1020) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  rcases Nat.lt_or_ge n 896 with h896 | h896
  · exact block_871_895 n hlo (Nat.lt_succ_iff.mp h896) h0
  rcases Nat.lt_or_ge n 921 with h921 | h921
  · exact block_896_920 n h896 (Nat.lt_succ_iff.mp h921) h0
  rcases Nat.lt_or_ge n 946 with h946 | h946
  · exact block_921_945 n h921 (Nat.lt_succ_iff.mp h946) h0
  rcases Nat.lt_or_ge n 971 with h971 | h971
  · exact block_946_970 n h946 (Nat.lt_succ_iff.mp h971) h0
  rcases Nat.lt_or_ge n 996 with h996 | h996
  · exact block_971_995 n h971 (Nat.lt_succ_iff.mp h996) h0
  exact block_996_1020 n h996 hN h0

def H1 : Prop := ∀ n : ℕ, 870 < n → n ≤ 1020 → n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q

def H2 : Prop := ∀ n : ℕ, 1020 < n → n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 871 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a258140_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1020
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a258140_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
