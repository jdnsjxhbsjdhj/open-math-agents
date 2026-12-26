import OMAReductions.R_oeis_a273432_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a273432.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1 at b = 1005 (cases in [856, 1005]). -/

namespace OMA.R_oeis_a273432_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem ex_0_856 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 856 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 16, 82, by decide, by decide, by decide⟩
private theorem ex_0_857 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 857 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 117, 4, by decide, by decide, by decide⟩
private theorem ex_0_858 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 858 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 17, 82, by decide, by decide, by decide⟩
private theorem ex_0_859 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 859 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 71, 66, by decide, by decide, by decide⟩
private theorem ex_0_860 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 860 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 63, 70, by decide, by decide, by decide⟩
private theorem ex_0_861 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 861 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 84, 58, by decide, by decide, by decide⟩
private theorem ex_0_862 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 862 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 114, 20, by decide, by decide, by decide⟩
private theorem ex_0_863 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 863 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 75, 64, by decide, by decide, by decide⟩
private theorem ex_0_864 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 864 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 106, 36, by decide, by decide, by decide⟩
private theorem ex_0_865 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 865 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 41, 78, by decide, by decide, by decide⟩
private theorem ex_0_866 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 866 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 41, 78, by decide, by decide, by decide⟩
private theorem ex_0_867 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 867 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 20, 82, by decide, by decide, by decide⟩
private theorem ex_0_868 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 868 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 64, 70, by decide, by decide, by decide⟩
private theorem ex_0_869 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 869 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 105, 38, by decide, by decide, by decide⟩
private theorem ex_0_870 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 870 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 79, 62, by decide, by decide, by decide⟩
private theorem ex_0_871 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 871 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 79, 62, by decide, by decide, by decide⟩
private theorem ex_0_872 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 872 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 34, 80, by decide, by decide, by decide⟩
private theorem ex_0_873 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 873 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 23, 82, by decide, by decide, by decide⟩
private theorem ex_0_874 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 874 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 23, 82, by decide, by decide, by decide⟩
private theorem ex_0_875 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 875 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 69, 68, by decide, by decide, by decide⟩
private theorem ex_0_876 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 876 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 35, 80, by decide, by decide, by decide⟩
private theorem ex_0_877 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 877 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 73, 66, by decide, by decide, by decide⟩
private theorem ex_0_878 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 878 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 93, 52, by decide, by decide, by decide⟩
private theorem ex_0_879 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 879 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 25, 82, by decide, by decide, by decide⟩
private theorem ex_0_880 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 880 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 61, 72, by decide, by decide, by decide⟩
private theorem ex_0_881 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 881 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 44, 78, by decide, by decide, by decide⟩
private theorem ex_0_882 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 882 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 3, 84, by decide, by decide, by decide⟩
private theorem ex_0_883 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 883 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 5, 84, by decide, by decide, by decide⟩
private theorem ex_0_884 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 884 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 51, 76, by decide, by decide, by decide⟩
private theorem ex_0_885 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 885 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 37, 80, by decide, by decide, by decide⟩
private theorem ex_0_886 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 886 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 37, 80, by decide, by decide, by decide⟩
private theorem ex_0_887 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 887 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 57, 74, by decide, by decide, by decide⟩
private theorem ex_0_888 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 888 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 96, 50, by decide, by decide, by decide⟩
private theorem ex_0_889 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 889 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 11, 84, by decide, by decide, by decide⟩
private theorem ex_0_890 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 890 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 81, 62, by decide, by decide, by decide⟩
private theorem ex_0_891 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 891 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 81, 62, by decide, by decide, by decide⟩
private theorem ex_0_892 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 892 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 13, 84, by decide, by decide, by decide⟩
private theorem ex_0_893 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 893 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 87, 58, by decide, by decide, by decide⟩
private theorem ex_0_894 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 894 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 14, 84, by decide, by decide, by decide⟩
private theorem ex_0_895 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 895 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 92, 54, by decide, by decide, by decide⟩
private theorem ex_0_896 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 896 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 104, 42, by decide, by decide, by decide⟩
private theorem ex_0_897 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 897 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 53, 76, by decide, by decide, by decide⟩
private theorem ex_0_898 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 898 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 47, 78, by decide, by decide, by decide⟩
private theorem ex_0_899 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 899 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 47, 78, by decide, by decide, by decide⟩
private theorem ex_0_900 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 900 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 31, 82, by decide, by decide, by decide⟩
private theorem ex_0_901 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 901 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 85, 60, by decide, by decide, by decide⟩
private theorem ex_0_902 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 902 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 18, 84, by decide, by decide, by decide⟩
private theorem ex_0_903 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 903 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 68, 70, by decide, by decide, by decide⟩
private theorem ex_0_904 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 904 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 19, 84, by decide, by decide, by decide⟩
private theorem ex_0_905 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 905 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 117, 20, by decide, by decide, by decide⟩
private theorem ex_0_906 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 906 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 117, 20, by decide, by decide, by decide⟩
private theorem ex_0_907 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 907 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 76, 66, by decide, by decide, by decide⟩
private theorem ex_0_908 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 908 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 33, 82, by decide, by decide, by decide⟩
private theorem ex_0_909 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 909 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 21, 84, by decide, by decide, by decide⟩
private theorem ex_0_910 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 910 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 49, 78, by decide, by decide, by decide⟩
private theorem ex_0_911 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 911 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 49, 78, by decide, by decide, by decide⟩
private theorem ex_0_912 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 912 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 120, 10, by decide, by decide, by decide⟩
private theorem ex_0_913 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 913 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 69, 70, by decide, by decide, by decide⟩
private theorem ex_0_914 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 914 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 111, 34, by decide, by decide, by decide⟩
private theorem ex_0_915 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 915 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 43, 80, by decide, by decide, by decide⟩
private theorem ex_0_916 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 916 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 43, 80, by decide, by decide, by decide⟩
private theorem ex_0_917 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 917 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 22, 84, by decide, by decide, by decide⟩
private theorem ex_0_918 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 918 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 110, 36, by decide, by decide, by decide⟩
private theorem ex_0_919 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 919 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 121, 6, by decide, by decide, by decide⟩
private theorem ex_0_920 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 920 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 66, 72, by decide, by decide, by decide⟩
private theorem ex_0_921 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 921 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 36, 82, by decide, by decide, by decide⟩
private theorem ex_0_922 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 922 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨19, 23, 84, by decide, by decide, by decide⟩
private theorem ex_0_923 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 923 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 36, 82, by decide, by decide, by decide⟩
private theorem ex_0_924 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 924 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 1, 86, by decide, by decide, by decide⟩
private theorem ex_0_925 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 925 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 101, 48, by decide, by decide, by decide⟩
private theorem ex_0_926 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 926 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 45, 80, by decide, by decide, by decide⟩
private theorem ex_0_927 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 927 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 7, 86, by decide, by decide, by decide⟩
private theorem ex_0_928 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 928 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 67, 72, by decide, by decide, by decide⟩
private theorem ex_0_929 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 929 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 9, 86, by decide, by decide, by decide⟩
private theorem ex_0_930 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 930 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 122, 0, by decide, by decide, by decide⟩
private theorem ex_0_931 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 931 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 52, 78, by decide, by decide, by decide⟩
private theorem ex_0_932 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 932 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 63, 74, by decide, by decide, by decide⟩
private theorem ex_0_933 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 933 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 12, 86, by decide, by decide, by decide⟩
private theorem ex_0_934 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 934 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 29, 84, by decide, by decide, by decide⟩
private theorem ex_0_935 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 935 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 39, 82, by decide, by decide, by decide⟩
private theorem ex_0_936 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 936 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 72, 70, by decide, by decide, by decide⟩
private theorem ex_0_937 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 937 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 100, 50, by decide, by decide, by decide⟩
private theorem ex_0_938 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 938 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 15, 86, by decide, by decide, by decide⟩
private theorem ex_0_939 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 939 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 59, 76, by decide, by decide, by decide⟩
private theorem ex_0_940 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 940 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 16, 86, by decide, by decide, by decide⟩
private theorem ex_0_941 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 941 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 47, 80, by decide, by decide, by decide⟩
private theorem ex_0_942 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 942 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 17, 86, by decide, by decide, by decide⟩
private theorem ex_0_943 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 943 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 17, 86, by decide, by decide, by decide⟩
private theorem ex_0_944 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 944 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 80, 66, by decide, by decide, by decide⟩
private theorem ex_0_945 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 945 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 41, 82, by decide, by decide, by decide⟩
private theorem ex_0_946 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 946 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 41, 82, by decide, by decide, by decide⟩
private theorem ex_0_947 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 947 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 123, 4, by decide, by decide, by decide⟩
private theorem ex_0_948 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 948 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 65, 74, by decide, by decide, by decide⟩
private theorem ex_0_949 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 949 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 55, 78, by decide, by decide, by decide⟩
private theorem ex_0_950 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 950 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 99, 52, by decide, by decide, by decide⟩
private theorem ex_0_951 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 951 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 99, 52, by decide, by decide, by decide⟩
private theorem ex_0_952 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 952 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 97, 54, by decide, by decide, by decide⟩
private theorem ex_0_953 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 953 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 87, 62, by decide, by decide, by decide⟩
private theorem ex_0_954 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 954 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 61, 76, by decide, by decide, by decide⟩
private theorem ex_0_955 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 955 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 121, 18, by decide, by decide, by decide⟩
private theorem ex_0_956 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 956 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 56, 78, by decide, by decide, by decide⟩
private theorem ex_0_957 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 957 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 23, 86, by decide, by decide, by decide⟩
private theorem ex_0_958 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 958 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 35, 84, by decide, by decide, by decide⟩
private theorem ex_0_959 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 959 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 35, 84, by decide, by decide, by decide⟩
private theorem ex_0_960 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 960 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 24, 86, by decide, by decide, by decide⟩
private theorem ex_0_961 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 961 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 44, 82, by decide, by decide, by decide⟩
private theorem ex_0_962 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 962 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 51, 80, by decide, by decide, by decide⟩
private theorem ex_0_963 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 963 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 25, 86, by decide, by decide, by decide⟩
private theorem ex_0_964 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 964 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 88, 62, by decide, by decide, by decide⟩
private theorem ex_0_965 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 965 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 124, 6, by decide, by decide, by decide⟩
private theorem ex_0_966 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 966 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 88, 62, by decide, by decide, by decide⟩
private theorem ex_0_967 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 967 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 37, 84, by decide, by decide, by decide⟩
private theorem ex_0_968 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 968 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 3, 88, by decide, by decide, by decide⟩
private theorem ex_0_969 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 969 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 5, 88, by decide, by decide, by decide⟩
private theorem ex_0_970 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 970 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 6, 88, by decide, by decide, by decide⟩
private theorem ex_0_971 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 971 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 79, 68, by decide, by decide, by decide⟩
private theorem ex_0_972 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 972 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 38, 84, by decide, by decide, by decide⟩
private theorem ex_0_973 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 973 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 28, 86, by decide, by decide, by decide⟩
private theorem ex_0_974 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 974 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 10, 88, by decide, by decide, by decide⟩
private theorem ex_0_975 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 975 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 11, 88, by decide, by decide, by decide⟩
private theorem ex_0_976 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 976 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 125, 0, by decide, by decide, by decide⟩
private theorem ex_0_977 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 977 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 123, 16, by decide, by decide, by decide⟩
private theorem ex_0_978 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 978 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 13, 88, by decide, by decide, by decide⟩
private theorem ex_0_979 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 979 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 13, 88, by decide, by decide, by decide⟩
private theorem ex_0_980 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 980 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 14, 88, by decide, by decide, by decide⟩
private theorem ex_0_981 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 981 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 59, 78, by decide, by decide, by decide⟩
private theorem ex_0_982 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 982 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 54, 80, by decide, by decide, by decide⟩
private theorem ex_0_983 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 983 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 117, 32, by decide, by decide, by decide⟩
private theorem ex_0_984 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 984 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 31, 86, by decide, by decide, by decide⟩
private theorem ex_0_985 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 985 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 60, 78, by decide, by decide, by decide⟩
private theorem ex_0_986 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 986 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 48, 82, by decide, by decide, by decide⟩
private theorem ex_0_987 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 987 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 60, 78, by decide, by decide, by decide⟩
private theorem ex_0_988 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 988 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 115, 36, by decide, by decide, by decide⟩
private theorem ex_0_989 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 989 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 100, 54, by decide, by decide, by decide⟩
private theorem ex_0_990 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 990 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 19, 88, by decide, by decide, by decide⟩
private theorem ex_0_991 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 991 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 19, 88, by decide, by decide, by decide⟩
private theorem ex_0_992 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 992 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 33, 86, by decide, by decide, by decide⟩
private theorem ex_0_993 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 993 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 108, 46, by decide, by decide, by decide⟩
private theorem ex_0_994 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 994 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 125, 12, by decide, by decide, by decide⟩
private theorem ex_0_995 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 995 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 21, 88, by decide, by decide, by decide⟩
private theorem ex_0_996 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 996 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 96, 58, by decide, by decide, by decide⟩
private theorem ex_0_997 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 997 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 43, 84, by decide, by decide, by decide⟩
private theorem ex_0_998 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 998 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 22, 88, by decide, by decide, by decide⟩
private theorem ex_0_999 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 999 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 71, 74, by decide, by decide, by decide⟩
private theorem ex_0_1000 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 1000 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 126, 8, by decide, by decide, by decide⟩
private theorem ex_0_1001 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 1001 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 105, 50, by decide, by decide, by decide⟩
private theorem ex_0_1002 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 1002 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 67, 76, by decide, by decide, by decide⟩
private theorem ex_0_1003 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 1003 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 107, 48, by decide, by decide, by decide⟩
private theorem ex_0_1004 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 1004 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 99, 56, by decide, by decide, by decide⟩
private theorem ex_0_1005 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 1005 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 36, 86, by decide, by decide, by decide⟩

private theorem blk_0_856_880 (b : ℕ) (hlo : 856 ≤ b) (hhi : b ≤ 880) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_856
  · exact ex_0_857
  · exact ex_0_858
  · exact ex_0_859
  · exact ex_0_860
  · exact ex_0_861
  · exact ex_0_862
  · exact ex_0_863
  · exact ex_0_864
  · exact ex_0_865
  · exact ex_0_866
  · exact ex_0_867
  · exact ex_0_868
  · exact ex_0_869
  · exact ex_0_870
  · exact ex_0_871
  · exact ex_0_872
  · exact ex_0_873
  · exact ex_0_874
  · exact ex_0_875
  · exact ex_0_876
  · exact ex_0_877
  · exact ex_0_878
  · exact ex_0_879
  · exact ex_0_880
private theorem blk_0_881_905 (b : ℕ) (hlo : 881 ≤ b) (hhi : b ≤ 905) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_881
  · exact ex_0_882
  · exact ex_0_883
  · exact ex_0_884
  · exact ex_0_885
  · exact ex_0_886
  · exact ex_0_887
  · exact ex_0_888
  · exact ex_0_889
  · exact ex_0_890
  · exact ex_0_891
  · exact ex_0_892
  · exact ex_0_893
  · exact ex_0_894
  · exact ex_0_895
  · exact ex_0_896
  · exact ex_0_897
  · exact ex_0_898
  · exact ex_0_899
  · exact ex_0_900
  · exact ex_0_901
  · exact ex_0_902
  · exact ex_0_903
  · exact ex_0_904
  · exact ex_0_905
private theorem blk_0_906_930 (b : ℕ) (hlo : 906 ≤ b) (hhi : b ≤ 930) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_906
  · exact ex_0_907
  · exact ex_0_908
  · exact ex_0_909
  · exact ex_0_910
  · exact ex_0_911
  · exact ex_0_912
  · exact ex_0_913
  · exact ex_0_914
  · exact ex_0_915
  · exact ex_0_916
  · exact ex_0_917
  · exact ex_0_918
  · exact ex_0_919
  · exact ex_0_920
  · exact ex_0_921
  · exact ex_0_922
  · exact ex_0_923
  · exact ex_0_924
  · exact ex_0_925
  · exact ex_0_926
  · exact ex_0_927
  · exact ex_0_928
  · exact ex_0_929
  · exact ex_0_930
private theorem blk_0_931_955 (b : ℕ) (hlo : 931 ≤ b) (hhi : b ≤ 955) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_931
  · exact ex_0_932
  · exact ex_0_933
  · exact ex_0_934
  · exact ex_0_935
  · exact ex_0_936
  · exact ex_0_937
  · exact ex_0_938
  · exact ex_0_939
  · exact ex_0_940
  · exact ex_0_941
  · exact ex_0_942
  · exact ex_0_943
  · exact ex_0_944
  · exact ex_0_945
  · exact ex_0_946
  · exact ex_0_947
  · exact ex_0_948
  · exact ex_0_949
  · exact ex_0_950
  · exact ex_0_951
  · exact ex_0_952
  · exact ex_0_953
  · exact ex_0_954
  · exact ex_0_955
private theorem blk_0_956_980 (b : ℕ) (hlo : 956 ≤ b) (hhi : b ≤ 980) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_956
  · exact ex_0_957
  · exact ex_0_958
  · exact ex_0_959
  · exact ex_0_960
  · exact ex_0_961
  · exact ex_0_962
  · exact ex_0_963
  · exact ex_0_964
  · exact ex_0_965
  · exact ex_0_966
  · exact ex_0_967
  · exact ex_0_968
  · exact ex_0_969
  · exact ex_0_970
  · exact ex_0_971
  · exact ex_0_972
  · exact ex_0_973
  · exact ex_0_974
  · exact ex_0_975
  · exact ex_0_976
  · exact ex_0_977
  · exact ex_0_978
  · exact ex_0_979
  · exact ex_0_980
private theorem blk_0_981_1005 (b : ℕ) (hlo : 981 ≤ b) (hhi : b ≤ 1005) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_981
  · exact ex_0_982
  · exact ex_0_983
  · exact ex_0_984
  · exact ex_0_985
  · exact ex_0_986
  · exact ex_0_987
  · exact ex_0_988
  · exact ex_0_989
  · exact ex_0_990
  · exact ex_0_991
  · exact ex_0_992
  · exact ex_0_993
  · exact ex_0_994
  · exact ex_0_995
  · exact ex_0_996
  · exact ex_0_997
  · exact ex_0_998
  · exact ex_0_999
  · exact ex_0_1000
  · exact ex_0_1001
  · exact ex_0_1002
  · exact ex_0_1003
  · exact ex_0_1004
  · exact ex_0_1005

private theorem rng_0 (b : ℕ) (hlo : 856 ≤ b) (hN : b ≤ 1005) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  rcases Nat.lt_or_ge b 881 with h881 | h881
  · exact blk_0_856_880 b hlo (Nat.lt_succ_iff.mp h881)
  rcases Nat.lt_or_ge b 906 with h906 | h906
  · exact blk_0_881_905 b h881 (Nat.lt_succ_iff.mp h906)
  rcases Nat.lt_or_ge b 931 with h931 | h931
  · exact blk_0_906_930 b h906 (Nat.lt_succ_iff.mp h931)
  rcases Nat.lt_or_ge b 956 with h956 | h956
  · exact blk_0_931_955 b h931 (Nat.lt_succ_iff.mp h956)
  rcases Nat.lt_or_ge b 981 with h981 | h981
  · exact blk_0_956_980 b h956 (Nat.lt_succ_iff.mp h981)
  exact blk_0_981_1005 b h981 hN

private theorem ex_1_856 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 856 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 118, 143, by decide, by decide, by decide⟩
private theorem ex_1_857 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 857 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 108, 147, by decide, by decide, by decide⟩
private theorem ex_1_858 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 858 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 136, 135, by decide, by decide, by decide⟩
private theorem ex_1_859 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 859 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 234, 7, by decide, by decide, by decide⟩
private theorem ex_1_860 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 860 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 230, 33, by decide, by decide, by decide⟩
private theorem ex_1_861 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 861 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 124, 141, by decide, by decide, by decide⟩
private theorem ex_1_862 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 862 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 58, 161, by decide, by decide, by decide⟩
private theorem ex_1_863 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 863 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 68, 159, by decide, by decide, by decide⟩
private theorem ex_1_864 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 864 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 222, 55, by decide, by decide, by decide⟩
private theorem ex_1_865 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 865 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 204, 83, by decide, by decide, by decide⟩
private theorem ex_1_866 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 866 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 70, 159, by decide, by decide, by decide⟩
private theorem ex_1_867 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 867 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 162, 121, by decide, by decide, by decide⟩
private theorem ex_1_868 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 868 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 156, 125, by decide, by decide, by decide⟩
private theorem ex_1_869 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 869 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 94, 153, by decide, by decide, by decide⟩
private theorem ex_1_870 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 870 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 196, 93, by decide, by decide, by decide⟩
private theorem ex_1_871 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 871 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 2, 167, by decide, by decide, by decide⟩
private theorem ex_1_872 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 872 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 8, 167, by decide, by decide, by decide⟩
private theorem ex_1_873 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 873 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 184, 105, by decide, by decide, by decide⟩
private theorem ex_1_874 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 874 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 14, 167, by decide, by decide, by decide⟩
private theorem ex_1_875 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 875 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 74, 159, by decide, by decide, by decide⟩
private theorem ex_1_876 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 876 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 18, 167, by decide, by decide, by decide⟩
private theorem ex_1_877 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 877 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 180, 109, by decide, by decide, by decide⟩
private theorem ex_1_878 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 878 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 148, 131, by decide, by decide, by decide⟩
private theorem ex_1_879 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 879 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 22, 167, by decide, by decide, by decide⟩
private theorem ex_1_880 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 880 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 24, 167, by decide, by decide, by decide⟩
private theorem ex_1_881 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 881 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 98, 153, by decide, by decide, by decide⟩
private theorem ex_1_882 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 882 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 26, 167, by decide, by decide, by decide⟩
private theorem ex_1_883 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 883 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 168, 119, by decide, by decide, by decide⟩
private theorem ex_1_884 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 884 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 142, 135, by decide, by decide, by decide⟩
private theorem ex_1_885 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 885 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 30, 167, by decide, by decide, by decide⟩
private theorem ex_1_886 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 886 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 70, 161, by decide, by decide, by decide⟩
private theorem ex_1_887 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 887 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 238, 9, by decide, by decide, by decide⟩
private theorem ex_1_888 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 888 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 232, 39, by decide, by decide, by decide⟩
private theorem ex_1_889 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 889 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 34, 167, by decide, by decide, by decide⟩
private theorem ex_1_890 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 890 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 154, 129, by decide, by decide, by decide⟩
private theorem ex_1_891 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 891 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨28, 32, 167, by decide, by decide, by decide⟩
private theorem ex_1_892 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 892 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 2, 169, by decide, by decide, by decide⟩
private theorem ex_1_893 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 893 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 8, 169, by decide, by decide, by decide⟩
private theorem ex_1_894 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 894 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 198, 95, by decide, by decide, by decide⟩
private theorem ex_1_895 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 895 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 14, 169, by decide, by decide, by decide⟩
private theorem ex_1_896 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 896 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 16, 169, by decide, by decide, by decide⟩
private theorem ex_1_897 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 897 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 18, 169, by decide, by decide, by decide⟩
private theorem ex_1_898 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 898 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 168, 121, by decide, by decide, by decide⟩
private theorem ex_1_899 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 899 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 206, 87, by decide, by decide, by decide⟩
private theorem ex_1_900 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 900 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 104, 153, by decide, by decide, by decide⟩
private theorem ex_1_901 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 901 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 110, 151, by decide, by decide, by decide⟩
private theorem ex_1_902 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 902 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 146, 135, by decide, by decide, by decide⟩
private theorem ex_1_903 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 903 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 26, 169, by decide, by decide, by decide⟩
private theorem ex_1_904 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 904 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 46, 167, by decide, by decide, by decide⟩
private theorem ex_1_905 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 905 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 86, 159, by decide, by decide, by decide⟩
private theorem ex_1_906 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 906 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 30, 169, by decide, by decide, by decide⟩
private theorem ex_1_907 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 907 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 48, 167, by decide, by decide, by decide⟩
private theorem ex_1_908 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 908 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 190, 105, by decide, by decide, by decide⟩
private theorem ex_1_909 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 909 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 170, 121, by decide, by decide, by decide⟩
private theorem ex_1_910 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 910 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 34, 169, by decide, by decide, by decide⟩
private theorem ex_1_911 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 911 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 136, 141, by decide, by decide, by decide⟩
private theorem ex_1_912 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 912 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 208, 87, by decide, by decide, by decide⟩
private theorem ex_1_913 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 913 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨40, 180, 113, by decide, by decide, by decide⟩
private theorem ex_1_914 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 914 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 162, 127, by decide, by decide, by decide⟩
private theorem ex_1_915 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 915 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 114, 151, by decide, by decide, by decide⟩
private theorem ex_1_916 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 916 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 90, 159, by decide, by decide, by decide⟩
private theorem ex_1_917 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 917 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 242, 9, by decide, by decide, by decide⟩
private theorem ex_1_918 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 918 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨40, 136, 141, by decide, by decide, by decide⟩
private theorem ex_1_919 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 919 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 134, 143, by decide, by decide, by decide⟩
private theorem ex_1_920 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 920 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 110, 153, by decide, by decide, by decide⟩
private theorem ex_1_921 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 921 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 130, 145, by decide, by decide, by decide⟩
private theorem ex_1_922 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 922 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 226, 63, by decide, by decide, by decide⟩
private theorem ex_1_923 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 923 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 188, 109, by decide, by decide, by decide⟩
private theorem ex_1_924 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 924 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 234, 47, by decide, by decide, by decide⟩
private theorem ex_1_925 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 925 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 46, 169, by decide, by decide, by decide⟩
private theorem ex_1_926 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 926 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 100, 157, by decide, by decide, by decide⟩
private theorem ex_1_927 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 927 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 222, 71, by decide, by decide, by decide⟩
private theorem ex_1_928 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 928 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 48, 169, by decide, by decide, by decide⟩
private theorem ex_1_929 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 929 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨52, 124, 147, by decide, by decide, by decide⟩
private theorem ex_1_930 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 930 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 174, 121, by decide, by decide, by decide⟩
private theorem ex_1_931 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 931 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 50, 169, by decide, by decide, by decide⟩
private theorem ex_1_932 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 932 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 194, 105, by decide, by decide, by decide⟩
private theorem ex_1_933 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 933 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 236, 45, by decide, by decide, by decide⟩
private theorem ex_1_934 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 934 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 114, 153, by decide, by decide, by decide⟩
private theorem ex_1_935 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 935 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 4, 173, by decide, by decide, by decide⟩
private theorem ex_1_936 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 936 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 90, 161, by decide, by decide, by decide⟩
private theorem ex_1_937 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 937 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 134, 145, by decide, by decide, by decide⟩
private theorem ex_1_938 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 938 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 54, 169, by decide, by decide, by decide⟩
private theorem ex_1_939 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 939 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 66, 167, by decide, by decide, by decide⟩
private theorem ex_1_940 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 940 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 84, 163, by decide, by decide, by decide⟩
private theorem ex_1_941 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 941 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 20, 173, by decide, by decide, by decide⟩
private theorem ex_1_942 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 942 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 232, 57, by decide, by decide, by decide⟩
private theorem ex_1_943 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 943 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 92, 161, by decide, by decide, by decide⟩
private theorem ex_1_944 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 944 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 198, 103, by decide, by decide, by decide⟩
private theorem ex_1_945 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 945 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 246, 1, by decide, by decide, by decide⟩
private theorem ex_1_946 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 946 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 140, 143, by decide, by decide, by decide⟩
private theorem ex_1_947 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 947 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 218, 81, by decide, by decide, by decide⟩
private theorem ex_1_948 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 948 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 70, 167, by decide, by decide, by decide⟩
private theorem ex_1_949 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 949 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 118, 153, by decide, by decide, by decide⟩
private theorem ex_1_950 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 950 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 166, 129, by decide, by decide, by decide⟩
private theorem ex_1_951 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 951 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 236, 51, by decide, by decide, by decide⟩
private theorem ex_1_952 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 952 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 62, 169, by decide, by decide, by decide⟩
private theorem ex_1_953 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 953 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨34, 218, 81, by decide, by decide, by decide⟩
private theorem ex_1_954 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 954 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 138, 145, by decide, by decide, by decide⟩
private theorem ex_1_955 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 955 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 170, 127, by decide, by decide, by decide⟩
private theorem ex_1_956 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 956 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 64, 169, by decide, by decide, by decide⟩
private theorem ex_1_957 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 957 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 6, 175, by decide, by decide, by decide⟩
private theorem ex_1_958 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 958 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 10, 175, by decide, by decide, by decide⟩
private theorem ex_1_959 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 959 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 158, 135, by decide, by decide, by decide⟩
private theorem ex_1_960 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 960 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 66, 169, by decide, by decide, by decide⟩
private theorem ex_1_961 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 961 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 40, 173, by decide, by decide, by decide⟩
private theorem ex_1_962 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 962 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 242, 39, by decide, by decide, by decide⟩
private theorem ex_1_963 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 963 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 148, 141, by decide, by decide, by decide⟩
private theorem ex_1_964 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 964 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 22, 175, by decide, by decide, by decide⟩
private theorem ex_1_965 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 965 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 106, 159, by decide, by decide, by decide⟩
private theorem ex_1_966 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 966 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 78, 167, by decide, by decide, by decide⟩
private theorem ex_1_967 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 967 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 26, 175, by decide, by decide, by decide⟩
private theorem ex_1_968 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 968 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 128, 151, by decide, by decide, by decide⟩
private theorem ex_1_969 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 969 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 160, 135, by decide, by decide, by decide⟩
private theorem ex_1_970 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 970 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 28, 175, by decide, by decide, by decide⟩
private theorem ex_1_971 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 971 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 170, 129, by decide, by decide, by decide⟩
private theorem ex_1_972 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 972 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 102, 161, by decide, by decide, by decide⟩
private theorem ex_1_973 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 973 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 72, 169, by decide, by decide, by decide⟩
private theorem ex_1_974 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 974 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 142, 145, by decide, by decide, by decide⟩
private theorem ex_1_975 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 975 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 246, 31, by decide, by decide, by decide⟩
private theorem ex_1_976 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 976 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 82, 167, by decide, by decide, by decide⟩
private theorem ex_1_977 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 977 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 52, 173, by decide, by decide, by decide⟩
private theorem ex_1_978 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 978 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 74, 169, by decide, by decide, by decide⟩
private theorem ex_1_979 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 979 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 6, 177, by decide, by decide, by decide⟩
private theorem ex_1_980 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 980 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 10, 177, by decide, by decide, by decide⟩
private theorem ex_1_981 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 981 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 140, 147, by decide, by decide, by decide⟩
private theorem ex_1_982 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 982 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 14, 177, by decide, by decide, by decide⟩
private theorem ex_1_983 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 983 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 250, 15, by decide, by decide, by decide⟩
private theorem ex_1_984 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 984 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 42, 175, by decide, by decide, by decide⟩
private theorem ex_1_985 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 985 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 106, 161, by decide, by decide, by decide⟩
private theorem ex_1_986 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 986 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 22, 177, by decide, by decide, by decide⟩
private theorem ex_1_987 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 987 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 78, 169, by decide, by decide, by decide⟩
private theorem ex_1_988 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 988 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 44, 175, by decide, by decide, by decide⟩
private theorem ex_1_989 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 989 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 26, 177, by decide, by decide, by decide⟩
private theorem ex_1_990 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 990 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 150, 143, by decide, by decide, by decide⟩
private theorem ex_1_991 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 991 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 60, 173, by decide, by decide, by decide⟩
private theorem ex_1_992 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 992 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 80, 169, by decide, by decide, by decide⟩
private theorem ex_1_993 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 993 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 244, 45, by decide, by decide, by decide⟩
private theorem ex_1_994 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 994 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 206, 103, by decide, by decide, by decide⟩
private theorem ex_1_995 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 995 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 130, 153, by decide, by decide, by decide⟩
private theorem ex_1_996 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 996 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 162, 137, by decide, by decide, by decide⟩
private theorem ex_1_997 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 997 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 82, 169, by decide, by decide, by decide⟩
private theorem ex_1_998 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 998 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 172, 131, by decide, by decide, by decide⟩
private theorem ex_1_999 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 999 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 110, 161, by decide, by decide, by decide⟩
private theorem ex_1_1000 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 1000 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 166, 135, by decide, by decide, by decide⟩
private theorem ex_1_1001 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 1001 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 38, 177, by decide, by decide, by decide⟩
private theorem ex_1_1002 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 1002 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 54, 175, by decide, by decide, by decide⟩
private theorem ex_1_1003 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 1003 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 12, 179, by decide, by decide, by decide⟩
private theorem ex_1_1004 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 1004 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨40, 200, 109, by decide, by decide, by decide⟩
private theorem ex_1_1005 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 1005 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 226, 81, by decide, by decide, by decide⟩

private theorem blk_1_856_880 (b : ℕ) (hlo : 856 ≤ b) (hhi : b ≤ 880) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_856
  · exact ex_1_857
  · exact ex_1_858
  · exact ex_1_859
  · exact ex_1_860
  · exact ex_1_861
  · exact ex_1_862
  · exact ex_1_863
  · exact ex_1_864
  · exact ex_1_865
  · exact ex_1_866
  · exact ex_1_867
  · exact ex_1_868
  · exact ex_1_869
  · exact ex_1_870
  · exact ex_1_871
  · exact ex_1_872
  · exact ex_1_873
  · exact ex_1_874
  · exact ex_1_875
  · exact ex_1_876
  · exact ex_1_877
  · exact ex_1_878
  · exact ex_1_879
  · exact ex_1_880
private theorem blk_1_881_905 (b : ℕ) (hlo : 881 ≤ b) (hhi : b ≤ 905) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_881
  · exact ex_1_882
  · exact ex_1_883
  · exact ex_1_884
  · exact ex_1_885
  · exact ex_1_886
  · exact ex_1_887
  · exact ex_1_888
  · exact ex_1_889
  · exact ex_1_890
  · exact ex_1_891
  · exact ex_1_892
  · exact ex_1_893
  · exact ex_1_894
  · exact ex_1_895
  · exact ex_1_896
  · exact ex_1_897
  · exact ex_1_898
  · exact ex_1_899
  · exact ex_1_900
  · exact ex_1_901
  · exact ex_1_902
  · exact ex_1_903
  · exact ex_1_904
  · exact ex_1_905
private theorem blk_1_906_930 (b : ℕ) (hlo : 906 ≤ b) (hhi : b ≤ 930) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_906
  · exact ex_1_907
  · exact ex_1_908
  · exact ex_1_909
  · exact ex_1_910
  · exact ex_1_911
  · exact ex_1_912
  · exact ex_1_913
  · exact ex_1_914
  · exact ex_1_915
  · exact ex_1_916
  · exact ex_1_917
  · exact ex_1_918
  · exact ex_1_919
  · exact ex_1_920
  · exact ex_1_921
  · exact ex_1_922
  · exact ex_1_923
  · exact ex_1_924
  · exact ex_1_925
  · exact ex_1_926
  · exact ex_1_927
  · exact ex_1_928
  · exact ex_1_929
  · exact ex_1_930
private theorem blk_1_931_955 (b : ℕ) (hlo : 931 ≤ b) (hhi : b ≤ 955) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_931
  · exact ex_1_932
  · exact ex_1_933
  · exact ex_1_934
  · exact ex_1_935
  · exact ex_1_936
  · exact ex_1_937
  · exact ex_1_938
  · exact ex_1_939
  · exact ex_1_940
  · exact ex_1_941
  · exact ex_1_942
  · exact ex_1_943
  · exact ex_1_944
  · exact ex_1_945
  · exact ex_1_946
  · exact ex_1_947
  · exact ex_1_948
  · exact ex_1_949
  · exact ex_1_950
  · exact ex_1_951
  · exact ex_1_952
  · exact ex_1_953
  · exact ex_1_954
  · exact ex_1_955
private theorem blk_1_956_980 (b : ℕ) (hlo : 956 ≤ b) (hhi : b ≤ 980) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_956
  · exact ex_1_957
  · exact ex_1_958
  · exact ex_1_959
  · exact ex_1_960
  · exact ex_1_961
  · exact ex_1_962
  · exact ex_1_963
  · exact ex_1_964
  · exact ex_1_965
  · exact ex_1_966
  · exact ex_1_967
  · exact ex_1_968
  · exact ex_1_969
  · exact ex_1_970
  · exact ex_1_971
  · exact ex_1_972
  · exact ex_1_973
  · exact ex_1_974
  · exact ex_1_975
  · exact ex_1_976
  · exact ex_1_977
  · exact ex_1_978
  · exact ex_1_979
  · exact ex_1_980
private theorem blk_1_981_1005 (b : ℕ) (hlo : 981 ≤ b) (hhi : b ≤ 1005) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_981
  · exact ex_1_982
  · exact ex_1_983
  · exact ex_1_984
  · exact ex_1_985
  · exact ex_1_986
  · exact ex_1_987
  · exact ex_1_988
  · exact ex_1_989
  · exact ex_1_990
  · exact ex_1_991
  · exact ex_1_992
  · exact ex_1_993
  · exact ex_1_994
  · exact ex_1_995
  · exact ex_1_996
  · exact ex_1_997
  · exact ex_1_998
  · exact ex_1_999
  · exact ex_1_1000
  · exact ex_1_1001
  · exact ex_1_1002
  · exact ex_1_1003
  · exact ex_1_1004
  · exact ex_1_1005

private theorem rng_1 (b : ℕ) (hlo : 856 ≤ b) (hN : b ≤ 1005) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  rcases Nat.lt_or_ge b 881 with h881 | h881
  · exact blk_1_856_880 b hlo (Nat.lt_succ_iff.mp h881)
  rcases Nat.lt_or_ge b 906 with h906 | h906
  · exact blk_1_881_905 b h881 (Nat.lt_succ_iff.mp h906)
  rcases Nat.lt_or_ge b 931 with h931 | h931
  · exact blk_1_906_930 b h906 (Nat.lt_succ_iff.mp h931)
  rcases Nat.lt_or_ge b 956 with h956 | h956
  · exact blk_1_931_955 b h931 (Nat.lt_succ_iff.mp h956)
  rcases Nat.lt_or_ge b 981 with h981 | h981
  · exact blk_1_956_980 b h956 (Nat.lt_succ_iff.mp h981)
  exact blk_1_981_1005 b h981 hN

private theorem ex_2_856 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 856 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 24, 81, by decide, by decide, by decide⟩
private theorem ex_2_857 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 857 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 90, 53, by decide, by decide, by decide⟩
private theorem ex_2_858 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 858 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 76, 63, by decide, by decide, by decide⟩
private theorem ex_2_859 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 859 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 50, 75, by decide, by decide, by decide⟩
private theorem ex_2_860 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 860 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 102, 41, by decide, by decide, by decide⟩
private theorem ex_2_861 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 861 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 2, 83, by decide, by decide, by decide⟩
private theorem ex_2_862 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 862 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 26, 81, by decide, by decide, by decide⟩
private theorem ex_2_863 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 863 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 6, 83, by decide, by decide, by decide⟩
private theorem ex_2_864 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 864 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 102, 41, by decide, by decide, by decide⟩
private theorem ex_2_865 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 865 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 8, 83, by decide, by decide, by decide⟩
private theorem ex_2_866 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 866 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 104, 39, by decide, by decide, by decide⟩
private theorem ex_2_867 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 867 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 10, 83, by decide, by decide, by decide⟩
private theorem ex_2_868 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 868 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 86, 57, by decide, by decide, by decide⟩
private theorem ex_2_869 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 869 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 28, 81, by decide, by decide, by decide⟩
private theorem ex_2_870 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 870 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 38, 79, by decide, by decide, by decide⟩
private theorem ex_2_871 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 871 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 118, 3, by decide, by decide, by decide⟩
private theorem ex_2_872 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 872 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 52, 75, by decide, by decide, by decide⟩
private theorem ex_2_873 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 873 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 14, 83, by decide, by decide, by decide⟩
private theorem ex_2_874 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 874 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 38, 79, by decide, by decide, by decide⟩
private theorem ex_2_875 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 875 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 112, 27, by decide, by decide, by decide⟩
private theorem ex_2_876 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 876 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 30, 81, by decide, by decide, by decide⟩
private theorem ex_2_877 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 877 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 94, 51, by decide, by decide, by decide⟩
private theorem ex_2_878 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 878 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 114, 23, by decide, by decide, by decide⟩
private theorem ex_2_879 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 879 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 100, 45, by decide, by decide, by decide⟩
private theorem ex_2_880 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 880 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 118, 9, by decide, by decide, by decide⟩
private theorem ex_2_881 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 881 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 18, 83, by decide, by decide, by decide⟩
private theorem ex_2_882 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 882 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 108, 35, by decide, by decide, by decide⟩
private theorem ex_2_883 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 883 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 108, 35, by decide, by decide, by decide⟩
private theorem ex_2_884 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 884 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 90, 55, by decide, by decide, by decide⟩
private theorem ex_2_885 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 885 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 54, 75, by decide, by decide, by decide⟩
private theorem ex_2_886 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 886 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 20, 83, by decide, by decide, by decide⟩
private theorem ex_2_887 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 887 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 20, 83, by decide, by decide, by decide⟩
private theorem ex_2_888 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 888 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 90, 55, by decide, by decide, by decide⟩
private theorem ex_2_889 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 889 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 76, 65, by decide, by decide, by decide⟩
private theorem ex_2_890 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 890 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 42, 79, by decide, by decide, by decide⟩
private theorem ex_2_891 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 891 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 22, 83, by decide, by decide, by decide⟩
private theorem ex_2_892 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 892 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 34, 81, by decide, by decide, by decide⟩
private theorem ex_2_893 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 893 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨20, 48, 77, by decide, by decide, by decide⟩
private theorem ex_2_894 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 894 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 42, 79, by decide, by decide, by decide⟩
private theorem ex_2_895 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 895 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 22, 83, by decide, by decide, by decide⟩
private theorem ex_2_896 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 896 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 80, 63, by decide, by decide, by decide⟩
private theorem ex_2_897 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 897 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 50, 77, by decide, by decide, by decide⟩
private theorem ex_2_898 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 898 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 118, 15, by decide, by decide, by decide⟩
private theorem ex_2_899 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 899 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 56, 75, by decide, by decide, by decide⟩
private theorem ex_2_900 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 900 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 98, 49, by decide, by decide, by decide⟩
private theorem ex_2_901 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 901 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 70, 69, by decide, by decide, by decide⟩
private theorem ex_2_902 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 902 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 66, 71, by decide, by decide, by decide⟩
private theorem ex_2_903 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 903 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 2, 85, by decide, by decide, by decide⟩
private theorem ex_2_904 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 904 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 4, 85, by decide, by decide, by decide⟩
private theorem ex_2_905 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 905 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 6, 85, by decide, by decide, by decide⟩
private theorem ex_2_906 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 906 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 62, 73, by decide, by decide, by decide⟩
private theorem ex_2_907 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 907 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 8, 85, by decide, by decide, by decide⟩
private theorem ex_2_908 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 908 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 78, 65, by decide, by decide, by decide⟩
private theorem ex_2_909 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 909 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 10, 85, by decide, by decide, by decide⟩
private theorem ex_2_910 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 910 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 38, 81, by decide, by decide, by decide⟩
private theorem ex_2_911 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 911 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 28, 83, by decide, by decide, by decide⟩
private theorem ex_2_912 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 912 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 46, 79, by decide, by decide, by decide⟩
private theorem ex_2_913 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 913 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 58, 75, by decide, by decide, by decide⟩
private theorem ex_2_914 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 914 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 38, 81, by decide, by decide, by decide⟩
private theorem ex_2_915 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 915 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 14, 85, by decide, by decide, by decide⟩
private theorem ex_2_916 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 916 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 82, 63, by decide, by decide, by decide⟩
private theorem ex_2_917 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 917 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 30, 83, by decide, by decide, by decide⟩
private theorem ex_2_918 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 918 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨20, 28, 83, by decide, by decide, by decide⟩
private theorem ex_2_919 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 919 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 16, 85, by decide, by decide, by decide⟩
private theorem ex_2_920 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 920 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 40, 81, by decide, by decide, by decide⟩
private theorem ex_2_921 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 921 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 120, 13, by decide, by decide, by decide⟩
private theorem ex_2_922 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 922 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 64, 73, by decide, by decide, by decide⟩
private theorem ex_2_923 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 923 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 18, 85, by decide, by decide, by decide⟩
private theorem ex_2_924 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 924 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 48, 79, by decide, by decide, by decide⟩
private theorem ex_2_925 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 925 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 98, 51, by decide, by decide, by decide⟩
private theorem ex_2_926 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 926 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 102, 47, by decide, by decide, by decide⟩
private theorem ex_2_927 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 927 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 86, 61, by decide, by decide, by decide⟩
private theorem ex_2_928 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 928 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 20, 85, by decide, by decide, by decide⟩
private theorem ex_2_929 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 929 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 104, 45, by decide, by decide, by decide⟩
private theorem ex_2_930 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 930 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 42, 81, by decide, by decide, by decide⟩
private theorem ex_2_931 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 931 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 122, 3, by decide, by decide, by decide⟩
private theorem ex_2_932 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 932 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 114, 31, by decide, by decide, by decide⟩
private theorem ex_2_933 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 933 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 22, 85, by decide, by decide, by decide⟩
private theorem ex_2_934 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 934 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 42, 81, by decide, by decide, by decide⟩
private theorem ex_2_935 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 935 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 92, 57, by decide, by decide, by decide⟩
private theorem ex_2_936 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 936 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 50, 79, by decide, by decide, by decide⟩
private theorem ex_2_937 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 937 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 74, 69, by decide, by decide, by decide⟩
private theorem ex_2_938 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 938 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 66, 73, by decide, by decide, by decide⟩
private theorem ex_2_939 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 939 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 24, 85, by decide, by decide, by decide⟩
private theorem ex_2_940 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 940 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 122, 9, by decide, by decide, by decide⟩
private theorem ex_2_941 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 941 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 78, 67, by decide, by decide, by decide⟩
private theorem ex_2_942 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 942 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 36, 83, by decide, by decide, by decide⟩
private theorem ex_2_943 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 943 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 62, 75, by decide, by decide, by decide⟩
private theorem ex_2_944 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 944 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 122, 9, by decide, by decide, by decide⟩
private theorem ex_2_945 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 945 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 26, 85, by decide, by decide, by decide⟩
private theorem ex_2_946 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 946 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 2, 87, by decide, by decide, by decide⟩
private theorem ex_2_947 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 947 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 4, 87, by decide, by decide, by decide⟩
private theorem ex_2_948 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 948 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 6, 87, by decide, by decide, by decide⟩
private theorem ex_2_949 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 949 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 52, 79, by decide, by decide, by decide⟩
private theorem ex_2_950 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 950 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 102, 49, by decide, by decide, by decide⟩
private theorem ex_2_951 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 951 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 38, 83, by decide, by decide, by decide⟩
private theorem ex_2_952 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 952 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 10, 87, by decide, by decide, by decide⟩
private theorem ex_2_953 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 953 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 28, 85, by decide, by decide, by decide⟩
private theorem ex_2_954 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 954 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 72, 71, by decide, by decide, by decide⟩
private theorem ex_2_955 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 955 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 106, 45, by decide, by decide, by decide⟩
private theorem ex_2_956 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 956 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 76, 69, by decide, by decide, by decide⟩
private theorem ex_2_957 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 957 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 76, 69, by decide, by decide, by decide⟩
private theorem ex_2_958 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 958 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 14, 87, by decide, by decide, by decide⟩
private theorem ex_2_959 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 959 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 30, 85, by decide, by decide, by decide⟩
private theorem ex_2_960 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 960 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 108, 43, by decide, by decide, by decide⟩
private theorem ex_2_961 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 961 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 118, 27, by decide, by decide, by decide⟩
private theorem ex_2_962 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 962 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 54, 79, by decide, by decide, by decide⟩
private theorem ex_2_963 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 963 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 16, 87, by decide, by decide, by decide⟩
private theorem ex_2_964 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 964 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 48, 81, by decide, by decide, by decide⟩
private theorem ex_2_965 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 965 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 114, 35, by decide, by decide, by decide⟩
private theorem ex_2_966 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 966 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 18, 87, by decide, by decide, by decide⟩
private theorem ex_2_967 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 967 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 32, 85, by decide, by decide, by decide⟩
private theorem ex_2_968 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 968 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 32, 85, by decide, by decide, by decide⟩
private theorem ex_2_969 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 969 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 84, 65, by decide, by decide, by decide⟩
private theorem ex_2_970 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 970 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 84, 65, by decide, by decide, by decide⟩
private theorem ex_2_971 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 971 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 42, 83, by decide, by decide, by decide⟩
private theorem ex_2_972 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 972 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 70, 73, by decide, by decide, by decide⟩
private theorem ex_2_973 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 973 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨26, 30, 85, by decide, by decide, by decide⟩
private theorem ex_2_974 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 974 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 112, 39, by decide, by decide, by decide⟩
private theorem ex_2_975 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 975 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 34, 85, by decide, by decide, by decide⟩
private theorem ex_2_976 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 976 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 22, 87, by decide, by decide, by decide⟩
private theorem ex_2_977 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 977 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 116, 33, by decide, by decide, by decide⟩
private theorem ex_2_978 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 978 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 98, 55, by decide, by decide, by decide⟩
private theorem ex_2_979 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 979 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 120, 25, by decide, by decide, by decide⟩
private theorem ex_2_980 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 980 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 88, 63, by decide, by decide, by decide⟩
private theorem ex_2_981 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 981 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 62, 77, by decide, by decide, by decide⟩
private theorem ex_2_982 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 982 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 24, 87, by decide, by decide, by decide⟩
private theorem ex_2_983 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 983 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 114, 37, by decide, by decide, by decide⟩
private theorem ex_2_984 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 984 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 36, 85, by decide, by decide, by decide⟩
private theorem ex_2_985 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 985 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 122, 21, by decide, by decide, by decide⟩
private theorem ex_2_986 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 986 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨20, 120, 25, by decide, by decide, by decide⟩
private theorem ex_2_987 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 987 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 94, 59, by decide, by decide, by decide⟩
private theorem ex_2_988 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 988 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 26, 87, by decide, by decide, by decide⟩
private theorem ex_2_989 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 989 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 52, 81, by decide, by decide, by decide⟩
private theorem ex_2_990 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 990 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 2, 89, by decide, by decide, by decide⟩
private theorem ex_2_991 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 991 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 4, 89, by decide, by decide, by decide⟩
private theorem ex_2_992 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 992 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 6, 89, by decide, by decide, by decide⟩
private theorem ex_2_993 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 993 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 38, 85, by decide, by decide, by decide⟩
private theorem ex_2_994 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 994 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 8, 89, by decide, by decide, by decide⟩
private theorem ex_2_995 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 995 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 126, 5, by decide, by decide, by decide⟩
private theorem ex_2_996 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 996 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 10, 89, by decide, by decide, by decide⟩
private theorem ex_2_997 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 997 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 64, 77, by decide, by decide, by decide⟩
private theorem ex_2_998 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 998 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 126, 7, by decide, by decide, by decide⟩
private theorem ex_2_999 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 999 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 12, 89, by decide, by decide, by decide⟩
private theorem ex_2_1000 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 1000 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 12, 89, by decide, by decide, by decide⟩
private theorem ex_2_1001 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 1001 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 102, 53, by decide, by decide, by decide⟩
private theorem ex_2_1002 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 1002 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 14, 89, by decide, by decide, by decide⟩
private theorem ex_2_1003 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 1003 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 40, 85, by decide, by decide, by decide⟩
private theorem ex_2_1004 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 1004 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 40, 85, by decide, by decide, by decide⟩
private theorem ex_2_1005 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 1005 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 48, 83, by decide, by decide, by decide⟩

private theorem blk_2_856_880 (b : ℕ) (hlo : 856 ≤ b) (hhi : b ≤ 880) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_856
  · exact ex_2_857
  · exact ex_2_858
  · exact ex_2_859
  · exact ex_2_860
  · exact ex_2_861
  · exact ex_2_862
  · exact ex_2_863
  · exact ex_2_864
  · exact ex_2_865
  · exact ex_2_866
  · exact ex_2_867
  · exact ex_2_868
  · exact ex_2_869
  · exact ex_2_870
  · exact ex_2_871
  · exact ex_2_872
  · exact ex_2_873
  · exact ex_2_874
  · exact ex_2_875
  · exact ex_2_876
  · exact ex_2_877
  · exact ex_2_878
  · exact ex_2_879
  · exact ex_2_880
private theorem blk_2_881_905 (b : ℕ) (hlo : 881 ≤ b) (hhi : b ≤ 905) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_881
  · exact ex_2_882
  · exact ex_2_883
  · exact ex_2_884
  · exact ex_2_885
  · exact ex_2_886
  · exact ex_2_887
  · exact ex_2_888
  · exact ex_2_889
  · exact ex_2_890
  · exact ex_2_891
  · exact ex_2_892
  · exact ex_2_893
  · exact ex_2_894
  · exact ex_2_895
  · exact ex_2_896
  · exact ex_2_897
  · exact ex_2_898
  · exact ex_2_899
  · exact ex_2_900
  · exact ex_2_901
  · exact ex_2_902
  · exact ex_2_903
  · exact ex_2_904
  · exact ex_2_905
private theorem blk_2_906_930 (b : ℕ) (hlo : 906 ≤ b) (hhi : b ≤ 930) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_906
  · exact ex_2_907
  · exact ex_2_908
  · exact ex_2_909
  · exact ex_2_910
  · exact ex_2_911
  · exact ex_2_912
  · exact ex_2_913
  · exact ex_2_914
  · exact ex_2_915
  · exact ex_2_916
  · exact ex_2_917
  · exact ex_2_918
  · exact ex_2_919
  · exact ex_2_920
  · exact ex_2_921
  · exact ex_2_922
  · exact ex_2_923
  · exact ex_2_924
  · exact ex_2_925
  · exact ex_2_926
  · exact ex_2_927
  · exact ex_2_928
  · exact ex_2_929
  · exact ex_2_930
private theorem blk_2_931_955 (b : ℕ) (hlo : 931 ≤ b) (hhi : b ≤ 955) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_931
  · exact ex_2_932
  · exact ex_2_933
  · exact ex_2_934
  · exact ex_2_935
  · exact ex_2_936
  · exact ex_2_937
  · exact ex_2_938
  · exact ex_2_939
  · exact ex_2_940
  · exact ex_2_941
  · exact ex_2_942
  · exact ex_2_943
  · exact ex_2_944
  · exact ex_2_945
  · exact ex_2_946
  · exact ex_2_947
  · exact ex_2_948
  · exact ex_2_949
  · exact ex_2_950
  · exact ex_2_951
  · exact ex_2_952
  · exact ex_2_953
  · exact ex_2_954
  · exact ex_2_955
private theorem blk_2_956_980 (b : ℕ) (hlo : 956 ≤ b) (hhi : b ≤ 980) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_956
  · exact ex_2_957
  · exact ex_2_958
  · exact ex_2_959
  · exact ex_2_960
  · exact ex_2_961
  · exact ex_2_962
  · exact ex_2_963
  · exact ex_2_964
  · exact ex_2_965
  · exact ex_2_966
  · exact ex_2_967
  · exact ex_2_968
  · exact ex_2_969
  · exact ex_2_970
  · exact ex_2_971
  · exact ex_2_972
  · exact ex_2_973
  · exact ex_2_974
  · exact ex_2_975
  · exact ex_2_976
  · exact ex_2_977
  · exact ex_2_978
  · exact ex_2_979
  · exact ex_2_980
private theorem blk_2_981_1005 (b : ℕ) (hlo : 981 ≤ b) (hhi : b ≤ 1005) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_981
  · exact ex_2_982
  · exact ex_2_983
  · exact ex_2_984
  · exact ex_2_985
  · exact ex_2_986
  · exact ex_2_987
  · exact ex_2_988
  · exact ex_2_989
  · exact ex_2_990
  · exact ex_2_991
  · exact ex_2_992
  · exact ex_2_993
  · exact ex_2_994
  · exact ex_2_995
  · exact ex_2_996
  · exact ex_2_997
  · exact ex_2_998
  · exact ex_2_999
  · exact ex_2_1000
  · exact ex_2_1001
  · exact ex_2_1002
  · exact ex_2_1003
  · exact ex_2_1004
  · exact ex_2_1005

private theorem rng_2 (b : ℕ) (hlo : 856 ≤ b) (hN : b ≤ 1005) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  rcases Nat.lt_or_ge b 881 with h881 | h881
  · exact blk_2_856_880 b hlo (Nat.lt_succ_iff.mp h881)
  rcases Nat.lt_or_ge b 906 with h906 | h906
  · exact blk_2_881_905 b h881 (Nat.lt_succ_iff.mp h906)
  rcases Nat.lt_or_ge b 931 with h931 | h931
  · exact blk_2_906_930 b h906 (Nat.lt_succ_iff.mp h931)
  rcases Nat.lt_or_ge b 956 with h956 | h956
  · exact blk_2_931_955 b h931 (Nat.lt_succ_iff.mp h956)
  rcases Nat.lt_or_ge b 981 with h981 | h981
  · exact blk_2_956_980 b h956 (Nat.lt_succ_iff.mp h981)
  exact blk_2_981_1005 b h981 hN

def H1 : Prop :=
  ∀ b : ℕ, 855 < b → b ≤ 1005 → ∀ a : ℕ, a < 3 →
    let n := if a = 1 then 4 * (8 * b + 5) else 8 * b + 5
    let s : ℕ := if a = 2 then 2 else 1
    ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * s ^ 2 = 6 * n ∧ A ≤ B ∧ (A % 3 = s % 3 ∨ A ≤ 2 * s)

def H2 : Prop :=
  ∀ b : ℕ, 1005 < b → ∀ a : ℕ, a < 3 →
    let n := if a = 1 then 4 * (8 * b + 5) else 8 * b + 5
    let s : ℕ := if a = 2 then 2 else 1
    ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * s ^ 2 = 6 * n ∧ A ≤ B ∧ (A % 3 = s % 3 ∨ A ≤ 2 * s)

theorem H1_holds : H1 := by
  intro b hlo hN a ha
  have hl : 856 ≤ b := by omega
  interval_cases a
  · refine Eq.mpr ?_ (rng_0 b hl hN); dsimp only; norm_num; try ring_nf
  · refine Eq.mpr ?_ (rng_1 b hl hN); dsimp only; norm_num; try ring_nf
  · refine Eq.mpr ?_ (rng_2 b hl hN); dsimp only; norm_num; try ring_nf

theorem main : H1 → H2 → OMA.R_oeis_a273432_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 b hb a ha
  by_cases hle : b ≤ 1005
  · exact h1 b hb hle a ha
  · exact h2 b (by omega) a ha

end OMA.R_oeis_a273432_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
