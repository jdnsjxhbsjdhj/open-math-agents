import OMAReductions.R_oeis_a227898_R1_H2_R2_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a227898.R1.H2.R2.H3.R1.H2.R1.H2.R1 at m = 1051 (cases in [902, 1051]). -/

namespace OMA.R_oeis_a227898_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1

private theorem exists_902 : ∃ a b : ℕ, a + b = 902 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 902 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_903 : ∃ a b : ℕ, a + b = 903 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 903 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 898, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_904 : ∃ a b : ℕ, a + b = 904 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 904 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_905 : ∃ a b : ℕ, a + b = 905 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 905 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 904, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_906 : ∃ a b : ℕ, a + b = 906 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 906 + 2 + 9 * b ^ 2).Prime :=
  ⟨77, 829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_907 : ∃ a b : ℕ, a + b = 907 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 907 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 904, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_908 : ∃ a b : ℕ, a + b = 908 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 908 + 2 + 9 * b ^ 2).Prime :=
  ⟨75, 833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 : ∃ a b : ℕ, a + b = 909 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 909 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 904, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_910 : ∃ a b : ℕ, a + b = 910 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 910 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 : ∃ a b : ℕ, a + b = 911 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 911 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 898, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_912 : ∃ a b : ℕ, a + b = 912 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 912 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_913 : ∃ a b : ℕ, a + b = 913 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 913 + 2 + 9 * b ^ 2).Prime :=
  ⟨35, 878, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_914 : ∃ a b : ℕ, a + b = 914 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 914 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 : ∃ a b : ℕ, a + b = 915 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 915 + 2 + 9 * b ^ 2).Prime :=
  ⟨27, 888, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_916 : ∃ a b : ℕ, a + b = 916 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 916 + 2 + 9 * b ^ 2).Prime :=
  ⟨17, 899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_917 : ∃ a b : ℕ, a + b = 917 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 917 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 914, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_918 : ∃ a b : ℕ, a + b = 918 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 918 + 2 + 9 * b ^ 2).Prime :=
  ⟨75, 843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 : ∃ a b : ℕ, a + b = 919 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 919 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 906, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_920 : ∃ a b : ℕ, a + b = 920 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 920 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_921 : ∃ a b : ℕ, a + b = 921 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 921 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 914, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_922 : ∃ a b : ℕ, a + b = 922 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 922 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 915, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 : ∃ a b : ℕ, a + b = 923 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 923 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 910, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_924 : ∃ a b : ℕ, a + b = 924 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 924 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_925 : ∃ a b : ℕ, a + b = 925 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 925 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 922, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_926 : ∃ a b : ℕ, a + b = 926 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 926 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 : ∃ a b : ℕ, a + b = 927 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 927 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 926, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_928 : ∃ a b : ℕ, a + b = 928 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 928 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 925, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_929 : ∃ a b : ℕ, a + b = 929 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 929 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 916, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_930 : ∃ a b : ℕ, a + b = 930 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 930 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_931 : ∃ a b : ℕ, a + b = 931 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 931 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 928, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_932 : ∃ a b : ℕ, a + b = 932 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 932 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_933 : ∃ a b : ℕ, a + b = 933 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 933 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 918, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_934 : ∃ a b : ℕ, a + b = 934 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 934 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_935 : ∃ a b : ℕ, a + b = 935 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 935 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 930, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_936 : ∃ a b : ℕ, a + b = 936 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 936 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_937 : ∃ a b : ℕ, a + b = 937 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 937 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 932, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_938 : ∃ a b : ℕ, a + b = 938 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 938 + 2 + 9 * b ^ 2).Prime :=
  ⟨63, 875, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 : ∃ a b : ℕ, a + b = 939 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 939 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 934, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_940 : ∃ a b : ℕ, a + b = 940 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 940 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_941 : ∃ a b : ℕ, a + b = 941 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 941 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 928, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_942 : ∃ a b : ℕ, a + b = 942 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 942 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_943 : ∃ a b : ℕ, a + b = 943 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 943 + 2 + 9 * b ^ 2).Prime :=
  ⟨35, 908, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_944 : ∃ a b : ℕ, a + b = 944 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 944 + 2 + 9 * b ^ 2).Prime :=
  ⟨33, 911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_945 : ∃ a b : ℕ, a + b = 945 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 945 + 2 + 9 * b ^ 2).Prime :=
  ⟨35, 910, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_946 : ∃ a b : ℕ, a + b = 946 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 946 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 : ∃ a b : ℕ, a + b = 947 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 947 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 946, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_948 : ∃ a b : ℕ, a + b = 948 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 948 + 2 + 9 * b ^ 2).Prime :=
  ⟨35, 913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 : ∃ a b : ℕ, a + b = 949 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 949 + 2 + 9 * b ^ 2).Prime :=
  ⟨33, 916, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_950 : ∃ a b : ℕ, a + b = 950 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 950 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_951 : ∃ a b : ℕ, a + b = 951 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 951 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_952 : ∃ a b : ℕ, a + b = 952 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 952 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_953 : ∃ a b : ℕ, a + b = 953 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 953 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_954 : ∃ a b : ℕ, a + b = 954 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 954 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_955 : ∃ a b : ℕ, a + b = 955 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 955 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 950, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_956 : ∃ a b : ℕ, a + b = 956 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 956 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 : ∃ a b : ℕ, a + b = 957 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 957 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 950, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_958 : ∃ a b : ℕ, a + b = 958 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 958 + 2 + 9 * b ^ 2).Prime :=
  ⟨55, 903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 : ∃ a b : ℕ, a + b = 959 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 959 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 946, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_960 : ∃ a b : ℕ, a + b = 960 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 960 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_961 : ∃ a b : ℕ, a + b = 961 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 961 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 954, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_962 : ∃ a b : ℕ, a + b = 962 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 962 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_963 : ∃ a b : ℕ, a + b = 963 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 963 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 950, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_964 : ∃ a b : ℕ, a + b = 964 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 964 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_965 : ∃ a b : ℕ, a + b = 965 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 965 + 2 + 9 * b ^ 2).Prime :=
  ⟨27, 938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_966 : ∃ a b : ℕ, a + b = 966 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 966 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_967 : ∃ a b : ℕ, a + b = 967 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 967 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 952, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_968 : ∃ a b : ℕ, a + b = 968 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 968 + 2 + 9 * b ^ 2).Prime :=
  ⟨75, 893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_969 : ∃ a b : ℕ, a + b = 969 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 969 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 966, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_970 : ∃ a b : ℕ, a + b = 970 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 970 + 2 + 9 * b ^ 2).Prime :=
  ⟨35, 935, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 : ∃ a b : ℕ, a + b = 971 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 971 + 2 + 9 * b ^ 2).Prime :=
  ⟨27, 944, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_972 : ∃ a b : ℕ, a + b = 972 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 972 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_973 : ∃ a b : ℕ, a + b = 973 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 973 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 968, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_974 : ∃ a b : ℕ, a + b = 974 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 974 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_975 : ∃ a b : ℕ, a + b = 975 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 975 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 974, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_976 : ∃ a b : ℕ, a + b = 976 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 976 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_977 : ∃ a b : ℕ, a + b = 977 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 977 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 972, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_978 : ∃ a b : ℕ, a + b = 978 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 978 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 965, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_979 : ∃ a b : ℕ, a + b = 979 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 979 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 976, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_980 : ∃ a b : ℕ, a + b = 980 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 980 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 : ∃ a b : ℕ, a + b = 981 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 981 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 978, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_982 : ∃ a b : ℕ, a + b = 982 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 982 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 : ∃ a b : ℕ, a + b = 983 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 983 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 978, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_984 : ∃ a b : ℕ, a + b = 984 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 984 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_985 : ∃ a b : ℕ, a + b = 985 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 985 + 2 + 9 * b ^ 2).Prime :=
  ⟨35, 950, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_986 : ∃ a b : ℕ, a + b = 986 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 986 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_987 : ∃ a b : ℕ, a + b = 987 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 987 + 2 + 9 * b ^ 2).Prime :=
  ⟨33, 954, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_988 : ∃ a b : ℕ, a + b = 988 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 988 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_989 : ∃ a b : ℕ, a + b = 989 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 989 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 984, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_990 : ∃ a b : ℕ, a + b = 990 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 990 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_991 : ∃ a b : ℕ, a + b = 991 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 991 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 978, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_992 : ∃ a b : ℕ, a + b = 992 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 992 + 2 + 9 * b ^ 2).Prime :=
  ⟨17, 975, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_993 : ∃ a b : ℕ, a + b = 993 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 993 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 980, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_994 : ∃ a b : ℕ, a + b = 994 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 994 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 : ∃ a b : ℕ, a + b = 995 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 995 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 994, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_996 : ∃ a b : ℕ, a + b = 996 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 996 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_997 : ∃ a b : ℕ, a + b = 997 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 997 + 2 + 9 * b ^ 2).Prime :=
  ⟨57, 940, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_998 : ∃ a b : ℕ, a + b = 998 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 998 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_999 : ∃ a b : ℕ, a + b = 999 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 999 + 2 + 9 * b ^ 2).Prime :=
  ⟨35, 964, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000 : ∃ a b : ℕ, a + b = 1000 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1000 + 2 + 9 * b ^ 2).Prime :=
  ⟨33, 967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001 : ∃ a b : ℕ, a + b = 1001 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1001 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 996, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 : ∃ a b : ℕ, a + b = 1002 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1002 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 : ∃ a b : ℕ, a + b = 1003 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1003 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 990, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 : ∃ a b : ℕ, a + b = 1004 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1004 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 : ∃ a b : ℕ, a + b = 1005 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1005 + 2 + 9 * b ^ 2).Prime :=
  ⟨55, 950, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 : ∃ a b : ℕ, a + b = 1006 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1006 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 : ∃ a b : ℕ, a + b = 1007 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1007 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1002, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 : ∃ a b : ℕ, a + b = 1008 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1008 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1005, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 : ∃ a b : ℕ, a + b = 1009 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1009 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 994, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 : ∃ a b : ℕ, a + b = 1010 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1010 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 : ∃ a b : ℕ, a + b = 1011 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1011 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 996, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 : ∃ a b : ℕ, a + b = 1012 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1012 + 2 + 9 * b ^ 2).Prime :=
  ⟨35, 977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 : ∃ a b : ℕ, a + b = 1013 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1013 + 2 + 9 * b ^ 2).Prime :=
  ⟨83, 930, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 : ∃ a b : ℕ, a + b = 1014 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1014 + 2 + 9 * b ^ 2).Prime :=
  ⟨63, 951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 : ∃ a b : ℕ, a + b = 1015 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1015 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1002, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 : ∃ a b : ℕ, a + b = 1016 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1016 + 2 + 9 * b ^ 2).Prime :=
  ⟨43, 973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 : ∃ a b : ℕ, a + b = 1017 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1017 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1004, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 : ∃ a b : ℕ, a + b = 1018 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1018 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 1017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 : ∃ a b : ℕ, a + b = 1019 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1019 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1016, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 : ∃ a b : ℕ, a + b = 1020 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1020 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 : ∃ a b : ℕ, a + b = 1021 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1021 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 : ∃ a b : ℕ, a + b = 1022 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1022 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 1015, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 : ∃ a b : ℕ, a + b = 1023 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1023 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1020, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 : ∃ a b : ℕ, a + b = 1024 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1024 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 : ∃ a b : ℕ, a + b = 1025 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1025 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 1018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 : ∃ a b : ℕ, a + b = 1026 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1026 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 : ∃ a b : ℕ, a + b = 1027 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1027 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1024, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 : ∃ a b : ℕ, a + b = 1028 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1028 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1025, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 : ∃ a b : ℕ, a + b = 1029 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1029 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1024, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 : ∃ a b : ℕ, a + b = 1030 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1030 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 : ∃ a b : ℕ, a + b = 1031 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1031 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1028, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 : ∃ a b : ℕ, a + b = 1032 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1032 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 : ∃ a b : ℕ, a + b = 1033 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1033 + 2 + 9 * b ^ 2).Prime :=
  ⟨63, 970, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 : ∃ a b : ℕ, a + b = 1034 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1034 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 : ∃ a b : ℕ, a + b = 1035 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1035 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1030, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 : ∃ a b : ℕ, a + b = 1036 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1036 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 : ∃ a b : ℕ, a + b = 1037 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1037 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 1022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 : ∃ a b : ℕ, a + b = 1038 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1038 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 1037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 : ∃ a b : ℕ, a + b = 1039 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1039 + 2 + 9 * b ^ 2).Prime :=
  ⟨15, 1024, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 : ∃ a b : ℕ, a + b = 1040 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1040 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 : ∃ a b : ℕ, a + b = 1041 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1041 + 2 + 9 * b ^ 2).Prime :=
  ⟨17, 1024, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 : ∃ a b : ℕ, a + b = 1042 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1042 + 2 + 9 * b ^ 2).Prime :=
  ⟨33, 1009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 : ∃ a b : ℕ, a + b = 1043 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1043 + 2 + 9 * b ^ 2).Prime :=
  ⟨35, 1008, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 : ∃ a b : ℕ, a + b = 1044 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1044 + 2 + 9 * b ^ 2).Prime :=
  ⟨13, 1031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 : ∃ a b : ℕ, a + b = 1045 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1045 + 2 + 9 * b ^ 2).Prime :=
  ⟨27, 1018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 : ∃ a b : ℕ, a + b = 1046 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1046 + 2 + 9 * b ^ 2).Prime :=
  ⟨7, 1039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 : ∃ a b : ℕ, a + b = 1047 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1047 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1044, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 : ∃ a b : ℕ, a + b = 1048 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1048 + 2 + 9 * b ^ 2).Prime :=
  ⟨5, 1043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 : ∃ a b : ℕ, a + b = 1049 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1049 + 2 + 9 * b ^ 2).Prime :=
  ⟨3, 1046, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 : ∃ a b : ℕ, a + b = 1050 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1050 + 2 + 9 * b ^ 2).Prime :=
  ⟨1, 1049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 : ∃ a b : ℕ, a + b = 1051 ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * 1051 + 2 + 9 * b ^ 2).Prime :=
  ⟨85, 966, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_902_926 (m : ℕ) (hlo : 902 ≤ m) (hhi : m ≤ 926) :
    ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime := by
  interval_cases m
  · exact exists_902
  · exact exists_903
  · exact exists_904
  · exact exists_905
  · exact exists_906
  · exact exists_907
  · exact exists_908
  · exact exists_909
  · exact exists_910
  · exact exists_911
  · exact exists_912
  · exact exists_913
  · exact exists_914
  · exact exists_915
  · exact exists_916
  · exact exists_917
  · exact exists_918
  · exact exists_919
  · exact exists_920
  · exact exists_921
  · exact exists_922
  · exact exists_923
  · exact exists_924
  · exact exists_925
  · exact exists_926
private theorem block_927_951 (m : ℕ) (hlo : 927 ≤ m) (hhi : m ≤ 951) :
    ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime := by
  interval_cases m
  · exact exists_927
  · exact exists_928
  · exact exists_929
  · exact exists_930
  · exact exists_931
  · exact exists_932
  · exact exists_933
  · exact exists_934
  · exact exists_935
  · exact exists_936
  · exact exists_937
  · exact exists_938
  · exact exists_939
  · exact exists_940
  · exact exists_941
  · exact exists_942
  · exact exists_943
  · exact exists_944
  · exact exists_945
  · exact exists_946
  · exact exists_947
  · exact exists_948
  · exact exists_949
  · exact exists_950
  · exact exists_951
private theorem block_952_976 (m : ℕ) (hlo : 952 ≤ m) (hhi : m ≤ 976) :
    ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime := by
  interval_cases m
  · exact exists_952
  · exact exists_953
  · exact exists_954
  · exact exists_955
  · exact exists_956
  · exact exists_957
  · exact exists_958
  · exact exists_959
  · exact exists_960
  · exact exists_961
  · exact exists_962
  · exact exists_963
  · exact exists_964
  · exact exists_965
  · exact exists_966
  · exact exists_967
  · exact exists_968
  · exact exists_969
  · exact exists_970
  · exact exists_971
  · exact exists_972
  · exact exists_973
  · exact exists_974
  · exact exists_975
  · exact exists_976
private theorem block_977_1001 (m : ℕ) (hlo : 977 ≤ m) (hhi : m ≤ 1001) :
    ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime := by
  interval_cases m
  · exact exists_977
  · exact exists_978
  · exact exists_979
  · exact exists_980
  · exact exists_981
  · exact exists_982
  · exact exists_983
  · exact exists_984
  · exact exists_985
  · exact exists_986
  · exact exists_987
  · exact exists_988
  · exact exists_989
  · exact exists_990
  · exact exists_991
  · exact exists_992
  · exact exists_993
  · exact exists_994
  · exact exists_995
  · exact exists_996
  · exact exists_997
  · exact exists_998
  · exact exists_999
  · exact exists_1000
  · exact exists_1001
private theorem block_1002_1026 (m : ℕ) (hlo : 1002 ≤ m) (hhi : m ≤ 1026) :
    ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime := by
  interval_cases m
  · exact exists_1002
  · exact exists_1003
  · exact exists_1004
  · exact exists_1005
  · exact exists_1006
  · exact exists_1007
  · exact exists_1008
  · exact exists_1009
  · exact exists_1010
  · exact exists_1011
  · exact exists_1012
  · exact exists_1013
  · exact exists_1014
  · exact exists_1015
  · exact exists_1016
  · exact exists_1017
  · exact exists_1018
  · exact exists_1019
  · exact exists_1020
  · exact exists_1021
  · exact exists_1022
  · exact exists_1023
  · exact exists_1024
  · exact exists_1025
  · exact exists_1026
private theorem block_1027_1051 (m : ℕ) (hlo : 1027 ≤ m) (hhi : m ≤ 1051) :
    ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime := by
  interval_cases m
  · exact exists_1027
  · exact exists_1028
  · exact exists_1029
  · exact exists_1030
  · exact exists_1031
  · exact exists_1032
  · exact exists_1033
  · exact exists_1034
  · exact exists_1035
  · exact exists_1036
  · exact exists_1037
  · exact exists_1038
  · exact exists_1039
  · exact exists_1040
  · exact exists_1041
  · exact exists_1042
  · exact exists_1043
  · exact exists_1044
  · exact exists_1045
  · exact exists_1046
  · exact exists_1047
  · exact exists_1048
  · exact exists_1049
  · exact exists_1050
  · exact exists_1051

private theorem of_range (m : ℕ) (hlo : 902 ≤ m) (hN : m ≤ 1051) :
    ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime := by
  rcases Nat.lt_or_ge m 927 with h927 | h927
  · exact block_902_926 m hlo (Nat.lt_succ_iff.mp h927)
  rcases Nat.lt_or_ge m 952 with h952 | h952
  · exact block_927_951 m h927 (Nat.lt_succ_iff.mp h952)
  rcases Nat.lt_or_ge m 977 with h977 | h977
  · exact block_952_976 m h952 (Nat.lt_succ_iff.mp h977)
  rcases Nat.lt_or_ge m 1002 with h1002 | h1002
  · exact block_977_1001 m h977 (Nat.lt_succ_iff.mp h1002)
  rcases Nat.lt_or_ge m 1027 with h1027 | h1027
  · exact block_1002_1026 m h1002 (Nat.lt_succ_iff.mp h1027)
  exact block_1027_1051 m h1027 hN

def H1 : Prop := ∀ m : ℕ, 901 < m → m ≤ 1051 → ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime

def H2 : Prop := ∀ m : ℕ, 1051 < m → ∃ a b : ℕ, a + b = m ∧ 0 < b ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧ (3 * m + 2 + 9 * b ^ 2).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi
  have hl : 902 ≤ m := by omega
  exact of_range m hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a227898_R1_H2_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 1051
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a227898_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1
