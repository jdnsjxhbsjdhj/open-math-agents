import OMAReductions.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a262956.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1070 (cases in [921, 1070]). -/

namespace OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_921 : ∃ x w y : ℕ, 0 < y ∧ (921 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 921 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_922 : ∃ x w y : ℕ, 0 < y ∧ (922 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 922 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 19, 33, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_923 : ∃ x w y : ℕ, 0 < y ∧ (923 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 923 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 19, 33, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_924 : ∃ x w y : ℕ, 0 < y ∧ (924 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 924 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 12, 39, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_925 : ∃ x w y : ℕ, 0 < y ∧ (925 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 925 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 24, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_926 : ∃ x w y : ℕ, 0 < y ∧ (926 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 926 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 25, 24, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_927 : ∃ x w y : ℕ, 0 < y ∧ (927 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 927 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_928 : ∃ x w y : ℕ, 0 < y ∧ (928 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 928 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_929 : ∃ x w y : ℕ, 0 < y ∧ (929 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 929 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_930 : ∃ x w y : ℕ, 0 < y ∧ (930 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 930 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 26, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_931 : ∃ x w y : ℕ, 0 < y ∧ (931 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 931 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 30, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_932 : ∃ x w y : ℕ, 0 < y ∧ (932 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 932 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_933 : ∃ x w y : ℕ, 0 < y ∧ (933 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 933 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 29, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_934 : ∃ x w y : ℕ, 0 < y ∧ (934 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 934 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 3, 24, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_935 : ∃ x w y : ℕ, 0 < y ∧ (935 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 935 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_936 : ∃ x w y : ℕ, 0 < y ∧ (936 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 936 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_937 : ∃ x w y : ℕ, 0 < y ∧ (937 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 937 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_938 : ∃ x w y : ℕ, 0 < y ∧ (938 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 938 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 28, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_939 : ∃ x w y : ℕ, 0 < y ∧ (939 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 939 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 20, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_940 : ∃ x w y : ℕ, 0 < y ∧ (940 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 940 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 27, 20, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_941 : ∃ x w y : ℕ, 0 < y ∧ (941 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 941 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 11, 40, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_942 : ∃ x w y : ℕ, 0 < y ∧ (942 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 942 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 9, 41, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_943 : ∃ x w y : ℕ, 0 < y ∧ (943 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 943 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 9, 41, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_944 : ∃ x w y : ℕ, 0 < y ∧ (944 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 944 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 30, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_945 : ∃ x w y : ℕ, 0 < y ∧ (945 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 945 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_946 : ∃ x w y : ℕ, 0 < y ∧ (946 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 946 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 14, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_947 : ∃ x w y : ℕ, 0 < y ∧ (947 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 947 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 1, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_948 : ∃ x w y : ℕ, 0 < y ∧ (948 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 948 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 1, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_949 : ∃ x w y : ℕ, 0 < y ∧ (949 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 949 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 30, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_950 : ∃ x w y : ℕ, 0 < y ∧ (950 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 950 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_951 : ∃ x w y : ℕ, 0 < y ∧ (951 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 951 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 25, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_952 : ∃ x w y : ℕ, 0 < y ∧ (952 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 952 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_953 : ∃ x w y : ℕ, 0 < y ∧ (953 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 953 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 26, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_954 : ∃ x w y : ℕ, 0 < y ∧ (954 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 954 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_955 : ∃ x w y : ℕ, 0 < y ∧ (955 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 955 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_956 : ∃ x w y : ℕ, 0 < y ∧ (956 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 956 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 19, 34, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_957 : ∃ x w y : ℕ, 0 < y ∧ (957 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 957 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 19, 34, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_958 : ∃ x w y : ℕ, 0 < y ∧ (958 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 958 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 9, 41, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_959 : ∃ x w y : ℕ, 0 < y ∧ (959 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 959 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 16, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_960 : ∃ x w y : ℕ, 0 < y ∧ (960 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 960 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_961 : ∃ x w y : ℕ, 0 < y ∧ (961 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 961 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_962 : ∃ x w y : ℕ, 0 < y ∧ (962 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 962 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_963 : ∃ x w y : ℕ, 0 < y ∧ (963 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 963 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 31, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_964 : ∃ x w y : ℕ, 0 < y ∧ (964 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 964 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_965 : ∃ x w y : ℕ, 0 < y ∧ (965 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 965 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 31, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_966 : ∃ x w y : ℕ, 0 < y ∧ (966 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 966 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_967 : ∃ x w y : ℕ, 0 < y ∧ (967 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 967 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_968 : ∃ x w y : ℕ, 0 < y ∧ (968 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 968 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 31, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_969 : ∃ x w y : ℕ, 0 < y ∧ (969 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 969 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 21, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_970 : ∃ x w y : ℕ, 0 < y ∧ (970 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 970 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 21, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_971 : ∃ x w y : ℕ, 0 < y ∧ (971 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 971 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_972 : ∃ x w y : ℕ, 0 < y ∧ (972 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 972 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 31, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_973 : ∃ x w y : ℕ, 0 < y ∧ (973 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 973 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨4, 21, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_974 : ∃ x w y : ℕ, 0 < y ∧ (974 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 974 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_975 : ∃ x w y : ℕ, 0 < y ∧ (975 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 975 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 28, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_976 : ∃ x w y : ℕ, 0 < y ∧ (976 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 976 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_977 : ∃ x w y : ℕ, 0 < y ∧ (977 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 977 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_978 : ∃ x w y : ℕ, 0 < y ∧ (978 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 978 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_979 : ∃ x w y : ℕ, 0 < y ∧ (979 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 979 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 30, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_980 : ∃ x w y : ℕ, 0 < y ∧ (980 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 980 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_981 : ∃ x w y : ℕ, 0 < y ∧ (981 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 981 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 22, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_982 : ∃ x w y : ℕ, 0 < y ∧ (982 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 982 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_983 : ∃ x w y : ℕ, 0 < y ∧ (983 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 983 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 31, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_984 : ∃ x w y : ℕ, 0 < y ∧ (984 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 984 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 9, 42, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_985 : ∃ x w y : ℕ, 0 < y ∧ (985 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 985 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 9, 42, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_986 : ∃ x w y : ℕ, 0 < y ∧ (986 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 986 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨4, 27, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_987 : ∃ x w y : ℕ, 0 < y ∧ (987 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 987 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 31, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_988 : ∃ x w y : ℕ, 0 < y ∧ (988 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 988 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 29, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_989 : ∃ x w y : ℕ, 0 < y ∧ (989 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 989 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_990 : ∃ x w y : ℕ, 0 < y ∧ (990 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 990 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 18, 36, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_991 : ∃ x w y : ℕ, 0 < y ∧ (991 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 991 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_992 : ∃ x w y : ℕ, 0 < y ∧ (992 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 992 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 17, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_993 : ∃ x w y : ℕ, 0 < y ∧ (993 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 993 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 17, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_994 : ∃ x w y : ℕ, 0 < y ∧ (994 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 994 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_995 : ∃ x w y : ℕ, 0 < y ∧ (995 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 995 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 20, 34, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_996 : ∃ x w y : ℕ, 0 < y ∧ (996 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 996 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 20, 34, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_997 : ∃ x w y : ℕ, 0 < y ∧ (997 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 997 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_998 : ∃ x w y : ℕ, 0 < y ∧ (998 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 998 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 31, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_999 : ∃ x w y : ℕ, 0 < y ∧ (999 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 999 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 3, 44, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1000 : ∃ x w y : ℕ, 0 < y ∧ (1000 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1000 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 3, 44, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1001 : ∃ x w y : ℕ, 0 < y ∧ (1001 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1001 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1002 : ∃ x w y : ℕ, 0 < y ∧ (1002 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1002 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 21, 33, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1003 : ∃ x w y : ℕ, 0 < y ∧ (1003 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1003 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1004 : ∃ x w y : ℕ, 0 < y ∧ (1004 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1004 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 25, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1005 : ∃ x w y : ℕ, 0 < y ∧ (1005 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1005 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 14, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1006 : ∃ x w y : ℕ, 0 < y ∧ (1006 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1006 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1007 : ∃ x w y : ℕ, 0 < y ∧ (1007 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1007 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 31, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1008 : ∃ x w y : ℕ, 0 < y ∧ (1008 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1008 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 17, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1009 : ∃ x w y : ℕ, 0 < y ∧ (1009 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1009 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 30, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1010 : ∃ x w y : ℕ, 0 < y ∧ (1010 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1010 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 8, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1011 : ∃ x w y : ℕ, 0 < y ∧ (1011 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1011 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 29, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1012 : ∃ x w y : ℕ, 0 < y ∧ (1012 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1012 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1013 : ∃ x w y : ℕ, 0 < y ∧ (1013 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1013 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 29, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1014 : ∃ x w y : ℕ, 0 < y ∧ (1014 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1014 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 19, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1015 : ∃ x w y : ℕ, 0 < y ∧ (1015 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1015 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1016 : ∃ x w y : ℕ, 0 < y ∧ (1016 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1016 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1017 : ∃ x w y : ℕ, 0 < y ∧ (1017 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1017 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 31, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1018 : ∃ x w y : ℕ, 0 < y ∧ (1018 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1018 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 21, 33, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1019 : ∃ x w y : ℕ, 0 < y ∧ (1019 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1019 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 25, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1020 : ∃ x w y : ℕ, 0 < y ∧ (1020 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1020 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1021 : ∃ x w y : ℕ, 0 < y ∧ (1021 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1021 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 30, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1022 : ∃ x w y : ℕ, 0 < y ∧ (1022 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1022 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 31, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1023 : ∃ x w y : ℕ, 0 < y ∧ (1023 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1023 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 9, 41, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1024 : ∃ x w y : ℕ, 0 < y ∧ (1024 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1024 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 11, 42, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1025 : ∃ x w y : ℕ, 0 < y ∧ (1025 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1025 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1026 : ∃ x w y : ℕ, 0 < y ∧ (1026 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1026 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 6, 44, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1027 : ∃ x w y : ℕ, 0 < y ∧ (1027 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1027 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1028 : ∃ x w y : ℕ, 0 < y ∧ (1028 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1028 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 32, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1029 : ∃ x w y : ℕ, 0 < y ∧ (1029 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1029 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 24, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1030 : ∃ x w y : ℕ, 0 < y ∧ (1030 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1030 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1031 : ∃ x w y : ℕ, 0 < y ∧ (1031 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1031 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1032 : ∃ x w y : ℕ, 0 < y ∧ (1032 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1032 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 29, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1033 : ∃ x w y : ℕ, 0 < y ∧ (1033 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1033 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 26, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1034 : ∃ x w y : ℕ, 0 < y ∧ (1034 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1034 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1035 : ∃ x w y : ℕ, 0 < y ∧ (1035 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1035 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 0, 45, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1036 : ∃ x w y : ℕ, 0 < y ∧ (1036 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1036 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1037 : ∃ x w y : ℕ, 0 < y ∧ (1037 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1037 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1038 : ∃ x w y : ℕ, 0 < y ∧ (1038 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1038 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 28, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1039 : ∃ x w y : ℕ, 0 < y ∧ (1039 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1039 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1040 : ∃ x w y : ℕ, 0 < y ∧ (1040 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1040 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 32, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1041 : ∃ x w y : ℕ, 0 < y ∧ (1041 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1041 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 30, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1042 : ∃ x w y : ℕ, 0 < y ∧ (1042 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1042 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 24, 30, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1043 : ∃ x w y : ℕ, 0 < y ∧ (1043 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1043 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 32, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1044 : ∃ x w y : ℕ, 0 < y ∧ (1044 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1044 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 3, 45, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1045 : ∃ x w y : ℕ, 0 < y ∧ (1045 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1045 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1046 : ∃ x w y : ℕ, 0 < y ∧ (1046 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1046 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 10, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1047 : ∃ x w y : ℕ, 0 < y ∧ (1047 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1047 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 12, 42, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1048 : ∃ x w y : ℕ, 0 < y ∧ (1048 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1048 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 12, 42, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1049 : ∃ x w y : ℕ, 0 < y ∧ (1049 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1049 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 32, 4, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1050 : ∃ x w y : ℕ, 0 < y ∧ (1050 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1050 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 32, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1051 : ∃ x w y : ℕ, 0 < y ∧ (1051 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1051 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 20, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1052 : ∃ x w y : ℕ, 0 < y ∧ (1052 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1052 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1053 : ∃ x w y : ℕ, 0 < y ∧ (1053 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1053 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1054 : ∃ x w y : ℕ, 0 < y ∧ (1054 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1054 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1055 : ∃ x w y : ℕ, 0 < y ∧ (1055 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1055 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 27, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1056 : ∃ x w y : ℕ, 0 < y ∧ (1056 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1056 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 5, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1057 : ∃ x w y : ℕ, 0 < y ∧ (1057 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1057 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1058 : ∃ x w y : ℕ, 0 < y ∧ (1058 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1058 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 23, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1059 : ∃ x w y : ℕ, 0 < y ∧ (1059 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1059 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 30, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1060 : ∃ x w y : ℕ, 0 < y ∧ (1060 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1060 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1061 : ∃ x w y : ℕ, 0 < y ∧ (1061 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1061 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 32, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1062 : ∃ x w y : ℕ, 0 < y ∧ (1062 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1062 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 10, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1063 : ∃ x w y : ℕ, 0 < y ∧ (1063 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1063 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 12, 42, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1064 : ∃ x w y : ℕ, 0 < y ∧ (1064 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1064 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 19, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1065 : ∃ x w y : ℕ, 0 < y ∧ (1065 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1065 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 18, 38, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1066 : ∃ x w y : ℕ, 0 < y ∧ (1066 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1066 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 14, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1067 : ∃ x w y : ℕ, 0 < y ∧ (1067 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1067 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 11, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1068 : ∃ x w y : ℕ, 0 < y ∧ (1068 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1068 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 11, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1069 : ∃ x w y : ℕ, 0 < y ∧ (1069 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1069 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1070 : ∃ x w y : ℕ, 0 < y ∧ (1070 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1070 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 32, 9, by norm_num, Or.inl (by norm_num)⟩

private theorem block_921_945 (n : ℕ) (hlo : 921 ≤ n) (hhi : n ≤ 945) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_921
  · exact exists_922
  · exact exists_923
  · exact exists_924
  · exact exists_925
  · exact exists_926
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
private theorem block_946_970 (n : ℕ) (hlo : 946 ≤ n) (hhi : n ≤ 970) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_946
  · exact exists_947
  · exact exists_948
  · exact exists_949
  · exact exists_950
  · exact exists_951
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
private theorem block_971_995 (n : ℕ) (hlo : 971 ≤ n) (hhi : n ≤ 995) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_971
  · exact exists_972
  · exact exists_973
  · exact exists_974
  · exact exists_975
  · exact exists_976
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
private theorem block_996_1020 (n : ℕ) (hlo : 996 ≤ n) (hhi : n ≤ 1020) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_996
  · exact exists_997
  · exact exists_998
  · exact exists_999
  · exact exists_1000
  · exact exists_1001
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
private theorem block_1021_1045 (n : ℕ) (hlo : 1021 ≤ n) (hhi : n ≤ 1045) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_1021
  · exact exists_1022
  · exact exists_1023
  · exact exists_1024
  · exact exists_1025
  · exact exists_1026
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
private theorem block_1046_1070 (n : ℕ) (hlo : 1046 ≤ n) (hhi : n ≤ 1070) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_1046
  · exact exists_1047
  · exact exists_1048
  · exact exists_1049
  · exact exists_1050
  · exact exists_1051
  · exact exists_1052
  · exact exists_1053
  · exact exists_1054
  · exact exists_1055
  · exact exists_1056
  · exact exists_1057
  · exact exists_1058
  · exact exists_1059
  · exact exists_1060
  · exact exists_1061
  · exact exists_1062
  · exact exists_1063
  · exact exists_1064
  · exact exists_1065
  · exact exists_1066
  · exact exists_1067
  · exact exists_1068
  · exact exists_1069
  · exact exists_1070

private theorem of_range (n : ℕ) (hlo : 921 ≤ n) (hN : n ≤ 1070) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  rcases Nat.lt_or_ge n 946 with h946 | h946
  · exact block_921_945 n hlo (Nat.lt_succ_iff.mp h946) h0
  rcases Nat.lt_or_ge n 971 with h971 | h971
  · exact block_946_970 n h946 (Nat.lt_succ_iff.mp h971) h0
  rcases Nat.lt_or_ge n 996 with h996 | h996
  · exact block_971_995 n h971 (Nat.lt_succ_iff.mp h996) h0
  rcases Nat.lt_or_ge n 1021 with h1021 | h1021
  · exact block_996_1020 n h996 (Nat.lt_succ_iff.mp h1021) h0
  rcases Nat.lt_or_ge n 1046 with h1046 | h1046
  · exact block_1021_1045 n h1021 (Nat.lt_succ_iff.mp h1046) h0
  exact block_1046_1070 n h1046 hN h0

def H1 : Prop := ∀ n : ℕ, 920 < n → n ≤ 1070 → 0 < n → ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2)

def H2 : Prop := ∀ n : ℕ, 1070 < n → 0 < n → ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 921 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1070
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
