import OMAReductions.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a232109.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 at m = 1083 (cases in [934, 1083]). -/

namespace OMA.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_934 (hnp : ¬ (3 * 934 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 934 ∧ (6 * k + 5).Prime ∧ (3 * 934 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_935 (hnp : ¬ (3 * 935 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 935 ∧ (6 * k + 5).Prime ∧ (3 * 935 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_936 (hnp : ¬ (3 * 936 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 936 ∧ (6 * k + 5).Prime ∧ (3 * 936 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_937 (hnp : ¬ (3 * 937 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 937 ∧ (6 * k + 5).Prime ∧ (3 * 937 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_938 (hnp : ¬ (3 * 938 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 938 ∧ (6 * k + 5).Prime ∧ (3 * 938 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 (hnp : ¬ (3 * 939 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 939 ∧ (6 * k + 5).Prime ∧ (3 * 939 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_940 (hnp : ¬ (3 * 940 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 940 ∧ (6 * k + 5).Prime ∧ (3 * 940 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_941 (hnp : ¬ (3 * 941 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 941 ∧ (6 * k + 5).Prime ∧ (3 * 941 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_942 (hnp : ¬ (3 * 942 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 942 ∧ (6 * k + 5).Prime ∧ (3 * 942 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_943 (hnp : ¬ (3 * 943 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 943 ∧ (6 * k + 5).Prime ∧ (3 * 943 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_944 (hnp : ¬ (3 * 944 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 944 ∧ (6 * k + 5).Prime ∧ (3 * 944 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_945 (hnp : ¬ (3 * 945 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 945 ∧ (6 * k + 5).Prime ∧ (3 * 945 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_946 (hnp : ¬ (3 * 946 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 946 ∧ (6 * k + 5).Prime ∧ (3 * 946 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 (hnp : ¬ (3 * 947 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 947 ∧ (6 * k + 5).Prime ∧ (3 * 947 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_948 (hnp : ¬ (3 * 948 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 948 ∧ (6 * k + 5).Prime ∧ (3 * 948 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 (hnp : ¬ (3 * 949 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 949 ∧ (6 * k + 5).Prime ∧ (3 * 949 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_950 (hnp : ¬ (3 * 950 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 950 ∧ (6 * k + 5).Prime ∧ (3 * 950 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_951 (hnp : ¬ (3 * 951 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 951 ∧ (6 * k + 5).Prime ∧ (3 * 951 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_952 (hnp : ¬ (3 * 952 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 952 ∧ (6 * k + 5).Prime ∧ (3 * 952 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_953 (hnp : ¬ (3 * 953 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 953 ∧ (6 * k + 5).Prime ∧ (3 * 953 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_954 (hnp : ¬ (3 * 954 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 954 ∧ (6 * k + 5).Prime ∧ (3 * 954 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_955 (hnp : ¬ (3 * 955 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 955 ∧ (6 * k + 5).Prime ∧ (3 * 955 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_956 (hnp : ¬ (3 * 956 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 956 ∧ (6 * k + 5).Prime ∧ (3 * 956 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 (hnp : ¬ (3 * 957 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 957 ∧ (6 * k + 5).Prime ∧ (3 * 957 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_958 (hnp : ¬ (3 * 958 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 958 ∧ (6 * k + 5).Prime ∧ (3 * 958 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 (hnp : ¬ (3 * 959 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 959 ∧ (6 * k + 5).Prime ∧ (3 * 959 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_960 (hnp : ¬ (3 * 960 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 960 ∧ (6 * k + 5).Prime ∧ (3 * 960 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_961 (hnp : ¬ (3 * 961 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 961 ∧ (6 * k + 5).Prime ∧ (3 * 961 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_962 (hnp : ¬ (3 * 962 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 962 ∧ (6 * k + 5).Prime ∧ (3 * 962 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_963 (hnp : ¬ (3 * 963 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 963 ∧ (6 * k + 5).Prime ∧ (3 * 963 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_964 (hnp : ¬ (3 * 964 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 964 ∧ (6 * k + 5).Prime ∧ (3 * 964 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_965 (hnp : ¬ (3 * 965 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 965 ∧ (6 * k + 5).Prime ∧ (3 * 965 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_966 (hnp : ¬ (3 * 966 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 966 ∧ (6 * k + 5).Prime ∧ (3 * 966 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_967 (hnp : ¬ (3 * 967 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 967 ∧ (6 * k + 5).Prime ∧ (3 * 967 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_968 (hnp : ¬ (3 * 968 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 968 ∧ (6 * k + 5).Prime ∧ (3 * 968 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_969 (hnp : ¬ (3 * 969 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 969 ∧ (6 * k + 5).Prime ∧ (3 * 969 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_970 (hnp : ¬ (3 * 970 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 970 ∧ (6 * k + 5).Prime ∧ (3 * 970 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 (hnp : ¬ (3 * 971 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 971 ∧ (6 * k + 5).Prime ∧ (3 * 971 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_972 (hnp : ¬ (3 * 972 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 972 ∧ (6 * k + 5).Prime ∧ (3 * 972 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_973 (hnp : ¬ (3 * 973 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 973 ∧ (6 * k + 5).Prime ∧ (3 * 973 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_974 (hnp : ¬ (3 * 974 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 974 ∧ (6 * k + 5).Prime ∧ (3 * 974 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_975 (hnp : ¬ (3 * 975 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 975 ∧ (6 * k + 5).Prime ∧ (3 * 975 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_976 (hnp : ¬ (3 * 976 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 976 ∧ (6 * k + 5).Prime ∧ (3 * 976 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_977 (hnp : ¬ (3 * 977 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 977 ∧ (6 * k + 5).Prime ∧ (3 * 977 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_978 (hnp : ¬ (3 * 978 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 978 ∧ (6 * k + 5).Prime ∧ (3 * 978 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_979 (hnp : ¬ (3 * 979 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 979 ∧ (6 * k + 5).Prime ∧ (3 * 979 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_980 (hnp : ¬ (3 * 980 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 980 ∧ (6 * k + 5).Prime ∧ (3 * 980 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 (hnp : ¬ (3 * 981 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 981 ∧ (6 * k + 5).Prime ∧ (3 * 981 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_982 (hnp : ¬ (3 * 982 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 982 ∧ (6 * k + 5).Prime ∧ (3 * 982 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 (hnp : ¬ (3 * 983 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 983 ∧ (6 * k + 5).Prime ∧ (3 * 983 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_984 (hnp : ¬ (3 * 984 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 984 ∧ (6 * k + 5).Prime ∧ (3 * 984 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_985 (hnp : ¬ (3 * 985 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 985 ∧ (6 * k + 5).Prime ∧ (3 * 985 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_986 (hnp : ¬ (3 * 986 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 986 ∧ (6 * k + 5).Prime ∧ (3 * 986 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_987 (hnp : ¬ (3 * 987 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 987 ∧ (6 * k + 5).Prime ∧ (3 * 987 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_988 (hnp : ¬ (3 * 988 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 988 ∧ (6 * k + 5).Prime ∧ (3 * 988 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_989 (hnp : ¬ (3 * 989 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 989 ∧ (6 * k + 5).Prime ∧ (3 * 989 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_990 (hnp : ¬ (3 * 990 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 990 ∧ (6 * k + 5).Prime ∧ (3 * 990 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_991 (hnp : ¬ (3 * 991 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 991 ∧ (6 * k + 5).Prime ∧ (3 * 991 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_992 (hnp : ¬ (3 * 992 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 992 ∧ (6 * k + 5).Prime ∧ (3 * 992 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_993 (hnp : ¬ (3 * 993 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 993 ∧ (6 * k + 5).Prime ∧ (3 * 993 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_994 (hnp : ¬ (3 * 994 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 994 ∧ (6 * k + 5).Prime ∧ (3 * 994 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 (hnp : ¬ (3 * 995 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 995 ∧ (6 * k + 5).Prime ∧ (3 * 995 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_996 (hnp : ¬ (3 * 996 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 996 ∧ (6 * k + 5).Prime ∧ (3 * 996 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_997 (hnp : ¬ (3 * 997 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 997 ∧ (6 * k + 5).Prime ∧ (3 * 997 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_998 (hnp : ¬ (3 * 998 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 998 ∧ (6 * k + 5).Prime ∧ (3 * 998 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_999 (hnp : ¬ (3 * 999 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 999 ∧ (6 * k + 5).Prime ∧ (3 * 999 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000 (hnp : ¬ (3 * 1000 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1000 ∧ (6 * k + 5).Prime ∧ (3 * 1000 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1001 (hnp : ¬ (3 * 1001 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1001 ∧ (6 * k + 5).Prime ∧ (3 * 1001 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 (hnp : ¬ (3 * 1002 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1002 ∧ (6 * k + 5).Prime ∧ (3 * 1002 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 (hnp : ¬ (3 * 1003 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1003 ∧ (6 * k + 5).Prime ∧ (3 * 1003 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 (hnp : ¬ (3 * 1004 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1004 ∧ (6 * k + 5).Prime ∧ (3 * 1004 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 (hnp : ¬ (3 * 1005 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1005 ∧ (6 * k + 5).Prime ∧ (3 * 1005 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 (hnp : ¬ (3 * 1006 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1006 ∧ (6 * k + 5).Prime ∧ (3 * 1006 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1007 (hnp : ¬ (3 * 1007 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1007 ∧ (6 * k + 5).Prime ∧ (3 * 1007 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 (hnp : ¬ (3 * 1008 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1008 ∧ (6 * k + 5).Prime ∧ (3 * 1008 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 (hnp : ¬ (3 * 1009 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1009 ∧ (6 * k + 5).Prime ∧ (3 * 1009 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 (hnp : ¬ (3 * 1010 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1010 ∧ (6 * k + 5).Prime ∧ (3 * 1010 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 (hnp : ¬ (3 * 1011 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1011 ∧ (6 * k + 5).Prime ∧ (3 * 1011 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 (hnp : ¬ (3 * 1012 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1012 ∧ (6 * k + 5).Prime ∧ (3 * 1012 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1013 (hnp : ¬ (3 * 1013 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1013 ∧ (6 * k + 5).Prime ∧ (3 * 1013 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 (hnp : ¬ (3 * 1014 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1014 ∧ (6 * k + 5).Prime ∧ (3 * 1014 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 (hnp : ¬ (3 * 1015 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1015 ∧ (6 * k + 5).Prime ∧ (3 * 1015 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 (hnp : ¬ (3 * 1016 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1016 ∧ (6 * k + 5).Prime ∧ (3 * 1016 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1017 (hnp : ¬ (3 * 1017 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1017 ∧ (6 * k + 5).Prime ∧ (3 * 1017 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 (hnp : ¬ (3 * 1018 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1018 ∧ (6 * k + 5).Prime ∧ (3 * 1018 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 (hnp : ¬ (3 * 1019 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1019 ∧ (6 * k + 5).Prime ∧ (3 * 1019 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 (hnp : ¬ (3 * 1020 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1020 ∧ (6 * k + 5).Prime ∧ (3 * 1020 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1021 (hnp : ¬ (3 * 1021 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1021 ∧ (6 * k + 5).Prime ∧ (3 * 1021 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 (hnp : ¬ (3 * 1022 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1022 ∧ (6 * k + 5).Prime ∧ (3 * 1022 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1023 (hnp : ¬ (3 * 1023 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1023 ∧ (6 * k + 5).Prime ∧ (3 * 1023 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 (hnp : ¬ (3 * 1024 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1024 ∧ (6 * k + 5).Prime ∧ (3 * 1024 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 (hnp : ¬ (3 * 1025 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1025 ∧ (6 * k + 5).Prime ∧ (3 * 1025 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 (hnp : ¬ (3 * 1026 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1026 ∧ (6 * k + 5).Prime ∧ (3 * 1026 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1027 (hnp : ¬ (3 * 1027 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1027 ∧ (6 * k + 5).Prime ∧ (3 * 1027 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 (hnp : ¬ (3 * 1028 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1028 ∧ (6 * k + 5).Prime ∧ (3 * 1028 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 (hnp : ¬ (3 * 1029 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1029 ∧ (6 * k + 5).Prime ∧ (3 * 1029 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 (hnp : ¬ (3 * 1030 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1030 ∧ (6 * k + 5).Prime ∧ (3 * 1030 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 (hnp : ¬ (3 * 1031 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1031 ∧ (6 * k + 5).Prime ∧ (3 * 1031 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 (hnp : ¬ (3 * 1032 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1032 ∧ (6 * k + 5).Prime ∧ (3 * 1032 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 (hnp : ¬ (3 * 1033 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1033 ∧ (6 * k + 5).Prime ∧ (3 * 1033 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 (hnp : ¬ (3 * 1034 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1034 ∧ (6 * k + 5).Prime ∧ (3 * 1034 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 (hnp : ¬ (3 * 1035 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1035 ∧ (6 * k + 5).Prime ∧ (3 * 1035 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 (hnp : ¬ (3 * 1036 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1036 ∧ (6 * k + 5).Prime ∧ (3 * 1036 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1037 (hnp : ¬ (3 * 1037 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1037 ∧ (6 * k + 5).Prime ∧ (3 * 1037 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 (hnp : ¬ (3 * 1038 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1038 ∧ (6 * k + 5).Prime ∧ (3 * 1038 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 (hnp : ¬ (3 * 1039 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1039 ∧ (6 * k + 5).Prime ∧ (3 * 1039 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 (hnp : ¬ (3 * 1040 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1040 ∧ (6 * k + 5).Prime ∧ (3 * 1040 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1041 (hnp : ¬ (3 * 1041 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1041 ∧ (6 * k + 5).Prime ∧ (3 * 1041 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 (hnp : ¬ (3 * 1042 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1042 ∧ (6 * k + 5).Prime ∧ (3 * 1042 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 (hnp : ¬ (3 * 1043 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1043 ∧ (6 * k + 5).Prime ∧ (3 * 1043 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 (hnp : ¬ (3 * 1044 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1044 ∧ (6 * k + 5).Prime ∧ (3 * 1044 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 (hnp : ¬ (3 * 1045 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1045 ∧ (6 * k + 5).Prime ∧ (3 * 1045 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 (hnp : ¬ (3 * 1046 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1046 ∧ (6 * k + 5).Prime ∧ (3 * 1046 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 (hnp : ¬ (3 * 1047 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1047 ∧ (6 * k + 5).Prime ∧ (3 * 1047 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 (hnp : ¬ (3 * 1048 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1048 ∧ (6 * k + 5).Prime ∧ (3 * 1048 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 (hnp : ¬ (3 * 1049 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1049 ∧ (6 * k + 5).Prime ∧ (3 * 1049 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (hnp : ¬ (3 * 1050 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1050 ∧ (6 * k + 5).Prime ∧ (3 * 1050 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 (hnp : ¬ (3 * 1051 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1051 ∧ (6 * k + 5).Prime ∧ (3 * 1051 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 (hnp : ¬ (3 * 1052 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1052 ∧ (6 * k + 5).Prime ∧ (3 * 1052 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 (hnp : ¬ (3 * 1053 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1053 ∧ (6 * k + 5).Prime ∧ (3 * 1053 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 (hnp : ¬ (3 * 1054 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1054 ∧ (6 * k + 5).Prime ∧ (3 * 1054 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1055 (hnp : ¬ (3 * 1055 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1055 ∧ (6 * k + 5).Prime ∧ (3 * 1055 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 (hnp : ¬ (3 * 1056 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1056 ∧ (6 * k + 5).Prime ∧ (3 * 1056 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1057 (hnp : ¬ (3 * 1057 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1057 ∧ (6 * k + 5).Prime ∧ (3 * 1057 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 (hnp : ¬ (3 * 1058 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1058 ∧ (6 * k + 5).Prime ∧ (3 * 1058 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 (hnp : ¬ (3 * 1059 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1059 ∧ (6 * k + 5).Prime ∧ (3 * 1059 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 (hnp : ¬ (3 * 1060 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1060 ∧ (6 * k + 5).Prime ∧ (3 * 1060 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1061 (hnp : ¬ (3 * 1061 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1061 ∧ (6 * k + 5).Prime ∧ (3 * 1061 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 (hnp : ¬ (3 * 1062 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1062 ∧ (6 * k + 5).Prime ∧ (3 * 1062 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1063 (hnp : ¬ (3 * 1063 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1063 ∧ (6 * k + 5).Prime ∧ (3 * 1063 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 (hnp : ¬ (3 * 1064 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1064 ∧ (6 * k + 5).Prime ∧ (3 * 1064 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 (hnp : ¬ (3 * 1065 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1065 ∧ (6 * k + 5).Prime ∧ (3 * 1065 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨77, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 (hnp : ¬ (3 * 1066 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1066 ∧ (6 * k + 5).Prime ∧ (3 * 1066 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 (hnp : ¬ (3 * 1067 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1067 ∧ (6 * k + 5).Prime ∧ (3 * 1067 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 (hnp : ¬ (3 * 1068 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1068 ∧ (6 * k + 5).Prime ∧ (3 * 1068 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 (hnp : ¬ (3 * 1069 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1069 ∧ (6 * k + 5).Prime ∧ (3 * 1069 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 (hnp : ¬ (3 * 1070 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1070 ∧ (6 * k + 5).Prime ∧ (3 * 1070 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 (hnp : ¬ (3 * 1071 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1071 ∧ (6 * k + 5).Prime ∧ (3 * 1071 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 (hnp : ¬ (3 * 1072 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1072 ∧ (6 * k + 5).Prime ∧ (3 * 1072 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1073 (hnp : ¬ (3 * 1073 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1073 ∧ (6 * k + 5).Prime ∧ (3 * 1073 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 (hnp : ¬ (3 * 1074 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1074 ∧ (6 * k + 5).Prime ∧ (3 * 1074 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 (hnp : ¬ (3 * 1075 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1075 ∧ (6 * k + 5).Prime ∧ (3 * 1075 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 (hnp : ¬ (3 * 1076 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1076 ∧ (6 * k + 5).Prime ∧ (3 * 1076 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1077 (hnp : ¬ (3 * 1077 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1077 ∧ (6 * k + 5).Prime ∧ (3 * 1077 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 (hnp : ¬ (3 * 1078 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1078 ∧ (6 * k + 5).Prime ∧ (3 * 1078 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 (hnp : ¬ (3 * 1079 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1079 ∧ (6 * k + 5).Prime ∧ (3 * 1079 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 (hnp : ¬ (3 * 1080 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1080 ∧ (6 * k + 5).Prime ∧ (3 * 1080 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 (hnp : ¬ (3 * 1081 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1081 ∧ (6 * k + 5).Prime ∧ (3 * 1081 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 (hnp : ¬ (3 * 1082 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1082 ∧ (6 * k + 5).Prime ∧ (3 * 1082 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 (hnp : ¬ (3 * 1083 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1083 ∧ (6 * k + 5).Prime ∧ (3 * 1083 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_934_958 (m : ℕ) (hlo : 934 ≤ m) (hhi : m ≤ 958) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
private theorem block_959_983 (m : ℕ) (hlo : 959 ≤ m) (hhi : m ≤ 983) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
private theorem block_984_1008 (m : ℕ) (hlo : 984 ≤ m) (hhi : m ≤ 1008) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
private theorem block_1009_1033 (m : ℕ) (hlo : 1009 ≤ m) (hhi : m ≤ 1033) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
  · exact exists_1021 h0
  · exact exists_1022 h0
  · exact exists_1023 h0
  · exact exists_1024 h0
  · exact exists_1025 h0
  · exact exists_1026 h0
  · exact exists_1027 h0
  · exact exists_1028 h0
  · exact exists_1029 h0
  · exact exists_1030 h0
  · exact exists_1031 h0
  · exact exists_1032 h0
  · exact exists_1033 h0
private theorem block_1034_1058 (m : ℕ) (hlo : 1034 ≤ m) (hhi : m ≤ 1058) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
  · exact exists_1034 h0
  · exact exists_1035 h0
  · exact exists_1036 h0
  · exact exists_1037 h0
  · exact exists_1038 h0
  · exact exists_1039 h0
  · exact exists_1040 h0
  · exact exists_1041 h0
  · exact exists_1042 h0
  · exact exists_1043 h0
  · exact exists_1044 h0
  · exact exists_1045 h0
  · exact exists_1046 h0
  · exact exists_1047 h0
  · exact exists_1048 h0
  · exact exists_1049 h0
  · exact exists_1050 h0
  · exact exists_1051 h0
  · exact exists_1052 h0
  · exact exists_1053 h0
  · exact exists_1054 h0
  · exact exists_1055 h0
  · exact exists_1056 h0
  · exact exists_1057 h0
  · exact exists_1058 h0
private theorem block_1059_1083 (m : ℕ) (hlo : 1059 ≤ m) (hhi : m ≤ 1083) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
  · exact exists_1059 h0
  · exact exists_1060 h0
  · exact exists_1061 h0
  · exact exists_1062 h0
  · exact exists_1063 h0
  · exact exists_1064 h0
  · exact exists_1065 h0
  · exact exists_1066 h0
  · exact exists_1067 h0
  · exact exists_1068 h0
  · exact exists_1069 h0
  · exact exists_1070 h0
  · exact exists_1071 h0
  · exact exists_1072 h0
  · exact exists_1073 h0
  · exact exists_1074 h0
  · exact exists_1075 h0
  · exact exists_1076 h0
  · exact exists_1077 h0
  · exact exists_1078 h0
  · exact exists_1079 h0
  · exact exists_1080 h0
  · exact exists_1081 h0
  · exact exists_1082 h0
  · exact exists_1083 h0

private theorem of_range (m : ℕ) (hlo : 934 ≤ m) (hN : m ≤ 1083) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  rcases Nat.lt_or_ge m 959 with h959 | h959
  · exact block_934_958 m hlo (Nat.lt_succ_iff.mp h959) h0
  rcases Nat.lt_or_ge m 984 with h984 | h984
  · exact block_959_983 m h959 (Nat.lt_succ_iff.mp h984) h0
  rcases Nat.lt_or_ge m 1009 with h1009 | h1009
  · exact block_984_1008 m h984 (Nat.lt_succ_iff.mp h1009) h0
  rcases Nat.lt_or_ge m 1034 with h1034 | h1034
  · exact block_1009_1033 m h1009 (Nat.lt_succ_iff.mp h1034) h0
  rcases Nat.lt_or_ge m 1059 with h1059 | h1059
  · exact block_1034_1058 m h1034 (Nat.lt_succ_iff.mp h1059) h0
  exact block_1059_1083 m h1059 hN h0

def H1 : Prop := ∀ m : ℕ, 933 < m → m ≤ 1083 → ¬ (3 * m + 1).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime

def H2 : Prop := ∀ m : ℕ, 1083 < m → ¬ (3 * m + 1).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 934 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 1083
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
