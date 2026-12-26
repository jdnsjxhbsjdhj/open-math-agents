import OMAReductions.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a232109.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1 at m = 1082 (cases in [933, 1082]). -/

namespace OMA.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_933 (h1 : ¬ (3 * 933 + 2).Prime) (h2 : ¬ (3 * 933 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 933 ∧ (6 * k + 7).Prime ∧ (3 * 933 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_934 (h1 : ¬ (3 * 934 + 2).Prime) (h2 : ¬ (3 * 934 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 934 ∧ (6 * k + 7).Prime ∧ (3 * 934 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_935 (h1 : ¬ (3 * 935 + 2).Prime) (h2 : ¬ (3 * 935 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 935 ∧ (6 * k + 7).Prime ∧ (3 * 935 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_936 (h1 : ¬ (3 * 936 + 2).Prime) (h2 : ¬ (3 * 936 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 936 ∧ (6 * k + 7).Prime ∧ (3 * 936 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_937 (h1 : ¬ (3 * 937 + 2).Prime) (h2 : ¬ (3 * 937 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 937 ∧ (6 * k + 7).Prime ∧ (3 * 937 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_938 (h1 : ¬ (3 * 938 + 2).Prime) (h2 : ¬ (3 * 938 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 938 ∧ (6 * k + 7).Prime ∧ (3 * 938 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_939 (h1 : ¬ (3 * 939 + 2).Prime) (h2 : ¬ (3 * 939 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 939 ∧ (6 * k + 7).Prime ∧ (3 * 939 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_940 (h1 : ¬ (3 * 940 + 2).Prime) (h2 : ¬ (3 * 940 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 940 ∧ (6 * k + 7).Prime ∧ (3 * 940 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_941 (h1 : ¬ (3 * 941 + 2).Prime) (h2 : ¬ (3 * 941 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 941 ∧ (6 * k + 7).Prime ∧ (3 * 941 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_942 (h1 : ¬ (3 * 942 + 2).Prime) (h2 : ¬ (3 * 942 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 942 ∧ (6 * k + 7).Prime ∧ (3 * 942 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_943 (h1 : ¬ (3 * 943 + 2).Prime) (h2 : ¬ (3 * 943 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 943 ∧ (6 * k + 7).Prime ∧ (3 * 943 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_944 (h1 : ¬ (3 * 944 + 2).Prime) (h2 : ¬ (3 * 944 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 944 ∧ (6 * k + 7).Prime ∧ (3 * 944 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_945 (h1 : ¬ (3 * 945 + 2).Prime) (h2 : ¬ (3 * 945 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 945 ∧ (6 * k + 7).Prime ∧ (3 * 945 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_946 (h1 : ¬ (3 * 946 + 2).Prime) (h2 : ¬ (3 * 946 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 946 ∧ (6 * k + 7).Prime ∧ (3 * 946 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_947 (h1 : ¬ (3 * 947 + 2).Prime) (h2 : ¬ (3 * 947 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 947 ∧ (6 * k + 7).Prime ∧ (3 * 947 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_948 (h1 : ¬ (3 * 948 + 2).Prime) (h2 : ¬ (3 * 948 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 948 ∧ (6 * k + 7).Prime ∧ (3 * 948 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 (h1 : ¬ (3 * 949 + 2).Prime) (h2 : ¬ (3 * 949 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 949 ∧ (6 * k + 7).Prime ∧ (3 * 949 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_950 (h1 : ¬ (3 * 950 + 2).Prime) (h2 : ¬ (3 * 950 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 950 ∧ (6 * k + 7).Prime ∧ (3 * 950 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_951 (h1 : ¬ (3 * 951 + 2).Prime) (h2 : ¬ (3 * 951 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 951 ∧ (6 * k + 7).Prime ∧ (3 * 951 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨55, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_952 (h1 : ¬ (3 * 952 + 2).Prime) (h2 : ¬ (3 * 952 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 952 ∧ (6 * k + 7).Prime ∧ (3 * 952 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_953 (h1 : ¬ (3 * 953 + 2).Prime) (h2 : ¬ (3 * 953 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 953 ∧ (6 * k + 7).Prime ∧ (3 * 953 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_954 (h1 : ¬ (3 * 954 + 2).Prime) (h2 : ¬ (3 * 954 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 954 ∧ (6 * k + 7).Prime ∧ (3 * 954 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_955 (h1 : ¬ (3 * 955 + 2).Prime) (h2 : ¬ (3 * 955 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 955 ∧ (6 * k + 7).Prime ∧ (3 * 955 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_956 (h1 : ¬ (3 * 956 + 2).Prime) (h2 : ¬ (3 * 956 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 956 ∧ (6 * k + 7).Prime ∧ (3 * 956 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 (h1 : ¬ (3 * 957 + 2).Prime) (h2 : ¬ (3 * 957 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 957 ∧ (6 * k + 7).Prime ∧ (3 * 957 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_958 (h1 : ¬ (3 * 958 + 2).Prime) (h2 : ¬ (3 * 958 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 958 ∧ (6 * k + 7).Prime ∧ (3 * 958 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_959 (h1 : ¬ (3 * 959 + 2).Prime) (h2 : ¬ (3 * 959 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 959 ∧ (6 * k + 7).Prime ∧ (3 * 959 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_960 (h1 : ¬ (3 * 960 + 2).Prime) (h2 : ¬ (3 * 960 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 960 ∧ (6 * k + 7).Prime ∧ (3 * 960 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_961 (h1 : ¬ (3 * 961 + 2).Prime) (h2 : ¬ (3 * 961 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 961 ∧ (6 * k + 7).Prime ∧ (3 * 961 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_962 (h1 : ¬ (3 * 962 + 2).Prime) (h2 : ¬ (3 * 962 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 962 ∧ (6 * k + 7).Prime ∧ (3 * 962 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_963 (h1 : ¬ (3 * 963 + 2).Prime) (h2 : ¬ (3 * 963 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 963 ∧ (6 * k + 7).Prime ∧ (3 * 963 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_964 (h1 : ¬ (3 * 964 + 2).Prime) (h2 : ¬ (3 * 964 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 964 ∧ (6 * k + 7).Prime ∧ (3 * 964 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_965 (h1 : ¬ (3 * 965 + 2).Prime) (h2 : ¬ (3 * 965 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 965 ∧ (6 * k + 7).Prime ∧ (3 * 965 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_966 (h1 : ¬ (3 * 966 + 2).Prime) (h2 : ¬ (3 * 966 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 966 ∧ (6 * k + 7).Prime ∧ (3 * 966 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_967 (h1 : ¬ (3 * 967 + 2).Prime) (h2 : ¬ (3 * 967 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 967 ∧ (6 * k + 7).Prime ∧ (3 * 967 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_968 (h1 : ¬ (3 * 968 + 2).Prime) (h2 : ¬ (3 * 968 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 968 ∧ (6 * k + 7).Prime ∧ (3 * 968 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_969 (h1 : ¬ (3 * 969 + 2).Prime) (h2 : ¬ (3 * 969 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 969 ∧ (6 * k + 7).Prime ∧ (3 * 969 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_970 (h1 : ¬ (3 * 970 + 2).Prime) (h2 : ¬ (3 * 970 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 970 ∧ (6 * k + 7).Prime ∧ (3 * 970 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 (h1 : ¬ (3 * 971 + 2).Prime) (h2 : ¬ (3 * 971 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 971 ∧ (6 * k + 7).Prime ∧ (3 * 971 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_972 (h1 : ¬ (3 * 972 + 2).Prime) (h2 : ¬ (3 * 972 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 972 ∧ (6 * k + 7).Prime ∧ (3 * 972 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_973 (h1 : ¬ (3 * 973 + 2).Prime) (h2 : ¬ (3 * 973 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 973 ∧ (6 * k + 7).Prime ∧ (3 * 973 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_974 (h1 : ¬ (3 * 974 + 2).Prime) (h2 : ¬ (3 * 974 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 974 ∧ (6 * k + 7).Prime ∧ (3 * 974 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_975 (h1 : ¬ (3 * 975 + 2).Prime) (h2 : ¬ (3 * 975 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 975 ∧ (6 * k + 7).Prime ∧ (3 * 975 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_976 (h1 : ¬ (3 * 976 + 2).Prime) (h2 : ¬ (3 * 976 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 976 ∧ (6 * k + 7).Prime ∧ (3 * 976 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_977 (h1 : ¬ (3 * 977 + 2).Prime) (h2 : ¬ (3 * 977 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 977 ∧ (6 * k + 7).Prime ∧ (3 * 977 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_978 (h1 : ¬ (3 * 978 + 2).Prime) (h2 : ¬ (3 * 978 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 978 ∧ (6 * k + 7).Prime ∧ (3 * 978 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_979 (h1 : ¬ (3 * 979 + 2).Prime) (h2 : ¬ (3 * 979 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 979 ∧ (6 * k + 7).Prime ∧ (3 * 979 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_980 (h1 : ¬ (3 * 980 + 2).Prime) (h2 : ¬ (3 * 980 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 980 ∧ (6 * k + 7).Prime ∧ (3 * 980 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 (h1 : ¬ (3 * 981 + 2).Prime) (h2 : ¬ (3 * 981 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 981 ∧ (6 * k + 7).Prime ∧ (3 * 981 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_982 (h1 : ¬ (3 * 982 + 2).Prime) (h2 : ¬ (3 * 982 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 982 ∧ (6 * k + 7).Prime ∧ (3 * 982 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 (h1 : ¬ (3 * 983 + 2).Prime) (h2 : ¬ (3 * 983 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 983 ∧ (6 * k + 7).Prime ∧ (3 * 983 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_984 (h1 : ¬ (3 * 984 + 2).Prime) (h2 : ¬ (3 * 984 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 984 ∧ (6 * k + 7).Prime ∧ (3 * 984 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_985 (h1 : ¬ (3 * 985 + 2).Prime) (h2 : ¬ (3 * 985 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 985 ∧ (6 * k + 7).Prime ∧ (3 * 985 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_986 (h1 : ¬ (3 * 986 + 2).Prime) (h2 : ¬ (3 * 986 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 986 ∧ (6 * k + 7).Prime ∧ (3 * 986 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_987 (h1 : ¬ (3 * 987 + 2).Prime) (h2 : ¬ (3 * 987 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 987 ∧ (6 * k + 7).Prime ∧ (3 * 987 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_988 (h1 : ¬ (3 * 988 + 2).Prime) (h2 : ¬ (3 * 988 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 988 ∧ (6 * k + 7).Prime ∧ (3 * 988 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_989 (h1 : ¬ (3 * 989 + 2).Prime) (h2 : ¬ (3 * 989 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 989 ∧ (6 * k + 7).Prime ∧ (3 * 989 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_990 (h1 : ¬ (3 * 990 + 2).Prime) (h2 : ¬ (3 * 990 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 990 ∧ (6 * k + 7).Prime ∧ (3 * 990 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_991 (h1 : ¬ (3 * 991 + 2).Prime) (h2 : ¬ (3 * 991 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 991 ∧ (6 * k + 7).Prime ∧ (3 * 991 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_992 (h1 : ¬ (3 * 992 + 2).Prime) (h2 : ¬ (3 * 992 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 992 ∧ (6 * k + 7).Prime ∧ (3 * 992 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_993 (h1 : ¬ (3 * 993 + 2).Prime) (h2 : ¬ (3 * 993 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 993 ∧ (6 * k + 7).Prime ∧ (3 * 993 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_994 (h1 : ¬ (3 * 994 + 2).Prime) (h2 : ¬ (3 * 994 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 994 ∧ (6 * k + 7).Prime ∧ (3 * 994 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 (h1 : ¬ (3 * 995 + 2).Prime) (h2 : ¬ (3 * 995 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 995 ∧ (6 * k + 7).Prime ∧ (3 * 995 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_996 (h1 : ¬ (3 * 996 + 2).Prime) (h2 : ¬ (3 * 996 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 996 ∧ (6 * k + 7).Prime ∧ (3 * 996 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_997 (h1 : ¬ (3 * 997 + 2).Prime) (h2 : ¬ (3 * 997 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 997 ∧ (6 * k + 7).Prime ∧ (3 * 997 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_998 (h1 : ¬ (3 * 998 + 2).Prime) (h2 : ¬ (3 * 998 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 998 ∧ (6 * k + 7).Prime ∧ (3 * 998 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_999 (h1 : ¬ (3 * 999 + 2).Prime) (h2 : ¬ (3 * 999 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 999 ∧ (6 * k + 7).Prime ∧ (3 * 999 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1000 (h1 : ¬ (3 * 1000 + 2).Prime) (h2 : ¬ (3 * 1000 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1000 ∧ (6 * k + 7).Prime ∧ (3 * 1000 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001 (h1 : ¬ (3 * 1001 + 2).Prime) (h2 : ¬ (3 * 1001 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1001 ∧ (6 * k + 7).Prime ∧ (3 * 1001 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 (h1 : ¬ (3 * 1002 + 2).Prime) (h2 : ¬ (3 * 1002 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1002 ∧ (6 * k + 7).Prime ∧ (3 * 1002 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1003 (h1 : ¬ (3 * 1003 + 2).Prime) (h2 : ¬ (3 * 1003 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1003 ∧ (6 * k + 7).Prime ∧ (3 * 1003 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1004 (h1 : ¬ (3 * 1004 + 2).Prime) (h2 : ¬ (3 * 1004 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1004 ∧ (6 * k + 7).Prime ∧ (3 * 1004 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 (h1 : ¬ (3 * 1005 + 2).Prime) (h2 : ¬ (3 * 1005 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1005 ∧ (6 * k + 7).Prime ∧ (3 * 1005 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 (h1 : ¬ (3 * 1006 + 2).Prime) (h2 : ¬ (3 * 1006 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1006 ∧ (6 * k + 7).Prime ∧ (3 * 1006 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1007 (h1 : ¬ (3 * 1007 + 2).Prime) (h2 : ¬ (3 * 1007 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1007 ∧ (6 * k + 7).Prime ∧ (3 * 1007 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1008 (h1 : ¬ (3 * 1008 + 2).Prime) (h2 : ¬ (3 * 1008 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1008 ∧ (6 * k + 7).Prime ∧ (3 * 1008 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 (h1 : ¬ (3 * 1009 + 2).Prime) (h2 : ¬ (3 * 1009 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1009 ∧ (6 * k + 7).Prime ∧ (3 * 1009 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 (h1 : ¬ (3 * 1010 + 2).Prime) (h2 : ¬ (3 * 1010 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1010 ∧ (6 * k + 7).Prime ∧ (3 * 1010 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 (h1 : ¬ (3 * 1011 + 2).Prime) (h2 : ¬ (3 * 1011 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1011 ∧ (6 * k + 7).Prime ∧ (3 * 1011 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 (h1 : ¬ (3 * 1012 + 2).Prime) (h2 : ¬ (3 * 1012 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1012 ∧ (6 * k + 7).Prime ∧ (3 * 1012 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1013 (h1 : ¬ (3 * 1013 + 2).Prime) (h2 : ¬ (3 * 1013 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1013 ∧ (6 * k + 7).Prime ∧ (3 * 1013 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1014 (h1 : ¬ (3 * 1014 + 2).Prime) (h2 : ¬ (3 * 1014 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1014 ∧ (6 * k + 7).Prime ∧ (3 * 1014 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 (h1 : ¬ (3 * 1015 + 2).Prime) (h2 : ¬ (3 * 1015 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1015 ∧ (6 * k + 7).Prime ∧ (3 * 1015 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 (h1 : ¬ (3 * 1016 + 2).Prime) (h2 : ¬ (3 * 1016 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1016 ∧ (6 * k + 7).Prime ∧ (3 * 1016 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 (h1 : ¬ (3 * 1017 + 2).Prime) (h2 : ¬ (3 * 1017 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1017 ∧ (6 * k + 7).Prime ∧ (3 * 1017 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 (h1 : ¬ (3 * 1018 + 2).Prime) (h2 : ¬ (3 * 1018 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1018 ∧ (6 * k + 7).Prime ∧ (3 * 1018 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 (h1 : ¬ (3 * 1019 + 2).Prime) (h2 : ¬ (3 * 1019 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1019 ∧ (6 * k + 7).Prime ∧ (3 * 1019 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 (h1 : ¬ (3 * 1020 + 2).Prime) (h2 : ¬ (3 * 1020 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1020 ∧ (6 * k + 7).Prime ∧ (3 * 1020 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 (h1 : ¬ (3 * 1021 + 2).Prime) (h2 : ¬ (3 * 1021 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1021 ∧ (6 * k + 7).Prime ∧ (3 * 1021 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 (h1 : ¬ (3 * 1022 + 2).Prime) (h2 : ¬ (3 * 1022 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1022 ∧ (6 * k + 7).Prime ∧ (3 * 1022 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 (h1 : ¬ (3 * 1023 + 2).Prime) (h2 : ¬ (3 * 1023 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1023 ∧ (6 * k + 7).Prime ∧ (3 * 1023 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 (h1 : ¬ (3 * 1024 + 2).Prime) (h2 : ¬ (3 * 1024 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1024 ∧ (6 * k + 7).Prime ∧ (3 * 1024 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 (h1 : ¬ (3 * 1025 + 2).Prime) (h2 : ¬ (3 * 1025 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1025 ∧ (6 * k + 7).Prime ∧ (3 * 1025 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 (h1 : ¬ (3 * 1026 + 2).Prime) (h2 : ¬ (3 * 1026 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1026 ∧ (6 * k + 7).Prime ∧ (3 * 1026 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1027 (h1 : ¬ (3 * 1027 + 2).Prime) (h2 : ¬ (3 * 1027 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1027 ∧ (6 * k + 7).Prime ∧ (3 * 1027 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1028 (h1 : ¬ (3 * 1028 + 2).Prime) (h2 : ¬ (3 * 1028 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1028 ∧ (6 * k + 7).Prime ∧ (3 * 1028 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1029 (h1 : ¬ (3 * 1029 + 2).Prime) (h2 : ¬ (3 * 1029 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1029 ∧ (6 * k + 7).Prime ∧ (3 * 1029 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1030 (h1 : ¬ (3 * 1030 + 2).Prime) (h2 : ¬ (3 * 1030 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1030 ∧ (6 * k + 7).Prime ∧ (3 * 1030 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 (h1 : ¬ (3 * 1031 + 2).Prime) (h2 : ¬ (3 * 1031 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1031 ∧ (6 * k + 7).Prime ∧ (3 * 1031 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 (h1 : ¬ (3 * 1032 + 2).Prime) (h2 : ¬ (3 * 1032 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1032 ∧ (6 * k + 7).Prime ∧ (3 * 1032 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 (h1 : ¬ (3 * 1033 + 2).Prime) (h2 : ¬ (3 * 1033 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1033 ∧ (6 * k + 7).Prime ∧ (3 * 1033 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 (h1 : ¬ (3 * 1034 + 2).Prime) (h2 : ¬ (3 * 1034 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1034 ∧ (6 * k + 7).Prime ∧ (3 * 1034 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 (h1 : ¬ (3 * 1035 + 2).Prime) (h2 : ¬ (3 * 1035 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1035 ∧ (6 * k + 7).Prime ∧ (3 * 1035 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 (h1 : ¬ (3 * 1036 + 2).Prime) (h2 : ¬ (3 * 1036 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1036 ∧ (6 * k + 7).Prime ∧ (3 * 1036 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 (h1 : ¬ (3 * 1037 + 2).Prime) (h2 : ¬ (3 * 1037 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1037 ∧ (6 * k + 7).Prime ∧ (3 * 1037 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 (h1 : ¬ (3 * 1038 + 2).Prime) (h2 : ¬ (3 * 1038 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1038 ∧ (6 * k + 7).Prime ∧ (3 * 1038 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1039 (h1 : ¬ (3 * 1039 + 2).Prime) (h2 : ¬ (3 * 1039 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1039 ∧ (6 * k + 7).Prime ∧ (3 * 1039 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1040 (h1 : ¬ (3 * 1040 + 2).Prime) (h2 : ¬ (3 * 1040 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1040 ∧ (6 * k + 7).Prime ∧ (3 * 1040 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 (h1 : ¬ (3 * 1041 + 2).Prime) (h2 : ¬ (3 * 1041 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1041 ∧ (6 * k + 7).Prime ∧ (3 * 1041 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 (h1 : ¬ (3 * 1042 + 2).Prime) (h2 : ¬ (3 * 1042 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1042 ∧ (6 * k + 7).Prime ∧ (3 * 1042 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 (h1 : ¬ (3 * 1043 + 2).Prime) (h2 : ¬ (3 * 1043 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1043 ∧ (6 * k + 7).Prime ∧ (3 * 1043 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 (h1 : ¬ (3 * 1044 + 2).Prime) (h2 : ¬ (3 * 1044 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1044 ∧ (6 * k + 7).Prime ∧ (3 * 1044 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1045 (h1 : ¬ (3 * 1045 + 2).Prime) (h2 : ¬ (3 * 1045 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1045 ∧ (6 * k + 7).Prime ∧ (3 * 1045 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1046 (h1 : ¬ (3 * 1046 + 2).Prime) (h2 : ¬ (3 * 1046 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1046 ∧ (6 * k + 7).Prime ∧ (3 * 1046 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 (h1 : ¬ (3 * 1047 + 2).Prime) (h2 : ¬ (3 * 1047 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1047 ∧ (6 * k + 7).Prime ∧ (3 * 1047 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 (h1 : ¬ (3 * 1048 + 2).Prime) (h2 : ¬ (3 * 1048 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1048 ∧ (6 * k + 7).Prime ∧ (3 * 1048 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 (h1 : ¬ (3 * 1049 + 2).Prime) (h2 : ¬ (3 * 1049 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1049 ∧ (6 * k + 7).Prime ∧ (3 * 1049 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (h1 : ¬ (3 * 1050 + 2).Prime) (h2 : ¬ (3 * 1050 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1050 ∧ (6 * k + 7).Prime ∧ (3 * 1050 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 (h1 : ¬ (3 * 1051 + 2).Prime) (h2 : ¬ (3 * 1051 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1051 ∧ (6 * k + 7).Prime ∧ (3 * 1051 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 (h1 : ¬ (3 * 1052 + 2).Prime) (h2 : ¬ (3 * 1052 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1052 ∧ (6 * k + 7).Prime ∧ (3 * 1052 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 (h1 : ¬ (3 * 1053 + 2).Prime) (h2 : ¬ (3 * 1053 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1053 ∧ (6 * k + 7).Prime ∧ (3 * 1053 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 (h1 : ¬ (3 * 1054 + 2).Prime) (h2 : ¬ (3 * 1054 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1054 ∧ (6 * k + 7).Prime ∧ (3 * 1054 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1055 (h1 : ¬ (3 * 1055 + 2).Prime) (h2 : ¬ (3 * 1055 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1055 ∧ (6 * k + 7).Prime ∧ (3 * 1055 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1056 (h1 : ¬ (3 * 1056 + 2).Prime) (h2 : ¬ (3 * 1056 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1056 ∧ (6 * k + 7).Prime ∧ (3 * 1056 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 (h1 : ¬ (3 * 1057 + 2).Prime) (h2 : ¬ (3 * 1057 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1057 ∧ (6 * k + 7).Prime ∧ (3 * 1057 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 (h1 : ¬ (3 * 1058 + 2).Prime) (h2 : ¬ (3 * 1058 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1058 ∧ (6 * k + 7).Prime ∧ (3 * 1058 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 (h1 : ¬ (3 * 1059 + 2).Prime) (h2 : ¬ (3 * 1059 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1059 ∧ (6 * k + 7).Prime ∧ (3 * 1059 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 (h1 : ¬ (3 * 1060 + 2).Prime) (h2 : ¬ (3 * 1060 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1060 ∧ (6 * k + 7).Prime ∧ (3 * 1060 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 (h1 : ¬ (3 * 1061 + 2).Prime) (h2 : ¬ (3 * 1061 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1061 ∧ (6 * k + 7).Prime ∧ (3 * 1061 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 (h1 : ¬ (3 * 1062 + 2).Prime) (h2 : ¬ (3 * 1062 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1062 ∧ (6 * k + 7).Prime ∧ (3 * 1062 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1063 (h1 : ¬ (3 * 1063 + 2).Prime) (h2 : ¬ (3 * 1063 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1063 ∧ (6 * k + 7).Prime ∧ (3 * 1063 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1064 (h1 : ¬ (3 * 1064 + 2).Prime) (h2 : ¬ (3 * 1064 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1064 ∧ (6 * k + 7).Prime ∧ (3 * 1064 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 (h1 : ¬ (3 * 1065 + 2).Prime) (h2 : ¬ (3 * 1065 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1065 ∧ (6 * k + 7).Prime ∧ (3 * 1065 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 (h1 : ¬ (3 * 1066 + 2).Prime) (h2 : ¬ (3 * 1066 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1066 ∧ (6 * k + 7).Prime ∧ (3 * 1066 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1067 (h1 : ¬ (3 * 1067 + 2).Prime) (h2 : ¬ (3 * 1067 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1067 ∧ (6 * k + 7).Prime ∧ (3 * 1067 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1068 (h1 : ¬ (3 * 1068 + 2).Prime) (h2 : ¬ (3 * 1068 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1068 ∧ (6 * k + 7).Prime ∧ (3 * 1068 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1069 (h1 : ¬ (3 * 1069 + 2).Prime) (h2 : ¬ (3 * 1069 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1069 ∧ (6 * k + 7).Prime ∧ (3 * 1069 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1070 (h1 : ¬ (3 * 1070 + 2).Prime) (h2 : ¬ (3 * 1070 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1070 ∧ (6 * k + 7).Prime ∧ (3 * 1070 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 (h1 : ¬ (3 * 1071 + 2).Prime) (h2 : ¬ (3 * 1071 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1071 ∧ (6 * k + 7).Prime ∧ (3 * 1071 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 (h1 : ¬ (3 * 1072 + 2).Prime) (h2 : ¬ (3 * 1072 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1072 ∧ (6 * k + 7).Prime ∧ (3 * 1072 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1073 (h1 : ¬ (3 * 1073 + 2).Prime) (h2 : ¬ (3 * 1073 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1073 ∧ (6 * k + 7).Prime ∧ (3 * 1073 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1074 (h1 : ¬ (3 * 1074 + 2).Prime) (h2 : ¬ (3 * 1074 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1074 ∧ (6 * k + 7).Prime ∧ (3 * 1074 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 (h1 : ¬ (3 * 1075 + 2).Prime) (h2 : ¬ (3 * 1075 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1075 ∧ (6 * k + 7).Prime ∧ (3 * 1075 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 (h1 : ¬ (3 * 1076 + 2).Prime) (h2 : ¬ (3 * 1076 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1076 ∧ (6 * k + 7).Prime ∧ (3 * 1076 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 (h1 : ¬ (3 * 1077 + 2).Prime) (h2 : ¬ (3 * 1077 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1077 ∧ (6 * k + 7).Prime ∧ (3 * 1077 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 (h1 : ¬ (3 * 1078 + 2).Prime) (h2 : ¬ (3 * 1078 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1078 ∧ (6 * k + 7).Prime ∧ (3 * 1078 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 (h1 : ¬ (3 * 1079 + 2).Prime) (h2 : ¬ (3 * 1079 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1079 ∧ (6 * k + 7).Prime ∧ (3 * 1079 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 (h1 : ¬ (3 * 1080 + 2).Prime) (h2 : ¬ (3 * 1080 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1080 ∧ (6 * k + 7).Prime ∧ (3 * 1080 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 (h1 : ¬ (3 * 1081 + 2).Prime) (h2 : ¬ (3 * 1081 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1081 ∧ (6 * k + 7).Prime ∧ (3 * 1081 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 (h1 : ¬ (3 * 1082 + 2).Prime) (h2 : ¬ (3 * 1082 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1082 ∧ (6 * k + 7).Prime ∧ (3 * 1082 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2

private theorem block_933_957 (m : ℕ) (hlo : 933 ≤ m) (hhi : m ≤ 957) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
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
  · exact exists_951 h0 h1
  · exact exists_952 h0 h1
  · exact exists_953 h0 h1
  · exact exists_954 h0 h1
  · exact exists_955 h0 h1
  · exact exists_956 h0 h1
  · exact exists_957 h0 h1
private theorem block_958_982 (m : ℕ) (hlo : 958 ≤ m) (hhi : m ≤ 982) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_958 h0 h1
  · exact exists_959 h0 h1
  · exact exists_960 h0 h1
  · exact exists_961 h0 h1
  · exact exists_962 h0 h1
  · exact exists_963 h0 h1
  · exact exists_964 h0 h1
  · exact exists_965 h0 h1
  · exact exists_966 h0 h1
  · exact exists_967 h0 h1
  · exact exists_968 h0 h1
  · exact exists_969 h0 h1
  · exact exists_970 h0 h1
  · exact exists_971 h0 h1
  · exact exists_972 h0 h1
  · exact exists_973 h0 h1
  · exact exists_974 h0 h1
  · exact exists_975 h0 h1
  · exact exists_976 h0 h1
  · exact exists_977 h0 h1
  · exact exists_978 h0 h1
  · exact exists_979 h0 h1
  · exact exists_980 h0 h1
  · exact exists_981 h0 h1
  · exact exists_982 h0 h1
private theorem block_983_1007 (m : ℕ) (hlo : 983 ≤ m) (hhi : m ≤ 1007) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_983 h0 h1
  · exact exists_984 h0 h1
  · exact exists_985 h0 h1
  · exact exists_986 h0 h1
  · exact exists_987 h0 h1
  · exact exists_988 h0 h1
  · exact exists_989 h0 h1
  · exact exists_990 h0 h1
  · exact exists_991 h0 h1
  · exact exists_992 h0 h1
  · exact exists_993 h0 h1
  · exact exists_994 h0 h1
  · exact exists_995 h0 h1
  · exact exists_996 h0 h1
  · exact exists_997 h0 h1
  · exact exists_998 h0 h1
  · exact exists_999 h0 h1
  · exact exists_1000 h0 h1
  · exact exists_1001 h0 h1
  · exact exists_1002 h0 h1
  · exact exists_1003 h0 h1
  · exact exists_1004 h0 h1
  · exact exists_1005 h0 h1
  · exact exists_1006 h0 h1
  · exact exists_1007 h0 h1
private theorem block_1008_1032 (m : ℕ) (hlo : 1008 ≤ m) (hhi : m ≤ 1032) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_1008 h0 h1
  · exact exists_1009 h0 h1
  · exact exists_1010 h0 h1
  · exact exists_1011 h0 h1
  · exact exists_1012 h0 h1
  · exact exists_1013 h0 h1
  · exact exists_1014 h0 h1
  · exact exists_1015 h0 h1
  · exact exists_1016 h0 h1
  · exact exists_1017 h0 h1
  · exact exists_1018 h0 h1
  · exact exists_1019 h0 h1
  · exact exists_1020 h0 h1
  · exact exists_1021 h0 h1
  · exact exists_1022 h0 h1
  · exact exists_1023 h0 h1
  · exact exists_1024 h0 h1
  · exact exists_1025 h0 h1
  · exact exists_1026 h0 h1
  · exact exists_1027 h0 h1
  · exact exists_1028 h0 h1
  · exact exists_1029 h0 h1
  · exact exists_1030 h0 h1
  · exact exists_1031 h0 h1
  · exact exists_1032 h0 h1
private theorem block_1033_1057 (m : ℕ) (hlo : 1033 ≤ m) (hhi : m ≤ 1057) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_1033 h0 h1
  · exact exists_1034 h0 h1
  · exact exists_1035 h0 h1
  · exact exists_1036 h0 h1
  · exact exists_1037 h0 h1
  · exact exists_1038 h0 h1
  · exact exists_1039 h0 h1
  · exact exists_1040 h0 h1
  · exact exists_1041 h0 h1
  · exact exists_1042 h0 h1
  · exact exists_1043 h0 h1
  · exact exists_1044 h0 h1
  · exact exists_1045 h0 h1
  · exact exists_1046 h0 h1
  · exact exists_1047 h0 h1
  · exact exists_1048 h0 h1
  · exact exists_1049 h0 h1
  · exact exists_1050 h0 h1
  · exact exists_1051 h0 h1
  · exact exists_1052 h0 h1
  · exact exists_1053 h0 h1
  · exact exists_1054 h0 h1
  · exact exists_1055 h0 h1
  · exact exists_1056 h0 h1
  · exact exists_1057 h0 h1
private theorem block_1058_1082 (m : ℕ) (hlo : 1058 ≤ m) (hhi : m ≤ 1082) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_1058 h0 h1
  · exact exists_1059 h0 h1
  · exact exists_1060 h0 h1
  · exact exists_1061 h0 h1
  · exact exists_1062 h0 h1
  · exact exists_1063 h0 h1
  · exact exists_1064 h0 h1
  · exact exists_1065 h0 h1
  · exact exists_1066 h0 h1
  · exact exists_1067 h0 h1
  · exact exists_1068 h0 h1
  · exact exists_1069 h0 h1
  · exact exists_1070 h0 h1
  · exact exists_1071 h0 h1
  · exact exists_1072 h0 h1
  · exact exists_1073 h0 h1
  · exact exists_1074 h0 h1
  · exact exists_1075 h0 h1
  · exact exists_1076 h0 h1
  · exact exists_1077 h0 h1
  · exact exists_1078 h0 h1
  · exact exists_1079 h0 h1
  · exact exists_1080 h0 h1
  · exact exists_1081 h0 h1
  · exact exists_1082 h0 h1

private theorem of_range (m : ℕ) (hlo : 933 ≤ m) (hN : m ≤ 1082) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  rcases Nat.lt_or_ge m 958 with h958 | h958
  · exact block_933_957 m hlo (Nat.lt_succ_iff.mp h958) h0 h1
  rcases Nat.lt_or_ge m 983 with h983 | h983
  · exact block_958_982 m h958 (Nat.lt_succ_iff.mp h983) h0 h1
  rcases Nat.lt_or_ge m 1008 with h1008 | h1008
  · exact block_983_1007 m h983 (Nat.lt_succ_iff.mp h1008) h0 h1
  rcases Nat.lt_or_ge m 1033 with h1033 | h1033
  · exact block_1008_1032 m h1008 (Nat.lt_succ_iff.mp h1033) h0 h1
  rcases Nat.lt_or_ge m 1058 with h1058 | h1058
  · exact block_1033_1057 m h1033 (Nat.lt_succ_iff.mp h1058) h0 h1
  exact block_1058_1082 m h1058 hN h0 h1

def H1 : Prop := ∀ m : ℕ, 932 < m → m ≤ 1082 → ¬ (3 * m + 2).Prime → ¬ (3 * m + 5).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime

def H2 : Prop := ∀ m : ℕ, 1082 < m → ¬ (3 * m + 2).Prime → ¬ (3 * m + 5).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1
  have hl : 933 ≤ m := by omega
  exact of_range m hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0 a1
  by_cases hle : m ≤ 1082
  · exact h1 m hlo hle a0 a1
  · exact h2 m (by omega) a0 a1

end OMA.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
