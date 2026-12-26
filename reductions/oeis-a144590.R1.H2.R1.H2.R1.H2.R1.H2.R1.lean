import OMAReductions.R_oeis_a144590_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a144590.R1.H2.R1.H2.R1.H2.R1 at p = 1150 (cases in [1001, 1150]). -/

namespace OMA.R_oeis_a144590_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1001 (hp : Nat.Prime 1001) (h1 : ¬ (1001 - 2).Prime) (h2 : ¬ (1001 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1001 :=
  by exact absurd hp (by norm_num)
private theorem exists_1002 (hp : Nat.Prime 1002) (h1 : ¬ (1002 - 2).Prime) (h2 : ¬ (1002 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1002 :=
  by exact absurd hp (by norm_num)
private theorem exists_1003 (hp : Nat.Prime 1003) (h1 : ¬ (1003 - 2).Prime) (h2 : ¬ (1003 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1003 :=
  by exact absurd hp (by norm_num)
private theorem exists_1004 (hp : Nat.Prime 1004) (h1 : ¬ (1004 - 2).Prime) (h2 : ¬ (1004 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1004 :=
  by exact absurd hp (by norm_num)
private theorem exists_1005 (hp : Nat.Prime 1005) (h1 : ¬ (1005 - 2).Prime) (h2 : ¬ (1005 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1005 :=
  by exact absurd hp (by norm_num)
private theorem exists_1006 (hp : Nat.Prime 1006) (h1 : ¬ (1006 - 2).Prime) (h2 : ¬ (1006 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1006 :=
  by exact absurd hp (by norm_num)
private theorem exists_1007 (hp : Nat.Prime 1007) (h1 : ¬ (1007 - 2).Prime) (h2 : ¬ (1007 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1007 :=
  by exact absurd hp (by norm_num)
private theorem exists_1008 (hp : Nat.Prime 1008) (h1 : ¬ (1008 - 2).Prime) (h2 : ¬ (1008 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1008 :=
  by exact absurd hp (by norm_num)
private theorem exists_1009 (hp : Nat.Prime 1009) (h1 : ¬ (1009 - 2).Prime) (h2 : ¬ (1009 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1009 :=
  ⟨997, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 (hp : Nat.Prime 1010) (h1 : ¬ (1010 - 2).Prime) (h2 : ¬ (1010 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1010 :=
  by exact absurd hp (by norm_num)
private theorem exists_1011 (hp : Nat.Prime 1011) (h1 : ¬ (1011 - 2).Prime) (h2 : ¬ (1011 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1011 :=
  by exact absurd hp (by norm_num)
private theorem exists_1012 (hp : Nat.Prime 1012) (h1 : ¬ (1012 - 2).Prime) (h2 : ¬ (1012 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1012 :=
  by exact absurd hp (by norm_num)
private theorem exists_1013 (hp : Nat.Prime 1013) (h1 : ¬ (1013 - 2).Prime) (h2 : ¬ (1013 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1013 :=
  ⟨983, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 (hp : Nat.Prime 1014) (h1 : ¬ (1014 - 2).Prime) (h2 : ¬ (1014 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1014 :=
  by exact absurd hp (by norm_num)
private theorem exists_1015 (hp : Nat.Prime 1015) (h1 : ¬ (1015 - 2).Prime) (h2 : ¬ (1015 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1015 :=
  by exact absurd hp (by norm_num)
private theorem exists_1016 (hp : Nat.Prime 1016) (h1 : ¬ (1016 - 2).Prime) (h2 : ¬ (1016 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1016 :=
  by exact absurd hp (by norm_num)
private theorem exists_1017 (hp : Nat.Prime 1017) (h1 : ¬ (1017 - 2).Prime) (h2 : ¬ (1017 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1017 :=
  by exact absurd hp (by norm_num)
private theorem exists_1018 (hp : Nat.Prime 1018) (h1 : ¬ (1018 - 2).Prime) (h2 : ¬ (1018 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1018 :=
  by exact absurd hp (by norm_num)
private theorem exists_1019 (hp : Nat.Prime 1019) (h1 : ¬ (1019 - 2).Prime) (h2 : ¬ (1019 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1019 :=
  by exact absurd (by norm_num : Nat.Prime 1013) h2
private theorem exists_1020 (hp : Nat.Prime 1020) (h1 : ¬ (1020 - 2).Prime) (h2 : ¬ (1020 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1020 :=
  by exact absurd hp (by norm_num)
private theorem exists_1021 (hp : Nat.Prime 1021) (h1 : ¬ (1021 - 2).Prime) (h2 : ¬ (1021 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1021 :=
  by exact absurd (by norm_num : Nat.Prime 1019) h1
private theorem exists_1022 (hp : Nat.Prime 1022) (h1 : ¬ (1022 - 2).Prime) (h2 : ¬ (1022 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1022 :=
  by exact absurd hp (by norm_num)
private theorem exists_1023 (hp : Nat.Prime 1023) (h1 : ¬ (1023 - 2).Prime) (h2 : ¬ (1023 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1023 :=
  by exact absurd hp (by norm_num)
private theorem exists_1024 (hp : Nat.Prime 1024) (h1 : ¬ (1024 - 2).Prime) (h2 : ¬ (1024 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1024 :=
  by exact absurd hp (by norm_num)
private theorem exists_1025 (hp : Nat.Prime 1025) (h1 : ¬ (1025 - 2).Prime) (h2 : ¬ (1025 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1025 :=
  by exact absurd hp (by norm_num)
private theorem exists_1026 (hp : Nat.Prime 1026) (h1 : ¬ (1026 - 2).Prime) (h2 : ¬ (1026 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1026 :=
  by exact absurd hp (by norm_num)
private theorem exists_1027 (hp : Nat.Prime 1027) (h1 : ¬ (1027 - 2).Prime) (h2 : ¬ (1027 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1027 :=
  by exact absurd hp (by norm_num)
private theorem exists_1028 (hp : Nat.Prime 1028) (h1 : ¬ (1028 - 2).Prime) (h2 : ¬ (1028 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1028 :=
  by exact absurd hp (by norm_num)
private theorem exists_1029 (hp : Nat.Prime 1029) (h1 : ¬ (1029 - 2).Prime) (h2 : ¬ (1029 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1029 :=
  by exact absurd hp (by norm_num)
private theorem exists_1030 (hp : Nat.Prime 1030) (h1 : ¬ (1030 - 2).Prime) (h2 : ¬ (1030 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1030 :=
  by exact absurd hp (by norm_num)
private theorem exists_1031 (hp : Nat.Prime 1031) (h1 : ¬ (1031 - 2).Prime) (h2 : ¬ (1031 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1031 :=
  ⟨1019, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 (hp : Nat.Prime 1032) (h1 : ¬ (1032 - 2).Prime) (h2 : ¬ (1032 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1032 :=
  by exact absurd hp (by norm_num)
private theorem exists_1033 (hp : Nat.Prime 1033) (h1 : ¬ (1033 - 2).Prime) (h2 : ¬ (1033 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1033 :=
  by exact absurd (by norm_num : Nat.Prime 1031) h1
private theorem exists_1034 (hp : Nat.Prime 1034) (h1 : ¬ (1034 - 2).Prime) (h2 : ¬ (1034 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1034 :=
  by exact absurd hp (by norm_num)
private theorem exists_1035 (hp : Nat.Prime 1035) (h1 : ¬ (1035 - 2).Prime) (h2 : ¬ (1035 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1035 :=
  by exact absurd hp (by norm_num)
private theorem exists_1036 (hp : Nat.Prime 1036) (h1 : ¬ (1036 - 2).Prime) (h2 : ¬ (1036 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1036 :=
  by exact absurd hp (by norm_num)
private theorem exists_1037 (hp : Nat.Prime 1037) (h1 : ¬ (1037 - 2).Prime) (h2 : ¬ (1037 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1037 :=
  by exact absurd hp (by norm_num)
private theorem exists_1038 (hp : Nat.Prime 1038) (h1 : ¬ (1038 - 2).Prime) (h2 : ¬ (1038 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1038 :=
  by exact absurd hp (by norm_num)
private theorem exists_1039 (hp : Nat.Prime 1039) (h1 : ¬ (1039 - 2).Prime) (h2 : ¬ (1039 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1039 :=
  by exact absurd (by norm_num : Nat.Prime 1033) h2
private theorem exists_1040 (hp : Nat.Prime 1040) (h1 : ¬ (1040 - 2).Prime) (h2 : ¬ (1040 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1040 :=
  by exact absurd hp (by norm_num)
private theorem exists_1041 (hp : Nat.Prime 1041) (h1 : ¬ (1041 - 2).Prime) (h2 : ¬ (1041 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1041 :=
  by exact absurd hp (by norm_num)
private theorem exists_1042 (hp : Nat.Prime 1042) (h1 : ¬ (1042 - 2).Prime) (h2 : ¬ (1042 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1042 :=
  by exact absurd hp (by norm_num)
private theorem exists_1043 (hp : Nat.Prime 1043) (h1 : ¬ (1043 - 2).Prime) (h2 : ¬ (1043 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1043 :=
  by exact absurd hp (by norm_num)
private theorem exists_1044 (hp : Nat.Prime 1044) (h1 : ¬ (1044 - 2).Prime) (h2 : ¬ (1044 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1044 :=
  by exact absurd hp (by norm_num)
private theorem exists_1045 (hp : Nat.Prime 1045) (h1 : ¬ (1045 - 2).Prime) (h2 : ¬ (1045 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1045 :=
  by exact absurd hp (by norm_num)
private theorem exists_1046 (hp : Nat.Prime 1046) (h1 : ¬ (1046 - 2).Prime) (h2 : ¬ (1046 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1046 :=
  by exact absurd hp (by norm_num)
private theorem exists_1047 (hp : Nat.Prime 1047) (h1 : ¬ (1047 - 2).Prime) (h2 : ¬ (1047 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1047 :=
  by exact absurd hp (by norm_num)
private theorem exists_1048 (hp : Nat.Prime 1048) (h1 : ¬ (1048 - 2).Prime) (h2 : ¬ (1048 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1048 :=
  by exact absurd hp (by norm_num)
private theorem exists_1049 (hp : Nat.Prime 1049) (h1 : ¬ (1049 - 2).Prime) (h2 : ¬ (1049 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1049 :=
  ⟨1019, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (hp : Nat.Prime 1050) (h1 : ¬ (1050 - 2).Prime) (h2 : ¬ (1050 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1050 :=
  by exact absurd hp (by norm_num)
private theorem exists_1051 (hp : Nat.Prime 1051) (h1 : ¬ (1051 - 2).Prime) (h2 : ¬ (1051 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1051 :=
  by exact absurd (by norm_num : Nat.Prime 1049) h1
private theorem exists_1052 (hp : Nat.Prime 1052) (h1 : ¬ (1052 - 2).Prime) (h2 : ¬ (1052 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1052 :=
  by exact absurd hp (by norm_num)
private theorem exists_1053 (hp : Nat.Prime 1053) (h1 : ¬ (1053 - 2).Prime) (h2 : ¬ (1053 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1053 :=
  by exact absurd hp (by norm_num)
private theorem exists_1054 (hp : Nat.Prime 1054) (h1 : ¬ (1054 - 2).Prime) (h2 : ¬ (1054 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1054 :=
  by exact absurd hp (by norm_num)
private theorem exists_1055 (hp : Nat.Prime 1055) (h1 : ¬ (1055 - 2).Prime) (h2 : ¬ (1055 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1055 :=
  by exact absurd hp (by norm_num)
private theorem exists_1056 (hp : Nat.Prime 1056) (h1 : ¬ (1056 - 2).Prime) (h2 : ¬ (1056 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1056 :=
  by exact absurd hp (by norm_num)
private theorem exists_1057 (hp : Nat.Prime 1057) (h1 : ¬ (1057 - 2).Prime) (h2 : ¬ (1057 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1057 :=
  by exact absurd hp (by norm_num)
private theorem exists_1058 (hp : Nat.Prime 1058) (h1 : ¬ (1058 - 2).Prime) (h2 : ¬ (1058 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1058 :=
  by exact absurd hp (by norm_num)
private theorem exists_1059 (hp : Nat.Prime 1059) (h1 : ¬ (1059 - 2).Prime) (h2 : ¬ (1059 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1059 :=
  by exact absurd hp (by norm_num)
private theorem exists_1060 (hp : Nat.Prime 1060) (h1 : ¬ (1060 - 2).Prime) (h2 : ¬ (1060 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1060 :=
  by exact absurd hp (by norm_num)
private theorem exists_1061 (hp : Nat.Prime 1061) (h1 : ¬ (1061 - 2).Prime) (h2 : ¬ (1061 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1061 :=
  ⟨1049, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 (hp : Nat.Prime 1062) (h1 : ¬ (1062 - 2).Prime) (h2 : ¬ (1062 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1062 :=
  by exact absurd hp (by norm_num)
private theorem exists_1063 (hp : Nat.Prime 1063) (h1 : ¬ (1063 - 2).Prime) (h2 : ¬ (1063 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1063 :=
  by exact absurd (by norm_num : Nat.Prime 1061) h1
private theorem exists_1064 (hp : Nat.Prime 1064) (h1 : ¬ (1064 - 2).Prime) (h2 : ¬ (1064 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1064 :=
  by exact absurd hp (by norm_num)
private theorem exists_1065 (hp : Nat.Prime 1065) (h1 : ¬ (1065 - 2).Prime) (h2 : ¬ (1065 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1065 :=
  by exact absurd hp (by norm_num)
private theorem exists_1066 (hp : Nat.Prime 1066) (h1 : ¬ (1066 - 2).Prime) (h2 : ¬ (1066 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1066 :=
  by exact absurd hp (by norm_num)
private theorem exists_1067 (hp : Nat.Prime 1067) (h1 : ¬ (1067 - 2).Prime) (h2 : ¬ (1067 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1067 :=
  by exact absurd hp (by norm_num)
private theorem exists_1068 (hp : Nat.Prime 1068) (h1 : ¬ (1068 - 2).Prime) (h2 : ¬ (1068 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1068 :=
  by exact absurd hp (by norm_num)
private theorem exists_1069 (hp : Nat.Prime 1069) (h1 : ¬ (1069 - 2).Prime) (h2 : ¬ (1069 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1069 :=
  by exact absurd (by norm_num : Nat.Prime 1063) h2
private theorem exists_1070 (hp : Nat.Prime 1070) (h1 : ¬ (1070 - 2).Prime) (h2 : ¬ (1070 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1070 :=
  by exact absurd hp (by norm_num)
private theorem exists_1071 (hp : Nat.Prime 1071) (h1 : ¬ (1071 - 2).Prime) (h2 : ¬ (1071 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1071 :=
  by exact absurd hp (by norm_num)
private theorem exists_1072 (hp : Nat.Prime 1072) (h1 : ¬ (1072 - 2).Prime) (h2 : ¬ (1072 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1072 :=
  by exact absurd hp (by norm_num)
private theorem exists_1073 (hp : Nat.Prime 1073) (h1 : ¬ (1073 - 2).Prime) (h2 : ¬ (1073 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1073 :=
  by exact absurd hp (by norm_num)
private theorem exists_1074 (hp : Nat.Prime 1074) (h1 : ¬ (1074 - 2).Prime) (h2 : ¬ (1074 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1074 :=
  by exact absurd hp (by norm_num)
private theorem exists_1075 (hp : Nat.Prime 1075) (h1 : ¬ (1075 - 2).Prime) (h2 : ¬ (1075 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1075 :=
  by exact absurd hp (by norm_num)
private theorem exists_1076 (hp : Nat.Prime 1076) (h1 : ¬ (1076 - 2).Prime) (h2 : ¬ (1076 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1076 :=
  by exact absurd hp (by norm_num)
private theorem exists_1077 (hp : Nat.Prime 1077) (h1 : ¬ (1077 - 2).Prime) (h2 : ¬ (1077 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1077 :=
  by exact absurd hp (by norm_num)
private theorem exists_1078 (hp : Nat.Prime 1078) (h1 : ¬ (1078 - 2).Prime) (h2 : ¬ (1078 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1078 :=
  by exact absurd hp (by norm_num)
private theorem exists_1079 (hp : Nat.Prime 1079) (h1 : ¬ (1079 - 2).Prime) (h2 : ¬ (1079 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1079 :=
  by exact absurd hp (by norm_num)
private theorem exists_1080 (hp : Nat.Prime 1080) (h1 : ¬ (1080 - 2).Prime) (h2 : ¬ (1080 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1080 :=
  by exact absurd hp (by norm_num)
private theorem exists_1081 (hp : Nat.Prime 1081) (h1 : ¬ (1081 - 2).Prime) (h2 : ¬ (1081 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1081 :=
  by exact absurd hp (by norm_num)
private theorem exists_1082 (hp : Nat.Prime 1082) (h1 : ¬ (1082 - 2).Prime) (h2 : ¬ (1082 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1082 :=
  by exact absurd hp (by norm_num)
private theorem exists_1083 (hp : Nat.Prime 1083) (h1 : ¬ (1083 - 2).Prime) (h2 : ¬ (1083 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1083 :=
  by exact absurd hp (by norm_num)
private theorem exists_1084 (hp : Nat.Prime 1084) (h1 : ¬ (1084 - 2).Prime) (h2 : ¬ (1084 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1084 :=
  by exact absurd hp (by norm_num)
private theorem exists_1085 (hp : Nat.Prime 1085) (h1 : ¬ (1085 - 2).Prime) (h2 : ¬ (1085 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1085 :=
  by exact absurd hp (by norm_num)
private theorem exists_1086 (hp : Nat.Prime 1086) (h1 : ¬ (1086 - 2).Prime) (h2 : ¬ (1086 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1086 :=
  by exact absurd hp (by norm_num)
private theorem exists_1087 (hp : Nat.Prime 1087) (h1 : ¬ (1087 - 2).Prime) (h2 : ¬ (1087 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1087 :=
  ⟨1031, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 (hp : Nat.Prime 1088) (h1 : ¬ (1088 - 2).Prime) (h2 : ¬ (1088 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1088 :=
  by exact absurd hp (by norm_num)
private theorem exists_1089 (hp : Nat.Prime 1089) (h1 : ¬ (1089 - 2).Prime) (h2 : ¬ (1089 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1089 :=
  by exact absurd hp (by norm_num)
private theorem exists_1090 (hp : Nat.Prime 1090) (h1 : ¬ (1090 - 2).Prime) (h2 : ¬ (1090 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1090 :=
  by exact absurd hp (by norm_num)
private theorem exists_1091 (hp : Nat.Prime 1091) (h1 : ¬ (1091 - 2).Prime) (h2 : ¬ (1091 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1091 :=
  ⟨1061, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 (hp : Nat.Prime 1092) (h1 : ¬ (1092 - 2).Prime) (h2 : ¬ (1092 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1092 :=
  by exact absurd hp (by norm_num)
private theorem exists_1093 (hp : Nat.Prime 1093) (h1 : ¬ (1093 - 2).Prime) (h2 : ¬ (1093 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1093 :=
  by exact absurd (by norm_num : Nat.Prime 1091) h1
private theorem exists_1094 (hp : Nat.Prime 1094) (h1 : ¬ (1094 - 2).Prime) (h2 : ¬ (1094 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1094 :=
  by exact absurd hp (by norm_num)
private theorem exists_1095 (hp : Nat.Prime 1095) (h1 : ¬ (1095 - 2).Prime) (h2 : ¬ (1095 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1095 :=
  by exact absurd hp (by norm_num)
private theorem exists_1096 (hp : Nat.Prime 1096) (h1 : ¬ (1096 - 2).Prime) (h2 : ¬ (1096 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1096 :=
  by exact absurd hp (by norm_num)
private theorem exists_1097 (hp : Nat.Prime 1097) (h1 : ¬ (1097 - 2).Prime) (h2 : ¬ (1097 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1097 :=
  by exact absurd (by norm_num : Nat.Prime 1091) h2
private theorem exists_1098 (hp : Nat.Prime 1098) (h1 : ¬ (1098 - 2).Prime) (h2 : ¬ (1098 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1098 :=
  by exact absurd hp (by norm_num)
private theorem exists_1099 (hp : Nat.Prime 1099) (h1 : ¬ (1099 - 2).Prime) (h2 : ¬ (1099 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1099 :=
  by exact absurd hp (by norm_num)
private theorem exists_1100 (hp : Nat.Prime 1100) (h1 : ¬ (1100 - 2).Prime) (h2 : ¬ (1100 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1100 :=
  by exact absurd hp (by norm_num)
private theorem exists_1101 (hp : Nat.Prime 1101) (h1 : ¬ (1101 - 2).Prime) (h2 : ¬ (1101 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1101 :=
  by exact absurd hp (by norm_num)
private theorem exists_1102 (hp : Nat.Prime 1102) (h1 : ¬ (1102 - 2).Prime) (h2 : ¬ (1102 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1102 :=
  by exact absurd hp (by norm_num)
private theorem exists_1103 (hp : Nat.Prime 1103) (h1 : ¬ (1103 - 2).Prime) (h2 : ¬ (1103 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1103 :=
  by exact absurd (by norm_num : Nat.Prime 1097) h2
private theorem exists_1104 (hp : Nat.Prime 1104) (h1 : ¬ (1104 - 2).Prime) (h2 : ¬ (1104 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1104 :=
  by exact absurd hp (by norm_num)
private theorem exists_1105 (hp : Nat.Prime 1105) (h1 : ¬ (1105 - 2).Prime) (h2 : ¬ (1105 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1105 :=
  by exact absurd hp (by norm_num)
private theorem exists_1106 (hp : Nat.Prime 1106) (h1 : ¬ (1106 - 2).Prime) (h2 : ¬ (1106 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1106 :=
  by exact absurd hp (by norm_num)
private theorem exists_1107 (hp : Nat.Prime 1107) (h1 : ¬ (1107 - 2).Prime) (h2 : ¬ (1107 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1107 :=
  by exact absurd hp (by norm_num)
private theorem exists_1108 (hp : Nat.Prime 1108) (h1 : ¬ (1108 - 2).Prime) (h2 : ¬ (1108 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1108 :=
  by exact absurd hp (by norm_num)
private theorem exists_1109 (hp : Nat.Prime 1109) (h1 : ¬ (1109 - 2).Prime) (h2 : ¬ (1109 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1109 :=
  by exact absurd (by norm_num : Nat.Prime 1103) h2
private theorem exists_1110 (hp : Nat.Prime 1110) (h1 : ¬ (1110 - 2).Prime) (h2 : ¬ (1110 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1110 :=
  by exact absurd hp (by norm_num)
private theorem exists_1111 (hp : Nat.Prime 1111) (h1 : ¬ (1111 - 2).Prime) (h2 : ¬ (1111 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1111 :=
  by exact absurd hp (by norm_num)
private theorem exists_1112 (hp : Nat.Prime 1112) (h1 : ¬ (1112 - 2).Prime) (h2 : ¬ (1112 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1112 :=
  by exact absurd hp (by norm_num)
private theorem exists_1113 (hp : Nat.Prime 1113) (h1 : ¬ (1113 - 2).Prime) (h2 : ¬ (1113 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1113 :=
  by exact absurd hp (by norm_num)
private theorem exists_1114 (hp : Nat.Prime 1114) (h1 : ¬ (1114 - 2).Prime) (h2 : ¬ (1114 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1114 :=
  by exact absurd hp (by norm_num)
private theorem exists_1115 (hp : Nat.Prime 1115) (h1 : ¬ (1115 - 2).Prime) (h2 : ¬ (1115 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1115 :=
  by exact absurd hp (by norm_num)
private theorem exists_1116 (hp : Nat.Prime 1116) (h1 : ¬ (1116 - 2).Prime) (h2 : ¬ (1116 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1116 :=
  by exact absurd hp (by norm_num)
private theorem exists_1117 (hp : Nat.Prime 1117) (h1 : ¬ (1117 - 2).Prime) (h2 : ¬ (1117 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1117 :=
  ⟨1097, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 (hp : Nat.Prime 1118) (h1 : ¬ (1118 - 2).Prime) (h2 : ¬ (1118 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1118 :=
  by exact absurd hp (by norm_num)
private theorem exists_1119 (hp : Nat.Prime 1119) (h1 : ¬ (1119 - 2).Prime) (h2 : ¬ (1119 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1119 :=
  by exact absurd hp (by norm_num)
private theorem exists_1120 (hp : Nat.Prime 1120) (h1 : ¬ (1120 - 2).Prime) (h2 : ¬ (1120 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1120 :=
  by exact absurd hp (by norm_num)
private theorem exists_1121 (hp : Nat.Prime 1121) (h1 : ¬ (1121 - 2).Prime) (h2 : ¬ (1121 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1121 :=
  by exact absurd hp (by norm_num)
private theorem exists_1122 (hp : Nat.Prime 1122) (h1 : ¬ (1122 - 2).Prime) (h2 : ¬ (1122 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1122 :=
  by exact absurd hp (by norm_num)
private theorem exists_1123 (hp : Nat.Prime 1123) (h1 : ¬ (1123 - 2).Prime) (h2 : ¬ (1123 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1123 :=
  by exact absurd (by norm_num : Nat.Prime 1117) h2
private theorem exists_1124 (hp : Nat.Prime 1124) (h1 : ¬ (1124 - 2).Prime) (h2 : ¬ (1124 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1124 :=
  by exact absurd hp (by norm_num)
private theorem exists_1125 (hp : Nat.Prime 1125) (h1 : ¬ (1125 - 2).Prime) (h2 : ¬ (1125 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1125 :=
  by exact absurd hp (by norm_num)
private theorem exists_1126 (hp : Nat.Prime 1126) (h1 : ¬ (1126 - 2).Prime) (h2 : ¬ (1126 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1126 :=
  by exact absurd hp (by norm_num)
private theorem exists_1127 (hp : Nat.Prime 1127) (h1 : ¬ (1127 - 2).Prime) (h2 : ¬ (1127 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1127 :=
  by exact absurd hp (by norm_num)
private theorem exists_1128 (hp : Nat.Prime 1128) (h1 : ¬ (1128 - 2).Prime) (h2 : ¬ (1128 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1128 :=
  by exact absurd hp (by norm_num)
private theorem exists_1129 (hp : Nat.Prime 1129) (h1 : ¬ (1129 - 2).Prime) (h2 : ¬ (1129 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1129 :=
  by exact absurd (by norm_num : Nat.Prime 1123) h2
private theorem exists_1130 (hp : Nat.Prime 1130) (h1 : ¬ (1130 - 2).Prime) (h2 : ¬ (1130 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1130 :=
  by exact absurd hp (by norm_num)
private theorem exists_1131 (hp : Nat.Prime 1131) (h1 : ¬ (1131 - 2).Prime) (h2 : ¬ (1131 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1131 :=
  by exact absurd hp (by norm_num)
private theorem exists_1132 (hp : Nat.Prime 1132) (h1 : ¬ (1132 - 2).Prime) (h2 : ¬ (1132 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1132 :=
  by exact absurd hp (by norm_num)
private theorem exists_1133 (hp : Nat.Prime 1133) (h1 : ¬ (1133 - 2).Prime) (h2 : ¬ (1133 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1133 :=
  by exact absurd hp (by norm_num)
private theorem exists_1134 (hp : Nat.Prime 1134) (h1 : ¬ (1134 - 2).Prime) (h2 : ¬ (1134 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1134 :=
  by exact absurd hp (by norm_num)
private theorem exists_1135 (hp : Nat.Prime 1135) (h1 : ¬ (1135 - 2).Prime) (h2 : ¬ (1135 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1135 :=
  by exact absurd hp (by norm_num)
private theorem exists_1136 (hp : Nat.Prime 1136) (h1 : ¬ (1136 - 2).Prime) (h2 : ¬ (1136 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1136 :=
  by exact absurd hp (by norm_num)
private theorem exists_1137 (hp : Nat.Prime 1137) (h1 : ¬ (1137 - 2).Prime) (h2 : ¬ (1137 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1137 :=
  by exact absurd hp (by norm_num)
private theorem exists_1138 (hp : Nat.Prime 1138) (h1 : ¬ (1138 - 2).Prime) (h2 : ¬ (1138 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1138 :=
  by exact absurd hp (by norm_num)
private theorem exists_1139 (hp : Nat.Prime 1139) (h1 : ¬ (1139 - 2).Prime) (h2 : ¬ (1139 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1139 :=
  by exact absurd hp (by norm_num)
private theorem exists_1140 (hp : Nat.Prime 1140) (h1 : ¬ (1140 - 2).Prime) (h2 : ¬ (1140 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1140 :=
  by exact absurd hp (by norm_num)
private theorem exists_1141 (hp : Nat.Prime 1141) (h1 : ¬ (1141 - 2).Prime) (h2 : ¬ (1141 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1141 :=
  by exact absurd hp (by norm_num)
private theorem exists_1142 (hp : Nat.Prime 1142) (h1 : ¬ (1142 - 2).Prime) (h2 : ¬ (1142 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1142 :=
  by exact absurd hp (by norm_num)
private theorem exists_1143 (hp : Nat.Prime 1143) (h1 : ¬ (1143 - 2).Prime) (h2 : ¬ (1143 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1143 :=
  by exact absurd hp (by norm_num)
private theorem exists_1144 (hp : Nat.Prime 1144) (h1 : ¬ (1144 - 2).Prime) (h2 : ¬ (1144 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1144 :=
  by exact absurd hp (by norm_num)
private theorem exists_1145 (hp : Nat.Prime 1145) (h1 : ¬ (1145 - 2).Prime) (h2 : ¬ (1145 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1145 :=
  by exact absurd hp (by norm_num)
private theorem exists_1146 (hp : Nat.Prime 1146) (h1 : ¬ (1146 - 2).Prime) (h2 : ¬ (1146 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1146 :=
  by exact absurd hp (by norm_num)
private theorem exists_1147 (hp : Nat.Prime 1147) (h1 : ¬ (1147 - 2).Prime) (h2 : ¬ (1147 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1147 :=
  by exact absurd hp (by norm_num)
private theorem exists_1148 (hp : Nat.Prime 1148) (h1 : ¬ (1148 - 2).Prime) (h2 : ¬ (1148 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1148 :=
  by exact absurd hp (by norm_num)
private theorem exists_1149 (hp : Nat.Prime 1149) (h1 : ¬ (1149 - 2).Prime) (h2 : ¬ (1149 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1149 :=
  by exact absurd hp (by norm_num)
private theorem exists_1150 (hp : Nat.Prime 1150) (h1 : ¬ (1150 - 2).Prime) (h2 : ¬ (1150 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1150 :=
  by exact absurd hp (by norm_num)

private theorem block_1001_1025 (p : ℕ) (hlo : 1001 ≤ p) (hhi : p ≤ 1025) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1001 h0 h1 h2
  · exact exists_1002 h0 h1 h2
  · exact exists_1003 h0 h1 h2
  · exact exists_1004 h0 h1 h2
  · exact exists_1005 h0 h1 h2
  · exact exists_1006 h0 h1 h2
  · exact exists_1007 h0 h1 h2
  · exact exists_1008 h0 h1 h2
  · exact exists_1009 h0 h1 h2
  · exact exists_1010 h0 h1 h2
  · exact exists_1011 h0 h1 h2
  · exact exists_1012 h0 h1 h2
  · exact exists_1013 h0 h1 h2
  · exact exists_1014 h0 h1 h2
  · exact exists_1015 h0 h1 h2
  · exact exists_1016 h0 h1 h2
  · exact exists_1017 h0 h1 h2
  · exact exists_1018 h0 h1 h2
  · exact exists_1019 h0 h1 h2
  · exact exists_1020 h0 h1 h2
  · exact exists_1021 h0 h1 h2
  · exact exists_1022 h0 h1 h2
  · exact exists_1023 h0 h1 h2
  · exact exists_1024 h0 h1 h2
  · exact exists_1025 h0 h1 h2
private theorem block_1026_1050 (p : ℕ) (hlo : 1026 ≤ p) (hhi : p ≤ 1050) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1026 h0 h1 h2
  · exact exists_1027 h0 h1 h2
  · exact exists_1028 h0 h1 h2
  · exact exists_1029 h0 h1 h2
  · exact exists_1030 h0 h1 h2
  · exact exists_1031 h0 h1 h2
  · exact exists_1032 h0 h1 h2
  · exact exists_1033 h0 h1 h2
  · exact exists_1034 h0 h1 h2
  · exact exists_1035 h0 h1 h2
  · exact exists_1036 h0 h1 h2
  · exact exists_1037 h0 h1 h2
  · exact exists_1038 h0 h1 h2
  · exact exists_1039 h0 h1 h2
  · exact exists_1040 h0 h1 h2
  · exact exists_1041 h0 h1 h2
  · exact exists_1042 h0 h1 h2
  · exact exists_1043 h0 h1 h2
  · exact exists_1044 h0 h1 h2
  · exact exists_1045 h0 h1 h2
  · exact exists_1046 h0 h1 h2
  · exact exists_1047 h0 h1 h2
  · exact exists_1048 h0 h1 h2
  · exact exists_1049 h0 h1 h2
  · exact exists_1050 h0 h1 h2
private theorem block_1051_1075 (p : ℕ) (hlo : 1051 ≤ p) (hhi : p ≤ 1075) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1051 h0 h1 h2
  · exact exists_1052 h0 h1 h2
  · exact exists_1053 h0 h1 h2
  · exact exists_1054 h0 h1 h2
  · exact exists_1055 h0 h1 h2
  · exact exists_1056 h0 h1 h2
  · exact exists_1057 h0 h1 h2
  · exact exists_1058 h0 h1 h2
  · exact exists_1059 h0 h1 h2
  · exact exists_1060 h0 h1 h2
  · exact exists_1061 h0 h1 h2
  · exact exists_1062 h0 h1 h2
  · exact exists_1063 h0 h1 h2
  · exact exists_1064 h0 h1 h2
  · exact exists_1065 h0 h1 h2
  · exact exists_1066 h0 h1 h2
  · exact exists_1067 h0 h1 h2
  · exact exists_1068 h0 h1 h2
  · exact exists_1069 h0 h1 h2
  · exact exists_1070 h0 h1 h2
  · exact exists_1071 h0 h1 h2
  · exact exists_1072 h0 h1 h2
  · exact exists_1073 h0 h1 h2
  · exact exists_1074 h0 h1 h2
  · exact exists_1075 h0 h1 h2
private theorem block_1076_1100 (p : ℕ) (hlo : 1076 ≤ p) (hhi : p ≤ 1100) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1076 h0 h1 h2
  · exact exists_1077 h0 h1 h2
  · exact exists_1078 h0 h1 h2
  · exact exists_1079 h0 h1 h2
  · exact exists_1080 h0 h1 h2
  · exact exists_1081 h0 h1 h2
  · exact exists_1082 h0 h1 h2
  · exact exists_1083 h0 h1 h2
  · exact exists_1084 h0 h1 h2
  · exact exists_1085 h0 h1 h2
  · exact exists_1086 h0 h1 h2
  · exact exists_1087 h0 h1 h2
  · exact exists_1088 h0 h1 h2
  · exact exists_1089 h0 h1 h2
  · exact exists_1090 h0 h1 h2
  · exact exists_1091 h0 h1 h2
  · exact exists_1092 h0 h1 h2
  · exact exists_1093 h0 h1 h2
  · exact exists_1094 h0 h1 h2
  · exact exists_1095 h0 h1 h2
  · exact exists_1096 h0 h1 h2
  · exact exists_1097 h0 h1 h2
  · exact exists_1098 h0 h1 h2
  · exact exists_1099 h0 h1 h2
  · exact exists_1100 h0 h1 h2
private theorem block_1101_1125 (p : ℕ) (hlo : 1101 ≤ p) (hhi : p ≤ 1125) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1101 h0 h1 h2
  · exact exists_1102 h0 h1 h2
  · exact exists_1103 h0 h1 h2
  · exact exists_1104 h0 h1 h2
  · exact exists_1105 h0 h1 h2
  · exact exists_1106 h0 h1 h2
  · exact exists_1107 h0 h1 h2
  · exact exists_1108 h0 h1 h2
  · exact exists_1109 h0 h1 h2
  · exact exists_1110 h0 h1 h2
  · exact exists_1111 h0 h1 h2
  · exact exists_1112 h0 h1 h2
  · exact exists_1113 h0 h1 h2
  · exact exists_1114 h0 h1 h2
  · exact exists_1115 h0 h1 h2
  · exact exists_1116 h0 h1 h2
  · exact exists_1117 h0 h1 h2
  · exact exists_1118 h0 h1 h2
  · exact exists_1119 h0 h1 h2
  · exact exists_1120 h0 h1 h2
  · exact exists_1121 h0 h1 h2
  · exact exists_1122 h0 h1 h2
  · exact exists_1123 h0 h1 h2
  · exact exists_1124 h0 h1 h2
  · exact exists_1125 h0 h1 h2
private theorem block_1126_1150 (p : ℕ) (hlo : 1126 ≤ p) (hhi : p ≤ 1150) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_1126 h0 h1 h2
  · exact exists_1127 h0 h1 h2
  · exact exists_1128 h0 h1 h2
  · exact exists_1129 h0 h1 h2
  · exact exists_1130 h0 h1 h2
  · exact exists_1131 h0 h1 h2
  · exact exists_1132 h0 h1 h2
  · exact exists_1133 h0 h1 h2
  · exact exists_1134 h0 h1 h2
  · exact exists_1135 h0 h1 h2
  · exact exists_1136 h0 h1 h2
  · exact exists_1137 h0 h1 h2
  · exact exists_1138 h0 h1 h2
  · exact exists_1139 h0 h1 h2
  · exact exists_1140 h0 h1 h2
  · exact exists_1141 h0 h1 h2
  · exact exists_1142 h0 h1 h2
  · exact exists_1143 h0 h1 h2
  · exact exists_1144 h0 h1 h2
  · exact exists_1145 h0 h1 h2
  · exact exists_1146 h0 h1 h2
  · exact exists_1147 h0 h1 h2
  · exact exists_1148 h0 h1 h2
  · exact exists_1149 h0 h1 h2
  · exact exists_1150 h0 h1 h2

private theorem of_range (p : ℕ) (hlo : 1001 ≤ p) (hN : p ≤ 1150) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  rcases Nat.lt_or_ge p 1026 with h1026 | h1026
  · exact block_1001_1025 p hlo (Nat.lt_succ_iff.mp h1026) h0 h1 h2
  rcases Nat.lt_or_ge p 1051 with h1051 | h1051
  · exact block_1026_1050 p h1026 (Nat.lt_succ_iff.mp h1051) h0 h1 h2
  rcases Nat.lt_or_ge p 1076 with h1076 | h1076
  · exact block_1051_1075 p h1051 (Nat.lt_succ_iff.mp h1076) h0 h1 h2
  rcases Nat.lt_or_ge p 1101 with h1101 | h1101
  · exact block_1076_1100 p h1076 (Nat.lt_succ_iff.mp h1101) h0 h1 h2
  rcases Nat.lt_or_ge p 1126 with h1126 | h1126
  · exact block_1101_1125 p h1101 (Nat.lt_succ_iff.mp h1126) h0 h1 h2
  exact block_1126_1150 p h1126 hN h0 h1 h2

def H1 : Prop := ∀ p : ℕ, 1000 < p → p ≤ 1150 → p.Prime → ¬ (p - 2).Prime → ¬ (p - 6).Prime → ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p

def H2 : Prop := ∀ p : ℕ, 1150 < p → p.Prime → ¬ (p - 2).Prime → ¬ (p - 6).Prime → ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p

theorem H1_holds : H1 := by
  intro p hlo hhi h0 h1 h2
  have hl : 1001 ≤ p := by omega
  exact of_range p hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a144590_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo a0 a1 a2
  by_cases hle : p ≤ 1150
  · exact h1 p hlo hle a0 a1 a2
  · exact h2 p (by omega) a0 a1 a2

end OMA.R_oeis_a144590_R1_H2_R1_H2_R1_H2_R1_H2_R1
