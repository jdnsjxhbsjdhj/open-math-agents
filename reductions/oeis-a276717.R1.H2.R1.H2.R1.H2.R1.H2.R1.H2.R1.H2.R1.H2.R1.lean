import OMAReductions.R_oeis_a276717_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a276717.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1170 (cases in [1021, 1170]). -/

namespace OMA.R_oeis_a276717_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1021 (_h2 : 2 < 1021) (_hne : 1021 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1021 ^ 2 :=
  ⟨1028617, 24, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 (_h2 : 2 < 1022) (_hne : 1022 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1022 ^ 2 :=
  ⟨1044457, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 (_h2 : 2 < 1023) (_hne : 1023 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1023 ^ 2 :=
  ⟨1045529, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 (_h2 : 2 < 1024) (_hne : 1024 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1024 ^ 2 :=
  ⟨1048549, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 (_h2 : 2 < 1025) (_hne : 1025 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1025 ^ 2 :=
  ⟨1048897, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 (_h2 : 2 < 1026) (_hne : 1026 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1026 ^ 2 :=
  ⟨1052551, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 (_h2 : 2 < 1027) (_hne : 1027 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1027 ^ 2 :=
  ⟨2053, 1026, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 (_h2 : 2 < 1028) (_hne : 1028 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1028 ^ 2 :=
  ⟨1056659, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 (_h2 : 2 < 1029) (_hne : 1029 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1029 ^ 2 :=
  ⟨1058329, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 (_h2 : 2 < 1030) (_hne : 1030 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1030 ^ 2 :=
  ⟨1051639, 21, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 (_h2 : 2 < 1031) (_hne : 1031 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1031 ^ 2 :=
  ⟨1057129, 18, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 (_h2 : 2 < 1032) (_hne : 1032 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1032 ^ 2 :=
  ⟨2063, 1031, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 (_h2 : 2 < 1033) (_hne : 1033 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1033 ^ 2 :=
  ⟨1066577, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 (_h2 : 2 < 1034) (_hne : 1034 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1034 ^ 2 :=
  ⟨1069129, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 (_h2 : 2 < 1035) (_hne : 1035 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1035 ^ 2 :=
  ⟨2069, 1034, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 (_h2 : 2 < 1036) (_hne : 1036 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1036 ^ 2 :=
  ⟨1069921, 15, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 (_h2 : 2 < 1037) (_hne : 1037 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1037 ^ 2 :=
  ⟨899753, 56, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 (_h2 : 2 < 1038) (_hne : 1038 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1038 ^ 2 :=
  ⟨1077101, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 (_h2 : 2 < 1039) (_hne : 1039 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1039 ^ 2 :=
  ⟨1079009, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 (_h2 : 2 < 1040) (_hne : 1040 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1040 ^ 2 :=
  ⟨1080269, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 (_h2 : 2 < 1041) (_hne : 1041 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1041 ^ 2 :=
  ⟨2081, 1040, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 (_h2 : 2 < 1042) (_hne : 1042 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1042 ^ 2 :=
  ⟨2083, 1041, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 (_h2 : 2 < 1043) (_hne : 1043 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1043 ^ 2 :=
  ⟨1087841, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 (_h2 : 2 < 1044) (_hne : 1044 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1044 ^ 2 :=
  ⟨2087, 1043, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 (_h2 : 2 < 1045) (_hne : 1045 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1045 ^ 2 :=
  ⟨2089, 1044, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 (_h2 : 2 < 1046) (_hne : 1046 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1046 ^ 2 :=
  ⟨1094089, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 (_h2 : 2 < 1047) (_hne : 1047 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1047 ^ 2 :=
  ⟨1096201, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 (_h2 : 2 < 1048) (_hne : 1048 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1048 ^ 2 :=
  ⟨1062367, 33, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 (_h2 : 2 < 1049) (_hne : 1049 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1049 ^ 2 :=
  ⟨1098673, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (_h2 : 2 < 1050) (_hne : 1050 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1050 ^ 2 :=
  ⟨2099, 1049, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 (_h2 : 2 < 1051) (_hne : 1051 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1051 ^ 2 :=
  ⟨947137, 54, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 (_h2 : 2 < 1052) (_hne : 1052 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1052 ^ 2 :=
  ⟨1097443, 21, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 (_h2 : 2 < 1053) (_hne : 1053 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1053 ^ 2 :=
  ⟨1108801, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 (_h2 : 2 < 1054) (_hne : 1054 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1054 ^ 2 :=
  ⟨836291, 65, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 (_h2 : 2 < 1055) (_hne : 1055 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1055 ^ 2 :=
  ⟨1112513, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 (_h2 : 2 < 1056) (_hne : 1056 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1056 ^ 2 :=
  ⟨2111, 1055, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 (_h2 : 2 < 1057) (_hne : 1057 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1057 ^ 2 :=
  ⟨2113, 1056, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 (_h2 : 2 < 1058) (_hne : 1058 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1058 ^ 2 :=
  ⟨1110103, 21, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 (_h2 : 2 < 1059) (_hne : 1059 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1059 ^ 2 :=
  ⟨1120969, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 (_h2 : 2 < 1060) (_hne : 1060 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1060 ^ 2 :=
  ⟨1122269, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 (_h2 : 2 < 1061) (_hne : 1061 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1061 ^ 2 :=
  ⟨1125713, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 (_h2 : 2 < 1062) (_hne : 1062 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1062 ^ 2 :=
  ⟨1126513, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 (_h2 : 2 < 1063) (_hne : 1063 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1063 ^ 2 :=
  ⟨1055881, 42, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 (_h2 : 2 < 1064) (_hne : 1064 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1064 ^ 2 :=
  ⟨1127183, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 (_h2 : 2 < 1065) (_hne : 1065 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1065 ^ 2 :=
  ⟨2129, 1064, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 (_h2 : 2 < 1066) (_hne : 1066 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1066 ^ 2 :=
  ⟨2131, 1065, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 (_h2 : 2 < 1067) (_hne : 1067 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1067 ^ 2 :=
  ⟨1138273, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 (_h2 : 2 < 1068) (_hne : 1068 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1068 ^ 2 :=
  ⟨1140281, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 (_h2 : 2 < 1069) (_hne : 1069 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1069 ^ 2 :=
  ⟨2137, 1068, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 (_h2 : 2 < 1070) (_hne : 1070 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1070 ^ 2 :=
  ⟨1125217, 27, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 (_h2 : 2 < 1071) (_hne : 1071 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1071 ^ 2 :=
  ⟨2141, 1070, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 (_h2 : 2 < 1072) (_hne : 1072 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1072 ^ 2 :=
  ⟨2143, 1071, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 (_h2 : 2 < 1073) (_hne : 1073 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1073 ^ 2 :=
  ⟨1151113, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 (_h2 : 2 < 1074) (_hne : 1074 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1074 ^ 2 :=
  ⟨1102823, 37, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 (_h2 : 2 < 1075) (_hne : 1075 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1075 ^ 2 :=
  ⟨1155617, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 (_h2 : 2 < 1076) (_hne : 1076 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1076 ^ 2 :=
  ⟨1157749, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 (_h2 : 2 < 1077) (_hne : 1077 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1077 ^ 2 :=
  ⟨2153, 1076, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 (_h2 : 2 < 1078) (_hne : 1078 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1078 ^ 2 :=
  ⟨1157171, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 (_h2 : 2 < 1079) (_hne : 1079 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1079 ^ 2 :=
  ⟨1161497, 14, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 (_h2 : 2 < 1080) (_hne : 1080 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1080 ^ 2 :=
  ⟨1166057, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 (_h2 : 2 < 1081) (_hne : 1081 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1081 ^ 2 :=
  ⟨2161, 1080, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 (_h2 : 2 < 1082) (_hne : 1082 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1082 ^ 2 :=
  ⟨1170599, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 (_h2 : 2 < 1083) (_hne : 1083 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1083 ^ 2 :=
  ⟨1172377, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 (_h2 : 2 < 1084) (_hne : 1084 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1084 ^ 2 :=
  ⟨1175029, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 (_h2 : 2 < 1085) (_hne : 1085 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1085 ^ 2 :=
  ⟨1177009, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 (_h2 : 2 < 1086) (_hne : 1086 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1086 ^ 2 :=
  ⟨1172537, 19, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 (_h2 : 2 < 1087) (_hne : 1087 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1087 ^ 2 :=
  ⟨1181561, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 (_h2 : 2 < 1088) (_hne : 1088 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1088 ^ 2 :=
  ⟨1182413, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 (_h2 : 2 < 1089) (_hne : 1089 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1089 ^ 2 :=
  ⟨1177921, 20, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 (_h2 : 2 < 1090) (_hne : 1090 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1090 ^ 2 :=
  ⟨2179, 1089, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 (_h2 : 2 < 1091) (_hne : 1091 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1091 ^ 2 :=
  ⟨1188553, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 (_h2 : 2 < 1092) (_hne : 1092 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1092 ^ 2 :=
  ⟨1192339, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 (_h2 : 2 < 1093) (_hne : 1093 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1093 ^ 2 :=
  ⟨1177073, 26, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 (_h2 : 2 < 1094) (_hne : 1094 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1094 ^ 2 :=
  ⟨1196809, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 (_h2 : 2 < 1095) (_hne : 1095 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1095 ^ 2 :=
  ⟨1198513, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 (_h2 : 2 < 1096) (_hne : 1096 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1096 ^ 2 :=
  ⟨1176827, 29, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 (_h2 : 2 < 1097) (_hne : 1097 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1097 ^ 2 :=
  ⟨1203193, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 (_h2 : 2 < 1098) (_hne : 1098 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1098 ^ 2 :=
  ⟨1200691, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 (_h2 : 2 < 1099) (_hne : 1099 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1099 ^ 2 :=
  ⟨1201969, 18, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 (_h2 : 2 < 1100) (_hne : 1100 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1100 ^ 2 :=
  ⟨1209973, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 (_h2 : 2 < 1101) (_hne : 1101 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1101 ^ 2 :=
  ⟨1211689, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 (_h2 : 2 < 1102) (_hne : 1102 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1102 ^ 2 :=
  ⟨2203, 1101, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 (_h2 : 2 < 1103) (_hne : 1103 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1103 ^ 2 :=
  ⟨1216601, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 (_h2 : 2 < 1104) (_hne : 1104 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1104 ^ 2 :=
  ⟨2207, 1103, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 (_h2 : 2 < 1105) (_hne : 1105 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1105 ^ 2 :=
  ⟨1219297, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 (_h2 : 2 < 1106) (_hne : 1106 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1106 ^ 2 :=
  ⟨1219861, 15, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 (_h2 : 2 < 1107) (_hne : 1107 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1107 ^ 2 :=
  ⟨2213, 1106, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 (_h2 : 2 < 1108) (_hne : 1108 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1108 ^ 2 :=
  ⟨1227637, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 (_h2 : 2 < 1109) (_hne : 1109 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1109 ^ 2 :=
  ⟨1229873, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 (_h2 : 2 < 1110) (_hne : 1110 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1110 ^ 2 :=
  ⟨1231757, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 (_h2 : 2 < 1111) (_hne : 1111 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1111 ^ 2 :=
  ⟨2221, 1110, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 (_h2 : 2 < 1112) (_hne : 1112 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1112 ^ 2 :=
  ⟨1236517, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 (_h2 : 2 < 1113) (_hne : 1113 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1113 ^ 2 :=
  ⟨1238761, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 (_h2 : 2 < 1114) (_hne : 1114 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1114 ^ 2 :=
  ⟨912487, 69, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 (_h2 : 2 < 1115) (_hne : 1115 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1115 ^ 2 :=
  ⟨1237393, 18, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 (_h2 : 2 < 1116) (_hne : 1116 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1116 ^ 2 :=
  ⟨1245331, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 (_h2 : 2 < 1117) (_hne : 1117 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1117 ^ 2 :=
  ⟨1247177, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 (_h2 : 2 < 1118) (_hne : 1118 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1118 ^ 2 :=
  ⟨1249799, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 (_h2 : 2 < 1119) (_hne : 1119 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1119 ^ 2 :=
  ⟨2237, 1118, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 (_h2 : 2 < 1120) (_hne : 1120 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1120 ^ 2 :=
  ⟨2239, 1119, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 (_h2 : 2 < 1121) (_hne : 1121 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1121 ^ 2 :=
  ⟨1253897, 14, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 (_h2 : 2 < 1122) (_hne : 1122 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1122 ^ 2 :=
  ⟨2243, 1121, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 (_h2 : 2 < 1123) (_hne : 1123 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1123 ^ 2 :=
  ⟨1261121, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 (_h2 : 2 < 1124) (_hne : 1124 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1124 ^ 2 :=
  ⟨1078183, 57, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 (_h2 : 2 < 1125) (_hne : 1125 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1125 ^ 2 :=
  ⟨1265617, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 (_h2 : 2 < 1126) (_hne : 1126 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1126 ^ 2 :=
  ⟨2251, 1125, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 (_h2 : 2 < 1127) (_hne : 1127 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1127 ^ 2 :=
  ⟨1243129, 30, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 (_h2 : 2 < 1128) (_hne : 1128 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1128 ^ 2 :=
  ⟨1203463, 41, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 (_h2 : 2 < 1129) (_hne : 1129 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1129 ^ 2 :=
  ⟨1274633, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 (_h2 : 2 < 1130) (_hne : 1130 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1130 ^ 2 :=
  ⟨1275569, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 (_h2 : 2 < 1131) (_hne : 1131 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1131 ^ 2 :=
  ⟨1271161, 20, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 (_h2 : 2 < 1132) (_hne : 1132 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1132 ^ 2 :=
  ⟨1276511, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 (_h2 : 2 < 1133) (_hne : 1133 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1133 ^ 2 :=
  ⟨1283473, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 (_h2 : 2 < 1134) (_hne : 1134 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1134 ^ 2 :=
  ⟨2267, 1133, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 (_h2 : 2 < 1135) (_hne : 1135 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1135 ^ 2 :=
  ⟨2269, 1134, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 (_h2 : 2 < 1136) (_hne : 1136 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1136 ^ 2 :=
  ⟨1290469, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 (_h2 : 2 < 1137) (_hne : 1137 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1137 ^ 2 :=
  ⟨2273, 1136, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 (_h2 : 2 < 1138) (_hne : 1138 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1138 ^ 2 :=
  ⟨1291669, 15, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 (_h2 : 2 < 1139) (_hne : 1139 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1139 ^ 2 :=
  ⟨1297313, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 (_h2 : 2 < 1140) (_hne : 1140 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1140 ^ 2 :=
  ⟨1299257, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 (_h2 : 2 < 1141) (_hne : 1141 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1141 ^ 2 :=
  ⟨2281, 1140, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 (_h2 : 2 < 1142) (_hne : 1142 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1142 ^ 2 :=
  ⟨1304137, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 (_h2 : 2 < 1143) (_hne : 1143 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1143 ^ 2 :=
  ⟨1305449, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 (_h2 : 2 < 1144) (_hne : 1144 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1144 ^ 2 :=
  ⟨2287, 1143, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 (_h2 : 2 < 1145) (_hne : 1145 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1145 ^ 2 :=
  ⟨1310809, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 (_h2 : 2 < 1146) (_hne : 1146 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1146 ^ 2 :=
  ⟨1308403, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 (_h2 : 2 < 1147) (_hne : 1147 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1147 ^ 2 :=
  ⟨2293, 1146, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 (_h2 : 2 < 1148) (_hne : 1148 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1148 ^ 2 :=
  ⟨1298221, 27, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 (_h2 : 2 < 1149) (_hne : 1149 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1149 ^ 2 :=
  ⟨2297, 1148, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 (_h2 : 2 < 1150) (_hne : 1150 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1150 ^ 2 :=
  ⟨1321169, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 (_h2 : 2 < 1151) (_hne : 1151 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1151 ^ 2 :=
  ⟨1323073, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 (_h2 : 2 < 1152) (_hne : 1152 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1152 ^ 2 :=
  ⟨1325773, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 (_h2 : 2 < 1153) (_hne : 1153 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1153 ^ 2 :=
  ⟨1328897, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 (_h2 : 2 < 1154) (_hne : 1154 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1154 ^ 2 :=
  ⟨1331591, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 (_h2 : 2 < 1155) (_hne : 1155 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1155 ^ 2 :=
  ⟨2309, 1154, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 (_h2 : 2 < 1156) (_hne : 1156 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1156 ^ 2 :=
  ⟨2311, 1155, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 (_h2 : 2 < 1157) (_hne : 1157 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1157 ^ 2 :=
  ⟨1338641, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 (_h2 : 2 < 1158) (_hne : 1158 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1158 ^ 2 :=
  ⟨1328797, 23, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 (_h2 : 2 < 1159) (_hne : 1159 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1159 ^ 2 :=
  ⟨1341553, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 (_h2 : 2 < 1160) (_hne : 1160 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1160 ^ 2 :=
  ⟨1340687, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 (_h2 : 2 < 1161) (_hne : 1161 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1161 ^ 2 :=
  ⟨1345177, 14, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 (_h2 : 2 < 1162) (_hne : 1162 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1162 ^ 2 :=
  ⟨1350119, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 (_h2 : 2 < 1163) (_hne : 1163 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1163 ^ 2 :=
  ⟨1344569, 20, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 (_h2 : 2 < 1164) (_hne : 1164 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1164 ^ 2 :=
  ⟨1304243, 37, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 (_h2 : 2 < 1165) (_hne : 1165 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1165 ^ 2 :=
  ⟨1357009, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 (_h2 : 2 < 1166) (_hne : 1166 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1166 ^ 2 :=
  ⟨1359529, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 (_h2 : 2 < 1167) (_hne : 1167 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1167 ^ 2 :=
  ⟨2333, 1166, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 (_h2 : 2 < 1168) (_hne : 1168 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1168 ^ 2 :=
  ⟨1359311, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 (_h2 : 2 < 1169) (_hne : 1169 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1169 ^ 2 :=
  ⟨1360729, 18, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 (_h2 : 2 < 1170) (_hne : 1170 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 1170 ^ 2 :=
  ⟨2339, 1169, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1021_1045 (n : ℕ) (hlo : 1021 ≤ n) (hhi : n ≤ 1045) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  interval_cases n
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
private theorem block_1046_1070 (n : ℕ) (hlo : 1046 ≤ n) (hhi : n ≤ 1070) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  interval_cases n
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
private theorem block_1071_1095 (n : ℕ) (hlo : 1071 ≤ n) (hhi : n ≤ 1095) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  interval_cases n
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
  · exact exists_1083 h0 h1
  · exact exists_1084 h0 h1
  · exact exists_1085 h0 h1
  · exact exists_1086 h0 h1
  · exact exists_1087 h0 h1
  · exact exists_1088 h0 h1
  · exact exists_1089 h0 h1
  · exact exists_1090 h0 h1
  · exact exists_1091 h0 h1
  · exact exists_1092 h0 h1
  · exact exists_1093 h0 h1
  · exact exists_1094 h0 h1
  · exact exists_1095 h0 h1
private theorem block_1096_1120 (n : ℕ) (hlo : 1096 ≤ n) (hhi : n ≤ 1120) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  interval_cases n
  · exact exists_1096 h0 h1
  · exact exists_1097 h0 h1
  · exact exists_1098 h0 h1
  · exact exists_1099 h0 h1
  · exact exists_1100 h0 h1
  · exact exists_1101 h0 h1
  · exact exists_1102 h0 h1
  · exact exists_1103 h0 h1
  · exact exists_1104 h0 h1
  · exact exists_1105 h0 h1
  · exact exists_1106 h0 h1
  · exact exists_1107 h0 h1
  · exact exists_1108 h0 h1
  · exact exists_1109 h0 h1
  · exact exists_1110 h0 h1
  · exact exists_1111 h0 h1
  · exact exists_1112 h0 h1
  · exact exists_1113 h0 h1
  · exact exists_1114 h0 h1
  · exact exists_1115 h0 h1
  · exact exists_1116 h0 h1
  · exact exists_1117 h0 h1
  · exact exists_1118 h0 h1
  · exact exists_1119 h0 h1
  · exact exists_1120 h0 h1
private theorem block_1121_1145 (n : ℕ) (hlo : 1121 ≤ n) (hhi : n ≤ 1145) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  interval_cases n
  · exact exists_1121 h0 h1
  · exact exists_1122 h0 h1
  · exact exists_1123 h0 h1
  · exact exists_1124 h0 h1
  · exact exists_1125 h0 h1
  · exact exists_1126 h0 h1
  · exact exists_1127 h0 h1
  · exact exists_1128 h0 h1
  · exact exists_1129 h0 h1
  · exact exists_1130 h0 h1
  · exact exists_1131 h0 h1
  · exact exists_1132 h0 h1
  · exact exists_1133 h0 h1
  · exact exists_1134 h0 h1
  · exact exists_1135 h0 h1
  · exact exists_1136 h0 h1
  · exact exists_1137 h0 h1
  · exact exists_1138 h0 h1
  · exact exists_1139 h0 h1
  · exact exists_1140 h0 h1
  · exact exists_1141 h0 h1
  · exact exists_1142 h0 h1
  · exact exists_1143 h0 h1
  · exact exists_1144 h0 h1
  · exact exists_1145 h0 h1
private theorem block_1146_1170 (n : ℕ) (hlo : 1146 ≤ n) (hhi : n ≤ 1170) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  interval_cases n
  · exact exists_1146 h0 h1
  · exact exists_1147 h0 h1
  · exact exists_1148 h0 h1
  · exact exists_1149 h0 h1
  · exact exists_1150 h0 h1
  · exact exists_1151 h0 h1
  · exact exists_1152 h0 h1
  · exact exists_1153 h0 h1
  · exact exists_1154 h0 h1
  · exact exists_1155 h0 h1
  · exact exists_1156 h0 h1
  · exact exists_1157 h0 h1
  · exact exists_1158 h0 h1
  · exact exists_1159 h0 h1
  · exact exists_1160 h0 h1
  · exact exists_1161 h0 h1
  · exact exists_1162 h0 h1
  · exact exists_1163 h0 h1
  · exact exists_1164 h0 h1
  · exact exists_1165 h0 h1
  · exact exists_1166 h0 h1
  · exact exists_1167 h0 h1
  · exact exists_1168 h0 h1
  · exact exists_1169 h0 h1
  · exact exists_1170 h0 h1

private theorem of_range (n : ℕ) (hlo : 1021 ≤ n) (hN : n ≤ 1170) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  rcases Nat.lt_or_ge n 1046 with h1046 | h1046
  · exact block_1021_1045 n hlo (Nat.lt_succ_iff.mp h1046) h0 h1
  rcases Nat.lt_or_ge n 1071 with h1071 | h1071
  · exact block_1046_1070 n h1046 (Nat.lt_succ_iff.mp h1071) h0 h1
  rcases Nat.lt_or_ge n 1096 with h1096 | h1096
  · exact block_1071_1095 n h1071 (Nat.lt_succ_iff.mp h1096) h0 h1
  rcases Nat.lt_or_ge n 1121 with h1121 | h1121
  · exact block_1096_1120 n h1096 (Nat.lt_succ_iff.mp h1121) h0 h1
  rcases Nat.lt_or_ge n 1146 with h1146 | h1146
  · exact block_1121_1145 n h1121 (Nat.lt_succ_iff.mp h1146) h0 h1
  exact block_1146_1170 n h1146 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 1020 < n → n ≤ 1170 → 2 < n → n ≠ 1331 → ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2

def H2 : Prop := ∀ n : ℕ, 1170 < n → 2 < n → n ≠ 1331 → ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 1021 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a276717_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1170
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a276717_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
