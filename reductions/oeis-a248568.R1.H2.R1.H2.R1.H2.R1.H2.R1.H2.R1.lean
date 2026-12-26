import OMAReductions.R_oeis_a248568_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a248568.R1.H2.R1.H2.R1.H2.R1.H2.R1 at p = 1200 (cases in [1051, 1200]). -/

namespace OMA.R_oeis_a248568_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1051 (hp : Nat.Prime 1051) (hnp : ¬ (2 * 1051 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1051 :=
  ⟨3, 2099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 (hp : Nat.Prime 1052) (hnp : ¬ (2 * 1052 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1052 :=
  by exact absurd hp (by norm_num)
private theorem exists_1053 (hp : Nat.Prime 1053) (hnp : ¬ (2 * 1053 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1053 :=
  by exact absurd hp (by norm_num)
private theorem exists_1054 (hp : Nat.Prime 1054) (hnp : ¬ (2 * 1054 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1054 :=
  by exact absurd hp (by norm_num)
private theorem exists_1055 (hp : Nat.Prime 1055) (hnp : ¬ (2 * 1055 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1055 :=
  by exact absurd hp (by norm_num)
private theorem exists_1056 (hp : Nat.Prime 1056) (hnp : ¬ (2 * 1056 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1056 :=
  by exact absurd hp (by norm_num)
private theorem exists_1057 (hp : Nat.Prime 1057) (hnp : ¬ (2 * 1057 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1057 :=
  by exact absurd hp (by norm_num)
private theorem exists_1058 (hp : Nat.Prime 1058) (hnp : ¬ (2 * 1058 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1058 :=
  by exact absurd hp (by norm_num)
private theorem exists_1059 (hp : Nat.Prime 1059) (hnp : ¬ (2 * 1059 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1059 :=
  by exact absurd hp (by norm_num)
private theorem exists_1060 (hp : Nat.Prime 1060) (hnp : ¬ (2 * 1060 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1060 :=
  by exact absurd hp (by norm_num)
private theorem exists_1061 (hp : Nat.Prime 1061) (hnp : ¬ (2 * 1061 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1061 :=
  ⟨11, 2111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 (hp : Nat.Prime 1062) (hnp : ¬ (2 * 1062 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1062 :=
  by exact absurd hp (by norm_num)
private theorem exists_1063 (hp : Nat.Prime 1063) (hnp : ¬ (2 * 1063 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1063 :=
  ⟨13, 2113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 (hp : Nat.Prime 1064) (hnp : ¬ (2 * 1064 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1064 :=
  by exact absurd hp (by norm_num)
private theorem exists_1065 (hp : Nat.Prime 1065) (hnp : ¬ (2 * 1065 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1065 :=
  by exact absurd hp (by norm_num)
private theorem exists_1066 (hp : Nat.Prime 1066) (hnp : ¬ (2 * 1066 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1066 :=
  by exact absurd hp (by norm_num)
private theorem exists_1067 (hp : Nat.Prime 1067) (hnp : ¬ (2 * 1067 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1067 :=
  by exact absurd hp (by norm_num)
private theorem exists_1068 (hp : Nat.Prime 1068) (hnp : ¬ (2 * 1068 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1068 :=
  by exact absurd hp (by norm_num)
private theorem exists_1069 (hp : Nat.Prime 1069) (hnp : ¬ (2 * 1069 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1069 :=
  by exact absurd (by norm_num : Nat.Prime 2137) hnp
private theorem exists_1070 (hp : Nat.Prime 1070) (hnp : ¬ (2 * 1070 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1070 :=
  by exact absurd hp (by norm_num)
private theorem exists_1071 (hp : Nat.Prime 1071) (hnp : ¬ (2 * 1071 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1071 :=
  by exact absurd hp (by norm_num)
private theorem exists_1072 (hp : Nat.Prime 1072) (hnp : ¬ (2 * 1072 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1072 :=
  by exact absurd hp (by norm_num)
private theorem exists_1073 (hp : Nat.Prime 1073) (hnp : ¬ (2 * 1073 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1073 :=
  by exact absurd hp (by norm_num)
private theorem exists_1074 (hp : Nat.Prime 1074) (hnp : ¬ (2 * 1074 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1074 :=
  by exact absurd hp (by norm_num)
private theorem exists_1075 (hp : Nat.Prime 1075) (hnp : ¬ (2 * 1075 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1075 :=
  by exact absurd hp (by norm_num)
private theorem exists_1076 (hp : Nat.Prime 1076) (hnp : ¬ (2 * 1076 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1076 :=
  by exact absurd hp (by norm_num)
private theorem exists_1077 (hp : Nat.Prime 1077) (hnp : ¬ (2 * 1077 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1077 :=
  by exact absurd hp (by norm_num)
private theorem exists_1078 (hp : Nat.Prime 1078) (hnp : ¬ (2 * 1078 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1078 :=
  by exact absurd hp (by norm_num)
private theorem exists_1079 (hp : Nat.Prime 1079) (hnp : ¬ (2 * 1079 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1079 :=
  by exact absurd hp (by norm_num)
private theorem exists_1080 (hp : Nat.Prime 1080) (hnp : ¬ (2 * 1080 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1080 :=
  by exact absurd hp (by norm_num)
private theorem exists_1081 (hp : Nat.Prime 1081) (hnp : ¬ (2 * 1081 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1081 :=
  by exact absurd hp (by norm_num)
private theorem exists_1082 (hp : Nat.Prime 1082) (hnp : ¬ (2 * 1082 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1082 :=
  by exact absurd hp (by norm_num)
private theorem exists_1083 (hp : Nat.Prime 1083) (hnp : ¬ (2 * 1083 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1083 :=
  by exact absurd hp (by norm_num)
private theorem exists_1084 (hp : Nat.Prime 1084) (hnp : ¬ (2 * 1084 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1084 :=
  by exact absurd hp (by norm_num)
private theorem exists_1085 (hp : Nat.Prime 1085) (hnp : ¬ (2 * 1085 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1085 :=
  by exact absurd hp (by norm_num)
private theorem exists_1086 (hp : Nat.Prime 1086) (hnp : ¬ (2 * 1086 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1086 :=
  by exact absurd hp (by norm_num)
private theorem exists_1087 (hp : Nat.Prime 1087) (hnp : ¬ (2 * 1087 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1087 :=
  ⟨13, 2161, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 (hp : Nat.Prime 1088) (hnp : ¬ (2 * 1088 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1088 :=
  by exact absurd hp (by norm_num)
private theorem exists_1089 (hp : Nat.Prime 1089) (hnp : ¬ (2 * 1089 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1089 :=
  by exact absurd hp (by norm_num)
private theorem exists_1090 (hp : Nat.Prime 1090) (hnp : ¬ (2 * 1090 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1090 :=
  by exact absurd hp (by norm_num)
private theorem exists_1091 (hp : Nat.Prime 1091) (hnp : ¬ (2 * 1091 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1091 :=
  ⟨3, 2179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 (hp : Nat.Prime 1092) (hnp : ¬ (2 * 1092 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1092 :=
  by exact absurd hp (by norm_num)
private theorem exists_1093 (hp : Nat.Prime 1093) (hnp : ¬ (2 * 1093 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1093 :=
  ⟨7, 2179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 (hp : Nat.Prime 1094) (hnp : ¬ (2 * 1094 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1094 :=
  by exact absurd hp (by norm_num)
private theorem exists_1095 (hp : Nat.Prime 1095) (hnp : ¬ (2 * 1095 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1095 :=
  by exact absurd hp (by norm_num)
private theorem exists_1096 (hp : Nat.Prime 1096) (hnp : ¬ (2 * 1096 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1096 :=
  by exact absurd hp (by norm_num)
private theorem exists_1097 (hp : Nat.Prime 1097) (hnp : ¬ (2 * 1097 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1097 :=
  ⟨41, 2153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 (hp : Nat.Prime 1098) (hnp : ¬ (2 * 1098 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1098 :=
  by exact absurd hp (by norm_num)
private theorem exists_1099 (hp : Nat.Prime 1099) (hnp : ¬ (2 * 1099 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1099 :=
  by exact absurd hp (by norm_num)
private theorem exists_1100 (hp : Nat.Prime 1100) (hnp : ¬ (2 * 1100 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1100 :=
  by exact absurd hp (by norm_num)
private theorem exists_1101 (hp : Nat.Prime 1101) (hnp : ¬ (2 * 1101 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1101 :=
  by exact absurd hp (by norm_num)
private theorem exists_1102 (hp : Nat.Prime 1102) (hnp : ¬ (2 * 1102 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1102 :=
  by exact absurd hp (by norm_num)
private theorem exists_1103 (hp : Nat.Prime 1103) (hnp : ¬ (2 * 1103 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1103 :=
  ⟨3, 2203, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 (hp : Nat.Prime 1104) (hnp : ¬ (2 * 1104 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1104 :=
  by exact absurd hp (by norm_num)
private theorem exists_1105 (hp : Nat.Prime 1105) (hnp : ¬ (2 * 1105 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1105 :=
  by exact absurd hp (by norm_num)
private theorem exists_1106 (hp : Nat.Prime 1106) (hnp : ¬ (2 * 1106 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1106 :=
  by exact absurd hp (by norm_num)
private theorem exists_1107 (hp : Nat.Prime 1107) (hnp : ¬ (2 * 1107 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1107 :=
  by exact absurd hp (by norm_num)
private theorem exists_1108 (hp : Nat.Prime 1108) (hnp : ¬ (2 * 1108 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1108 :=
  by exact absurd hp (by norm_num)
private theorem exists_1109 (hp : Nat.Prime 1109) (hnp : ¬ (2 * 1109 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1109 :=
  ⟨5, 2213, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 (hp : Nat.Prime 1110) (hnp : ¬ (2 * 1110 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1110 :=
  by exact absurd hp (by norm_num)
private theorem exists_1111 (hp : Nat.Prime 1111) (hnp : ¬ (2 * 1111 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1111 :=
  by exact absurd hp (by norm_num)
private theorem exists_1112 (hp : Nat.Prime 1112) (hnp : ¬ (2 * 1112 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1112 :=
  by exact absurd hp (by norm_num)
private theorem exists_1113 (hp : Nat.Prime 1113) (hnp : ¬ (2 * 1113 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1113 :=
  by exact absurd hp (by norm_num)
private theorem exists_1114 (hp : Nat.Prime 1114) (hnp : ¬ (2 * 1114 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1114 :=
  by exact absurd hp (by norm_num)
private theorem exists_1115 (hp : Nat.Prime 1115) (hnp : ¬ (2 * 1115 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1115 :=
  by exact absurd hp (by norm_num)
private theorem exists_1116 (hp : Nat.Prime 1116) (hnp : ¬ (2 * 1116 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1116 :=
  by exact absurd hp (by norm_num)
private theorem exists_1117 (hp : Nat.Prime 1117) (hnp : ¬ (2 * 1117 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1117 :=
  ⟨13, 2221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 (hp : Nat.Prime 1118) (hnp : ¬ (2 * 1118 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1118 :=
  by exact absurd hp (by norm_num)
private theorem exists_1119 (hp : Nat.Prime 1119) (hnp : ¬ (2 * 1119 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1119 :=
  by exact absurd hp (by norm_num)
private theorem exists_1120 (hp : Nat.Prime 1120) (hnp : ¬ (2 * 1120 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1120 :=
  by exact absurd hp (by norm_num)
private theorem exists_1121 (hp : Nat.Prime 1121) (hnp : ¬ (2 * 1121 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1121 :=
  by exact absurd hp (by norm_num)
private theorem exists_1122 (hp : Nat.Prime 1122) (hnp : ¬ (2 * 1122 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1122 :=
  by exact absurd hp (by norm_num)
private theorem exists_1123 (hp : Nat.Prime 1123) (hnp : ¬ (2 * 1123 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1123 :=
  ⟨3, 2243, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 (hp : Nat.Prime 1124) (hnp : ¬ (2 * 1124 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1124 :=
  by exact absurd hp (by norm_num)
private theorem exists_1125 (hp : Nat.Prime 1125) (hnp : ¬ (2 * 1125 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1125 :=
  by exact absurd hp (by norm_num)
private theorem exists_1126 (hp : Nat.Prime 1126) (hnp : ¬ (2 * 1126 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1126 :=
  by exact absurd hp (by norm_num)
private theorem exists_1127 (hp : Nat.Prime 1127) (hnp : ¬ (2 * 1127 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1127 :=
  by exact absurd hp (by norm_num)
private theorem exists_1128 (hp : Nat.Prime 1128) (hnp : ¬ (2 * 1128 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1128 :=
  by exact absurd hp (by norm_num)
private theorem exists_1129 (hp : Nat.Prime 1129) (hnp : ¬ (2 * 1129 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1129 :=
  ⟨7, 2251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 (hp : Nat.Prime 1130) (hnp : ¬ (2 * 1130 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1130 :=
  by exact absurd hp (by norm_num)
private theorem exists_1131 (hp : Nat.Prime 1131) (hnp : ¬ (2 * 1131 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1131 :=
  by exact absurd hp (by norm_num)
private theorem exists_1132 (hp : Nat.Prime 1132) (hnp : ¬ (2 * 1132 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1132 :=
  by exact absurd hp (by norm_num)
private theorem exists_1133 (hp : Nat.Prime 1133) (hnp : ¬ (2 * 1133 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1133 :=
  by exact absurd hp (by norm_num)
private theorem exists_1134 (hp : Nat.Prime 1134) (hnp : ¬ (2 * 1134 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1134 :=
  by exact absurd hp (by norm_num)
private theorem exists_1135 (hp : Nat.Prime 1135) (hnp : ¬ (2 * 1135 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1135 :=
  by exact absurd hp (by norm_num)
private theorem exists_1136 (hp : Nat.Prime 1136) (hnp : ¬ (2 * 1136 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1136 :=
  by exact absurd hp (by norm_num)
private theorem exists_1137 (hp : Nat.Prime 1137) (hnp : ¬ (2 * 1137 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1137 :=
  by exact absurd hp (by norm_num)
private theorem exists_1138 (hp : Nat.Prime 1138) (hnp : ¬ (2 * 1138 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1138 :=
  by exact absurd hp (by norm_num)
private theorem exists_1139 (hp : Nat.Prime 1139) (hnp : ¬ (2 * 1139 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1139 :=
  by exact absurd hp (by norm_num)
private theorem exists_1140 (hp : Nat.Prime 1140) (hnp : ¬ (2 * 1140 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1140 :=
  by exact absurd hp (by norm_num)
private theorem exists_1141 (hp : Nat.Prime 1141) (hnp : ¬ (2 * 1141 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1141 :=
  by exact absurd hp (by norm_num)
private theorem exists_1142 (hp : Nat.Prime 1142) (hnp : ¬ (2 * 1142 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1142 :=
  by exact absurd hp (by norm_num)
private theorem exists_1143 (hp : Nat.Prime 1143) (hnp : ¬ (2 * 1143 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1143 :=
  by exact absurd hp (by norm_num)
private theorem exists_1144 (hp : Nat.Prime 1144) (hnp : ¬ (2 * 1144 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1144 :=
  by exact absurd hp (by norm_num)
private theorem exists_1145 (hp : Nat.Prime 1145) (hnp : ¬ (2 * 1145 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1145 :=
  by exact absurd hp (by norm_num)
private theorem exists_1146 (hp : Nat.Prime 1146) (hnp : ¬ (2 * 1146 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1146 :=
  by exact absurd hp (by norm_num)
private theorem exists_1147 (hp : Nat.Prime 1147) (hnp : ¬ (2 * 1147 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1147 :=
  by exact absurd hp (by norm_num)
private theorem exists_1148 (hp : Nat.Prime 1148) (hnp : ¬ (2 * 1148 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1148 :=
  by exact absurd hp (by norm_num)
private theorem exists_1149 (hp : Nat.Prime 1149) (hnp : ¬ (2 * 1149 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1149 :=
  by exact absurd hp (by norm_num)
private theorem exists_1150 (hp : Nat.Prime 1150) (hnp : ¬ (2 * 1150 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1150 :=
  by exact absurd hp (by norm_num)
private theorem exists_1151 (hp : Nat.Prime 1151) (hnp : ¬ (2 * 1151 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1151 :=
  ⟨5, 2297, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 (hp : Nat.Prime 1152) (hnp : ¬ (2 * 1152 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1152 :=
  by exact absurd hp (by norm_num)
private theorem exists_1153 (hp : Nat.Prime 1153) (hnp : ¬ (2 * 1153 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1153 :=
  ⟨13, 2293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 (hp : Nat.Prime 1154) (hnp : ¬ (2 * 1154 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1154 :=
  by exact absurd hp (by norm_num)
private theorem exists_1155 (hp : Nat.Prime 1155) (hnp : ¬ (2 * 1155 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1155 :=
  by exact absurd hp (by norm_num)
private theorem exists_1156 (hp : Nat.Prime 1156) (hnp : ¬ (2 * 1156 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1156 :=
  by exact absurd hp (by norm_num)
private theorem exists_1157 (hp : Nat.Prime 1157) (hnp : ¬ (2 * 1157 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1157 :=
  by exact absurd hp (by norm_num)
private theorem exists_1158 (hp : Nat.Prime 1158) (hnp : ¬ (2 * 1158 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1158 :=
  by exact absurd hp (by norm_num)
private theorem exists_1159 (hp : Nat.Prime 1159) (hnp : ¬ (2 * 1159 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1159 :=
  by exact absurd hp (by norm_num)
private theorem exists_1160 (hp : Nat.Prime 1160) (hnp : ¬ (2 * 1160 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1160 :=
  by exact absurd hp (by norm_num)
private theorem exists_1161 (hp : Nat.Prime 1161) (hnp : ¬ (2 * 1161 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1161 :=
  by exact absurd hp (by norm_num)
private theorem exists_1162 (hp : Nat.Prime 1162) (hnp : ¬ (2 * 1162 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1162 :=
  by exact absurd hp (by norm_num)
private theorem exists_1163 (hp : Nat.Prime 1163) (hnp : ¬ (2 * 1163 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1163 :=
  ⟨17, 2309, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 (hp : Nat.Prime 1164) (hnp : ¬ (2 * 1164 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1164 :=
  by exact absurd hp (by norm_num)
private theorem exists_1165 (hp : Nat.Prime 1165) (hnp : ¬ (2 * 1165 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1165 :=
  by exact absurd hp (by norm_num)
private theorem exists_1166 (hp : Nat.Prime 1166) (hnp : ¬ (2 * 1166 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1166 :=
  by exact absurd hp (by norm_num)
private theorem exists_1167 (hp : Nat.Prime 1167) (hnp : ¬ (2 * 1167 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1167 :=
  by exact absurd hp (by norm_num)
private theorem exists_1168 (hp : Nat.Prime 1168) (hnp : ¬ (2 * 1168 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1168 :=
  by exact absurd hp (by norm_num)
private theorem exists_1169 (hp : Nat.Prime 1169) (hnp : ¬ (2 * 1169 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1169 :=
  by exact absurd hp (by norm_num)
private theorem exists_1170 (hp : Nat.Prime 1170) (hnp : ¬ (2 * 1170 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1170 :=
  by exact absurd hp (by norm_num)
private theorem exists_1171 (hp : Nat.Prime 1171) (hnp : ¬ (2 * 1171 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1171 :=
  by exact absurd (by norm_num : Nat.Prime 2341) hnp
private theorem exists_1172 (hp : Nat.Prime 1172) (hnp : ¬ (2 * 1172 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1172 :=
  by exact absurd hp (by norm_num)
private theorem exists_1173 (hp : Nat.Prime 1173) (hnp : ¬ (2 * 1173 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1173 :=
  by exact absurd hp (by norm_num)
private theorem exists_1174 (hp : Nat.Prime 1174) (hnp : ¬ (2 * 1174 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1174 :=
  by exact absurd hp (by norm_num)
private theorem exists_1175 (hp : Nat.Prime 1175) (hnp : ¬ (2 * 1175 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1175 :=
  by exact absurd hp (by norm_num)
private theorem exists_1176 (hp : Nat.Prime 1176) (hnp : ¬ (2 * 1176 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1176 :=
  by exact absurd hp (by norm_num)
private theorem exists_1177 (hp : Nat.Prime 1177) (hnp : ¬ (2 * 1177 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1177 :=
  by exact absurd hp (by norm_num)
private theorem exists_1178 (hp : Nat.Prime 1178) (hnp : ¬ (2 * 1178 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1178 :=
  by exact absurd hp (by norm_num)
private theorem exists_1179 (hp : Nat.Prime 1179) (hnp : ¬ (2 * 1179 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1179 :=
  by exact absurd hp (by norm_num)
private theorem exists_1180 (hp : Nat.Prime 1180) (hnp : ¬ (2 * 1180 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1180 :=
  by exact absurd hp (by norm_num)
private theorem exists_1181 (hp : Nat.Prime 1181) (hnp : ¬ (2 * 1181 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1181 :=
  ⟨5, 2357, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 (hp : Nat.Prime 1182) (hnp : ¬ (2 * 1182 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1182 :=
  by exact absurd hp (by norm_num)
private theorem exists_1183 (hp : Nat.Prime 1183) (hnp : ¬ (2 * 1183 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1183 :=
  by exact absurd hp (by norm_num)
private theorem exists_1184 (hp : Nat.Prime 1184) (hnp : ¬ (2 * 1184 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1184 :=
  by exact absurd hp (by norm_num)
private theorem exists_1185 (hp : Nat.Prime 1185) (hnp : ¬ (2 * 1185 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1185 :=
  by exact absurd hp (by norm_num)
private theorem exists_1186 (hp : Nat.Prime 1186) (hnp : ¬ (2 * 1186 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1186 :=
  by exact absurd hp (by norm_num)
private theorem exists_1187 (hp : Nat.Prime 1187) (hnp : ¬ (2 * 1187 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1187 :=
  ⟨3, 2371, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 (hp : Nat.Prime 1188) (hnp : ¬ (2 * 1188 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1188 :=
  by exact absurd hp (by norm_num)
private theorem exists_1189 (hp : Nat.Prime 1189) (hnp : ¬ (2 * 1189 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1189 :=
  by exact absurd hp (by norm_num)
private theorem exists_1190 (hp : Nat.Prime 1190) (hnp : ¬ (2 * 1190 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1190 :=
  by exact absurd hp (by norm_num)
private theorem exists_1191 (hp : Nat.Prime 1191) (hnp : ¬ (2 * 1191 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1191 :=
  by exact absurd hp (by norm_num)
private theorem exists_1192 (hp : Nat.Prime 1192) (hnp : ¬ (2 * 1192 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1192 :=
  by exact absurd hp (by norm_num)
private theorem exists_1193 (hp : Nat.Prime 1193) (hnp : ¬ (2 * 1193 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1193 :=
  ⟨3, 2383, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 (hp : Nat.Prime 1194) (hnp : ¬ (2 * 1194 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1194 :=
  by exact absurd hp (by norm_num)
private theorem exists_1195 (hp : Nat.Prime 1195) (hnp : ¬ (2 * 1195 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1195 :=
  by exact absurd hp (by norm_num)
private theorem exists_1196 (hp : Nat.Prime 1196) (hnp : ¬ (2 * 1196 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1196 :=
  by exact absurd hp (by norm_num)
private theorem exists_1197 (hp : Nat.Prime 1197) (hnp : ¬ (2 * 1197 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1197 :=
  by exact absurd hp (by norm_num)
private theorem exists_1198 (hp : Nat.Prime 1198) (hnp : ¬ (2 * 1198 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1198 :=
  by exact absurd hp (by norm_num)
private theorem exists_1199 (hp : Nat.Prime 1199) (hnp : ¬ (2 * 1199 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1199 :=
  by exact absurd hp (by norm_num)
private theorem exists_1200 (hp : Nat.Prime 1200) (hnp : ¬ (2 * 1200 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1200 :=
  by exact absurd hp (by norm_num)

private theorem block_1051_1075 (p : ℕ) (hlo : 1051 ≤ p) (hhi : p ≤ 1075) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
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
  · exact exists_1071 h0 h1
  · exact exists_1072 h0 h1
  · exact exists_1073 h0 h1
  · exact exists_1074 h0 h1
  · exact exists_1075 h0 h1
private theorem block_1076_1100 (p : ℕ) (hlo : 1076 ≤ p) (hhi : p ≤ 1100) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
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
  · exact exists_1096 h0 h1
  · exact exists_1097 h0 h1
  · exact exists_1098 h0 h1
  · exact exists_1099 h0 h1
  · exact exists_1100 h0 h1
private theorem block_1101_1125 (p : ℕ) (hlo : 1101 ≤ p) (hhi : p ≤ 1125) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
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
  · exact exists_1121 h0 h1
  · exact exists_1122 h0 h1
  · exact exists_1123 h0 h1
  · exact exists_1124 h0 h1
  · exact exists_1125 h0 h1
private theorem block_1126_1150 (p : ℕ) (hlo : 1126 ≤ p) (hhi : p ≤ 1150) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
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
  · exact exists_1146 h0 h1
  · exact exists_1147 h0 h1
  · exact exists_1148 h0 h1
  · exact exists_1149 h0 h1
  · exact exists_1150 h0 h1
private theorem block_1151_1175 (p : ℕ) (hlo : 1151 ≤ p) (hhi : p ≤ 1175) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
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
  · exact exists_1171 h0 h1
  · exact exists_1172 h0 h1
  · exact exists_1173 h0 h1
  · exact exists_1174 h0 h1
  · exact exists_1175 h0 h1
private theorem block_1176_1200 (p : ℕ) (hlo : 1176 ≤ p) (hhi : p ≤ 1200) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_1176 h0 h1
  · exact exists_1177 h0 h1
  · exact exists_1178 h0 h1
  · exact exists_1179 h0 h1
  · exact exists_1180 h0 h1
  · exact exists_1181 h0 h1
  · exact exists_1182 h0 h1
  · exact exists_1183 h0 h1
  · exact exists_1184 h0 h1
  · exact exists_1185 h0 h1
  · exact exists_1186 h0 h1
  · exact exists_1187 h0 h1
  · exact exists_1188 h0 h1
  · exact exists_1189 h0 h1
  · exact exists_1190 h0 h1
  · exact exists_1191 h0 h1
  · exact exists_1192 h0 h1
  · exact exists_1193 h0 h1
  · exact exists_1194 h0 h1
  · exact exists_1195 h0 h1
  · exact exists_1196 h0 h1
  · exact exists_1197 h0 h1
  · exact exists_1198 h0 h1
  · exact exists_1199 h0 h1
  · exact exists_1200 h0 h1

private theorem of_range (p : ℕ) (hlo : 1051 ≤ p) (hN : p ≤ 1200) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  rcases Nat.lt_or_ge p 1076 with h1076 | h1076
  · exact block_1051_1075 p hlo (Nat.lt_succ_iff.mp h1076) h0 h1
  rcases Nat.lt_or_ge p 1101 with h1101 | h1101
  · exact block_1076_1100 p h1076 (Nat.lt_succ_iff.mp h1101) h0 h1
  rcases Nat.lt_or_ge p 1126 with h1126 | h1126
  · exact block_1101_1125 p h1101 (Nat.lt_succ_iff.mp h1126) h0 h1
  rcases Nat.lt_or_ge p 1151 with h1151 | h1151
  · exact block_1126_1150 p h1126 (Nat.lt_succ_iff.mp h1151) h0 h1
  rcases Nat.lt_or_ge p 1176 with h1176 | h1176
  · exact block_1151_1175 p h1151 (Nat.lt_succ_iff.mp h1176) h0 h1
  exact block_1176_1200 p h1176 hN h0 h1

def H1 : Prop := ∀ p : ℕ, 1050 < p → p ≤ 1200 → p.Prime → ¬ (2 * p - 1).Prime → ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p

def H2 : Prop := ∀ p : ℕ, 1200 < p → p.Prime → ¬ (2 * p - 1).Prime → ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p

theorem H1_holds : H1 := by
  intro p hlo hhi h0 h1
  have hl : 1051 ≤ p := by omega
  exact of_range p hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a248568_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo a0 a1
  by_cases hle : p ≤ 1200
  · exact h1 p hlo hle a0 a1
  · exact h2 p (by omega) a0 a1

end OMA.R_oeis_a248568_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
