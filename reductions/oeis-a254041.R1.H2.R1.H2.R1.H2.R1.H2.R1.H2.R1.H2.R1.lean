import OMAReductions.R_oeis_a254041_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a254041.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1200 (cases in [1051, 1200]). -/

namespace OMA.R_oeis_a254041_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a254041

private theorem exists_1051 (h4 : 4 < 1051) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1051 :=
  ⟨13, 2089, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1052 (h4 : 4 < 1052) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1052 :=
  ⟨17, 2087, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1053 (h4 : 4 < 1053) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1053 :=
  ⟨17, 2089, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1054 (h4 : 4 < 1054) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1054 :=
  ⟨19, 2089, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1055 (h4 : 4 < 1055) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1055 :=
  ⟨23, 2087, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1056 (h4 : 4 < 1056) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1056 :=
  ⟨23, 2089, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1057 (h4 : 4 < 1057) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1057 :=
  ⟨31, 2083, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1058 (h4 : 4 < 1058) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1058 :=
  ⟨29, 2087, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1059 (h4 : 4 < 1059) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1059 :=
  ⟨29, 2089, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1060 (h4 : 4 < 1060) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1060 :=
  ⟨31, 2089, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1061 (h4 : 4 < 1061) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1061 :=
  ⟨41, 2081, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1062 (h4 : 4 < 1062) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1062 :=
  ⟨37, 2087, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1063 (h4 : 4 < 1063) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1063 :=
  ⟨37, 2089, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1064 (h4 : 4 < 1064) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1064 :=
  ⟨41, 2087, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1065 (h4 : 4 < 1065) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1065 :=
  ⟨41, 2089, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1066 (h4 : 4 < 1066) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1066 :=
  ⟨43, 2089, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1067 (h4 : 4 < 1067) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1067 :=
  ⟨47, 2087, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1068 (h4 : 4 < 1068) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1068 :=
  ⟨5, 2131, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1069 (h4 : 4 < 1069) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1069 :=
  ⟨7, 2131, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1070 (h4 : 4 < 1070) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1070 :=
  ⟨53, 2087, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1071 (h4 : 4 < 1071) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1071 :=
  ⟨5, 2137, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1072 (h4 : 4 < 1072) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1072 :=
  ⟨7, 2137, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1073 (h4 : 4 < 1073) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1073 :=
  ⟨59, 2087, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1074 (h4 : 4 < 1074) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1074 :=
  ⟨5, 2143, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1075 (h4 : 4 < 1075) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1075 :=
  ⟨7, 2143, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1076 (h4 : 4 < 1076) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1076 :=
  ⟨83, 2069, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1077 (h4 : 4 < 1077) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1077 :=
  ⟨11, 2143, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1078 (h4 : 4 < 1078) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1078 :=
  ⟨13, 2143, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1079 (h4 : 4 < 1079) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1079 :=
  ⟨89, 2069, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1080 (h4 : 4 < 1080) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1080 :=
  ⟨17, 2143, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1081 (h4 : 4 < 1081) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1081 :=
  ⟨19, 2143, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1082 (h4 : 4 < 1082) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1082 :=
  ⟨83, 2081, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1083 (h4 : 4 < 1083) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1083 :=
  ⟨23, 2143, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1084 (h4 : 4 < 1084) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1084 :=
  ⟨31, 2137, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1085 (h4 : 4 < 1085) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1085 :=
  ⟨83, 2087, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1086 (h4 : 4 < 1086) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1086 :=
  ⟨29, 2143, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1087 (h4 : 4 < 1087) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1087 :=
  ⟨31, 2143, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1088 (h4 : 4 < 1088) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1088 :=
  ⟨89, 2087, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1089 (h4 : 4 < 1089) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1089 :=
  ⟨41, 2137, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1090 (h4 : 4 < 1090) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1090 :=
  ⟨37, 2143, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1091 (h4 : 4 < 1091) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1091 :=
  ⟨101, 2081, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1092 (h4 : 4 < 1092) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1092 :=
  ⟨41, 2143, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1093 (h4 : 4 < 1093) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1093 :=
  ⟨43, 2143, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1094 (h4 : 4 < 1094) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1094 :=
  ⟨101, 2087, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1095 (h4 : 4 < 1095) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1095 :=
  ⟨47, 2143, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1096 (h4 : 4 < 1096) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1096 :=
  ⟨61, 2131, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1097 (h4 : 4 < 1097) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1097 :=
  ⟨107, 2087, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1098 (h4 : 4 < 1098) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1098 :=
  ⟨53, 2143, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1099 (h4 : 4 < 1099) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1099 :=
  ⟨61, 2137, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1100 (h4 : 4 < 1100) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1100 :=
  ⟨113, 2087, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1101 (h4 : 4 < 1101) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1101 :=
  ⟨59, 2143, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1102 (h4 : 4 < 1102) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1102 :=
  ⟨61, 2143, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1103 (h4 : 4 < 1103) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1103 :=
  ⟨137, 2069, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1104 (h4 : 4 < 1104) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1104 :=
  ⟨191, 2017, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1105 (h4 : 4 < 1105) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1105 :=
  ⟨67, 2143, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1106 (h4 : 4 < 1106) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1106 :=
  ⟨5, 2207, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1107 (h4 : 4 < 1107) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1107 :=
  ⟨7, 2207, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1108 (h4 : 4 < 1108) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1108 :=
  ⟨73, 2143, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1109 (h4 : 4 < 1109) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1109 :=
  ⟨5, 2213, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1110 (h4 : 4 < 1110) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1110 :=
  ⟨7, 2213, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1111 (h4 : 4 < 1111) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1111 :=
  ⟨79, 2143, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1112 (h4 : 4 < 1112) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1112 :=
  ⟨11, 2213, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1113 (h4 : 4 < 1113) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1113 :=
  ⟨13, 2213, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1114 (h4 : 4 < 1114) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1114 :=
  ⟨97, 2131, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1115 (h4 : 4 < 1115) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1115 :=
  ⟨17, 2213, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1116 (h4 : 4 < 1116) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1116 :=
  ⟨19, 2213, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1117 (h4 : 4 < 1117) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1117 :=
  ⟨97, 2137, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1118 (h4 : 4 < 1118) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1118 :=
  ⟨23, 2213, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1119 (h4 : 4 < 1119) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1119 :=
  ⟨31, 2207, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1120 (h4 : 4 < 1120) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1120 :=
  ⟨97, 2143, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1121 (h4 : 4 < 1121) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1121 :=
  ⟨5, 2237, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1122 (h4 : 4 < 1122) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1122 :=
  ⟨7, 2237, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1123 (h4 : 4 < 1123) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1123 :=
  ⟨103, 2143, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1124 (h4 : 4 < 1124) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1124 :=
  ⟨5, 2243, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1125 (h4 : 4 < 1125) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1125 :=
  ⟨7, 2243, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1126 (h4 : 4 < 1126) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1126 :=
  ⟨109, 2143, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1127 (h4 : 4 < 1127) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1127 :=
  ⟨11, 2243, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1128 (h4 : 4 < 1128) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1128 :=
  ⟨13, 2243, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1129 (h4 : 4 < 1129) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1129 :=
  ⟨271, 1987, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1130 (h4 : 4 < 1130) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1130 :=
  ⟨17, 2243, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1131 (h4 : 4 < 1131) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1131 :=
  ⟨19, 2243, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1132 (h4 : 4 < 1132) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1132 :=
  ⟨271, 1993, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1133 (h4 : 4 < 1133) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1133 :=
  ⟨23, 2243, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1134 (h4 : 4 < 1134) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1134 :=
  ⟨31, 2237, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1135 (h4 : 4 < 1135) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1135 :=
  ⟨271, 1999, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1136 (h4 : 4 < 1136) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1136 :=
  ⟨5, 2267, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1137 (h4 : 4 < 1137) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1137 :=
  ⟨7, 2267, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1138 (h4 : 4 < 1138) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1138 :=
  ⟨193, 2083, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1139 (h4 : 4 < 1139) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1139 :=
  ⟨5, 2273, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1140 (h4 : 4 < 1140) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1140 :=
  ⟨7, 2273, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1141 (h4 : 4 < 1141) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1141 :=
  ⟨151, 2131, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1142 (h4 : 4 < 1142) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1142 :=
  ⟨11, 2273, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1143 (h4 : 4 < 1143) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1143 :=
  ⟨5, 2281, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1144 (h4 : 4 < 1144) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1144 :=
  ⟨7, 2281, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1145 (h4 : 4 < 1145) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1145 :=
  ⟨17, 2273, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1146 (h4 : 4 < 1146) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1146 :=
  ⟨5, 2287, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1147 (h4 : 4 < 1147) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1147 :=
  ⟨7, 2287, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1148 (h4 : 4 < 1148) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1148 :=
  ⟨23, 2273, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1149 (h4 : 4 < 1149) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1149 :=
  ⟨5, 2293, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1150 (h4 : 4 < 1150) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1150 :=
  ⟨7, 2293, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1151 (h4 : 4 < 1151) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1151 :=
  ⟨29, 2273, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1152 (h4 : 4 < 1152) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1152 :=
  ⟨11, 2293, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1153 (h4 : 4 < 1153) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1153 :=
  ⟨13, 2293, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1154 (h4 : 4 < 1154) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1154 :=
  ⟨41, 2267, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1155 (h4 : 4 < 1155) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1155 :=
  ⟨17, 2293, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1156 (h4 : 4 < 1156) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1156 :=
  ⟨19, 2293, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1157 (h4 : 4 < 1157) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1157 :=
  ⟨41, 2273, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1158 (h4 : 4 < 1158) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1158 :=
  ⟨23, 2293, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1159 (h4 : 4 < 1159) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1159 :=
  ⟨31, 2287, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1160 (h4 : 4 < 1160) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1160 :=
  ⟨47, 2273, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1161 (h4 : 4 < 1161) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1161 :=
  ⟨29, 2293, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1162 (h4 : 4 < 1162) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1162 :=
  ⟨31, 2293, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1163 (h4 : 4 < 1163) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1163 :=
  ⟨53, 2273, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1164 (h4 : 4 < 1164) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1164 :=
  ⟨41, 2287, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1165 (h4 : 4 < 1165) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1165 :=
  ⟨37, 2293, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1166 (h4 : 4 < 1166) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1166 :=
  ⟨59, 2273, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1167 (h4 : 4 < 1167) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1167 :=
  ⟨41, 2293, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1168 (h4 : 4 < 1168) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1168 :=
  ⟨43, 2293, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1169 (h4 : 4 < 1169) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1169 :=
  ⟨5, 2333, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1170 (h4 : 4 < 1170) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1170 :=
  ⟨7, 2333, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1171 (h4 : 4 < 1171) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1171 :=
  ⟨61, 2281, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1172 (h4 : 4 < 1172) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1172 :=
  ⟨5, 2339, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1173 (h4 : 4 < 1173) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1173 :=
  ⟨5, 2341, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1174 (h4 : 4 < 1174) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1174 :=
  ⟨7, 2341, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1175 (h4 : 4 < 1175) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1175 :=
  ⟨11, 2339, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1176 (h4 : 4 < 1176) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1176 :=
  ⟨5, 2347, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1177 (h4 : 4 < 1177) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1177 :=
  ⟨7, 2347, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1178 (h4 : 4 < 1178) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1178 :=
  ⟨5, 2351, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1179 (h4 : 4 < 1179) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1179 :=
  ⟨7, 2351, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1180 (h4 : 4 < 1180) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1180 :=
  ⟨13, 2347, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1181 (h4 : 4 < 1181) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1181 :=
  ⟨5, 2357, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1182 (h4 : 4 < 1182) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1182 :=
  ⟨7, 2357, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1183 (h4 : 4 < 1183) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1183 :=
  ⟨19, 2347, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1184 (h4 : 4 < 1184) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1184 :=
  ⟨11, 2357, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1185 (h4 : 4 < 1185) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1185 :=
  ⟨13, 2357, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1186 (h4 : 4 < 1186) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1186 :=
  ⟨31, 2341, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1187 (h4 : 4 < 1187) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1187 :=
  ⟨17, 2357, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1188 (h4 : 4 < 1188) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1188 :=
  ⟨5, 2371, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1189 (h4 : 4 < 1189) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1189 :=
  ⟨7, 2371, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1190 (h4 : 4 < 1190) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1190 :=
  ⟨23, 2357, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1191 (h4 : 4 < 1191) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1191 :=
  ⟨5, 2377, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1192 (h4 : 4 < 1192) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1192 :=
  ⟨7, 2377, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1193 (h4 : 4 < 1193) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1193 :=
  ⟨29, 2357, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1194 (h4 : 4 < 1194) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1194 :=
  ⟨5, 2383, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1195 (h4 : 4 < 1195) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1195 :=
  ⟨7, 2383, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1196 (h4 : 4 < 1196) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1196 :=
  ⟨41, 2351, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1197 (h4 : 4 < 1197) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1197 :=
  ⟨5, 2389, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1198 (h4 : 4 < 1198) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1198 :=
  ⟨7, 2389, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1199 (h4 : 4 < 1199) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1199 :=
  ⟨5, 2393, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1200 (h4 : 4 < 1200) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1200 :=
  ⟨7, 2393, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩

private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1051 h0
  · exact exists_1052 h0
  · exact exists_1053 h0
  · exact exists_1054 h0
  · exact exists_1055 h0
  · exact exists_1056 h0
  · exact exists_1057 h0
  · exact exists_1058 h0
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
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1076 h0
  · exact exists_1077 h0
  · exact exists_1078 h0
  · exact exists_1079 h0
  · exact exists_1080 h0
  · exact exists_1081 h0
  · exact exists_1082 h0
  · exact exists_1083 h0
  · exact exists_1084 h0
  · exact exists_1085 h0
  · exact exists_1086 h0
  · exact exists_1087 h0
  · exact exists_1088 h0
  · exact exists_1089 h0
  · exact exists_1090 h0
  · exact exists_1091 h0
  · exact exists_1092 h0
  · exact exists_1093 h0
  · exact exists_1094 h0
  · exact exists_1095 h0
  · exact exists_1096 h0
  · exact exists_1097 h0
  · exact exists_1098 h0
  · exact exists_1099 h0
  · exact exists_1100 h0
private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1101 h0
  · exact exists_1102 h0
  · exact exists_1103 h0
  · exact exists_1104 h0
  · exact exists_1105 h0
  · exact exists_1106 h0
  · exact exists_1107 h0
  · exact exists_1108 h0
  · exact exists_1109 h0
  · exact exists_1110 h0
  · exact exists_1111 h0
  · exact exists_1112 h0
  · exact exists_1113 h0
  · exact exists_1114 h0
  · exact exists_1115 h0
  · exact exists_1116 h0
  · exact exists_1117 h0
  · exact exists_1118 h0
  · exact exists_1119 h0
  · exact exists_1120 h0
  · exact exists_1121 h0
  · exact exists_1122 h0
  · exact exists_1123 h0
  · exact exists_1124 h0
  · exact exists_1125 h0
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1126 h0
  · exact exists_1127 h0
  · exact exists_1128 h0
  · exact exists_1129 h0
  · exact exists_1130 h0
  · exact exists_1131 h0
  · exact exists_1132 h0
  · exact exists_1133 h0
  · exact exists_1134 h0
  · exact exists_1135 h0
  · exact exists_1136 h0
  · exact exists_1137 h0
  · exact exists_1138 h0
  · exact exists_1139 h0
  · exact exists_1140 h0
  · exact exists_1141 h0
  · exact exists_1142 h0
  · exact exists_1143 h0
  · exact exists_1144 h0
  · exact exists_1145 h0
  · exact exists_1146 h0
  · exact exists_1147 h0
  · exact exists_1148 h0
  · exact exists_1149 h0
  · exact exists_1150 h0
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1151 h0
  · exact exists_1152 h0
  · exact exists_1153 h0
  · exact exists_1154 h0
  · exact exists_1155 h0
  · exact exists_1156 h0
  · exact exists_1157 h0
  · exact exists_1158 h0
  · exact exists_1159 h0
  · exact exists_1160 h0
  · exact exists_1161 h0
  · exact exists_1162 h0
  · exact exists_1163 h0
  · exact exists_1164 h0
  · exact exists_1165 h0
  · exact exists_1166 h0
  · exact exists_1167 h0
  · exact exists_1168 h0
  · exact exists_1169 h0
  · exact exists_1170 h0
  · exact exists_1171 h0
  · exact exists_1172 h0
  · exact exists_1173 h0
  · exact exists_1174 h0
  · exact exists_1175 h0
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1176 h0
  · exact exists_1177 h0
  · exact exists_1178 h0
  · exact exists_1179 h0
  · exact exists_1180 h0
  · exact exists_1181 h0
  · exact exists_1182 h0
  · exact exists_1183 h0
  · exact exists_1184 h0
  · exact exists_1185 h0
  · exact exists_1186 h0
  · exact exists_1187 h0
  · exact exists_1188 h0
  · exact exists_1189 h0
  · exact exists_1190 h0
  · exact exists_1191 h0
  · exact exists_1192 h0
  · exact exists_1193 h0
  · exact exists_1194 h0
  · exact exists_1195 h0
  · exact exists_1196 h0
  · exact exists_1197 h0
  · exact exists_1198 h0
  · exact exists_1199 h0
  · exact exists_1200 h0

private theorem of_range (n : ℕ) (hlo : 1051 ≤ n) (hN : n ≤ 1200) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n hlo (Nat.lt_succ_iff.mp h1076) h0
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact block_1076_1100 n h1076 (Nat.lt_succ_iff.mp h1101) h0
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n h1101 (Nat.lt_succ_iff.mp h1126) h0
  rcases Nat.lt_or_ge n 1151 with h1151 | h1151
  · exact block_1126_1150 n h1126 (Nat.lt_succ_iff.mp h1151) h0
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n h1151 (Nat.lt_succ_iff.mp h1176) h0
  exact block_1176_1200 n h1176 hN h0

def H1 : Prop := ∀ n : ℕ, 1050 < n → n ≤ 1200 → 4 < n → ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n

def H2 : Prop := ∀ n : ℕ, 1200 < n → 4 < n → ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1051 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a254041_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1200
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a254041_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
