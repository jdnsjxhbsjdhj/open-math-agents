import OMAReductions.R_oeis_a083396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a083396.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1200 (cases in [1051, 1200]). -/

namespace OMA.R_oeis_a083396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1051 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1051) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1052 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1052) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1053 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1053) :=
  ⟨517, ⟨11, 47, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1054 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1054) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1055 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1055) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1056 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1056) :=
  ⟨589, ⟨19, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1057 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1057) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1058 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1058) :=
  ⟨697, ⟨17, 41, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1059 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1059) :=
  ⟨289, ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1060 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1060) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1061 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1061) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1062 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1062) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1063 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1063) :=
  ⟨323, ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1064 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1064) :=
  ⟨943, ⟨23, 41, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1065 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1065) :=
  ⟨289, ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1066 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1066) :=
  ⟨779, ⟨19, 41, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1067 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1067) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1068 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1068) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1069 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1069) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1070 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1070) :=
  ⟨361, ⟨19, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1071 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1071) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1072 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1072) :=
  ⟨437, ⟨19, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1073 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1073) :=
  ⟨391, ⟨17, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1074 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1074) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1075 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1075) :=
  ⟨299, ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1076 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1076) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1077 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1077) :=
  ⟨253, ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1078 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1078) :=
  ⟨323, ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1079 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1079) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1080 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1080) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1081 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1081) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1082 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1082) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1083 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1083) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1084 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1084) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1085 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1085) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1086 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1086) :=
  ⟨247, ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1087 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1087) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1088 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1088) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1089 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1089) :=
  ⟨323, ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1090 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1090) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1091 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1091) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1092 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1092) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1093 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1093) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1094 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1094) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1095 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1095) :=
  ⟨289, ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1096 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1096) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1097 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1097) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1098 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1098) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1099 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1099) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1100 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1100) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1101 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1101) :=
  ⟨247, ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1102 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1102) :=
  ⟨377, ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1103 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1103) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1104 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1104) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1105 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1105) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1106 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1106) :=
  ⟨289, ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1107 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1107) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1108 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1108) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1109 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1109) :=
  ⟨319, ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1110 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1110) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1111 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1111) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1112 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1112) :=
  ⟨403, ⟨13, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1113 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1113) :=
  ⟨253, ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1114 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1114) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1115 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1115) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1116 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1116) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1117 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1117) :=
  ⟨689, ⟨13, 53, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1118 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1118) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1119 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1119) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1120 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1120) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1121 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1121) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1122 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1122) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1123 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1123) :=
  ⟨377, ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1124 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1124) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1125 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1125) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1126 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1126) :=
  ⟨629, ⟨17, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1127 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1127) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1128 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1128) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1129 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1129) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1130 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1130) :=
  ⟨793, ⟨13, 61, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1131 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1131) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1132 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1132) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1133 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1133) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1134 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1134) :=
  ⟨803, ⟨11, 73, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1135 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1135) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1136 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1136) :=
  ⟨781, ⟨11, 71, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1137 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1137) :=
  ⟨299, ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1138 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1138) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1139 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1139) :=
  ⟨481, ⟨13, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1140 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1140) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1141 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1141) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1142 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1142) :=
  ⟨253, ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1143 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1143) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1144 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1144) :=
  ⟨851, ⟨23, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1145 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1145) :=
  ⟨247, ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1146 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1146) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1147 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1147) :=
  ⟨407, ⟨11, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1148 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1148) :=
  ⟨451, ⟨11, 41, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1149 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1149) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1150 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1150) :=
  ⟨323, ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1151 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1151) :=
  ⟨1411, ⟨17, 83, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1152 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1152) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1153 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1153) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1154 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1154) :=
  ⟨319, ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1155 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1155) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1156 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1156) :=
  ⟨611, ⟨13, 47, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1157 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1157) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1158 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1158) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1159 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1159) :=
  ⟨689, ⟨13, 53, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1160 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1160) :=
  ⟨253, ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1161 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1161) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1162 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1162) :=
  ⟨299, ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1163 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1163) :=
  ⟨247, ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1164 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1164) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1165 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1165) :=
  ⟨551, ⟨19, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1166 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1166) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1167 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1167) :=
  ⟨247, ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1168 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1168) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1169 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1169) :=
  ⟨289, ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1170 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1170) :=
  ⟨361, ⟨19, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1171 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1171) :=
  ⟨1139, ⟨17, 67, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨59, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1172 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1172) :=
  ⟨403, ⟨13, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1173 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1173) :=
  ⟨781, ⟨11, 71, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨53, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1174 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1174) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1175 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1175) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1176 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1176) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1177 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1177) :=
  ⟨527, ⟨17, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1178 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1178) :=
  ⟨391, ⟨17, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1179 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1179) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1180 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1180) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1181 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1181) :=
  ⟨451, ⟨11, 41, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1182 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1182) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1183 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1183) :=
  ⟨407, ⟨11, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1184 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1184) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1185 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1185) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1186 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1186) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1187 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1187) :=
  ⟨253, ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1188 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1188) :=
  ⟨247, ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1189 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1189) :=
  ⟨323, ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1190 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1190) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1191 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1191) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1192 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1192) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1193 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1193) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1194 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1194) :=
  ⟨493, ⟨17, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1195 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1195) :=
  ⟨533, ⟨13, 41, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1196 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1196) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1197 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1197) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1198 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1198) :=
  ⟨377, ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1199 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1199) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1200 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1200) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩

private theorem block_1051_1075 (k : ℕ) (hlo : 1051 ≤ k) (hhi : k ≤ 1075) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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
  · exact exists_1071
  · exact exists_1072
  · exact exists_1073
  · exact exists_1074
  · exact exists_1075
private theorem block_1076_1100 (k : ℕ) (hlo : 1076 ≤ k) (hhi : k ≤ 1100) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
  · exact exists_1076
  · exact exists_1077
  · exact exists_1078
  · exact exists_1079
  · exact exists_1080
  · exact exists_1081
  · exact exists_1082
  · exact exists_1083
  · exact exists_1084
  · exact exists_1085
  · exact exists_1086
  · exact exists_1087
  · exact exists_1088
  · exact exists_1089
  · exact exists_1090
  · exact exists_1091
  · exact exists_1092
  · exact exists_1093
  · exact exists_1094
  · exact exists_1095
  · exact exists_1096
  · exact exists_1097
  · exact exists_1098
  · exact exists_1099
  · exact exists_1100
private theorem block_1101_1125 (k : ℕ) (hlo : 1101 ≤ k) (hhi : k ≤ 1125) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
  · exact exists_1101
  · exact exists_1102
  · exact exists_1103
  · exact exists_1104
  · exact exists_1105
  · exact exists_1106
  · exact exists_1107
  · exact exists_1108
  · exact exists_1109
  · exact exists_1110
  · exact exists_1111
  · exact exists_1112
  · exact exists_1113
  · exact exists_1114
  · exact exists_1115
  · exact exists_1116
  · exact exists_1117
  · exact exists_1118
  · exact exists_1119
  · exact exists_1120
  · exact exists_1121
  · exact exists_1122
  · exact exists_1123
  · exact exists_1124
  · exact exists_1125
private theorem block_1126_1150 (k : ℕ) (hlo : 1126 ≤ k) (hhi : k ≤ 1150) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
  · exact exists_1126
  · exact exists_1127
  · exact exists_1128
  · exact exists_1129
  · exact exists_1130
  · exact exists_1131
  · exact exists_1132
  · exact exists_1133
  · exact exists_1134
  · exact exists_1135
  · exact exists_1136
  · exact exists_1137
  · exact exists_1138
  · exact exists_1139
  · exact exists_1140
  · exact exists_1141
  · exact exists_1142
  · exact exists_1143
  · exact exists_1144
  · exact exists_1145
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150
private theorem block_1151_1175 (k : ℕ) (hlo : 1151 ≤ k) (hhi : k ≤ 1175) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
  · exact exists_1151
  · exact exists_1152
  · exact exists_1153
  · exact exists_1154
  · exact exists_1155
  · exact exists_1156
  · exact exists_1157
  · exact exists_1158
  · exact exists_1159
  · exact exists_1160
  · exact exists_1161
  · exact exists_1162
  · exact exists_1163
  · exact exists_1164
  · exact exists_1165
  · exact exists_1166
  · exact exists_1167
  · exact exists_1168
  · exact exists_1169
  · exact exists_1170
  · exact exists_1171
  · exact exists_1172
  · exact exists_1173
  · exact exists_1174
  · exact exists_1175
private theorem block_1176_1200 (k : ℕ) (hlo : 1176 ≤ k) (hhi : k ≤ 1200) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
  · exact exists_1176
  · exact exists_1177
  · exact exists_1178
  · exact exists_1179
  · exact exists_1180
  · exact exists_1181
  · exact exists_1182
  · exact exists_1183
  · exact exists_1184
  · exact exists_1185
  · exact exists_1186
  · exact exists_1187
  · exact exists_1188
  · exact exists_1189
  · exact exists_1190
  · exact exists_1191
  · exact exists_1192
  · exact exists_1193
  · exact exists_1194
  · exact exists_1195
  · exact exists_1196
  · exact exists_1197
  · exact exists_1198
  · exact exists_1199
  · exact exists_1200

private theorem of_range (k : ℕ) (hlo : 1051 ≤ k) (hN : k ≤ 1200) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  rcases Nat.lt_or_ge k 1076 with h1076 | h1076
  · exact block_1051_1075 k hlo (Nat.lt_succ_iff.mp h1076)
  rcases Nat.lt_or_ge k 1101 with h1101 | h1101
  · exact block_1076_1100 k h1076 (Nat.lt_succ_iff.mp h1101)
  rcases Nat.lt_or_ge k 1126 with h1126 | h1126
  · exact block_1101_1125 k h1101 (Nat.lt_succ_iff.mp h1126)
  rcases Nat.lt_or_ge k 1151 with h1151 | h1151
  · exact block_1126_1150 k h1126 (Nat.lt_succ_iff.mp h1151)
  rcases Nat.lt_or_ge k 1176 with h1176 | h1176
  · exact block_1151_1175 k h1151 (Nat.lt_succ_iff.mp h1176)
  exact block_1176_1200 k h1176 hN

def H1 : Prop := ∀ k : ℕ, 1050 < k → k ≤ 1200 → ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k)

def H2 : Prop := ∀ k : ℕ, 1200 < k → ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k)

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1051 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a083396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1200
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a083396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
