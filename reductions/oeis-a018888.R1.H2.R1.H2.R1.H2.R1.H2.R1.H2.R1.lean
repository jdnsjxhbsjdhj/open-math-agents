import OMAReductions.R_oeis_a018888_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a018888.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1204 (cases in [1055, 1204]). -/

namespace OMA.R_oeis_a018888_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a018888

private theorem exists_1055 (h8 : ¬ 8 ∣ 1055) : SumSevenCubes 1055 :=
  ⟨![10, 3, 3, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1056 (h8 : ¬ 8 ∣ 1056) : SumSevenCubes 1056 :=
  absurd (by decide) h8
private theorem exists_1057 (h8 : ¬ 8 ∣ 1057) : SumSevenCubes 1057 :=
  ⟨![10, 3, 3, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1058 (h8 : ¬ 8 ∣ 1058) : SumSevenCubes 1058 :=
  ⟨![10, 3, 3, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1059 (h8 : ¬ 8 ∣ 1059) : SumSevenCubes 1059 :=
  ⟨![10, 3, 2, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1060 (h8 : ¬ 8 ∣ 1060) : SumSevenCubes 1060 :=
  ⟨![10, 3, 2, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1061 (h8 : ¬ 8 ∣ 1061) : SumSevenCubes 1061 :=
  ⟨![9, 6, 3, 3, 3, 3, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1062 (h8 : ¬ 8 ∣ 1062) : SumSevenCubes 1062 :=
  ⟨![10, 3, 3, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1063 (h8 : ¬ 8 ∣ 1063) : SumSevenCubes 1063 :=
  ⟨![10, 3, 3, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1064 (h8 : ¬ 8 ∣ 1064) : SumSevenCubes 1064 :=
  absurd (by decide) h8
private theorem exists_1065 (h8 : ¬ 8 ∣ 1065) : SumSevenCubes 1065 :=
  ⟨![10, 4, 1, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1066 (h8 : ¬ 8 ∣ 1066) : SumSevenCubes 1066 :=
  ⟨![10, 4, 1, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1067 (h8 : ¬ 8 ∣ 1067) : SumSevenCubes 1067 :=
  ⟨![10, 4, 1, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1068 (h8 : ¬ 8 ∣ 1068) : SumSevenCubes 1068 :=
  ⟨![10, 4, 1, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1069 (h8 : ¬ 8 ∣ 1069) : SumSevenCubes 1069 :=
  ⟨![10, 4, 1, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1070 (h8 : ¬ 8 ∣ 1070) : SumSevenCubes 1070 :=
  ⟨![10, 3, 3, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1071 (h8 : ¬ 8 ∣ 1071) : SumSevenCubes 1071 :=
  ⟨![10, 3, 3, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1072 (h8 : ¬ 8 ∣ 1072) : SumSevenCubes 1072 :=
  absurd (by decide) h8
private theorem exists_1073 (h8 : ¬ 8 ∣ 1073) : SumSevenCubes 1073 :=
  ⟨![10, 4, 2, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1074 (h8 : ¬ 8 ∣ 1074) : SumSevenCubes 1074 :=
  ⟨![10, 4, 2, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1075 (h8 : ¬ 8 ∣ 1075) : SumSevenCubes 1075 :=
  ⟨![10, 4, 2, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1076 (h8 : ¬ 8 ∣ 1076) : SumSevenCubes 1076 :=
  ⟨![10, 4, 2, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1077 (h8 : ¬ 8 ∣ 1077) : SumSevenCubes 1077 :=
  ⟨![9, 7, 1, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1078 (h8 : ¬ 8 ∣ 1078) : SumSevenCubes 1078 :=
  ⟨![10, 3, 3, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1079 (h8 : ¬ 8 ∣ 1079) : SumSevenCubes 1079 :=
  ⟨![10, 3, 3, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1080 (h8 : ¬ 8 ∣ 1080) : SumSevenCubes 1080 :=
  absurd (by decide) h8
private theorem exists_1081 (h8 : ¬ 8 ∣ 1081) : SumSevenCubes 1081 :=
  ⟨![10, 4, 2, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1082 (h8 : ¬ 8 ∣ 1082) : SumSevenCubes 1082 :=
  ⟨![10, 4, 2, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1083 (h8 : ¬ 8 ∣ 1083) : SumSevenCubes 1083 :=
  ⟨![10, 4, 2, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1084 (h8 : ¬ 8 ∣ 1084) : SumSevenCubes 1084 :=
  ⟨![10, 3, 3, 3, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1085 (h8 : ¬ 8 ∣ 1085) : SumSevenCubes 1085 :=
  ⟨![8, 6, 6, 5, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1086 (h8 : ¬ 8 ∣ 1086) : SumSevenCubes 1086 :=
  ⟨![10, 3, 3, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1087 (h8 : ¬ 8 ∣ 1087) : SumSevenCubes 1087 :=
  ⟨![9, 6, 5, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1088 (h8 : ¬ 8 ∣ 1088) : SumSevenCubes 1088 :=
  absurd (by decide) h8
private theorem exists_1089 (h8 : ¬ 8 ∣ 1089) : SumSevenCubes 1089 :=
  ⟨![10, 4, 2, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1090 (h8 : ¬ 8 ∣ 1090) : SumSevenCubes 1090 :=
  ⟨![10, 4, 2, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1091 (h8 : ¬ 8 ∣ 1091) : SumSevenCubes 1091 :=
  ⟨![10, 4, 3, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1092 (h8 : ¬ 8 ∣ 1092) : SumSevenCubes 1092 :=
  ⟨![10, 4, 3, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1093 (h8 : ¬ 8 ∣ 1093) : SumSevenCubes 1093 :=
  ⟨![10, 4, 3, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1094 (h8 : ¬ 8 ∣ 1094) : SumSevenCubes 1094 :=
  ⟨![10, 4, 3, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1095 (h8 : ¬ 8 ∣ 1095) : SumSevenCubes 1095 :=
  ⟨![10, 4, 3, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1096 (h8 : ¬ 8 ∣ 1096) : SumSevenCubes 1096 :=
  absurd (by decide) h8
private theorem exists_1097 (h8 : ¬ 8 ∣ 1097) : SumSevenCubes 1097 :=
  ⟨![10, 4, 2, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1098 (h8 : ¬ 8 ∣ 1098) : SumSevenCubes 1098 :=
  ⟨![10, 3, 3, 3, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1099 (h8 : ¬ 8 ∣ 1099) : SumSevenCubes 1099 :=
  ⟨![10, 4, 3, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1100 (h8 : ¬ 8 ∣ 1100) : SumSevenCubes 1100 :=
  ⟨![10, 4, 3, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1101 (h8 : ¬ 8 ∣ 1101) : SumSevenCubes 1101 :=
  ⟨![10, 4, 3, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1102 (h8 : ¬ 8 ∣ 1102) : SumSevenCubes 1102 :=
  ⟨![10, 4, 3, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1103 (h8 : ¬ 8 ∣ 1103) : SumSevenCubes 1103 :=
  ⟨![9, 7, 3, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1104 (h8 : ¬ 8 ∣ 1104) : SumSevenCubes 1104 :=
  absurd (by decide) h8
private theorem exists_1105 (h8 : ¬ 8 ∣ 1105) : SumSevenCubes 1105 :=
  ⟨![10, 3, 3, 3, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1106 (h8 : ¬ 8 ∣ 1106) : SumSevenCubes 1106 :=
  ⟨![9, 6, 5, 3, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1107 (h8 : ¬ 8 ∣ 1107) : SumSevenCubes 1107 :=
  ⟨![10, 4, 3, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1108 (h8 : ¬ 8 ∣ 1108) : SumSevenCubes 1108 :=
  ⟨![10, 4, 3, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1109 (h8 : ¬ 8 ∣ 1109) : SumSevenCubes 1109 :=
  ⟨![10, 4, 3, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1110 (h8 : ¬ 8 ∣ 1110) : SumSevenCubes 1110 :=
  ⟨![10, 3, 3, 3, 3, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1111 (h8 : ¬ 8 ∣ 1111) : SumSevenCubes 1111 :=
  ⟨![9, 5, 4, 4, 4, 4, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1112 (h8 : ¬ 8 ∣ 1112) : SumSevenCubes 1112 :=
  absurd (by decide) h8
private theorem exists_1113 (h8 : ¬ 8 ∣ 1113) : SumSevenCubes 1113 :=
  ⟨![9, 6, 5, 3, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1114 (h8 : ¬ 8 ∣ 1114) : SumSevenCubes 1114 :=
  ⟨![9, 6, 5, 3, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1115 (h8 : ¬ 8 ∣ 1115) : SumSevenCubes 1115 :=
  ⟨![10, 4, 3, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1116 (h8 : ¬ 8 ∣ 1116) : SumSevenCubes 1116 :=
  ⟨![10, 4, 3, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1117 (h8 : ¬ 8 ∣ 1117) : SumSevenCubes 1117 :=
  ⟨![10, 3, 3, 3, 3, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1118 (h8 : ¬ 8 ∣ 1118) : SumSevenCubes 1118 :=
  ⟨![10, 4, 3, 3, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1119 (h8 : ¬ 8 ∣ 1119) : SumSevenCubes 1119 :=
  ⟨![10, 4, 3, 3, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1120 (h8 : ¬ 8 ∣ 1120) : SumSevenCubes 1120 :=
  absurd (by decide) h8
private theorem exists_1121 (h8 : ¬ 8 ∣ 1121) : SumSevenCubes 1121 :=
  ⟨![10, 4, 3, 3, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1122 (h8 : ¬ 8 ∣ 1122) : SumSevenCubes 1122 :=
  ⟨![8, 7, 6, 3, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1123 (h8 : ¬ 8 ∣ 1123) : SumSevenCubes 1123 :=
  ⟨![10, 4, 3, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1124 (h8 : ¬ 8 ∣ 1124) : SumSevenCubes 1124 :=
  ⟨![10, 3, 3, 3, 3, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1125 (h8 : ¬ 8 ∣ 1125) : SumSevenCubes 1125 :=
  ⟨![10, 5, 0, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1126 (h8 : ¬ 8 ∣ 1126) : SumSevenCubes 1126 :=
  ⟨![10, 5, 1, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1127 (h8 : ¬ 8 ∣ 1127) : SumSevenCubes 1127 :=
  ⟨![10, 5, 1, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1128 (h8 : ¬ 8 ∣ 1128) : SumSevenCubes 1128 :=
  absurd (by decide) h8
private theorem exists_1129 (h8 : ¬ 8 ∣ 1129) : SumSevenCubes 1129 :=
  ⟨![10, 5, 1, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1130 (h8 : ¬ 8 ∣ 1130) : SumSevenCubes 1130 :=
  ⟨![10, 5, 1, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1131 (h8 : ¬ 8 ∣ 1131) : SumSevenCubes 1131 :=
  ⟨![10, 4, 4, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1132 (h8 : ¬ 8 ∣ 1132) : SumSevenCubes 1132 :=
  ⟨![10, 4, 4, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1133 (h8 : ¬ 8 ∣ 1133) : SumSevenCubes 1133 :=
  ⟨![10, 5, 2, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1134 (h8 : ¬ 8 ∣ 1134) : SumSevenCubes 1134 :=
  ⟨![10, 5, 2, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1135 (h8 : ¬ 8 ∣ 1135) : SumSevenCubes 1135 :=
  ⟨![10, 5, 2, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1136 (h8 : ¬ 8 ∣ 1136) : SumSevenCubes 1136 :=
  absurd (by decide) h8
private theorem exists_1137 (h8 : ¬ 8 ∣ 1137) : SumSevenCubes 1137 :=
  ⟨![10, 5, 2, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1138 (h8 : ¬ 8 ∣ 1138) : SumSevenCubes 1138 :=
  ⟨![10, 4, 4, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1139 (h8 : ¬ 8 ∣ 1139) : SumSevenCubes 1139 :=
  ⟨![10, 4, 4, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1140 (h8 : ¬ 8 ∣ 1140) : SumSevenCubes 1140 :=
  ⟨![9, 7, 4, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1141 (h8 : ¬ 8 ∣ 1141) : SumSevenCubes 1141 :=
  ⟨![10, 5, 2, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1142 (h8 : ¬ 8 ∣ 1142) : SumSevenCubes 1142 :=
  ⟨![10, 5, 2, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1143 (h8 : ¬ 8 ∣ 1143) : SumSevenCubes 1143 :=
  ⟨![10, 5, 2, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1144 (h8 : ¬ 8 ∣ 1144) : SumSevenCubes 1144 :=
  absurd (by decide) h8
private theorem exists_1145 (h8 : ¬ 8 ∣ 1145) : SumSevenCubes 1145 :=
  ⟨![10, 4, 4, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1146 (h8 : ¬ 8 ∣ 1146) : SumSevenCubes 1146 :=
  ⟨![10, 4, 4, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1147 (h8 : ¬ 8 ∣ 1147) : SumSevenCubes 1147 :=
  ⟨![10, 4, 3, 3, 3, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1148 (h8 : ¬ 8 ∣ 1148) : SumSevenCubes 1148 :=
  ⟨![8, 7, 5, 5, 3, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1149 (h8 : ¬ 8 ∣ 1149) : SumSevenCubes 1149 :=
  ⟨![10, 5, 2, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1150 (h8 : ¬ 8 ∣ 1150) : SumSevenCubes 1150 :=
  ⟨![10, 5, 2, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1151 (h8 : ¬ 8 ∣ 1151) : SumSevenCubes 1151 :=
  ⟨![10, 5, 2, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1152 (h8 : ¬ 8 ∣ 1152) : SumSevenCubes 1152 :=
  absurd (by decide) h8
private theorem exists_1153 (h8 : ¬ 8 ∣ 1153) : SumSevenCubes 1153 :=
  ⟨![10, 5, 3, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1154 (h8 : ¬ 8 ∣ 1154) : SumSevenCubes 1154 :=
  ⟨![10, 5, 3, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1155 (h8 : ¬ 8 ∣ 1155) : SumSevenCubes 1155 :=
  ⟨![10, 5, 3, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1156 (h8 : ¬ 8 ∣ 1156) : SumSevenCubes 1156 :=
  ⟨![10, 5, 3, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1157 (h8 : ¬ 8 ∣ 1157) : SumSevenCubes 1157 :=
  ⟨![10, 5, 2, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1158 (h8 : ¬ 8 ∣ 1158) : SumSevenCubes 1158 :=
  ⟨![10, 5, 2, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1159 (h8 : ¬ 8 ∣ 1159) : SumSevenCubes 1159 :=
  ⟨![9, 6, 5, 3, 3, 3, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1160 (h8 : ¬ 8 ∣ 1160) : SumSevenCubes 1160 :=
  absurd (by decide) h8
private theorem exists_1161 (h8 : ¬ 8 ∣ 1161) : SumSevenCubes 1161 :=
  ⟨![10, 5, 3, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1162 (h8 : ¬ 8 ∣ 1162) : SumSevenCubes 1162 :=
  ⟨![10, 5, 3, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1163 (h8 : ¬ 8 ∣ 1163) : SumSevenCubes 1163 :=
  ⟨![10, 5, 3, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1164 (h8 : ¬ 8 ∣ 1164) : SumSevenCubes 1164 :=
  ⟨![10, 4, 4, 3, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1165 (h8 : ¬ 8 ∣ 1165) : SumSevenCubes 1165 :=
  ⟨![10, 5, 2, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1166 (h8 : ¬ 8 ∣ 1166) : SumSevenCubes 1166 :=
  ⟨![9, 7, 4, 3, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1167 (h8 : ¬ 8 ∣ 1167) : SumSevenCubes 1167 :=
  ⟨![8, 8, 5, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1168 (h8 : ¬ 8 ∣ 1168) : SumSevenCubes 1168 :=
  absurd (by decide) h8
private theorem exists_1169 (h8 : ¬ 8 ∣ 1169) : SumSevenCubes 1169 :=
  ⟨![10, 5, 3, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1170 (h8 : ¬ 8 ∣ 1170) : SumSevenCubes 1170 :=
  ⟨![10, 5, 3, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1171 (h8 : ¬ 8 ∣ 1171) : SumSevenCubes 1171 :=
  ⟨![10, 4, 4, 3, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1172 (h8 : ¬ 8 ∣ 1172) : SumSevenCubes 1172 :=
  ⟨![10, 4, 4, 3, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1173 (h8 : ¬ 8 ∣ 1173) : SumSevenCubes 1173 :=
  ⟨![10, 4, 3, 3, 3, 3, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1174 (h8 : ¬ 8 ∣ 1174) : SumSevenCubes 1174 :=
  ⟨![9, 5, 4, 4, 4, 4, 4], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1175 (h8 : ¬ 8 ∣ 1175) : SumSevenCubes 1175 :=
  ⟨![8, 7, 4, 4, 4, 4, 4], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1176 (h8 : ¬ 8 ∣ 1176) : SumSevenCubes 1176 :=
  absurd (by decide) h8
private theorem exists_1177 (h8 : ¬ 8 ∣ 1177) : SumSevenCubes 1177 :=
  ⟨![10, 5, 3, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1178 (h8 : ¬ 8 ∣ 1178) : SumSevenCubes 1178 :=
  ⟨![9, 6, 6, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1179 (h8 : ¬ 8 ∣ 1179) : SumSevenCubes 1179 :=
  ⟨![10, 5, 3, 3, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1180 (h8 : ¬ 8 ∣ 1180) : SumSevenCubes 1180 :=
  ⟨![10, 5, 3, 3, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1181 (h8 : ¬ 8 ∣ 1181) : SumSevenCubes 1181 :=
  ⟨![10, 5, 3, 3, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1182 (h8 : ¬ 8 ∣ 1182) : SumSevenCubes 1182 :=
  ⟨![10, 5, 3, 3, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1183 (h8 : ¬ 8 ∣ 1183) : SumSevenCubes 1183 :=
  ⟨![10, 4, 4, 3, 3, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1184 (h8 : ¬ 8 ∣ 1184) : SumSevenCubes 1184 :=
  absurd (by decide) h8
private theorem exists_1185 (h8 : ¬ 8 ∣ 1185) : SumSevenCubes 1185 :=
  ⟨![9, 6, 6, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1186 (h8 : ¬ 8 ∣ 1186) : SumSevenCubes 1186 :=
  ⟨![9, 6, 6, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1187 (h8 : ¬ 8 ∣ 1187) : SumSevenCubes 1187 :=
  ⟨![10, 5, 3, 3, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1188 (h8 : ¬ 8 ∣ 1188) : SumSevenCubes 1188 :=
  ⟨![10, 5, 3, 3, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1189 (h8 : ¬ 8 ∣ 1189) : SumSevenCubes 1189 :=
  ⟨![10, 5, 4, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1190 (h8 : ¬ 8 ∣ 1190) : SumSevenCubes 1190 :=
  ⟨![10, 5, 4, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1191 (h8 : ¬ 8 ∣ 1191) : SumSevenCubes 1191 :=
  ⟨![10, 5, 4, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1192 (h8 : ¬ 8 ∣ 1192) : SumSevenCubes 1192 :=
  absurd (by decide) h8
private theorem exists_1193 (h8 : ¬ 8 ∣ 1193) : SumSevenCubes 1193 :=
  ⟨![10, 5, 4, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1194 (h8 : ¬ 8 ∣ 1194) : SumSevenCubes 1194 :=
  ⟨![10, 4, 4, 4, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1195 (h8 : ¬ 8 ∣ 1195) : SumSevenCubes 1195 :=
  ⟨![10, 5, 3, 3, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1196 (h8 : ¬ 8 ∣ 1196) : SumSevenCubes 1196 :=
  ⟨![10, 5, 3, 3, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1197 (h8 : ¬ 8 ∣ 1197) : SumSevenCubes 1197 :=
  ⟨![10, 5, 4, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1198 (h8 : ¬ 8 ∣ 1198) : SumSevenCubes 1198 :=
  ⟨![10, 5, 4, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1199 (h8 : ¬ 8 ∣ 1199) : SumSevenCubes 1199 :=
  ⟨![10, 5, 4, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1200 (h8 : ¬ 8 ∣ 1200) : SumSevenCubes 1200 :=
  absurd (by decide) h8
private theorem exists_1201 (h8 : ¬ 8 ∣ 1201) : SumSevenCubes 1201 :=
  ⟨![10, 4, 4, 4, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1202 (h8 : ¬ 8 ∣ 1202) : SumSevenCubes 1202 :=
  ⟨![10, 4, 4, 4, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1203 (h8 : ¬ 8 ∣ 1203) : SumSevenCubes 1203 :=
  ⟨![10, 5, 3, 3, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1204 (h8 : ¬ 8 ∣ 1204) : SumSevenCubes 1204 :=
  ⟨![9, 6, 6, 3, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩

private theorem block_1055_1079 (n : ℕ) (hlo : 1055 ≤ n) (hhi : n ≤ 1079) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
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
  · exact exists_1076 h0
  · exact exists_1077 h0
  · exact exists_1078 h0
  · exact exists_1079 h0
private theorem block_1080_1104 (n : ℕ) (hlo : 1080 ≤ n) (hhi : n ≤ 1104) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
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
  · exact exists_1101 h0
  · exact exists_1102 h0
  · exact exists_1103 h0
  · exact exists_1104 h0
private theorem block_1105_1129 (n : ℕ) (hlo : 1105 ≤ n) (hhi : n ≤ 1129) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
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
  · exact exists_1126 h0
  · exact exists_1127 h0
  · exact exists_1128 h0
  · exact exists_1129 h0
private theorem block_1130_1154 (n : ℕ) (hlo : 1130 ≤ n) (hhi : n ≤ 1154) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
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
  · exact exists_1151 h0
  · exact exists_1152 h0
  · exact exists_1153 h0
  · exact exists_1154 h0
private theorem block_1155_1179 (n : ℕ) (hlo : 1155 ≤ n) (hhi : n ≤ 1179) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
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
  · exact exists_1176 h0
  · exact exists_1177 h0
  · exact exists_1178 h0
  · exact exists_1179 h0
private theorem block_1180_1204 (n : ℕ) (hlo : 1180 ≤ n) (hhi : n ≤ 1204) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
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
  · exact exists_1201 h0
  · exact exists_1202 h0
  · exact exists_1203 h0
  · exact exists_1204 h0

private theorem of_range (n : ℕ) (hlo : 1055 ≤ n) (hN : n ≤ 1204) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  rcases Nat.lt_or_ge n 1080 with h1080 | h1080
  · exact block_1055_1079 n hlo (Nat.lt_succ_iff.mp h1080) h0
  rcases Nat.lt_or_ge n 1105 with h1105 | h1105
  · exact block_1080_1104 n h1080 (Nat.lt_succ_iff.mp h1105) h0
  rcases Nat.lt_or_ge n 1130 with h1130 | h1130
  · exact block_1105_1129 n h1105 (Nat.lt_succ_iff.mp h1130) h0
  rcases Nat.lt_or_ge n 1155 with h1155 | h1155
  · exact block_1130_1154 n h1130 (Nat.lt_succ_iff.mp h1155) h0
  rcases Nat.lt_or_ge n 1180 with h1180 | h1180
  · exact block_1155_1179 n h1155 (Nat.lt_succ_iff.mp h1180) h0
  exact block_1180_1204 n h1180 hN h0

def H1 : Prop := ∀ n : ℕ, 1054 < n → n ≤ 1204 → ¬ 8 ∣ n → SumSevenCubes n

def H2 : Prop := ∀ n : ℕ, 1204 < n → ¬ 8 ∣ n → SumSevenCubes n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1055 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a018888_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1204
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a018888_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
