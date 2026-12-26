import OMAReductions.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a232109.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 1233 (cases in [1084, 1233]). -/

namespace OMA.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1084 (hnp : ¬ (3 * 1084 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1084 ∧ (6 * k + 5).Prime ∧ (3 * 1084 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1085 (hnp : ¬ (3 * 1085 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1085 ∧ (6 * k + 5).Prime ∧ (3 * 1085 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 (hnp : ¬ (3 * 1086 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1086 ∧ (6 * k + 5).Prime ∧ (3 * 1086 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1087 (hnp : ¬ (3 * 1087 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1087 ∧ (6 * k + 5).Prime ∧ (3 * 1087 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 (hnp : ¬ (3 * 1088 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1088 ∧ (6 * k + 5).Prime ∧ (3 * 1088 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 (hnp : ¬ (3 * 1089 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1089 ∧ (6 * k + 5).Prime ∧ (3 * 1089 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 (hnp : ¬ (3 * 1090 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1090 ∧ (6 * k + 5).Prime ∧ (3 * 1090 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1091 (hnp : ¬ (3 * 1091 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1091 ∧ (6 * k + 5).Prime ∧ (3 * 1091 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 (hnp : ¬ (3 * 1092 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1092 ∧ (6 * k + 5).Prime ∧ (3 * 1092 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 (hnp : ¬ (3 * 1093 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1093 ∧ (6 * k + 5).Prime ∧ (3 * 1093 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 (hnp : ¬ (3 * 1094 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1094 ∧ (6 * k + 5).Prime ∧ (3 * 1094 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 (hnp : ¬ (3 * 1095 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1095 ∧ (6 * k + 5).Prime ∧ (3 * 1095 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 (hnp : ¬ (3 * 1096 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1096 ∧ (6 * k + 5).Prime ∧ (3 * 1096 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 (hnp : ¬ (3 * 1097 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1097 ∧ (6 * k + 5).Prime ∧ (3 * 1097 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 (hnp : ¬ (3 * 1098 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1098 ∧ (6 * k + 5).Prime ∧ (3 * 1098 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 (hnp : ¬ (3 * 1099 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1099 ∧ (6 * k + 5).Prime ∧ (3 * 1099 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 (hnp : ¬ (3 * 1100 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1100 ∧ (6 * k + 5).Prime ∧ (3 * 1100 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1101 (hnp : ¬ (3 * 1101 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1101 ∧ (6 * k + 5).Prime ∧ (3 * 1101 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 (hnp : ¬ (3 * 1102 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1102 ∧ (6 * k + 5).Prime ∧ (3 * 1102 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1103 (hnp : ¬ (3 * 1103 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1103 ∧ (6 * k + 5).Prime ∧ (3 * 1103 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 (hnp : ¬ (3 * 1104 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1104 ∧ (6 * k + 5).Prime ∧ (3 * 1104 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1105 (hnp : ¬ (3 * 1105 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1105 ∧ (6 * k + 5).Prime ∧ (3 * 1105 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 (hnp : ¬ (3 * 1106 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1106 ∧ (6 * k + 5).Prime ∧ (3 * 1106 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1107 (hnp : ¬ (3 * 1107 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1107 ∧ (6 * k + 5).Prime ∧ (3 * 1107 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 (hnp : ¬ (3 * 1108 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1108 ∧ (6 * k + 5).Prime ∧ (3 * 1108 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 (hnp : ¬ (3 * 1109 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1109 ∧ (6 * k + 5).Prime ∧ (3 * 1109 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 (hnp : ¬ (3 * 1110 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1110 ∧ (6 * k + 5).Prime ∧ (3 * 1110 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1111 (hnp : ¬ (3 * 1111 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1111 ∧ (6 * k + 5).Prime ∧ (3 * 1111 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 (hnp : ¬ (3 * 1112 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1112 ∧ (6 * k + 5).Prime ∧ (3 * 1112 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 (hnp : ¬ (3 * 1113 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1113 ∧ (6 * k + 5).Prime ∧ (3 * 1113 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 (hnp : ¬ (3 * 1114 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1114 ∧ (6 * k + 5).Prime ∧ (3 * 1114 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1115 (hnp : ¬ (3 * 1115 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1115 ∧ (6 * k + 5).Prime ∧ (3 * 1115 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 (hnp : ¬ (3 * 1116 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1116 ∧ (6 * k + 5).Prime ∧ (3 * 1116 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 (hnp : ¬ (3 * 1117 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1117 ∧ (6 * k + 5).Prime ∧ (3 * 1117 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 (hnp : ¬ (3 * 1118 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1118 ∧ (6 * k + 5).Prime ∧ (3 * 1118 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 (hnp : ¬ (3 * 1119 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1119 ∧ (6 * k + 5).Prime ∧ (3 * 1119 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 (hnp : ¬ (3 * 1120 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1120 ∧ (6 * k + 5).Prime ∧ (3 * 1120 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1121 (hnp : ¬ (3 * 1121 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1121 ∧ (6 * k + 5).Prime ∧ (3 * 1121 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 (hnp : ¬ (3 * 1122 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1122 ∧ (6 * k + 5).Prime ∧ (3 * 1122 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 (hnp : ¬ (3 * 1123 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1123 ∧ (6 * k + 5).Prime ∧ (3 * 1123 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 (hnp : ¬ (3 * 1124 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1124 ∧ (6 * k + 5).Prime ∧ (3 * 1124 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1125 (hnp : ¬ (3 * 1125 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1125 ∧ (6 * k + 5).Prime ∧ (3 * 1125 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 (hnp : ¬ (3 * 1126 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1126 ∧ (6 * k + 5).Prime ∧ (3 * 1126 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 (hnp : ¬ (3 * 1127 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1127 ∧ (6 * k + 5).Prime ∧ (3 * 1127 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 (hnp : ¬ (3 * 1128 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1128 ∧ (6 * k + 5).Prime ∧ (3 * 1128 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 (hnp : ¬ (3 * 1129 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1129 ∧ (6 * k + 5).Prime ∧ (3 * 1129 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 (hnp : ¬ (3 * 1130 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1130 ∧ (6 * k + 5).Prime ∧ (3 * 1130 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1131 (hnp : ¬ (3 * 1131 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1131 ∧ (6 * k + 5).Prime ∧ (3 * 1131 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 (hnp : ¬ (3 * 1132 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1132 ∧ (6 * k + 5).Prime ∧ (3 * 1132 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 (hnp : ¬ (3 * 1133 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1133 ∧ (6 * k + 5).Prime ∧ (3 * 1133 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 (hnp : ¬ (3 * 1134 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1134 ∧ (6 * k + 5).Prime ∧ (3 * 1134 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 (hnp : ¬ (3 * 1135 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1135 ∧ (6 * k + 5).Prime ∧ (3 * 1135 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 (hnp : ¬ (3 * 1136 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1136 ∧ (6 * k + 5).Prime ∧ (3 * 1136 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 (hnp : ¬ (3 * 1137 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1137 ∧ (6 * k + 5).Prime ∧ (3 * 1137 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 (hnp : ¬ (3 * 1138 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1138 ∧ (6 * k + 5).Prime ∧ (3 * 1138 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 (hnp : ¬ (3 * 1139 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1139 ∧ (6 * k + 5).Prime ∧ (3 * 1139 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 (hnp : ¬ (3 * 1140 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1140 ∧ (6 * k + 5).Prime ∧ (3 * 1140 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 (hnp : ¬ (3 * 1141 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1141 ∧ (6 * k + 5).Prime ∧ (3 * 1141 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 (hnp : ¬ (3 * 1142 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1142 ∧ (6 * k + 5).Prime ∧ (3 * 1142 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 (hnp : ¬ (3 * 1143 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1143 ∧ (6 * k + 5).Prime ∧ (3 * 1143 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 (hnp : ¬ (3 * 1144 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1144 ∧ (6 * k + 5).Prime ∧ (3 * 1144 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1145 (hnp : ¬ (3 * 1145 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1145 ∧ (6 * k + 5).Prime ∧ (3 * 1145 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 (hnp : ¬ (3 * 1146 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1146 ∧ (6 * k + 5).Prime ∧ (3 * 1146 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 (hnp : ¬ (3 * 1147 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1147 ∧ (6 * k + 5).Prime ∧ (3 * 1147 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 (hnp : ¬ (3 * 1148 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1148 ∧ (6 * k + 5).Prime ∧ (3 * 1148 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 (hnp : ¬ (3 * 1149 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1149 ∧ (6 * k + 5).Prime ∧ (3 * 1149 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 (hnp : ¬ (3 * 1150 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1150 ∧ (6 * k + 5).Prime ∧ (3 * 1150 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 (hnp : ¬ (3 * 1151 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1151 ∧ (6 * k + 5).Prime ∧ (3 * 1151 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 (hnp : ¬ (3 * 1152 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1152 ∧ (6 * k + 5).Prime ∧ (3 * 1152 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1153 (hnp : ¬ (3 * 1153 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1153 ∧ (6 * k + 5).Prime ∧ (3 * 1153 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 (hnp : ¬ (3 * 1154 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1154 ∧ (6 * k + 5).Prime ∧ (3 * 1154 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1155 (hnp : ¬ (3 * 1155 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1155 ∧ (6 * k + 5).Prime ∧ (3 * 1155 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 (hnp : ¬ (3 * 1156 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1156 ∧ (6 * k + 5).Prime ∧ (3 * 1156 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1157 (hnp : ¬ (3 * 1157 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1157 ∧ (6 * k + 5).Prime ∧ (3 * 1157 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 (hnp : ¬ (3 * 1158 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1158 ∧ (6 * k + 5).Prime ∧ (3 * 1158 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 (hnp : ¬ (3 * 1159 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1159 ∧ (6 * k + 5).Prime ∧ (3 * 1159 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 (hnp : ¬ (3 * 1160 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1160 ∧ (6 * k + 5).Prime ∧ (3 * 1160 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 (hnp : ¬ (3 * 1161 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1161 ∧ (6 * k + 5).Prime ∧ (3 * 1161 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 (hnp : ¬ (3 * 1162 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1162 ∧ (6 * k + 5).Prime ∧ (3 * 1162 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 (hnp : ¬ (3 * 1163 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1163 ∧ (6 * k + 5).Prime ∧ (3 * 1163 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 (hnp : ¬ (3 * 1164 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1164 ∧ (6 * k + 5).Prime ∧ (3 * 1164 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 (hnp : ¬ (3 * 1165 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1165 ∧ (6 * k + 5).Prime ∧ (3 * 1165 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 (hnp : ¬ (3 * 1166 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1166 ∧ (6 * k + 5).Prime ∧ (3 * 1166 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1167 (hnp : ¬ (3 * 1167 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1167 ∧ (6 * k + 5).Prime ∧ (3 * 1167 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 (hnp : ¬ (3 * 1168 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1168 ∧ (6 * k + 5).Prime ∧ (3 * 1168 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 (hnp : ¬ (3 * 1169 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1169 ∧ (6 * k + 5).Prime ∧ (3 * 1169 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 (hnp : ¬ (3 * 1170 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1170 ∧ (6 * k + 5).Prime ∧ (3 * 1170 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1171 (hnp : ¬ (3 * 1171 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1171 ∧ (6 * k + 5).Prime ∧ (3 * 1171 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 (hnp : ¬ (3 * 1172 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1172 ∧ (6 * k + 5).Prime ∧ (3 * 1172 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1173 (hnp : ¬ (3 * 1173 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1173 ∧ (6 * k + 5).Prime ∧ (3 * 1173 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 (hnp : ¬ (3 * 1174 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1174 ∧ (6 * k + 5).Prime ∧ (3 * 1174 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 (hnp : ¬ (3 * 1175 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1175 ∧ (6 * k + 5).Prime ∧ (3 * 1175 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 (hnp : ¬ (3 * 1176 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1176 ∧ (6 * k + 5).Prime ∧ (3 * 1176 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1177 (hnp : ¬ (3 * 1177 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1177 ∧ (6 * k + 5).Prime ∧ (3 * 1177 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 (hnp : ¬ (3 * 1178 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1178 ∧ (6 * k + 5).Prime ∧ (3 * 1178 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 (hnp : ¬ (3 * 1179 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1179 ∧ (6 * k + 5).Prime ∧ (3 * 1179 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 (hnp : ¬ (3 * 1180 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1180 ∧ (6 * k + 5).Prime ∧ (3 * 1180 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1181 (hnp : ¬ (3 * 1181 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1181 ∧ (6 * k + 5).Prime ∧ (3 * 1181 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 (hnp : ¬ (3 * 1182 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1182 ∧ (6 * k + 5).Prime ∧ (3 * 1182 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1183 (hnp : ¬ (3 * 1183 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1183 ∧ (6 * k + 5).Prime ∧ (3 * 1183 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 (hnp : ¬ (3 * 1184 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1184 ∧ (6 * k + 5).Prime ∧ (3 * 1184 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 (hnp : ¬ (3 * 1185 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1185 ∧ (6 * k + 5).Prime ∧ (3 * 1185 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 (hnp : ¬ (3 * 1186 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1186 ∧ (6 * k + 5).Prime ∧ (3 * 1186 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1187 (hnp : ¬ (3 * 1187 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1187 ∧ (6 * k + 5).Prime ∧ (3 * 1187 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 (hnp : ¬ (3 * 1188 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1188 ∧ (6 * k + 5).Prime ∧ (3 * 1188 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 (hnp : ¬ (3 * 1189 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1189 ∧ (6 * k + 5).Prime ∧ (3 * 1189 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 (hnp : ¬ (3 * 1190 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1190 ∧ (6 * k + 5).Prime ∧ (3 * 1190 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1191 (hnp : ¬ (3 * 1191 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1191 ∧ (6 * k + 5).Prime ∧ (3 * 1191 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 (hnp : ¬ (3 * 1192 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1192 ∧ (6 * k + 5).Prime ∧ (3 * 1192 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 (hnp : ¬ (3 * 1193 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1193 ∧ (6 * k + 5).Prime ∧ (3 * 1193 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 (hnp : ¬ (3 * 1194 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1194 ∧ (6 * k + 5).Prime ∧ (3 * 1194 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1195 (hnp : ¬ (3 * 1195 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1195 ∧ (6 * k + 5).Prime ∧ (3 * 1195 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 (hnp : ¬ (3 * 1196 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1196 ∧ (6 * k + 5).Prime ∧ (3 * 1196 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 (hnp : ¬ (3 * 1197 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1197 ∧ (6 * k + 5).Prime ∧ (3 * 1197 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 (hnp : ¬ (3 * 1198 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1198 ∧ (6 * k + 5).Prime ∧ (3 * 1198 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 (hnp : ¬ (3 * 1199 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1199 ∧ (6 * k + 5).Prime ∧ (3 * 1199 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 (hnp : ¬ (3 * 1200 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1200 ∧ (6 * k + 5).Prime ∧ (3 * 1200 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 (hnp : ¬ (3 * 1201 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1201 ∧ (6 * k + 5).Prime ∧ (3 * 1201 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 (hnp : ¬ (3 * 1202 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1202 ∧ (6 * k + 5).Prime ∧ (3 * 1202 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1203 (hnp : ¬ (3 * 1203 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1203 ∧ (6 * k + 5).Prime ∧ (3 * 1203 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 (hnp : ¬ (3 * 1204 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1204 ∧ (6 * k + 5).Prime ∧ (3 * 1204 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1205 (hnp : ¬ (3 * 1205 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1205 ∧ (6 * k + 5).Prime ∧ (3 * 1205 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 (hnp : ¬ (3 * 1206 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1206 ∧ (6 * k + 5).Prime ∧ (3 * 1206 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 (hnp : ¬ (3 * 1207 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1207 ∧ (6 * k + 5).Prime ∧ (3 * 1207 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 (hnp : ¬ (3 * 1208 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1208 ∧ (6 * k + 5).Prime ∧ (3 * 1208 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 (hnp : ¬ (3 * 1209 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1209 ∧ (6 * k + 5).Prime ∧ (3 * 1209 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 (hnp : ¬ (3 * 1210 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1210 ∧ (6 * k + 5).Prime ∧ (3 * 1210 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1211 (hnp : ¬ (3 * 1211 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1211 ∧ (6 * k + 5).Prime ∧ (3 * 1211 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 (hnp : ¬ (3 * 1212 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1212 ∧ (6 * k + 5).Prime ∧ (3 * 1212 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1213 (hnp : ¬ (3 * 1213 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1213 ∧ (6 * k + 5).Prime ∧ (3 * 1213 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 (hnp : ¬ (3 * 1214 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1214 ∧ (6 * k + 5).Prime ∧ (3 * 1214 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1215 (hnp : ¬ (3 * 1215 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1215 ∧ (6 * k + 5).Prime ∧ (3 * 1215 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 (hnp : ¬ (3 * 1216 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1216 ∧ (6 * k + 5).Prime ∧ (3 * 1216 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 (hnp : ¬ (3 * 1217 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1217 ∧ (6 * k + 5).Prime ∧ (3 * 1217 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 (hnp : ¬ (3 * 1218 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1218 ∧ (6 * k + 5).Prime ∧ (3 * 1218 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 (hnp : ¬ (3 * 1219 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1219 ∧ (6 * k + 5).Prime ∧ (3 * 1219 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 (hnp : ¬ (3 * 1220 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1220 ∧ (6 * k + 5).Prime ∧ (3 * 1220 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 (hnp : ¬ (3 * 1221 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1221 ∧ (6 * k + 5).Prime ∧ (3 * 1221 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 (hnp : ¬ (3 * 1222 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1222 ∧ (6 * k + 5).Prime ∧ (3 * 1222 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 (hnp : ¬ (3 * 1223 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1223 ∧ (6 * k + 5).Prime ∧ (3 * 1223 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 (hnp : ¬ (3 * 1224 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1224 ∧ (6 * k + 5).Prime ∧ (3 * 1224 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1225 (hnp : ¬ (3 * 1225 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1225 ∧ (6 * k + 5).Prime ∧ (3 * 1225 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1226 (hnp : ¬ (3 * 1226 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1226 ∧ (6 * k + 5).Prime ∧ (3 * 1226 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 (hnp : ¬ (3 * 1227 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1227 ∧ (6 * k + 5).Prime ∧ (3 * 1227 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 (hnp : ¬ (3 * 1228 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1228 ∧ (6 * k + 5).Prime ∧ (3 * 1228 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 (hnp : ¬ (3 * 1229 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1229 ∧ (6 * k + 5).Prime ∧ (3 * 1229 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 (hnp : ¬ (3 * 1230 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1230 ∧ (6 * k + 5).Prime ∧ (3 * 1230 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1231 (hnp : ¬ (3 * 1231 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1231 ∧ (6 * k + 5).Prime ∧ (3 * 1231 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 (hnp : ¬ (3 * 1232 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1232 ∧ (6 * k + 5).Prime ∧ (3 * 1232 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1233 (hnp : ¬ (3 * 1233 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1233 ∧ (6 * k + 5).Prime ∧ (3 * 1233 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1084_1108 (m : ℕ) (hlo : 1084 ≤ m) (hhi : m ≤ 1108) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
  · exact exists_1105 h0
  · exact exists_1106 h0
  · exact exists_1107 h0
  · exact exists_1108 h0
private theorem block_1109_1133 (m : ℕ) (hlo : 1109 ≤ m) (hhi : m ≤ 1133) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
  · exact exists_1130 h0
  · exact exists_1131 h0
  · exact exists_1132 h0
  · exact exists_1133 h0
private theorem block_1134_1158 (m : ℕ) (hlo : 1134 ≤ m) (hhi : m ≤ 1158) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
  · exact exists_1155 h0
  · exact exists_1156 h0
  · exact exists_1157 h0
  · exact exists_1158 h0
private theorem block_1159_1183 (m : ℕ) (hlo : 1159 ≤ m) (hhi : m ≤ 1183) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
  · exact exists_1180 h0
  · exact exists_1181 h0
  · exact exists_1182 h0
  · exact exists_1183 h0
private theorem block_1184_1208 (m : ℕ) (hlo : 1184 ≤ m) (hhi : m ≤ 1208) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
  · exact exists_1205 h0
  · exact exists_1206 h0
  · exact exists_1207 h0
  · exact exists_1208 h0
private theorem block_1209_1233 (m : ℕ) (hlo : 1209 ≤ m) (hhi : m ≤ 1233) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
  · exact exists_1209 h0
  · exact exists_1210 h0
  · exact exists_1211 h0
  · exact exists_1212 h0
  · exact exists_1213 h0
  · exact exists_1214 h0
  · exact exists_1215 h0
  · exact exists_1216 h0
  · exact exists_1217 h0
  · exact exists_1218 h0
  · exact exists_1219 h0
  · exact exists_1220 h0
  · exact exists_1221 h0
  · exact exists_1222 h0
  · exact exists_1223 h0
  · exact exists_1224 h0
  · exact exists_1225 h0
  · exact exists_1226 h0
  · exact exists_1227 h0
  · exact exists_1228 h0
  · exact exists_1229 h0
  · exact exists_1230 h0
  · exact exists_1231 h0
  · exact exists_1232 h0
  · exact exists_1233 h0

private theorem of_range (m : ℕ) (hlo : 1084 ≤ m) (hN : m ≤ 1233) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  rcases Nat.lt_or_ge m 1109 with h1109 | h1109
  · exact block_1084_1108 m hlo (Nat.lt_succ_iff.mp h1109) h0
  rcases Nat.lt_or_ge m 1134 with h1134 | h1134
  · exact block_1109_1133 m h1109 (Nat.lt_succ_iff.mp h1134) h0
  rcases Nat.lt_or_ge m 1159 with h1159 | h1159
  · exact block_1134_1158 m h1134 (Nat.lt_succ_iff.mp h1159) h0
  rcases Nat.lt_or_ge m 1184 with h1184 | h1184
  · exact block_1159_1183 m h1159 (Nat.lt_succ_iff.mp h1184) h0
  rcases Nat.lt_or_ge m 1209 with h1209 | h1209
  · exact block_1184_1208 m h1184 (Nat.lt_succ_iff.mp h1209) h0
  exact block_1209_1233 m h1209 hN h0

def H1 : Prop := ∀ m : ℕ, 1083 < m → m ≤ 1233 → ¬ (3 * m + 1).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime

def H2 : Prop := ∀ m : ℕ, 1233 < m → ¬ (3 * m + 1).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 1084 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 1233
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
