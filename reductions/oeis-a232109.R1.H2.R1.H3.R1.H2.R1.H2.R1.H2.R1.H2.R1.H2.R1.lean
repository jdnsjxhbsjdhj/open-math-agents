import OMAReductions.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a232109.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 1232 (cases in [1083, 1232]). -/

namespace OMA.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1083 (h1 : ¬ (3 * 1083 + 2).Prime) (h2 : ¬ (3 * 1083 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1083 ∧ (6 * k + 7).Prime ∧ (3 * 1083 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1084 (h1 : ¬ (3 * 1084 + 2).Prime) (h2 : ¬ (3 * 1084 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1084 ∧ (6 * k + 7).Prime ∧ (3 * 1084 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1085 (h1 : ¬ (3 * 1085 + 2).Prime) (h2 : ¬ (3 * 1085 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1085 ∧ (6 * k + 7).Prime ∧ (3 * 1085 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1086 (h1 : ¬ (3 * 1086 + 2).Prime) (h2 : ¬ (3 * 1086 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1086 ∧ (6 * k + 7).Prime ∧ (3 * 1086 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 (h1 : ¬ (3 * 1087 + 2).Prime) (h2 : ¬ (3 * 1087 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1087 ∧ (6 * k + 7).Prime ∧ (3 * 1087 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 (h1 : ¬ (3 * 1088 + 2).Prime) (h2 : ¬ (3 * 1088 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1088 ∧ (6 * k + 7).Prime ∧ (3 * 1088 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 (h1 : ¬ (3 * 1089 + 2).Prime) (h2 : ¬ (3 * 1089 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1089 ∧ (6 * k + 7).Prime ∧ (3 * 1089 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 (h1 : ¬ (3 * 1090 + 2).Prime) (h2 : ¬ (3 * 1090 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1090 ∧ (6 * k + 7).Prime ∧ (3 * 1090 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 (h1 : ¬ (3 * 1091 + 2).Prime) (h2 : ¬ (3 * 1091 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1091 ∧ (6 * k + 7).Prime ∧ (3 * 1091 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 (h1 : ¬ (3 * 1092 + 2).Prime) (h2 : ¬ (3 * 1092 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1092 ∧ (6 * k + 7).Prime ∧ (3 * 1092 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 (h1 : ¬ (3 * 1093 + 2).Prime) (h2 : ¬ (3 * 1093 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1093 ∧ (6 * k + 7).Prime ∧ (3 * 1093 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 (h1 : ¬ (3 * 1094 + 2).Prime) (h2 : ¬ (3 * 1094 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1094 ∧ (6 * k + 7).Prime ∧ (3 * 1094 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 (h1 : ¬ (3 * 1095 + 2).Prime) (h2 : ¬ (3 * 1095 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1095 ∧ (6 * k + 7).Prime ∧ (3 * 1095 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 (h1 : ¬ (3 * 1096 + 2).Prime) (h2 : ¬ (3 * 1096 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1096 ∧ (6 * k + 7).Prime ∧ (3 * 1096 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 (h1 : ¬ (3 * 1097 + 2).Prime) (h2 : ¬ (3 * 1097 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1097 ∧ (6 * k + 7).Prime ∧ (3 * 1097 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 (h1 : ¬ (3 * 1098 + 2).Prime) (h2 : ¬ (3 * 1098 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1098 ∧ (6 * k + 7).Prime ∧ (3 * 1098 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1099 (h1 : ¬ (3 * 1099 + 2).Prime) (h2 : ¬ (3 * 1099 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1099 ∧ (6 * k + 7).Prime ∧ (3 * 1099 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1100 (h1 : ¬ (3 * 1100 + 2).Prime) (h2 : ¬ (3 * 1100 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1100 ∧ (6 * k + 7).Prime ∧ (3 * 1100 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 (h1 : ¬ (3 * 1101 + 2).Prime) (h2 : ¬ (3 * 1101 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1101 ∧ (6 * k + 7).Prime ∧ (3 * 1101 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 (h1 : ¬ (3 * 1102 + 2).Prime) (h2 : ¬ (3 * 1102 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1102 ∧ (6 * k + 7).Prime ∧ (3 * 1102 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 (h1 : ¬ (3 * 1103 + 2).Prime) (h2 : ¬ (3 * 1103 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1103 ∧ (6 * k + 7).Prime ∧ (3 * 1103 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 (h1 : ¬ (3 * 1104 + 2).Prime) (h2 : ¬ (3 * 1104 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1104 ∧ (6 * k + 7).Prime ∧ (3 * 1104 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 (h1 : ¬ (3 * 1105 + 2).Prime) (h2 : ¬ (3 * 1105 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1105 ∧ (6 * k + 7).Prime ∧ (3 * 1105 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 (h1 : ¬ (3 * 1106 + 2).Prime) (h2 : ¬ (3 * 1106 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1106 ∧ (6 * k + 7).Prime ∧ (3 * 1106 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1107 (h1 : ¬ (3 * 1107 + 2).Prime) (h2 : ¬ (3 * 1107 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1107 ∧ (6 * k + 7).Prime ∧ (3 * 1107 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1108 (h1 : ¬ (3 * 1108 + 2).Prime) (h2 : ¬ (3 * 1108 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1108 ∧ (6 * k + 7).Prime ∧ (3 * 1108 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1109 (h1 : ¬ (3 * 1109 + 2).Prime) (h2 : ¬ (3 * 1109 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1109 ∧ (6 * k + 7).Prime ∧ (3 * 1109 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1110 (h1 : ¬ (3 * 1110 + 2).Prime) (h2 : ¬ (3 * 1110 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1110 ∧ (6 * k + 7).Prime ∧ (3 * 1110 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 (h1 : ¬ (3 * 1111 + 2).Prime) (h2 : ¬ (3 * 1111 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1111 ∧ (6 * k + 7).Prime ∧ (3 * 1111 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 (h1 : ¬ (3 * 1112 + 2).Prime) (h2 : ¬ (3 * 1112 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1112 ∧ (6 * k + 7).Prime ∧ (3 * 1112 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 (h1 : ¬ (3 * 1113 + 2).Prime) (h2 : ¬ (3 * 1113 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1113 ∧ (6 * k + 7).Prime ∧ (3 * 1113 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 (h1 : ¬ (3 * 1114 + 2).Prime) (h2 : ¬ (3 * 1114 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1114 ∧ (6 * k + 7).Prime ∧ (3 * 1114 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1115 (h1 : ¬ (3 * 1115 + 2).Prime) (h2 : ¬ (3 * 1115 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1115 ∧ (6 * k + 7).Prime ∧ (3 * 1115 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1116 (h1 : ¬ (3 * 1116 + 2).Prime) (h2 : ¬ (3 * 1116 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1116 ∧ (6 * k + 7).Prime ∧ (3 * 1116 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 (h1 : ¬ (3 * 1117 + 2).Prime) (h2 : ¬ (3 * 1117 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1117 ∧ (6 * k + 7).Prime ∧ (3 * 1117 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 (h1 : ¬ (3 * 1118 + 2).Prime) (h2 : ¬ (3 * 1118 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1118 ∧ (6 * k + 7).Prime ∧ (3 * 1118 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1119 (h1 : ¬ (3 * 1119 + 2).Prime) (h2 : ¬ (3 * 1119 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1119 ∧ (6 * k + 7).Prime ∧ (3 * 1119 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1120 (h1 : ¬ (3 * 1120 + 2).Prime) (h2 : ¬ (3 * 1120 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1120 ∧ (6 * k + 7).Prime ∧ (3 * 1120 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 (h1 : ¬ (3 * 1121 + 2).Prime) (h2 : ¬ (3 * 1121 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1121 ∧ (6 * k + 7).Prime ∧ (3 * 1121 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 (h1 : ¬ (3 * 1122 + 2).Prime) (h2 : ¬ (3 * 1122 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1122 ∧ (6 * k + 7).Prime ∧ (3 * 1122 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1123 (h1 : ¬ (3 * 1123 + 2).Prime) (h2 : ¬ (3 * 1123 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1123 ∧ (6 * k + 7).Prime ∧ (3 * 1123 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1124 (h1 : ¬ (3 * 1124 + 2).Prime) (h2 : ¬ (3 * 1124 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1124 ∧ (6 * k + 7).Prime ∧ (3 * 1124 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 (h1 : ¬ (3 * 1125 + 2).Prime) (h2 : ¬ (3 * 1125 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1125 ∧ (6 * k + 7).Prime ∧ (3 * 1125 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 (h1 : ¬ (3 * 1126 + 2).Prime) (h2 : ¬ (3 * 1126 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1126 ∧ (6 * k + 7).Prime ∧ (3 * 1126 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 (h1 : ¬ (3 * 1127 + 2).Prime) (h2 : ¬ (3 * 1127 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1127 ∧ (6 * k + 7).Prime ∧ (3 * 1127 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 (h1 : ¬ (3 * 1128 + 2).Prime) (h2 : ¬ (3 * 1128 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1128 ∧ (6 * k + 7).Prime ∧ (3 * 1128 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1129 (h1 : ¬ (3 * 1129 + 2).Prime) (h2 : ¬ (3 * 1129 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1129 ∧ (6 * k + 7).Prime ∧ (3 * 1129 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1130 (h1 : ¬ (3 * 1130 + 2).Prime) (h2 : ¬ (3 * 1130 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1130 ∧ (6 * k + 7).Prime ∧ (3 * 1130 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 (h1 : ¬ (3 * 1131 + 2).Prime) (h2 : ¬ (3 * 1131 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1131 ∧ (6 * k + 7).Prime ∧ (3 * 1131 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 (h1 : ¬ (3 * 1132 + 2).Prime) (h2 : ¬ (3 * 1132 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1132 ∧ (6 * k + 7).Prime ∧ (3 * 1132 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 (h1 : ¬ (3 * 1133 + 2).Prime) (h2 : ¬ (3 * 1133 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1133 ∧ (6 * k + 7).Prime ∧ (3 * 1133 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 (h1 : ¬ (3 * 1134 + 2).Prime) (h2 : ¬ (3 * 1134 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1134 ∧ (6 * k + 7).Prime ∧ (3 * 1134 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1135 (h1 : ¬ (3 * 1135 + 2).Prime) (h2 : ¬ (3 * 1135 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1135 ∧ (6 * k + 7).Prime ∧ (3 * 1135 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1136 (h1 : ¬ (3 * 1136 + 2).Prime) (h2 : ¬ (3 * 1136 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1136 ∧ (6 * k + 7).Prime ∧ (3 * 1136 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1137 (h1 : ¬ (3 * 1137 + 2).Prime) (h2 : ¬ (3 * 1137 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1137 ∧ (6 * k + 7).Prime ∧ (3 * 1137 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1138 (h1 : ¬ (3 * 1138 + 2).Prime) (h2 : ¬ (3 * 1138 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1138 ∧ (6 * k + 7).Prime ∧ (3 * 1138 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 (h1 : ¬ (3 * 1139 + 2).Prime) (h2 : ¬ (3 * 1139 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1139 ∧ (6 * k + 7).Prime ∧ (3 * 1139 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 (h1 : ¬ (3 * 1140 + 2).Prime) (h2 : ¬ (3 * 1140 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1140 ∧ (6 * k + 7).Prime ∧ (3 * 1140 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 (h1 : ¬ (3 * 1141 + 2).Prime) (h2 : ¬ (3 * 1141 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1141 ∧ (6 * k + 7).Prime ∧ (3 * 1141 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 (h1 : ¬ (3 * 1142 + 2).Prime) (h2 : ¬ (3 * 1142 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1142 ∧ (6 * k + 7).Prime ∧ (3 * 1142 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 (h1 : ¬ (3 * 1143 + 2).Prime) (h2 : ¬ (3 * 1143 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1143 ∧ (6 * k + 7).Prime ∧ (3 * 1143 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 (h1 : ¬ (3 * 1144 + 2).Prime) (h2 : ¬ (3 * 1144 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1144 ∧ (6 * k + 7).Prime ∧ (3 * 1144 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 (h1 : ¬ (3 * 1145 + 2).Prime) (h2 : ¬ (3 * 1145 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1145 ∧ (6 * k + 7).Prime ∧ (3 * 1145 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 (h1 : ¬ (3 * 1146 + 2).Prime) (h2 : ¬ (3 * 1146 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1146 ∧ (6 * k + 7).Prime ∧ (3 * 1146 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 (h1 : ¬ (3 * 1147 + 2).Prime) (h2 : ¬ (3 * 1147 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1147 ∧ (6 * k + 7).Prime ∧ (3 * 1147 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 (h1 : ¬ (3 * 1148 + 2).Prime) (h2 : ¬ (3 * 1148 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1148 ∧ (6 * k + 7).Prime ∧ (3 * 1148 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1149 (h1 : ¬ (3 * 1149 + 2).Prime) (h2 : ¬ (3 * 1149 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1149 ∧ (6 * k + 7).Prime ∧ (3 * 1149 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1150 (h1 : ¬ (3 * 1150 + 2).Prime) (h2 : ¬ (3 * 1150 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1150 ∧ (6 * k + 7).Prime ∧ (3 * 1150 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 (h1 : ¬ (3 * 1151 + 2).Prime) (h2 : ¬ (3 * 1151 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1151 ∧ (6 * k + 7).Prime ∧ (3 * 1151 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 (h1 : ¬ (3 * 1152 + 2).Prime) (h2 : ¬ (3 * 1152 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1152 ∧ (6 * k + 7).Prime ∧ (3 * 1152 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1153 (h1 : ¬ (3 * 1153 + 2).Prime) (h2 : ¬ (3 * 1153 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1153 ∧ (6 * k + 7).Prime ∧ (3 * 1153 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1154 (h1 : ¬ (3 * 1154 + 2).Prime) (h2 : ¬ (3 * 1154 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1154 ∧ (6 * k + 7).Prime ∧ (3 * 1154 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1155 (h1 : ¬ (3 * 1155 + 2).Prime) (h2 : ¬ (3 * 1155 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1155 ∧ (6 * k + 7).Prime ∧ (3 * 1155 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1156 (h1 : ¬ (3 * 1156 + 2).Prime) (h2 : ¬ (3 * 1156 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1156 ∧ (6 * k + 7).Prime ∧ (3 * 1156 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 (h1 : ¬ (3 * 1157 + 2).Prime) (h2 : ¬ (3 * 1157 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1157 ∧ (6 * k + 7).Prime ∧ (3 * 1157 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 (h1 : ¬ (3 * 1158 + 2).Prime) (h2 : ¬ (3 * 1158 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1158 ∧ (6 * k + 7).Prime ∧ (3 * 1158 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 (h1 : ¬ (3 * 1159 + 2).Prime) (h2 : ¬ (3 * 1159 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1159 ∧ (6 * k + 7).Prime ∧ (3 * 1159 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 (h1 : ¬ (3 * 1160 + 2).Prime) (h2 : ¬ (3 * 1160 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1160 ∧ (6 * k + 7).Prime ∧ (3 * 1160 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 (h1 : ¬ (3 * 1161 + 2).Prime) (h2 : ¬ (3 * 1161 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1161 ∧ (6 * k + 7).Prime ∧ (3 * 1161 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 (h1 : ¬ (3 * 1162 + 2).Prime) (h2 : ¬ (3 * 1162 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1162 ∧ (6 * k + 7).Prime ∧ (3 * 1162 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1163 (h1 : ¬ (3 * 1163 + 2).Prime) (h2 : ¬ (3 * 1163 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1163 ∧ (6 * k + 7).Prime ∧ (3 * 1163 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1164 (h1 : ¬ (3 * 1164 + 2).Prime) (h2 : ¬ (3 * 1164 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1164 ∧ (6 * k + 7).Prime ∧ (3 * 1164 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 (h1 : ¬ (3 * 1165 + 2).Prime) (h2 : ¬ (3 * 1165 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1165 ∧ (6 * k + 7).Prime ∧ (3 * 1165 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 (h1 : ¬ (3 * 1166 + 2).Prime) (h2 : ¬ (3 * 1166 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1166 ∧ (6 * k + 7).Prime ∧ (3 * 1166 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 (h1 : ¬ (3 * 1167 + 2).Prime) (h2 : ¬ (3 * 1167 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1167 ∧ (6 * k + 7).Prime ∧ (3 * 1167 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 (h1 : ¬ (3 * 1168 + 2).Prime) (h2 : ¬ (3 * 1168 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1168 ∧ (6 * k + 7).Prime ∧ (3 * 1168 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 (h1 : ¬ (3 * 1169 + 2).Prime) (h2 : ¬ (3 * 1169 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1169 ∧ (6 * k + 7).Prime ∧ (3 * 1169 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 (h1 : ¬ (3 * 1170 + 2).Prime) (h2 : ¬ (3 * 1170 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1170 ∧ (6 * k + 7).Prime ∧ (3 * 1170 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 (h1 : ¬ (3 * 1171 + 2).Prime) (h2 : ¬ (3 * 1171 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1171 ∧ (6 * k + 7).Prime ∧ (3 * 1171 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 (h1 : ¬ (3 * 1172 + 2).Prime) (h2 : ¬ (3 * 1172 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1172 ∧ (6 * k + 7).Prime ∧ (3 * 1172 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 (h1 : ¬ (3 * 1173 + 2).Prime) (h2 : ¬ (3 * 1173 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1173 ∧ (6 * k + 7).Prime ∧ (3 * 1173 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 (h1 : ¬ (3 * 1174 + 2).Prime) (h2 : ¬ (3 * 1174 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1174 ∧ (6 * k + 7).Prime ∧ (3 * 1174 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1175 (h1 : ¬ (3 * 1175 + 2).Prime) (h2 : ¬ (3 * 1175 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1175 ∧ (6 * k + 7).Prime ∧ (3 * 1175 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1176 (h1 : ¬ (3 * 1176 + 2).Prime) (h2 : ¬ (3 * 1176 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1176 ∧ (6 * k + 7).Prime ∧ (3 * 1176 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1177 (h1 : ¬ (3 * 1177 + 2).Prime) (h2 : ¬ (3 * 1177 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1177 ∧ (6 * k + 7).Prime ∧ (3 * 1177 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1178 (h1 : ¬ (3 * 1178 + 2).Prime) (h2 : ¬ (3 * 1178 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1178 ∧ (6 * k + 7).Prime ∧ (3 * 1178 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1179 (h1 : ¬ (3 * 1179 + 2).Prime) (h2 : ¬ (3 * 1179 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1179 ∧ (6 * k + 7).Prime ∧ (3 * 1179 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1180 (h1 : ¬ (3 * 1180 + 2).Prime) (h2 : ¬ (3 * 1180 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1180 ∧ (6 * k + 7).Prime ∧ (3 * 1180 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 (h1 : ¬ (3 * 1181 + 2).Prime) (h2 : ¬ (3 * 1181 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1181 ∧ (6 * k + 7).Prime ∧ (3 * 1181 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 (h1 : ¬ (3 * 1182 + 2).Prime) (h2 : ¬ (3 * 1182 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1182 ∧ (6 * k + 7).Prime ∧ (3 * 1182 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 (h1 : ¬ (3 * 1183 + 2).Prime) (h2 : ¬ (3 * 1183 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1183 ∧ (6 * k + 7).Prime ∧ (3 * 1183 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 (h1 : ¬ (3 * 1184 + 2).Prime) (h2 : ¬ (3 * 1184 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1184 ∧ (6 * k + 7).Prime ∧ (3 * 1184 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1185 (h1 : ¬ (3 * 1185 + 2).Prime) (h2 : ¬ (3 * 1185 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1185 ∧ (6 * k + 7).Prime ∧ (3 * 1185 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1186 (h1 : ¬ (3 * 1186 + 2).Prime) (h2 : ¬ (3 * 1186 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1186 ∧ (6 * k + 7).Prime ∧ (3 * 1186 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 (h1 : ¬ (3 * 1187 + 2).Prime) (h2 : ¬ (3 * 1187 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1187 ∧ (6 * k + 7).Prime ∧ (3 * 1187 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 (h1 : ¬ (3 * 1188 + 2).Prime) (h2 : ¬ (3 * 1188 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1188 ∧ (6 * k + 7).Prime ∧ (3 * 1188 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 (h1 : ¬ (3 * 1189 + 2).Prime) (h2 : ¬ (3 * 1189 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1189 ∧ (6 * k + 7).Prime ∧ (3 * 1189 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 (h1 : ¬ (3 * 1190 + 2).Prime) (h2 : ¬ (3 * 1190 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1190 ∧ (6 * k + 7).Prime ∧ (3 * 1190 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 (h1 : ¬ (3 * 1191 + 2).Prime) (h2 : ¬ (3 * 1191 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1191 ∧ (6 * k + 7).Prime ∧ (3 * 1191 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 (h1 : ¬ (3 * 1192 + 2).Prime) (h2 : ¬ (3 * 1192 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1192 ∧ (6 * k + 7).Prime ∧ (3 * 1192 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1193 (h1 : ¬ (3 * 1193 + 2).Prime) (h2 : ¬ (3 * 1193 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1193 ∧ (6 * k + 7).Prime ∧ (3 * 1193 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1194 (h1 : ¬ (3 * 1194 + 2).Prime) (h2 : ¬ (3 * 1194 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1194 ∧ (6 * k + 7).Prime ∧ (3 * 1194 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 (h1 : ¬ (3 * 1195 + 2).Prime) (h2 : ¬ (3 * 1195 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1195 ∧ (6 * k + 7).Prime ∧ (3 * 1195 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 (h1 : ¬ (3 * 1196 + 2).Prime) (h2 : ¬ (3 * 1196 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1196 ∧ (6 * k + 7).Prime ∧ (3 * 1196 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1197 (h1 : ¬ (3 * 1197 + 2).Prime) (h2 : ¬ (3 * 1197 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1197 ∧ (6 * k + 7).Prime ∧ (3 * 1197 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1198 (h1 : ¬ (3 * 1198 + 2).Prime) (h2 : ¬ (3 * 1198 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1198 ∧ (6 * k + 7).Prime ∧ (3 * 1198 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 (h1 : ¬ (3 * 1199 + 2).Prime) (h2 : ¬ (3 * 1199 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1199 ∧ (6 * k + 7).Prime ∧ (3 * 1199 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 (h1 : ¬ (3 * 1200 + 2).Prime) (h2 : ¬ (3 * 1200 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1200 ∧ (6 * k + 7).Prime ∧ (3 * 1200 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 (h1 : ¬ (3 * 1201 + 2).Prime) (h2 : ¬ (3 * 1201 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1201 ∧ (6 * k + 7).Prime ∧ (3 * 1201 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 (h1 : ¬ (3 * 1202 + 2).Prime) (h2 : ¬ (3 * 1202 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1202 ∧ (6 * k + 7).Prime ∧ (3 * 1202 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 (h1 : ¬ (3 * 1203 + 2).Prime) (h2 : ¬ (3 * 1203 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1203 ∧ (6 * k + 7).Prime ∧ (3 * 1203 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 (h1 : ¬ (3 * 1204 + 2).Prime) (h2 : ¬ (3 * 1204 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1204 ∧ (6 * k + 7).Prime ∧ (3 * 1204 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1205 (h1 : ¬ (3 * 1205 + 2).Prime) (h2 : ¬ (3 * 1205 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1205 ∧ (6 * k + 7).Prime ∧ (3 * 1205 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1206 (h1 : ¬ (3 * 1206 + 2).Prime) (h2 : ¬ (3 * 1206 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1206 ∧ (6 * k + 7).Prime ∧ (3 * 1206 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1207 (h1 : ¬ (3 * 1207 + 2).Prime) (h2 : ¬ (3 * 1207 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1207 ∧ (6 * k + 7).Prime ∧ (3 * 1207 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1208 (h1 : ¬ (3 * 1208 + 2).Prime) (h2 : ¬ (3 * 1208 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1208 ∧ (6 * k + 7).Prime ∧ (3 * 1208 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 (h1 : ¬ (3 * 1209 + 2).Prime) (h2 : ¬ (3 * 1209 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1209 ∧ (6 * k + 7).Prime ∧ (3 * 1209 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 (h1 : ¬ (3 * 1210 + 2).Prime) (h2 : ¬ (3 * 1210 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1210 ∧ (6 * k + 7).Prime ∧ (3 * 1210 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 (h1 : ¬ (3 * 1211 + 2).Prime) (h2 : ¬ (3 * 1211 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1211 ∧ (6 * k + 7).Prime ∧ (3 * 1211 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 (h1 : ¬ (3 * 1212 + 2).Prime) (h2 : ¬ (3 * 1212 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1212 ∧ (6 * k + 7).Prime ∧ (3 * 1212 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 (h1 : ¬ (3 * 1213 + 2).Prime) (h2 : ¬ (3 * 1213 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1213 ∧ (6 * k + 7).Prime ∧ (3 * 1213 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 (h1 : ¬ (3 * 1214 + 2).Prime) (h2 : ¬ (3 * 1214 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1214 ∧ (6 * k + 7).Prime ∧ (3 * 1214 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 (h1 : ¬ (3 * 1215 + 2).Prime) (h2 : ¬ (3 * 1215 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1215 ∧ (6 * k + 7).Prime ∧ (3 * 1215 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 (h1 : ¬ (3 * 1216 + 2).Prime) (h2 : ¬ (3 * 1216 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1216 ∧ (6 * k + 7).Prime ∧ (3 * 1216 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 (h1 : ¬ (3 * 1217 + 2).Prime) (h2 : ¬ (3 * 1217 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1217 ∧ (6 * k + 7).Prime ∧ (3 * 1217 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 (h1 : ¬ (3 * 1218 + 2).Prime) (h2 : ¬ (3 * 1218 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1218 ∧ (6 * k + 7).Prime ∧ (3 * 1218 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1219 (h1 : ¬ (3 * 1219 + 2).Prime) (h2 : ¬ (3 * 1219 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1219 ∧ (6 * k + 7).Prime ∧ (3 * 1219 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1220 (h1 : ¬ (3 * 1220 + 2).Prime) (h2 : ¬ (3 * 1220 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1220 ∧ (6 * k + 7).Prime ∧ (3 * 1220 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 (h1 : ¬ (3 * 1221 + 2).Prime) (h2 : ¬ (3 * 1221 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1221 ∧ (6 * k + 7).Prime ∧ (3 * 1221 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 (h1 : ¬ (3 * 1222 + 2).Prime) (h2 : ¬ (3 * 1222 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1222 ∧ (6 * k + 7).Prime ∧ (3 * 1222 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1223 (h1 : ¬ (3 * 1223 + 2).Prime) (h2 : ¬ (3 * 1223 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1223 ∧ (6 * k + 7).Prime ∧ (3 * 1223 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1224 (h1 : ¬ (3 * 1224 + 2).Prime) (h2 : ¬ (3 * 1224 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1224 ∧ (6 * k + 7).Prime ∧ (3 * 1224 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_1225 (h1 : ¬ (3 * 1225 + 2).Prime) (h2 : ¬ (3 * 1225 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1225 ∧ (6 * k + 7).Prime ∧ (3 * 1225 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_1226 (h1 : ¬ (3 * 1226 + 2).Prime) (h2 : ¬ (3 * 1226 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1226 ∧ (6 * k + 7).Prime ∧ (3 * 1226 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 (h1 : ¬ (3 * 1227 + 2).Prime) (h2 : ¬ (3 * 1227 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1227 ∧ (6 * k + 7).Prime ∧ (3 * 1227 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 (h1 : ¬ (3 * 1228 + 2).Prime) (h2 : ¬ (3 * 1228 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1228 ∧ (6 * k + 7).Prime ∧ (3 * 1228 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 (h1 : ¬ (3 * 1229 + 2).Prime) (h2 : ¬ (3 * 1229 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1229 ∧ (6 * k + 7).Prime ∧ (3 * 1229 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 (h1 : ¬ (3 * 1230 + 2).Prime) (h2 : ¬ (3 * 1230 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1230 ∧ (6 * k + 7).Prime ∧ (3 * 1230 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 (h1 : ¬ (3 * 1231 + 2).Prime) (h2 : ¬ (3 * 1231 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1231 ∧ (6 * k + 7).Prime ∧ (3 * 1231 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨75, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 (h1 : ¬ (3 * 1232 + 2).Prime) (h2 : ¬ (3 * 1232 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 1232 ∧ (6 * k + 7).Prime ∧ (3 * 1232 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2

private theorem block_1083_1107 (m : ℕ) (hlo : 1083 ≤ m) (hhi : m ≤ 1107) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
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
  · exact exists_1101 h0 h1
  · exact exists_1102 h0 h1
  · exact exists_1103 h0 h1
  · exact exists_1104 h0 h1
  · exact exists_1105 h0 h1
  · exact exists_1106 h0 h1
  · exact exists_1107 h0 h1
private theorem block_1108_1132 (m : ℕ) (hlo : 1108 ≤ m) (hhi : m ≤ 1132) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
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
  · exact exists_1126 h0 h1
  · exact exists_1127 h0 h1
  · exact exists_1128 h0 h1
  · exact exists_1129 h0 h1
  · exact exists_1130 h0 h1
  · exact exists_1131 h0 h1
  · exact exists_1132 h0 h1
private theorem block_1133_1157 (m : ℕ) (hlo : 1133 ≤ m) (hhi : m ≤ 1157) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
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
  · exact exists_1151 h0 h1
  · exact exists_1152 h0 h1
  · exact exists_1153 h0 h1
  · exact exists_1154 h0 h1
  · exact exists_1155 h0 h1
  · exact exists_1156 h0 h1
  · exact exists_1157 h0 h1
private theorem block_1158_1182 (m : ℕ) (hlo : 1158 ≤ m) (hhi : m ≤ 1182) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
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
  · exact exists_1176 h0 h1
  · exact exists_1177 h0 h1
  · exact exists_1178 h0 h1
  · exact exists_1179 h0 h1
  · exact exists_1180 h0 h1
  · exact exists_1181 h0 h1
  · exact exists_1182 h0 h1
private theorem block_1183_1207 (m : ℕ) (hlo : 1183 ≤ m) (hhi : m ≤ 1207) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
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
  · exact exists_1201 h0 h1
  · exact exists_1202 h0 h1
  · exact exists_1203 h0 h1
  · exact exists_1204 h0 h1
  · exact exists_1205 h0 h1
  · exact exists_1206 h0 h1
  · exact exists_1207 h0 h1
private theorem block_1208_1232 (m : ℕ) (hlo : 1208 ≤ m) (hhi : m ≤ 1232) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_1208 h0 h1
  · exact exists_1209 h0 h1
  · exact exists_1210 h0 h1
  · exact exists_1211 h0 h1
  · exact exists_1212 h0 h1
  · exact exists_1213 h0 h1
  · exact exists_1214 h0 h1
  · exact exists_1215 h0 h1
  · exact exists_1216 h0 h1
  · exact exists_1217 h0 h1
  · exact exists_1218 h0 h1
  · exact exists_1219 h0 h1
  · exact exists_1220 h0 h1
  · exact exists_1221 h0 h1
  · exact exists_1222 h0 h1
  · exact exists_1223 h0 h1
  · exact exists_1224 h0 h1
  · exact exists_1225 h0 h1
  · exact exists_1226 h0 h1
  · exact exists_1227 h0 h1
  · exact exists_1228 h0 h1
  · exact exists_1229 h0 h1
  · exact exists_1230 h0 h1
  · exact exists_1231 h0 h1
  · exact exists_1232 h0 h1

private theorem of_range (m : ℕ) (hlo : 1083 ≤ m) (hN : m ≤ 1232) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  rcases Nat.lt_or_ge m 1108 with h1108 | h1108
  · exact block_1083_1107 m hlo (Nat.lt_succ_iff.mp h1108) h0 h1
  rcases Nat.lt_or_ge m 1133 with h1133 | h1133
  · exact block_1108_1132 m h1108 (Nat.lt_succ_iff.mp h1133) h0 h1
  rcases Nat.lt_or_ge m 1158 with h1158 | h1158
  · exact block_1133_1157 m h1133 (Nat.lt_succ_iff.mp h1158) h0 h1
  rcases Nat.lt_or_ge m 1183 with h1183 | h1183
  · exact block_1158_1182 m h1158 (Nat.lt_succ_iff.mp h1183) h0 h1
  rcases Nat.lt_or_ge m 1208 with h1208 | h1208
  · exact block_1183_1207 m h1183 (Nat.lt_succ_iff.mp h1208) h0 h1
  exact block_1208_1232 m h1208 hN h0 h1

def H1 : Prop := ∀ m : ℕ, 1082 < m → m ≤ 1232 → ¬ (3 * m + 2).Prime → ¬ (3 * m + 5).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime

def H2 : Prop := ∀ m : ℕ, 1232 < m → ¬ (3 * m + 2).Prime → ¬ (3 * m + 5).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1
  have hl : 1083 ≤ m := by omega
  exact of_range m hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0 a1
  by_cases hle : m ≤ 1232
  · exact h1 m hlo hle a0 a1
  · exact h2 m (by omega) a0 a1

end OMA.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
