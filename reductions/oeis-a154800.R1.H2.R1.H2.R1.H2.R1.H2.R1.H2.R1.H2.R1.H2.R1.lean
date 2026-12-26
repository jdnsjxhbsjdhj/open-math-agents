import OMAReductions.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a154800.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1234 (cases in [1085, 1234]). -/

namespace OMA.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1085 (hp : ¬ (6509).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1085 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1080, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 (hp : ¬ (6515).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1086 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 1080, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 (hp : ¬ (6521).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1087 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6521) hp
private theorem exists_1088 (hp : ¬ (6527).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1088 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨10, 1078, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 (hp : ¬ (6533).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1089 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1088, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 (hp : ¬ (6539).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1090 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1088, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 (hp : ¬ (6545).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1091 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1088, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 (hp : ¬ (6551).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1092 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6551) hp
private theorem exists_1093 (hp : ¬ (6557).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1093 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1092, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 (hp : ¬ (6563).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1094 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6563) hp
private theorem exists_1095 (hp : ¬ (6569).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1095 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6569) hp
private theorem exists_1096 (hp : ¬ (6575).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1096 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1095, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 (hp : ¬ (6581).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1097 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6581) hp
private theorem exists_1098 (hp : ¬ (6587).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1098 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1096, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 (hp : ¬ (6593).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1099 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1096, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 (hp : ¬ (6599).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1100 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6599) hp
private theorem exists_1101 (hp : ¬ (6605).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1101 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1096, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 (hp : ¬ (6611).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1102 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 (hp : ¬ (6617).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1103 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 (hp : ¬ (6623).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1104 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 (hp : ¬ (6629).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1105 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 (hp : ¬ (6635).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1106 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 (hp : ¬ (6641).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1107 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1106, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 (hp : ¬ (6647).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1108 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1106, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 (hp : ¬ (6653).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1109 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6653) hp
private theorem exists_1110 (hp : ¬ (6659).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1110 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6659) hp
private theorem exists_1111 (hp : ¬ (6665).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1111 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1110, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 (hp : ¬ (6671).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1112 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1110, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 (hp : ¬ (6677).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1113 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1112, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 (hp : ¬ (6683).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1114 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 (hp : ¬ (6689).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1115 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6689) hp
private theorem exists_1116 (hp : ¬ (6695).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1116 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1115, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 (hp : ¬ (6701).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1117 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6701) hp
private theorem exists_1118 (hp : ¬ (6707).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1118 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1117, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 (hp : ¬ (6713).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1119 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1118, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 (hp : ¬ (6719).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1120 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6719) hp
private theorem exists_1121 (hp : ¬ (6725).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1121 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1118, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 (hp : ¬ (6731).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1122 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1117, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 (hp : ¬ (6737).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1123 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6737) hp
private theorem exists_1124 (hp : ¬ (6743).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1124 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1122, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 (hp : ¬ (6749).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1125 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1122, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 (hp : ¬ (6755).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1126 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨11, 1115, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 (hp : ¬ (6761).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1127 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6761) hp
private theorem exists_1128 (hp : ¬ (6767).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1128 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 (hp : ¬ (6773).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1129 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 (hp : ¬ (6779).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1130 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6779) hp
private theorem exists_1131 (hp : ¬ (6785).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1131 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1130, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 (hp : ¬ (6791).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1132 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6791) hp
private theorem exists_1133 (hp : ¬ (6797).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1133 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1132, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 (hp : ¬ (6803).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1134 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6803) hp
private theorem exists_1135 (hp : ¬ (6809).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1135 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1132, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 (hp : ¬ (6815).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1136 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 1130, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 (hp : ¬ (6821).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1137 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1132, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 (hp : ¬ (6827).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1138 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6827) hp
private theorem exists_1139 (hp : ¬ (6833).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1139 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6833) hp
private theorem exists_1140 (hp : ¬ (6839).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1140 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 (hp : ¬ (6845).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1141 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1140, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 (hp : ¬ (6851).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1142 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1140, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 (hp : ¬ (6857).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1143 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6857) hp
private theorem exists_1144 (hp : ¬ (6863).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1144 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6863) hp
private theorem exists_1145 (hp : ¬ (6869).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1145 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6869) hp
private theorem exists_1146 (hp : ¬ (6875).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1146 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1145, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 (hp : ¬ (6881).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1147 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1145, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 (hp : ¬ (6887).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1148 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1147, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 (hp : ¬ (6893).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1149 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1147, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 (hp : ¬ (6899).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1150 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6899) hp
private theorem exists_1151 (hp : ¬ (6905).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1151 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 1145, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 (hp : ¬ (6911).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1152 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6911) hp
private theorem exists_1153 (hp : ¬ (6917).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1153 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6917) hp
private theorem exists_1154 (hp : ¬ (6923).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1154 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 (hp : ¬ (6929).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1155 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨10, 1145, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 (hp : ¬ (6935).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1156 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 (hp : ¬ (6941).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1157 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 (hp : ¬ (6947).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1158 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6947) hp
private theorem exists_1159 (hp : ¬ (6953).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1159 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1158, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 (hp : ¬ (6959).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1160 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6959) hp
private theorem exists_1161 (hp : ¬ (6965).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1161 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1160, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 (hp : ¬ (6971).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1162 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6971) hp
private theorem exists_1163 (hp : ¬ (6977).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1163 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6977) hp
private theorem exists_1164 (hp : ¬ (6983).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1164 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6983) hp
private theorem exists_1165 (hp : ¬ (6989).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1165 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1160, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 (hp : ¬ (6995).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1166 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1165, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 (hp : ¬ (7001).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1167 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7001) hp
private theorem exists_1168 (hp : ¬ (7007).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1168 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1166, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 (hp : ¬ (7013).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1169 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7013) hp
private theorem exists_1170 (hp : ¬ (7019).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1170 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7019) hp
private theorem exists_1171 (hp : ¬ (7025).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1171 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1166, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 (hp : ¬ (7031).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1172 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 (hp : ¬ (7037).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1173 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 (hp : ¬ (7043).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1174 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7043) hp
private theorem exists_1175 (hp : ¬ (7049).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1175 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 (hp : ¬ (7055).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1176 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 (hp : ¬ (7061).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1177 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1176, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 (hp : ¬ (7067).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1178 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1176, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 (hp : ¬ (7073).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1179 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1178, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 (hp : ¬ (7079).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1180 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7079) hp
private theorem exists_1181 (hp : ¬ (7085).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1181 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1178, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 (hp : ¬ (7091).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1182 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 1176, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 (hp : ¬ (7097).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1183 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1178, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 (hp : ¬ (7103).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1184 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7103) hp
private theorem exists_1185 (hp : ¬ (7109).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1185 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7109) hp
private theorem exists_1186 (hp : ¬ (7115).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1186 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨10, 1176, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 (hp : ¬ (7121).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1187 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7121) hp
private theorem exists_1188 (hp : ¬ (7127).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1188 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7127) hp
private theorem exists_1189 (hp : ¬ (7133).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1189 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1188, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 (hp : ¬ (7139).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1190 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1188, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 (hp : ¬ (7145).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1191 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1188, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 (hp : ¬ (7151).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1192 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7151) hp
private theorem exists_1193 (hp : ¬ (7157).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1193 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1188, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 (hp : ¬ (7163).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1194 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 (hp : ¬ (7169).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1195 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 (hp : ¬ (7175).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1196 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 (hp : ¬ (7181).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1197 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1196, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 (hp : ¬ (7187).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1198 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7187) hp
private theorem exists_1199 (hp : ¬ (7193).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1199 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7193) hp
private theorem exists_1200 (hp : ¬ (7199).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1200 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨7, 1193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 (hp : ¬ (7205).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1201 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1196, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 (hp : ¬ (7211).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1202 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7211) hp
private theorem exists_1203 (hp : ¬ (7217).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1203 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1202, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 (hp : ¬ (7223).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1204 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1203, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 (hp : ¬ (7229).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1205 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7229) hp
private theorem exists_1206 (hp : ¬ (7235).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1206 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1203, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 (hp : ¬ (7241).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1207 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1206, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 (hp : ¬ (7247).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1208 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7247) hp
private theorem exists_1209 (hp : ¬ (7253).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1209 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7253) hp
private theorem exists_1210 (hp : ¬ (7259).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1210 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1207, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 (hp : ¬ (7265).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1211 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1206, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 (hp : ¬ (7271).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1212 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1207, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 (hp : ¬ (7277).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1213 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 1207, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 (hp : ¬ (7283).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1214 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7283) hp
private theorem exists_1215 (hp : ¬ (7289).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1215 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨12, 1203, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 (hp : ¬ (7295).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1216 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨10, 1206, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 (hp : ¬ (7301).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1217 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1216, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 (hp : ¬ (7307).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1218 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7307) hp
private theorem exists_1219 (hp : ¬ (7313).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1219 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1218, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 (hp : ¬ (7319).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1220 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1218, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 (hp : ¬ (7325).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1221 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1220, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 (hp : ¬ (7331).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1222 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7331) hp
private theorem exists_1223 (hp : ¬ (7337).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1223 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1222, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 (hp : ¬ (7343).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1224 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1222, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 (hp : ¬ (7349).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1225 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7349) hp
private theorem exists_1226 (hp : ¬ (7355).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1226 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1225, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 (hp : ¬ (7361).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1227 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1225, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 (hp : ¬ (7367).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1228 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1225, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 (hp : ¬ (7373).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1229 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1228, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 (hp : ¬ (7379).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1230 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1228, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 (hp : ¬ (7385).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1231 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1228, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 (hp : ¬ (7391).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1232 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨7, 1225, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 (hp : ¬ (7397).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1233 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1232, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 (hp : ¬ (7403).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1234 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1232, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1085_1109 (k : ℕ) (hlo : 1085 ≤ k) (hhi : k ≤ 1109) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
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
  · exact exists_1109 h0
private theorem block_1110_1134 (k : ℕ) (hlo : 1110 ≤ k) (hhi : k ≤ 1134) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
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
  · exact exists_1134 h0
private theorem block_1135_1159 (k : ℕ) (hlo : 1135 ≤ k) (hhi : k ≤ 1159) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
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
  · exact exists_1159 h0
private theorem block_1160_1184 (k : ℕ) (hlo : 1160 ≤ k) (hhi : k ≤ 1184) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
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
  · exact exists_1184 h0
private theorem block_1185_1209 (k : ℕ) (hlo : 1185 ≤ k) (hhi : k ≤ 1209) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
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
  · exact exists_1209 h0
private theorem block_1210_1234 (k : ℕ) (hlo : 1210 ≤ k) (hhi : k ≤ 1234) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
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
  · exact exists_1234 h0

private theorem of_range (k : ℕ) (hlo : 1085 ≤ k) (hN : k ≤ 1234) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  rcases Nat.lt_or_ge k 1110 with h1110 | h1110
  · exact block_1085_1109 k hlo (Nat.lt_succ_iff.mp h1110) h0
  rcases Nat.lt_or_ge k 1135 with h1135 | h1135
  · exact block_1110_1134 k h1110 (Nat.lt_succ_iff.mp h1135) h0
  rcases Nat.lt_or_ge k 1160 with h1160 | h1160
  · exact block_1135_1159 k h1135 (Nat.lt_succ_iff.mp h1160) h0
  rcases Nat.lt_or_ge k 1185 with h1185 | h1185
  · exact block_1160_1184 k h1160 (Nat.lt_succ_iff.mp h1185) h0
  rcases Nat.lt_or_ge k 1210 with h1210 | h1210
  · exact block_1185_1209 k h1185 (Nat.lt_succ_iff.mp h1210) h0
  exact block_1210_1234 k h1210 hN h0

def H1 : Prop := ∀ k : ℕ, 1084 < k → k ≤ 1234 → ¬ (6 * k - 1).Prime → ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime

def H2 : Prop := ∀ k : ℕ, 1234 < k → ¬ (6 * k - 1).Prime → ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 1085 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 1234
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
