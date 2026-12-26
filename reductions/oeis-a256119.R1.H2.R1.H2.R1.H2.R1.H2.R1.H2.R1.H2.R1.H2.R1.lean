import OMAReductions.R_oeis_a256119_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a256119.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1220 (cases in [1071, 1220]). -/

namespace OMA.R_oeis_a256119_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1071 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1071 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨461, Or.inr ⟨by norm_num, by decide⟩, -20, by norm_num⟩
private theorem exists_1072 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1072 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨521, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_1073 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1073 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨197, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1074 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1074 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨47, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1075 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1075 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨199, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1076 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1076 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨271, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1077 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1077 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨127, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1078 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1078 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨733, Or.inr ⟨by norm_num, by decide⟩, -15, by norm_num⟩
private theorem exists_1079 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1079 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨857, Or.inr ⟨by norm_num, by decide⟩, -12, by norm_num⟩
private theorem exists_1080 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1080 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨53, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1081 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1081 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨131, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1082 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1082 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨277, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1083 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1083 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨641, Or.inr ⟨by norm_num, by decide⟩, -17, by norm_num⟩
private theorem exists_1084 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1084 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨347, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1085 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1085 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨643, Or.inr ⟨by norm_num, by decide⟩, -17, by norm_num⟩
private theorem exists_1086 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1086 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨59, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1087 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1087 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨137, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1088 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1088 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨61, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1089 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1089 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨139, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1090 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1090 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨353, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1091 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1091 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨419, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1092 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1092 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨541, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_1093 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1093 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨421, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1094 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1094 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨67, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1095 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1095 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨653, Or.inr ⟨by norm_num, by decide⟩, -17, by norm_num⟩
private theorem exists_1096 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1096 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨359, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1097 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1097 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨487, Or.inr ⟨by norm_num, by decide⟩, -20, by norm_num⟩
private theorem exists_1098 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1098 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨71, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1099 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1099 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨149, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1100 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1100 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨73, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1101 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1101 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨151, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1102 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1102 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨607, Or.inr ⟨by norm_num, by decide⟩, -18, by norm_num⟩
private theorem exists_1103 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1103 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨227, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1104 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1104 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨367, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1105 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1105 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨229, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1106 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1106 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨79, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1107 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1107 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨0, Or.inl rfl, -27, by norm_num⟩
private theorem exists_1108 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1108 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨557, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_1109 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1109 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨233, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1110 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1110 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨3, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1111 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1111 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨439, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1112 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1112 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨5, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1113 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1113 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨163, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1114 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1114 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨7, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1115 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1115 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨239, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1116 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1116 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨89, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1117 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1117 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨167, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1118 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1118 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨11, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1119 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1119 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨509, Or.inr ⟨by norm_num, by decide⟩, -20, by norm_num⟩
private theorem exists_1120 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1120 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨13, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1121 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1121 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨449, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1122 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1122 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨317, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1123 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1123 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨173, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1124 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1124 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨17, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1125 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1125 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨683, Or.inr ⟨by norm_num, by decide⟩, -17, by norm_num⟩
private theorem exists_1126 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1126 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨19, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1127 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1127 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨251, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1128 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1128 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨101, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1129 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1129 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨179, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1130 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1130 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨23, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1131 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1131 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨181, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1132 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1132 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨787, Or.inr ⟨by norm_num, by decide⟩, -15, by norm_num⟩
private theorem exists_1133 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1133 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨257, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1134 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1134 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨107, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1135 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1135 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨463, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1136 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1136 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨29, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1137 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1137 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨877, Or.inr ⟨by norm_num, by decide⟩, -13, by norm_num⟩
private theorem exists_1138 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1138 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨31, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1139 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1139 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨263, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1140 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1140 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨113, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1141 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1141 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨191, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1142 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1142 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨337, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1143 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1143 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨193, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1144 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1144 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨37, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1145 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1145 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨269, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1146 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1146 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨409, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1147 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1147 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨197, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1148 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1148 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨41, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1149 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1149 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨199, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1150 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1150 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨43, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1151 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1151 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨479, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1152 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1152 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨347, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1153 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1153 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨277, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1154 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1154 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨47, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1155 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1155 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1129, Or.inr ⟨by norm_num, by decide⟩, -4, by norm_num⟩
private theorem exists_1156 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1156 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨419, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1157 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1157 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨281, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1158 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1158 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨131, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1159 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1159 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨283, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1160 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1160 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨53, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1161 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1161 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨211, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1162 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1162 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨0, Or.inl rfl, 28, by norm_num⟩
private theorem exists_1163 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1163 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨491, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1164 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1164 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨137, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1165 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1165 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨773, Or.inr ⟨by norm_num, by decide⟩, -16, by norm_num⟩
private theorem exists_1166 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1166 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨59, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1167 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1167 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨557, Or.inr ⟨by norm_num, by decide⟩, -20, by norm_num⟩
private theorem exists_1168 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1168 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨61, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1169 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1169 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨293, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1170 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1170 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨433, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1171 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1171 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨499, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1172 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1172 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨367, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1173 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1173 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨223, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1174 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1174 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨67, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1175 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1175 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨503, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1176 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1176 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨149, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1177 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1177 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨227, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1178 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1178 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨71, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1179 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1179 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨229, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1180 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1180 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨73, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1181 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1181 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨509, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1182 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1182 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨631, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_1183 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1183 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨233, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1184 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1184 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨157, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1185 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1185 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨743, Or.inr ⟨by norm_num, by decide⟩, -17, by norm_num⟩
private theorem exists_1186 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1186 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨79, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1187 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1187 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨311, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1188 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1188 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨383, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1189 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1189 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨239, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1190 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1190 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨0, Or.inl rfl, -28, by norm_num⟩
private theorem exists_1191 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1191 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨241, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1192 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1192 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨641, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_1193 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1193 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨3, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1194 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1194 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨167, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1195 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1195 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨5, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1196 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1196 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨89, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1197 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1197 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨7, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1198 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1198 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨461, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1199 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1199 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨757, Or.inr ⟨by norm_num, by decide⟩, -17, by norm_num⟩
private theorem exists_1200 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1200 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨173, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1201 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1201 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨11, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1202 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1202 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨397, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1203 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1203 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨13, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1204 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1204 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨97, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1205 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1205 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨983, Or.inr ⟨by norm_num, by decide⟩, -12, by norm_num⟩
private theorem exists_1206 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1206 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨179, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1207 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1207 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨17, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1208 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1208 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨101, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1209 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1209 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨19, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1210 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1210 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨103, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1211 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1211 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨601, Or.inr ⟨by norm_num, by decide⟩, -20, by norm_num⟩
private theorem exists_1212 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1212 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨661, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_1213 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1213 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨23, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1214 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1214 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨107, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1215 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1215 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨773, Or.inr ⟨by norm_num, by decide⟩, -17, by norm_num⟩
private theorem exists_1216 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1216 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨109, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1217 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1217 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨607, Or.inr ⟨by norm_num, by decide⟩, -20, by norm_num⟩
private theorem exists_1218 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1218 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨191, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1219 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1219 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨29, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1220 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1220 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨113, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩

private theorem block_1071_1095 (n : ℕ) (hlo : 1071 ≤ n) (hhi : n ≤ 1095) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_1071
  · exact exists_1072
  · exact exists_1073
  · exact exists_1074
  · exact exists_1075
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
private theorem block_1096_1120 (n : ℕ) (hlo : 1096 ≤ n) (hhi : n ≤ 1120) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_1096
  · exact exists_1097
  · exact exists_1098
  · exact exists_1099
  · exact exists_1100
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
private theorem block_1121_1145 (n : ℕ) (hlo : 1121 ≤ n) (hhi : n ≤ 1145) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_1121
  · exact exists_1122
  · exact exists_1123
  · exact exists_1124
  · exact exists_1125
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
private theorem block_1146_1170 (n : ℕ) (hlo : 1146 ≤ n) (hhi : n ≤ 1170) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150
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
private theorem block_1171_1195 (n : ℕ) (hlo : 1171 ≤ n) (hhi : n ≤ 1195) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_1171
  · exact exists_1172
  · exact exists_1173
  · exact exists_1174
  · exact exists_1175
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
private theorem block_1196_1220 (n : ℕ) (hlo : 1196 ≤ n) (hhi : n ≤ 1220) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_1196
  · exact exists_1197
  · exact exists_1198
  · exact exists_1199
  · exact exists_1200
  · exact exists_1201
  · exact exists_1202
  · exact exists_1203
  · exact exists_1204
  · exact exists_1205
  · exact exists_1206
  · exact exists_1207
  · exact exists_1208
  · exact exists_1209
  · exact exists_1210
  · exact exists_1211
  · exact exists_1212
  · exact exists_1213
  · exact exists_1214
  · exact exists_1215
  · exact exists_1216
  · exact exists_1217
  · exact exists_1218
  · exact exists_1219
  · exact exists_1220

private theorem of_range (n : ℕ) (hlo : 1071 ≤ n) (hN : n ≤ 1220) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  rcases Nat.lt_or_ge n 1096 with h1096 | h1096
  · exact block_1071_1095 n hlo (Nat.lt_succ_iff.mp h1096)
  rcases Nat.lt_or_ge n 1121 with h1121 | h1121
  · exact block_1096_1120 n h1096 (Nat.lt_succ_iff.mp h1121)
  rcases Nat.lt_or_ge n 1146 with h1146 | h1146
  · exact block_1121_1145 n h1121 (Nat.lt_succ_iff.mp h1146)
  rcases Nat.lt_or_ge n 1171 with h1171 | h1171
  · exact block_1146_1170 n h1146 (Nat.lt_succ_iff.mp h1171)
  rcases Nat.lt_or_ge n 1196 with h1196 | h1196
  · exact block_1171_1195 n h1171 (Nat.lt_succ_iff.mp h1196)
  exact block_1196_1220 n h1196 hN

def H1 : Prop := ∀ n : ℕ, 1070 < n → n ≤ 1220 → ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1)

def H2 : Prop := ∀ n : ℕ, 1220 < n → ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1071 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a256119_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1220
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a256119_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
