import OMAReductions.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275001.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1200 (cases in [1051, 1200]). -/

namespace OMA.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1051 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1051 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 5, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1052 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1052 :=
  ⟨6, by norm_num, ![2, 2, 3, 5, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1053 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1053 :=
  ⟨5, by norm_num, ![3, 3, 5, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1054 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1054 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1055 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1055 :=
  ⟨7, by norm_num, ![3, 3, 3, 3, 3, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1056 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1056 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 5, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1057 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1057 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1058 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1058 :=
  ⟨2, by norm_num, ![23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1059 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1059 :=
  ⟨3, by norm_num, ![7, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1060 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1060 :=
  ⟨4, by norm_num, ![5, 5, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1061 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1061 :=
  ⟨5, by norm_num, ![5, 5, 5, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1062 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1062 :=
  ⟨3, by norm_num, ![2, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1063 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1063 :=
  ⟨4, by norm_num, ![2, 7, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1064 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1064 :=
  ⟨5, by norm_num, ![2, 5, 5, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1065 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1065 :=
  ⟨6, by norm_num, ![2, 5, 5, 5, 5, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1066 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1066 :=
  ⟨4, by norm_num, ![2, 2, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1067 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1067 :=
  ⟨3, by norm_num, ![3, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1068 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1068 :=
  ⟨4, by norm_num, ![3, 7, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1069 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1069 :=
  ⟨5, by norm_num, ![3, 5, 5, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1070 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1070 :=
  ⟨5, by norm_num, ![2, 2, 2, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1071 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1071 :=
  ⟨4, by norm_num, ![2, 3, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1072 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1072 :=
  ⟨5, by norm_num, ![2, 3, 7, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1073 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1073 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1074 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1074 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1075 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1075 :=
  ⟨5, by norm_num, ![2, 2, 3, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1076 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1076 :=
  ⟨4, by norm_num, ![3, 3, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1077 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1077 :=
  ⟨5, by norm_num, ![3, 3, 7, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1078 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1078 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1079 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1079 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1080 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1080 :=
  ⟨5, by norm_num, ![2, 3, 3, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1081 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1081 :=
  ⟨6, by norm_num, ![2, 3, 3, 7, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1082 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1082 :=
  ⟨2, by norm_num, ![11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1083 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1083 :=
  ⟨3, by norm_num, ![5, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1084 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1084 :=
  ⟨4, by norm_num, ![5, 7, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1085 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1085 :=
  ⟨5, by norm_num, ![3, 3, 3, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1086 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1086 :=
  ⟨3, by norm_num, ![2, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1087 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1087 :=
  ⟨4, by norm_num, ![2, 5, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1088 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1088 :=
  ⟨5, by norm_num, ![2, 5, 7, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1089 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1089 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1090 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1090 :=
  ⟨4, by norm_num, ![2, 2, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1091 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1091 :=
  ⟨3, by norm_num, ![3, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1092 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1092 :=
  ⟨4, by norm_num, ![3, 5, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1093 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1093 :=
  ⟨5, by norm_num, ![3, 5, 7, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1094 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1094 :=
  ⟨5, by norm_num, ![2, 2, 2, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1095 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1095 :=
  ⟨4, by norm_num, ![2, 3, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1096 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1096 :=
  ⟨5, by norm_num, ![2, 3, 5, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1097 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1097 :=
  ⟨6, by norm_num, ![2, 3, 5, 7, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1098 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1098 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1099 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1099 :=
  ⟨5, by norm_num, ![2, 2, 3, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1100 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1100 :=
  ⟨4, by norm_num, ![3, 3, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1101 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1101 :=
  ⟨5, by norm_num, ![3, 3, 5, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1102 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1102 :=
  ⟨6, by norm_num, ![3, 3, 5, 7, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1103 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1103 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1104 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1104 :=
  ⟨5, by norm_num, ![2, 3, 3, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1105 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1105 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1106 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1106 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 7, 7, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1107 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1107 :=
  ⟨3, by norm_num, ![5, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1108 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1108 :=
  ⟨4, by norm_num, ![5, 5, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1109 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1109 :=
  ⟨5, by norm_num, ![3, 3, 3, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1110 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1110 :=
  ⟨6, by norm_num, ![3, 3, 3, 5, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1111 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1111 :=
  ⟨4, by norm_num, ![2, 5, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1112 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1112 :=
  ⟨5, by norm_num, ![2, 5, 5, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1113 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1113 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1114 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1114 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 5, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1115 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1115 :=
  ⟨5, by norm_num, ![2, 2, 5, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1116 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1116 :=
  ⟨4, by norm_num, ![3, 5, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1117 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1117 :=
  ⟨5, by norm_num, ![3, 5, 5, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1118 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1118 :=
  ⟨6, by norm_num, ![3, 3, 3, 3, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1119 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1119 :=
  ⟨6, by norm_num, ![2, 2, 2, 5, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1120 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1120 :=
  ⟨5, by norm_num, ![2, 3, 5, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1121 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1121 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1122 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1122 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 3, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1123 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1123 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 5, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1124 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1124 :=
  ⟨6, by norm_num, ![2, 2, 3, 5, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1125 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1125 :=
  ⟨5, by norm_num, ![3, 3, 5, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1126 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1126 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1127 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1127 :=
  ⟨7, by norm_num, ![3, 3, 3, 3, 3, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1128 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1128 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 5, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1129 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1129 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1130 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1130 :=
  ⟨2, by norm_num, ![13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1131 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1131 :=
  ⟨3, by norm_num, ![7, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1132 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1132 :=
  ⟨4, by norm_num, ![5, 5, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1133 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1133 :=
  ⟨5, by norm_num, ![5, 5, 5, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1134 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1134 :=
  ⟨3, by norm_num, ![2, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1135 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1135 :=
  ⟨4, by norm_num, ![2, 7, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1136 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1136 :=
  ⟨5, by norm_num, ![2, 5, 5, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1137 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1137 :=
  ⟨6, by norm_num, ![2, 5, 5, 5, 23, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1138 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1138 :=
  ⟨4, by norm_num, ![2, 2, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1139 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1139 :=
  ⟨3, by norm_num, ![3, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1140 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1140 :=
  ⟨4, by norm_num, ![3, 7, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1141 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1141 :=
  ⟨5, by norm_num, ![3, 5, 5, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1142 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1142 :=
  ⟨5, by norm_num, ![2, 2, 2, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1143 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1143 :=
  ⟨4, by norm_num, ![2, 3, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1144 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1144 :=
  ⟨5, by norm_num, ![2, 3, 7, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1145 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1145 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1146 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1146 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1147 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1147 :=
  ⟨5, by norm_num, ![2, 2, 3, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1148 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1148 :=
  ⟨4, by norm_num, ![3, 3, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1149 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1149 :=
  ⟨5, by norm_num, ![3, 3, 7, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1150 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1150 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1151 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1151 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1152 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1152 :=
  ⟨5, by norm_num, ![2, 3, 3, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1153 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1153 :=
  ⟨6, by norm_num, ![2, 3, 3, 7, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1154 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1154 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 5, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1155 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1155 :=
  ⟨3, by norm_num, ![5, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1156 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1156 :=
  ⟨4, by norm_num, ![5, 7, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1157 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1157 :=
  ⟨5, by norm_num, ![3, 3, 3, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1158 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1158 :=
  ⟨6, by norm_num, ![3, 3, 3, 7, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1159 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1159 :=
  ⟨4, by norm_num, ![2, 5, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1160 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1160 :=
  ⟨5, by norm_num, ![2, 5, 7, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1161 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1161 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1162 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1162 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 7, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1163 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1163 :=
  ⟨5, by norm_num, ![2, 2, 5, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1164 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1164 :=
  ⟨4, by norm_num, ![3, 5, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1165 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1165 :=
  ⟨5, by norm_num, ![3, 5, 7, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1166 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1166 :=
  ⟨6, by norm_num, ![3, 3, 3, 3, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1167 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1167 :=
  ⟨6, by norm_num, ![2, 2, 2, 5, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1168 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1168 :=
  ⟨5, by norm_num, ![2, 3, 5, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1169 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1169 :=
  ⟨6, by norm_num, ![2, 3, 5, 7, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1170 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1170 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 3, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1171 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1171 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 5, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1172 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1172 :=
  ⟨6, by norm_num, ![2, 2, 3, 5, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1173 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1173 :=
  ⟨5, by norm_num, ![3, 3, 5, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1174 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1174 :=
  ⟨6, by norm_num, ![3, 3, 5, 7, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1175 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1175 :=
  ⟨7, by norm_num, ![3, 3, 3, 3, 3, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1176 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1176 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 5, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1177 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1177 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1178 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1178 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 7, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1179 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1179 :=
  ⟨3, by norm_num, ![7, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1180 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1180 :=
  ⟨4, by norm_num, ![5, 5, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1181 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1181 :=
  ⟨5, by norm_num, ![5, 5, 7, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1182 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1182 :=
  ⟨6, by norm_num, ![3, 3, 3, 5, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1183 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1183 :=
  ⟨4, by norm_num, ![2, 7, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1184 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1184 :=
  ⟨5, by norm_num, ![2, 5, 5, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1185 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1185 :=
  ⟨6, by norm_num, ![2, 5, 5, 7, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1186 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1186 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 5, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1187 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1187 :=
  ⟨5, by norm_num, ![2, 2, 7, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1188 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1188 :=
  ⟨4, by norm_num, ![3, 7, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1189 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1189 :=
  ⟨5, by norm_num, ![3, 5, 5, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1190 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1190 :=
  ⟨6, by norm_num, ![3, 5, 5, 7, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1191 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1191 :=
  ⟨6, by norm_num, ![2, 2, 2, 7, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1192 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1192 :=
  ⟨5, by norm_num, ![2, 3, 7, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1193 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1193 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1194 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1194 :=
  ⟨7, by norm_num, ![2, 3, 5, 5, 7, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1195 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1195 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 7, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1196 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1196 :=
  ⟨6, by norm_num, ![2, 2, 3, 7, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1197 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1197 :=
  ⟨5, by norm_num, ![3, 3, 7, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1198 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1198 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1199 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1199 :=
  ⟨7, by norm_num, ![3, 3, 5, 5, 7, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1200 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1200 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 7, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩

private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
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
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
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
private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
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
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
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
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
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
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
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

private theorem of_range (n : ℕ) (hlo : 1051 ≤ n) (hN : n ≤ 1200) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n hlo (Nat.lt_succ_iff.mp h1076)
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact block_1076_1100 n h1076 (Nat.lt_succ_iff.mp h1101)
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n h1101 (Nat.lt_succ_iff.mp h1126)
  rcases Nat.lt_or_ge n 1151 with h1151 | h1151
  · exact block_1126_1150 n h1126 (Nat.lt_succ_iff.mp h1151)
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n h1151 (Nat.lt_succ_iff.mp h1176)
  exact block_1176_1200 n h1176 hN

def H1 : Prop := ∀ n : ℕ, 1050 < n → n ≤ 1200 → ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 1200 < n → ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1051 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1200
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
