import OMAReductions.R_oeis_a303393_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a303393.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1200 (cases in [1051, 1200]). -/

namespace OMA.R_oeis_a303393_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a303393

private theorem exists_1051 (_h5 : ¬ 5 ∣ 4 * 1051 + 1) :
    ∃ i j m : ℕ, 1051 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1052 (_h5 : ¬ 5 ∣ 4 * 1052 + 1) :
    ∃ i j m : ℕ, 1052 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1050, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨40, 51, by norm_num⟩
private theorem exists_1053 (_h5 : ¬ 5 ∣ 4 * 1053 + 1) :
    ∃ i j m : ℕ, 1053 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1051, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨19, 62, by norm_num⟩
private theorem exists_1054 (_h5 : ¬ 5 ∣ 4 * 1054 + 1) :
    ∃ i j m : ℕ, 1054 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 1028, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 63, by norm_num⟩
private theorem exists_1055 (_h5 : ¬ 5 ∣ 4 * 1055 + 1) :
    ∃ i j m : ℕ, 1055 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 4, 429, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨6, 41, by norm_num⟩
private theorem exists_1056 (_h5 : ¬ 5 ∣ 4 * 1056 + 1) :
    ∃ i j m : ℕ, 1056 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1057 (_h5 : ¬ 5 ∣ 4 * 1057 + 1) :
    ∃ i j m : ℕ, 1057 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1051, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨19, 62, by norm_num⟩
private theorem exists_1058 (_h5 : ¬ 5 ∣ 4 * 1058 + 1) :
    ∃ i j m : ℕ, 1058 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1056, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨0, 65, by norm_num⟩
private theorem exists_1059 (_h5 : ¬ 5 ∣ 4 * 1059 + 1) :
    ∃ i j m : ℕ, 1059 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1057, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 65, by norm_num⟩
private theorem exists_1060 (_h5 : ¬ 5 ∣ 4 * 1060 + 1) :
    ∃ i j m : ℕ, 1060 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1054, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨11, 64, by norm_num⟩
private theorem exists_1061 (_h5 : ¬ 5 ∣ 4 * 1061 + 1) :
    ∃ i j m : ℕ, 1061 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1062 (_h5 : ¬ 5 ∣ 4 * 1062 + 1) :
    ∃ i j m : ℕ, 1062 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1060, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 65, by norm_num⟩
private theorem exists_1063 (_h5 : ¬ 5 ∣ 4 * 1063 + 1) :
    ∃ i j m : ℕ, 1063 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1057, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 65, by norm_num⟩
private theorem exists_1064 (_h5 : ¬ 5 ∣ 4 * 1064 + 1) :
    ∃ i j m : ℕ, 1064 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 1038, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨43, 48, by norm_num⟩
private theorem exists_1065 (_h5 : ¬ 5 ∣ 4 * 1065 + 1) :
    ∃ i j m : ℕ, 1065 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1063, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨38, 53, by norm_num⟩
private theorem exists_1066 (_h5 : ¬ 5 ∣ 4 * 1066 + 1) :
    ∃ i j m : ℕ, 1066 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1067 (_h5 : ¬ 5 ∣ 4 * 1067 + 1) :
    ∃ i j m : ℕ, 1067 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1065, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨6, 65, by norm_num⟩
private theorem exists_1068 (_h5 : ¬ 5 ∣ 4 * 1068 + 1) :
    ∃ i j m : ℕ, 1068 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1066, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 64, by norm_num⟩
private theorem exists_1069 (_h5 : ¬ 5 ∣ 4 * 1069 + 1) :
    ∃ i j m : ℕ, 1069 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1063, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨38, 53, by norm_num⟩
private theorem exists_1070 (_h5 : ¬ 5 ∣ 4 * 1070 + 1) :
    ∃ i j m : ℕ, 1070 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1068, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨32, 57, by norm_num⟩
private theorem exists_1071 (_h5 : ¬ 5 ∣ 4 * 1071 + 1) :
    ∃ i j m : ℕ, 1071 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1072 (_h5 : ¬ 5 ∣ 4 * 1072 + 1) :
    ∃ i j m : ℕ, 1072 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1066, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 64, by norm_num⟩
private theorem exists_1073 (_h5 : ¬ 5 ∣ 4 * 1073 + 1) :
    ∃ i j m : ℕ, 1073 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1071, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨21, 62, by norm_num⟩
private theorem exists_1074 (_h5 : ¬ 5 ∣ 4 * 1074 + 1) :
    ∃ i j m : ℕ, 1074 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1072, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 65, by norm_num⟩
private theorem exists_1075 (_h5 : ¬ 5 ∣ 4 * 1075 + 1) :
    ∃ i j m : ℕ, 1075 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1073, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 63, by norm_num⟩
private theorem exists_1076 (_h5 : ¬ 5 ∣ 4 * 1076 + 1) :
    ∃ i j m : ℕ, 1076 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1077 (_h5 : ¬ 5 ∣ 4 * 1077 + 1) :
    ∃ i j m : ℕ, 1077 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1071, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨21, 62, by norm_num⟩
private theorem exists_1078 (_h5 : ¬ 5 ∣ 4 * 1078 + 1) :
    ∃ i j m : ℕ, 1078 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1072, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 65, by norm_num⟩
private theorem exists_1079 (_h5 : ¬ 5 ∣ 4 * 1079 + 1) :
    ∃ i j m : ℕ, 1079 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1073, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 63, by norm_num⟩
private theorem exists_1080 (_h5 : ¬ 5 ∣ 4 * 1080 + 1) :
    ∃ i j m : ℕ, 1080 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1074, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨24, 61, by norm_num⟩
private theorem exists_1081 (_h5 : ¬ 5 ∣ 4 * 1081 + 1) :
    ∃ i j m : ℕ, 1081 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1082 (_h5 : ¬ 5 ∣ 4 * 1082 + 1) :
    ∃ i j m : ℕ, 1082 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1080, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨15, 64, by norm_num⟩
private theorem exists_1083 (_h5 : ¬ 5 ∣ 4 * 1083 + 1) :
    ∃ i j m : ℕ, 1083 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1081, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨10, 65, by norm_num⟩
private theorem exists_1084 (_h5 : ¬ 5 ∣ 4 * 1084 + 1) :
    ∃ i j m : ℕ, 1084 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1082, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨27, 60, by norm_num⟩
private theorem exists_1085 (_h5 : ¬ 5 ∣ 4 * 1085 + 1) :
    ∃ i j m : ℕ, 1085 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨1, 3, 955, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨10, 61, by norm_num⟩
private theorem exists_1086 (_h5 : ¬ 5 ∣ 4 * 1086 + 1) :
    ∃ i j m : ℕ, 1086 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1087 (_h5 : ¬ 5 ∣ 4 * 1087 + 1) :
    ∃ i j m : ℕ, 1087 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1081, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨10, 65, by norm_num⟩
private theorem exists_1088 (_h5 : ¬ 5 ∣ 4 * 1088 + 1) :
    ∃ i j m : ℕ, 1088 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1082, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨27, 60, by norm_num⟩
private theorem exists_1089 (_h5 : ¬ 5 ∣ 4 * 1089 + 1) :
    ∃ i j m : ℕ, 1089 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1087, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨43, 50, by norm_num⟩
private theorem exists_1090 (_h5 : ¬ 5 ∣ 4 * 1090 + 1) :
    ∃ i j m : ℕ, 1090 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1084, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨44, 49, by norm_num⟩
private theorem exists_1091 (_h5 : ¬ 5 ∣ 4 * 1091 + 1) :
    ∃ i j m : ℕ, 1091 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1092 (_h5 : ¬ 5 ∣ 4 * 1092 + 1) :
    ∃ i j m : ℕ, 1092 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1090, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨35, 56, by norm_num⟩
private theorem exists_1093 (_h5 : ¬ 5 ∣ 4 * 1093 + 1) :
    ∃ i j m : ℕ, 1093 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1091, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨3, 66, by norm_num⟩
private theorem exists_1094 (_h5 : ¬ 5 ∣ 4 * 1094 + 1) :
    ∃ i j m : ℕ, 1094 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1092, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 65, by norm_num⟩
private theorem exists_1095 (_h5 : ¬ 5 ∣ 4 * 1095 + 1) :
    ∃ i j m : ℕ, 1095 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1093, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨23, 62, by norm_num⟩
private theorem exists_1096 (_h5 : ¬ 5 ∣ 4 * 1096 + 1) :
    ∃ i j m : ℕ, 1096 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1097 (_h5 : ¬ 5 ∣ 4 * 1097 + 1) :
    ∃ i j m : ℕ, 1097 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1095, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 66, by norm_num⟩
private theorem exists_1098 (_h5 : ¬ 5 ∣ 4 * 1098 + 1) :
    ∃ i j m : ℕ, 1098 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1096, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 64, by norm_num⟩
private theorem exists_1099 (_h5 : ¬ 5 ∣ 4 * 1099 + 1) :
    ∃ i j m : ℕ, 1099 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1093, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨23, 62, by norm_num⟩
private theorem exists_1100 (_h5 : ¬ 5 ∣ 4 * 1100 + 1) :
    ∃ i j m : ℕ, 1100 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 1074, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨24, 61, by norm_num⟩
private theorem exists_1101 (_h5 : ¬ 5 ∣ 4 * 1101 + 1) :
    ∃ i j m : ℕ, 1101 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1102 (_h5 : ¬ 5 ∣ 4 * 1102 + 1) :
    ∃ i j m : ℕ, 1102 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1096, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 64, by norm_num⟩
private theorem exists_1103 (_h5 : ¬ 5 ∣ 4 * 1103 + 1) :
    ∃ i j m : ℕ, 1103 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1101, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 66, by norm_num⟩
private theorem exists_1104 (_h5 : ¬ 5 ∣ 4 * 1104 + 1) :
    ∃ i j m : ℕ, 1104 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1102, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨40, 53, by norm_num⟩
private theorem exists_1105 (_h5 : ¬ 5 ∣ 4 * 1105 + 1) :
    ∃ i j m : ℕ, 1105 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1099, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨26, 61, by norm_num⟩
private theorem exists_1106 (_h5 : ¬ 5 ∣ 4 * 1106 + 1) :
    ∃ i j m : ℕ, 1106 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1107 (_h5 : ¬ 5 ∣ 4 * 1107 + 1) :
    ∃ i j m : ℕ, 1107 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1105, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨14, 65, by norm_num⟩
private theorem exists_1108 (_h5 : ¬ 5 ∣ 4 * 1108 + 1) :
    ∃ i j m : ℕ, 1108 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1102, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨40, 53, by norm_num⟩
private theorem exists_1109 (_h5 : ¬ 5 ∣ 4 * 1109 + 1) :
    ∃ i j m : ℕ, 1109 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 4, 483, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 42, by norm_num⟩
private theorem exists_1110 (_h5 : ¬ 5 ∣ 4 * 1110 + 1) :
    ∃ i j m : ℕ, 1110 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 1084, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨44, 49, by norm_num⟩
private theorem exists_1111 (_h5 : ¬ 5 ∣ 4 * 1111 + 1) :
    ∃ i j m : ℕ, 1111 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1112 (_h5 : ¬ 5 ∣ 4 * 1112 + 1) :
    ∃ i j m : ℕ, 1112 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1110, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨29, 60, by norm_num⟩
private theorem exists_1113 (_h5 : ¬ 5 ∣ 4 * 1113 + 1) :
    ∃ i j m : ℕ, 1113 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 1087, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨43, 50, by norm_num⟩
private theorem exists_1114 (_h5 : ¬ 5 ∣ 4 * 1114 + 1) :
    ∃ i j m : ℕ, 1114 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨1, 2, 1084, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨44, 49, by norm_num⟩
private theorem exists_1115 (_h5 : ¬ 5 ∣ 4 * 1115 + 1) :
    ∃ i j m : ℕ, 1115 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1113, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 63, by norm_num⟩
private theorem exists_1116 (_h5 : ¬ 5 ∣ 4 * 1116 + 1) :
    ∃ i j m : ℕ, 1116 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1117 (_h5 : ¬ 5 ∣ 4 * 1117 + 1) :
    ∃ i j m : ℕ, 1117 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 1091, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨3, 66, by norm_num⟩
private theorem exists_1118 (_h5 : ¬ 5 ∣ 4 * 1118 + 1) :
    ∃ i j m : ℕ, 1118 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 1092, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 65, by norm_num⟩
private theorem exists_1119 (_h5 : ¬ 5 ∣ 4 * 1119 + 1) :
    ∃ i j m : ℕ, 1119 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1117, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨25, 62, by norm_num⟩
private theorem exists_1120 (_h5 : ¬ 5 ∣ 4 * 1120 + 1) :
    ∃ i j m : ℕ, 1120 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1114, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨19, 64, by norm_num⟩
private theorem exists_1121 (_h5 : ¬ 5 ∣ 4 * 1121 + 1) :
    ∃ i j m : ℕ, 1121 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1122 (_h5 : ¬ 5 ∣ 4 * 1122 + 1) :
    ∃ i j m : ℕ, 1122 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1120, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨16, 65, by norm_num⟩
private theorem exists_1123 (_h5 : ¬ 5 ∣ 4 * 1123 + 1) :
    ∃ i j m : ℕ, 1123 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1117, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨25, 62, by norm_num⟩
private theorem exists_1124 (_h5 : ¬ 5 ∣ 4 * 1124 + 1) :
    ∃ i j m : ℕ, 1124 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1122, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨0, 67, by norm_num⟩
private theorem exists_1125 (_h5 : ¬ 5 ∣ 4 * 1125 + 1) :
    ∃ i j m : ℕ, 1125 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1123, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 67, by norm_num⟩
private theorem exists_1126 (_h5 : ¬ 5 ∣ 4 * 1126 + 1) :
    ∃ i j m : ℕ, 1126 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1127 (_h5 : ¬ 5 ∣ 4 * 1127 + 1) :
    ∃ i j m : ℕ, 1127 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 1101, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 66, by norm_num⟩
private theorem exists_1128 (_h5 : ¬ 5 ∣ 4 * 1128 + 1) :
    ∃ i j m : ℕ, 1128 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1126, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 67, by norm_num⟩
private theorem exists_1129 (_h5 : ¬ 5 ∣ 4 * 1129 + 1) :
    ∃ i j m : ℕ, 1129 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1123, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 67, by norm_num⟩
private theorem exists_1130 (_h5 : ¬ 5 ∣ 4 * 1130 + 1) :
    ∃ i j m : ℕ, 1130 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1128, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨47, 48, by norm_num⟩
private theorem exists_1131 (_h5 : ¬ 5 ∣ 4 * 1131 + 1) :
    ∃ i j m : ℕ, 1131 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1132 (_h5 : ¬ 5 ∣ 4 * 1132 + 1) :
    ∃ i j m : ℕ, 1132 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1126, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 67, by norm_num⟩
private theorem exists_1133 (_h5 : ¬ 5 ∣ 4 * 1133 + 1) :
    ∃ i j m : ℕ, 1133 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1131, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨6, 67, by norm_num⟩
private theorem exists_1134 (_h5 : ¬ 5 ∣ 4 * 1134 + 1) :
    ∃ i j m : ℕ, 1134 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1128, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨47, 48, by norm_num⟩
private theorem exists_1135 (_h5 : ¬ 5 ∣ 4 * 1135 + 1) :
    ∃ i j m : ℕ, 1135 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1129, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨46, 49, by norm_num⟩
private theorem exists_1136 (_h5 : ¬ 5 ∣ 4 * 1136 + 1) :
    ∃ i j m : ℕ, 1136 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1137 (_h5 : ¬ 5 ∣ 4 * 1137 + 1) :
    ∃ i j m : ℕ, 1137 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1131, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨6, 67, by norm_num⟩
private theorem exists_1138 (_h5 : ¬ 5 ∣ 4 * 1138 + 1) :
    ∃ i j m : ℕ, 1138 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1136, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨24, 63, by norm_num⟩
private theorem exists_1139 (_h5 : ¬ 5 ∣ 4 * 1139 + 1) :
    ∃ i j m : ℕ, 1139 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1137, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 65, by norm_num⟩
private theorem exists_1140 (_h5 : ¬ 5 ∣ 4 * 1140 + 1) :
    ∃ i j m : ℕ, 1140 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1138, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 67, by norm_num⟩
private theorem exists_1141 (_h5 : ¬ 5 ∣ 4 * 1141 + 1) :
    ∃ i j m : ℕ, 1141 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1142 (_h5 : ¬ 5 ∣ 4 * 1142 + 1) :
    ∃ i j m : ℕ, 1142 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1140, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨31, 60, by norm_num⟩
private theorem exists_1143 (_h5 : ¬ 5 ∣ 4 * 1143 + 1) :
    ∃ i j m : ℕ, 1143 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1137, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 65, by norm_num⟩
private theorem exists_1144 (_h5 : ¬ 5 ∣ 4 * 1144 + 1) :
    ∃ i j m : ℕ, 1144 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1138, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 67, by norm_num⟩
private theorem exists_1145 (_h5 : ¬ 5 ∣ 4 * 1145 + 1) :
    ∃ i j m : ℕ, 1145 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1143, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨27, 62, by norm_num⟩
private theorem exists_1146 (_h5 : ¬ 5 ∣ 4 * 1146 + 1) :
    ∃ i j m : ℕ, 1146 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1147 (_h5 : ¬ 5 ∣ 4 * 1147 + 1) :
    ∃ i j m : ℕ, 1147 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1145, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨15, 66, by norm_num⟩
private theorem exists_1148 (_h5 : ¬ 5 ∣ 4 * 1148 + 1) :
    ∃ i j m : ℕ, 1148 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 1122, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨0, 67, by norm_num⟩
private theorem exists_1149 (_h5 : ¬ 5 ∣ 4 * 1149 + 1) :
    ∃ i j m : ℕ, 1149 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1147, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨10, 67, by norm_num⟩
private theorem exists_1150 (_h5 : ¬ 5 ∣ 4 * 1150 + 1) :
    ∃ i j m : ℕ, 1150 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 1024, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨1, 64, by norm_num⟩
private theorem exists_1151 (_h5 : ¬ 5 ∣ 4 * 1151 + 1) :
    ∃ i j m : ℕ, 1151 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1152 (_h5 : ¬ 5 ∣ 4 * 1152 + 1) :
    ∃ i j m : ℕ, 1152 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 1126, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 67, by norm_num⟩
private theorem exists_1153 (_h5 : ¬ 5 ∣ 4 * 1153 + 1) :
    ∃ i j m : ℕ, 1153 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1147, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨10, 67, by norm_num⟩
private theorem exists_1154 (_h5 : ¬ 5 ∣ 4 * 1154 + 1) :
    ∃ i j m : ℕ, 1154 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 1128, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨47, 48, by norm_num⟩
private theorem exists_1155 (_h5 : ¬ 5 ∣ 4 * 1155 + 1) :
    ∃ i j m : ℕ, 1155 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1149, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨41, 54, by norm_num⟩
private theorem exists_1156 (_h5 : ¬ 5 ∣ 4 * 1156 + 1) :
    ∃ i j m : ℕ, 1156 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1157 (_h5 : ¬ 5 ∣ 4 * 1157 + 1) :
    ∃ i j m : ℕ, 1157 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1155, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨30, 61, by norm_num⟩
private theorem exists_1158 (_h5 : ¬ 5 ∣ 4 * 1158 + 1) :
    ∃ i j m : ℕ, 1158 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1156, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨1, 68, by norm_num⟩
private theorem exists_1159 (_h5 : ¬ 5 ∣ 4 * 1159 + 1) :
    ∃ i j m : ℕ, 1159 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 1033, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 62, by norm_num⟩
private theorem exists_1160 (_h5 : ¬ 5 ∣ 4 * 1160 + 1) :
    ∃ i j m : ℕ, 1160 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1158, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨3, 68, by norm_num⟩
private theorem exists_1161 (_h5 : ¬ 5 ∣ 4 * 1161 + 1) :
    ∃ i j m : ℕ, 1161 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1162 (_h5 : ¬ 5 ∣ 4 * 1162 + 1) :
    ∃ i j m : ℕ, 1162 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1156, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨1, 68, by norm_num⟩
private theorem exists_1163 (_h5 : ¬ 5 ∣ 4 * 1163 + 1) :
    ∃ i j m : ℕ, 1163 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1161, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 66, by norm_num⟩
private theorem exists_1164 (_h5 : ¬ 5 ∣ 4 * 1164 + 1) :
    ∃ i j m : ℕ, 1164 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1162, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 68, by norm_num⟩
private theorem exists_1165 (_h5 : ¬ 5 ∣ 4 * 1165 + 1) :
    ∃ i j m : ℕ, 1165 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1159, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨34, 59, by norm_num⟩
private theorem exists_1166 (_h5 : ¬ 5 ∣ 4 * 1166 + 1) :
    ∃ i j m : ℕ, 1166 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1167 (_h5 : ¬ 5 ∣ 4 * 1167 + 1) :
    ∃ i j m : ℕ, 1167 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1161, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 66, by norm_num⟩
private theorem exists_1168 (_h5 : ¬ 5 ∣ 4 * 1168 + 1) :
    ∃ i j m : ℕ, 1168 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1162, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 68, by norm_num⟩
private theorem exists_1169 (_h5 : ¬ 5 ∣ 4 * 1169 + 1) :
    ∃ i j m : ℕ, 1169 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 1143, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨27, 62, by norm_num⟩
private theorem exists_1170 (_h5 : ¬ 5 ∣ 4 * 1170 + 1) :
    ∃ i j m : ℕ, 1170 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1168, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 68, by norm_num⟩
private theorem exists_1171 (_h5 : ¬ 5 ∣ 4 * 1171 + 1) :
    ∃ i j m : ℕ, 1171 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1172 (_h5 : ¬ 5 ∣ 4 * 1172 + 1) :
    ∃ i j m : ℕ, 1172 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨1, 1, 1162, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 68, by norm_num⟩
private theorem exists_1173 (_h5 : ¬ 5 ∣ 4 * 1173 + 1) :
    ∃ i j m : ℕ, 1173 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1171, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨14, 67, by norm_num⟩
private theorem exists_1174 (_h5 : ¬ 5 ∣ 4 * 1174 + 1) :
    ∃ i j m : ℕ, 1174 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1172, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨33, 60, by norm_num⟩
private theorem exists_1175 (_h5 : ¬ 5 ∣ 4 * 1175 + 1) :
    ∃ i j m : ℕ, 1175 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1173, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨38, 57, by norm_num⟩
private theorem exists_1176 (_h5 : ¬ 5 ∣ 4 * 1176 + 1) :
    ∃ i j m : ℕ, 1176 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1177 (_h5 : ¬ 5 ∣ 4 * 1177 + 1) :
    ∃ i j m : ℕ, 1177 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1171, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨14, 67, by norm_num⟩
private theorem exists_1178 (_h5 : ¬ 5 ∣ 4 * 1178 + 1) :
    ∃ i j m : ℕ, 1178 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1176, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨9, 68, by norm_num⟩
private theorem exists_1179 (_h5 : ¬ 5 ∣ 4 * 1179 + 1) :
    ∃ i j m : ℕ, 1179 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1177, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 65, by norm_num⟩
private theorem exists_1180 (_h5 : ¬ 5 ∣ 4 * 1180 + 1) :
    ∃ i j m : ℕ, 1180 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 1054, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨11, 64, by norm_num⟩
private theorem exists_1181 (_h5 : ¬ 5 ∣ 4 * 1181 + 1) :
    ∃ i j m : ℕ, 1181 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1182 (_h5 : ¬ 5 ∣ 4 * 1182 + 1) :
    ∃ i j m : ℕ, 1182 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1180, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨25, 64, by norm_num⟩
private theorem exists_1183 (_h5 : ¬ 5 ∣ 4 * 1183 + 1) :
    ∃ i j m : ℕ, 1183 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1177, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 65, by norm_num⟩
private theorem exists_1184 (_h5 : ¬ 5 ∣ 4 * 1184 + 1) :
    ∃ i j m : ℕ, 1184 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1182, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨45, 52, by norm_num⟩
private theorem exists_1185 (_h5 : ¬ 5 ∣ 4 * 1185 + 1) :
    ∃ i j m : ℕ, 1185 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1183, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨37, 58, by norm_num⟩
private theorem exists_1186 (_h5 : ¬ 5 ∣ 4 * 1186 + 1) :
    ∃ i j m : ℕ, 1186 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1187 (_h5 : ¬ 5 ∣ 4 * 1187 + 1) :
    ∃ i j m : ℕ, 1187 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 1161, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 66, by norm_num⟩
private theorem exists_1188 (_h5 : ¬ 5 ∣ 4 * 1188 + 1) :
    ∃ i j m : ℕ, 1188 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1186, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨11, 68, by norm_num⟩
private theorem exists_1189 (_h5 : ¬ 5 ∣ 4 * 1189 + 1) :
    ∃ i j m : ℕ, 1189 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1183, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨37, 58, by norm_num⟩
private theorem exists_1190 (_h5 : ¬ 5 ∣ 4 * 1190 + 1) :
    ∃ i j m : ℕ, 1190 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1188, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨28, 63, by norm_num⟩
private theorem exists_1191 (_h5 : ¬ 5 ∣ 4 * 1191 + 1) :
    ∃ i j m : ℕ, 1191 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1192 (_h5 : ¬ 5 ∣ 4 * 1192 + 1) :
    ∃ i j m : ℕ, 1192 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1190, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨0, 69, by norm_num⟩
private theorem exists_1193 (_h5 : ¬ 5 ∣ 4 * 1193 + 1) :
    ∃ i j m : ℕ, 1193 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1191, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 69, by norm_num⟩
private theorem exists_1194 (_h5 : ¬ 5 ∣ 4 * 1194 + 1) :
    ∃ i j m : ℕ, 1194 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1188, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨28, 63, by norm_num⟩
private theorem exists_1195 (_h5 : ¬ 5 ∣ 4 * 1195 + 1) :
    ∃ i j m : ℕ, 1195 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨1, 3, 1065, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨6, 65, by norm_num⟩
private theorem exists_1196 (_h5 : ¬ 5 ∣ 4 * 1196 + 1) :
    ∃ i j m : ℕ, 1196 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_1197 (_h5 : ¬ 5 ∣ 4 * 1197 + 1) :
    ∃ i j m : ℕ, 1197 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 1191, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 69, by norm_num⟩
private theorem exists_1198 (_h5 : ¬ 5 ∣ 4 * 1198 + 1) :
    ∃ i j m : ℕ, 1198 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 1172, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨33, 60, by norm_num⟩
private theorem exists_1199 (_h5 : ¬ 5 ∣ 4 * 1199 + 1) :
    ∃ i j m : ℕ, 1199 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1197, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨42, 55, by norm_num⟩
private theorem exists_1200 (_h5 : ¬ 5 ∣ 4 * 1200 + 1) :
    ∃ i j m : ℕ, 1200 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 1198, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 68, by norm_num⟩

private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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

private theorem of_range (n : ℕ) (hlo : 1051 ≤ n) (hN : n ≤ 1200) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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

def H1 : Prop := ∀ n : ℕ, 1050 < n → n ≤ 1200 → ¬ 5 ∣ 4 * n + 1 → ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1))

def H2 : Prop := ∀ n : ℕ, 1200 < n → ¬ 5 ∣ 4 * n + 1 → ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1))

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1051 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a303393_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1200
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a303393_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
