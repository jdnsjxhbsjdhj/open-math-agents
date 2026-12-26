import OMAReductions.R_oeis_a255472_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a255472.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1200 (cases in [1051, 1200]). -/

namespace OMA.R_oeis_a255472_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a255472

private theorem exists_1051 :
    3 < 1051 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1051 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2089, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1052 :
    3 < 1052 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1052 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2099, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1053 :
    3 < 1053 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1053 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2099, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1054 :
    3 < 1054 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1054 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨97, 2011, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1055 :
    3 < 1055 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1055 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2099, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1056 :
    3 < 1056 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1056 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2099, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1057 :
    3 < 1057 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1057 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 2083, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1058 :
    3 < 1058 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1058 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2111, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1059 :
    3 < 1059 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1059 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2113, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1060 :
    3 < 1060 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1060 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2113, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1061 :
    3 < 1061 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1061 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2111, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1062 :
    3 < 1062 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1062 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2113, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1063 :
    3 < 1063 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1063 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2113, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1064 :
    3 < 1064 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1064 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2111, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1065 :
    3 < 1065 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1065 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2113, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1066 :
    3 < 1066 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1066 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨103, 2029, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1067 :
    3 < 1067 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1067 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2131, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1068 :
    3 < 1068 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1068 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2131, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1069 :
    3 < 1069 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1069 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2131, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1070 :
    3 < 1070 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1070 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2137, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1071 :
    3 < 1071 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1071 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2137, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1072 :
    3 < 1072 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1072 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2137, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1073 :
    3 < 1073 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1073 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2141, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1074 :
    3 < 1074 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1074 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2143, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1075 :
    3 < 1075 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1075 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2143, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1076 :
    3 < 1076 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1076 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2141, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1077 :
    3 < 1077 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1077 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2143, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1078 :
    3 < 1078 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1078 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2143, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1079 :
    3 < 1079 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1079 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2153, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1080 :
    3 < 1080 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1080 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2153, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1081 :
    3 < 1081 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1081 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 2131, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1082 :
    3 < 1082 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1082 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2153, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1083 :
    3 < 1083 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1083 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2161, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1084 :
    3 < 1084 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1084 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2161, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1085 :
    3 < 1085 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1085 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2153, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1086 :
    3 < 1086 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1086 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2161, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1087 :
    3 < 1087 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1087 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2161, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1088 :
    3 < 1088 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1088 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 2153, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1089 :
    3 < 1089 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1089 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2161, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1090 :
    3 < 1090 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1090 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 2143, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1091 :
    3 < 1091 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1091 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨41, 2141, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1092 :
    3 < 1092 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1092 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2179, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1093 :
    3 < 1093 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1093 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2179, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1094 :
    3 < 1094 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1094 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨47, 2141, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1095 :
    3 < 1095 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1095 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2179, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1096 :
    3 < 1096 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1096 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2179, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1097 :
    3 < 1097 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1097 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨41, 2153, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1098 :
    3 < 1098 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1098 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2179, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1099 :
    3 < 1099 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1099 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 2161, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1100 :
    3 < 1100 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1100 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨47, 2153, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1101 :
    3 < 1101 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1101 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 2179, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1102 :
    3 < 1102 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1102 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨61, 2143, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1103 :
    3 < 1103 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1103 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨53, 2153, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1104 :
    3 < 1104 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1104 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2203, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1105 :
    3 < 1105 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1105 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2207, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1106 :
    3 < 1106 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1106 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2207, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1107 :
    3 < 1107 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1107 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2207, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1108 :
    3 < 1108 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1108 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2203, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1109 :
    3 < 1109 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1109 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2213, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1110 :
    3 < 1110 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1110 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2213, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1111 :
    3 < 1111 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1111 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨61, 2161, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1112 :
    3 < 1112 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1112 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2213, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1113 :
    3 < 1113 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1113 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2221, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1114 :
    3 < 1114 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1114 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2221, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1115 :
    3 < 1115 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1115 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2213, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1116 :
    3 < 1116 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1116 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2221, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1117 :
    3 < 1117 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1117 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2221, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1118 :
    3 < 1118 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1118 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 2213, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1119 :
    3 < 1119 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1119 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2221, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1120 :
    3 < 1120 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1120 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2237, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1121 :
    3 < 1121 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1121 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2237, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1122 :
    3 < 1122 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1122 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2239, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1123 :
    3 < 1123 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1123 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2239, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1124 :
    3 < 1124 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1124 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2243, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1125 :
    3 < 1125 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1125 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2243, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1126 :
    3 < 1126 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1126 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2239, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1127 :
    3 < 1127 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1127 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2243, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1128 :
    3 < 1128 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1128 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2251, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1129 :
    3 < 1129 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1129 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2251, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1130 :
    3 < 1130 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1130 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2243, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1131 :
    3 < 1131 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1131 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2251, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1132 :
    3 < 1132 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1132 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2251, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1133 :
    3 < 1133 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1133 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 2243, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1134 :
    3 < 1134 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1134 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2251, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1135 :
    3 < 1135 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1135 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2267, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1136 :
    3 < 1136 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1136 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2267, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1137 :
    3 < 1137 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1137 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2269, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1138 :
    3 < 1138 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1138 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2269, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1139 :
    3 < 1139 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1139 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2273, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1140 :
    3 < 1140 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1140 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2273, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1141 :
    3 < 1141 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1141 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2269, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1142 :
    3 < 1142 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1142 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2281, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1143 :
    3 < 1143 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1143 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2281, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1144 :
    3 < 1144 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1144 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2281, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1145 :
    3 < 1145 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1145 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2287, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1146 :
    3 < 1146 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1146 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2287, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1147 :
    3 < 1147 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1147 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2287, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1148 :
    3 < 1148 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1148 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 2273, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1149 :
    3 < 1149 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1149 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2293, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1150 :
    3 < 1150 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1150 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2293, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1151 :
    3 < 1151 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1151 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2297, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1152 :
    3 < 1152 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1152 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2297, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1153 :
    3 < 1153 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1153 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2293, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1154 :
    3 < 1154 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1154 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2297, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1155 :
    3 < 1155 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1155 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2297, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1156 :
    3 < 1156 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1156 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 2281, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1157 :
    3 < 1157 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1157 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2309, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1158 :
    3 < 1158 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1158 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2311, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1159 :
    3 < 1159 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1159 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2311, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1160 :
    3 < 1160 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1160 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2309, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1161 :
    3 < 1161 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1161 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2311, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1162 :
    3 < 1162 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1162 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2311, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1163 :
    3 < 1163 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1163 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2309, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1164 :
    3 < 1164 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1164 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2311, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1165 :
    3 < 1165 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1165 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 2293, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1166 :
    3 < 1166 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1166 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 2309, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1167 :
    3 < 1167 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1167 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 2311, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1168 :
    3 < 1168 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1168 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2333, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1169 :
    3 < 1169 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1169 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2333, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1170 :
    3 < 1170 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1170 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2333, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1171 :
    3 < 1171 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1171 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 2311, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1172 :
    3 < 1172 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1172 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2341, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1173 :
    3 < 1173 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1173 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2341, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1174 :
    3 < 1174 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1174 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2341, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1175 :
    3 < 1175 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1175 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2339, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1176 :
    3 < 1176 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1176 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2347, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1177 :
    3 < 1177 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1177 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2351, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1178 :
    3 < 1178 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1178 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2351, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1179 :
    3 < 1179 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1179 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2351, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1180 :
    3 < 1180 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1180 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2347, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1181 :
    3 < 1181 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1181 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2357, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1182 :
    3 < 1182 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1182 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2357, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1183 :
    3 < 1183 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1183 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨73, 2293, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1184 :
    3 < 1184 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1184 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2357, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1185 :
    3 < 1185 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1185 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2357, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1186 :
    3 < 1186 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1186 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 2341, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1187 :
    3 < 1187 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1187 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2371, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1188 :
    3 < 1188 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1188 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2371, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1189 :
    3 < 1189 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1189 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2371, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1190 :
    3 < 1190 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1190 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2377, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1191 :
    3 < 1191 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1191 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2377, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1192 :
    3 < 1192 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1192 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2377, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1193 :
    3 < 1193 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1193 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2383, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1194 :
    3 < 1194 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1194 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2383, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1195 :
    3 < 1195 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1195 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2383, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1196 :
    3 < 1196 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1196 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2381, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1197 :
    3 < 1197 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1197 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2389, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1198 :
    3 < 1198 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1198 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2393, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1199 :
    3 < 1199 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1199 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2393, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1200 :
    3 < 1200 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1200 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2393, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩

private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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

def H1 : Prop := ∀ n : ℕ, 1050 < n → n ≤ 1200 → 3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q)

def H2 : Prop := ∀ n : ℕ, 1200 < n → 3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1051 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a255472_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1200
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a255472_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
