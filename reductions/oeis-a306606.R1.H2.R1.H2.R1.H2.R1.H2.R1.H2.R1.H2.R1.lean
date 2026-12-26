import OMAReductions.R_oeis_a306606_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306606.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1200 (cases in [1051, 1200]). -/

namespace OMA.R_oeis_a306606_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a306606

private theorem exists_1051 (h0 : 0 < 1051) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1051 : ℤ) :=
  ⟨4, 6, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1052 (h0 : 0 < 1052) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1052 : ℤ) :=
  ⟨11, 7, (-2 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_1053 (h0 : 0 < 1053) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1053 : ℤ) :=
  ⟨6, 0, (-2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1054 (h0 : 0 < 1054) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1054 : ℤ) :=
  ⟨1, 3, (-2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1055 (h0 : 0 < 1055) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1055 : ℤ) :=
  ⟨11, 0, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1056 (h0 : 0 < 1056) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1056 : ℤ) :=
  ⟨9, 6, (4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1057 (h0 : 0 < 1057) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1057 : ℤ) :=
  ⟨2, 3, (-2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1058 (h0 : 0 < 1058) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1058 : ℤ) :=
  ⟨7, 7, (-3 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_1059 (h0 : 0 < 1059) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1059 : ℤ) :=
  ⟨5, 4, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1060 (h0 : 0 < 1060) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1060 : ℤ) :=
  ⟨1, 7, (-3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1061 (h0 : 0 < 1061) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1061 : ℤ) :=
  ⟨8, 5, (4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1062 (h0 : 0 < 1062) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1062 : ℤ) :=
  ⟨3, 3, (-2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1063 (h0 : 0 < 1063) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1063 : ℤ) :=
  ⟨2, 7, (-3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1064 (h0 : 0 < 1064) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1064 : ℤ) :=
  ⟨8, 3, (-4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1065 (h0 : 0 < 1065) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1065 : ℤ) :=
  ⟨1, 4, (-4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1066 (h0 : 0 < 1066) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1066 : ℤ) :=
  ⟨7, 0, (-2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1067 (h0 : 0 < 1067) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1067 : ℤ) :=
  ⟨7, 1, (-2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1068 (h0 : 0 < 1068) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1068 : ℤ) :=
  ⟨2, 4, (-4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1069 (h0 : 0 < 1069) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1069 : ℤ) :=
  ⟨1, 4, (0 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1070 (h0 : 0 < 1070) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1070 : ℤ) :=
  ⟨1, 4, (1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1071 (h0 : 0 < 1071) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1071 : ℤ) :=
  ⟨6, 6, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1072 (h0 : 0 < 1072) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1072 : ℤ) :=
  ⟨2, 4, (0 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1073 (h0 : 0 < 1073) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1073 : ℤ) :=
  ⟨1, 4, (-1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1074 (h0 : 0 < 1074) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1074 : ℤ) :=
  ⟨1, 7, (1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1075 (h0 : 0 < 1075) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1075 : ℤ) :=
  ⟨4, 7, (-3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1076 (h0 : 0 < 1076) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1076 : ℤ) :=
  ⟨2, 4, (-1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1077 (h0 : 0 < 1077) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1077 : ℤ) :=
  ⟨1, 7, (-1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1078 (h0 : 0 < 1078) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1078 : ℤ) :=
  ⟨3, 4, (1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1079 (h0 : 0 < 1079) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1079 : ℤ) :=
  ⟨12, 1, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1080 (h0 : 0 < 1080) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1080 : ℤ) :=
  ⟨2, 7, (-1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1081 (h0 : 0 < 1081) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1081 : ℤ) :=
  ⟨3, 4, (-1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1082 (h0 : 0 < 1082) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1082 : ℤ) :=
  ⟨3, 7, (1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1083 (h0 : 0 < 1083) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1083 : ℤ) :=
  ⟨7, 4, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1084 (h0 : 0 < 1084) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1084 : ℤ) :=
  ⟨4, 4, (0 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1085 (h0 : 0 < 1085) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1085 : ℤ) :=
  ⟨3, 7, (-1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1086 (h0 : 0 < 1086) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1086 : ℤ) :=
  ⟨9, 3, (1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1087 (h0 : 0 < 1087) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1087 : ℤ) :=
  ⟨8, 6, (4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_1088 (h0 : 0 < 1088) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1088 : ℤ) :=
  ⟨4, 4, (-1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1089 (h0 : 0 < 1089) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1089 : ℤ) :=
  ⟨4, 7, (1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1090 (h0 : 0 < 1090) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1090 : ℤ) :=
  ⟨8, 2, (-2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1091 (h0 : 0 < 1091) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1091 : ℤ) :=
  ⟨11, 1, (1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1092 (h0 : 0 < 1092) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1092 : ℤ) :=
  ⟨4, 7, (-1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1093 (h0 : 0 < 1093) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1093 : ℤ) :=
  ⟨5, 4, (0 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1094 (h0 : 0 < 1094) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1094 : ℤ) :=
  ⟨1, 4, (2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1095 (h0 : 0 < 1095) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1095 : ℤ) :=
  ⟨6, 7, (-3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1096 (h0 : 0 < 1096) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1096 : ℤ) :=
  ⟨11, 6, (4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1097 (h0 : 0 < 1097) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1097 : ℤ) :=
  ⟨2, 4, (2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1098 (h0 : 0 < 1098) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1098 : ℤ) :=
  ⟨1, 7, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1099 (h0 : 0 < 1099) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1099 : ℤ) :=
  ⟨8, 6, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1100 (h0 : 0 < 1100) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1100 : ℤ) :=
  ⟨6, 4, (-4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1101 (h0 : 0 < 1101) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1101 : ℤ) :=
  ⟨2, 7, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1102 (h0 : 0 < 1102) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1102 : ℤ) :=
  ⟨3, 4, (2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1103 (h0 : 0 < 1103) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1103 : ℤ) :=
  ⟨13, 0, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1104 (h0 : 0 < 1104) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1104 : ℤ) :=
  ⟨6, 4, (0 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1105 (h0 : 0 < 1105) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1105 : ℤ) :=
  ⟨6, 4, (1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1106 (h0 : 0 < 1106) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1106 : ℤ) :=
  ⟨3, 7, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1107 (h0 : 0 < 1107) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1107 : ℤ) :=
  ⟨9, 2, (-2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1108 (h0 : 0 < 1108) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1108 : ℤ) :=
  ⟨1, 7, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_1109 (h0 : 0 < 1109) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1109 : ℤ) :=
  ⟨4, 4, (2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1110 (h0 : 0 < 1110) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1110 : ℤ) :=
  ⟨9, 3, (2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1111 (h0 : 0 < 1111) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1111 : ℤ) :=
  ⟨2, 7, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_1112 (h0 : 0 < 1112) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1112 : ℤ) :=
  ⟨6, 7, (-1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1113 (h0 : 0 < 1113) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1113 : ℤ) :=
  ⟨1, 0, (3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1114 (h0 : 0 < 1114) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1114 : ℤ) :=
  ⟨1, 1, (3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1115 (h0 : 0 < 1115) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1115 : ℤ) :=
  ⟨9, 4, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1116 (h0 : 0 < 1116) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1116 : ℤ) :=
  ⟨2, 0, (3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1117 (h0 : 0 < 1117) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1117 : ℤ) :=
  ⟨1, 6, (-3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1118 (h0 : 0 < 1118) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1118 : ℤ) :=
  ⟨1, 4, (-2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1119 (h0 : 0 < 1119) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1119 : ℤ) :=
  ⟨12, 6, (4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1120 (h0 : 0 < 1120) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1120 : ℤ) :=
  ⟨1, 6, (-4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1121 (h0 : 0 < 1121) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1121 : ℤ) :=
  ⟨2, 4, (-2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1122 (h0 : 0 < 1122) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1122 : ℤ) :=
  ⟨1, 2, (3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1123 (h0 : 0 < 1123) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1123 : ℤ) :=
  ⟨2, 6, (-4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1124 (h0 : 0 < 1124) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1124 : ℤ) :=
  ⟨14, 7, (3 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_1125 (h0 : 0 < 1125) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1125 : ℤ) :=
  ⟨2, 2, (3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1126 (h0 : 0 < 1126) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1126 : ℤ) :=
  ⟨1, 6, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1127 (h0 : 0 < 1127) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1127 : ℤ) :=
  ⟨1, 0, (-4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1128 (h0 : 0 < 1128) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1128 : ℤ) :=
  ⟨1, 1, (-4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1129 (h0 : 0 < 1129) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1129 : ℤ) :=
  ⟨2, 6, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1130 (h0 : 0 < 1130) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1130 : ℤ) :=
  ⟨2, 0, (-4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1131 (h0 : 0 < 1131) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1131 : ℤ) :=
  ⟨2, 1, (-4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1132 (h0 : 0 < 1132) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1132 : ℤ) :=
  ⟨4, 6, (-3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1133 (h0 : 0 < 1133) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1133 : ℤ) :=
  ⟨4, 4, (-2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1134 (h0 : 0 < 1134) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1134 : ℤ) :=
  ⟨3, 6, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1135 (h0 : 0 < 1135) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1135 : ℤ) :=
  ⟨3, 0, (-4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1136 (h0 : 0 < 1136) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1136 : ℤ) :=
  ⟨1, 2, (-4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1137 (h0 : 0 < 1137) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1137 : ℤ) :=
  ⟨4, 2, (3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1138 (h0 : 0 < 1138) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1138 : ℤ) :=
  ⟨5, 1, (3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1139 (h0 : 0 < 1139) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1139 : ℤ) :=
  ⟨2, 2, (-4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1140 (h0 : 0 < 1140) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1140 : ℤ) :=
  ⟨8, 7, (-1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1141 (h0 : 0 < 1141) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1141 : ℤ) :=
  ⟨4, 6, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1142 (h0 : 0 < 1142) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1142 : ℤ) :=
  ⟨4, 0, (-4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1143 (h0 : 0 < 1143) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1143 : ℤ) :=
  ⟨4, 1, (-4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1144 (h0 : 0 < 1144) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1144 : ℤ) :=
  ⟨3, 2, (-4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1145 (h0 : 0 < 1145) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1145 : ℤ) :=
  ⟨9, 4, (-4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1146 (h0 : 0 < 1146) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1146 : ℤ) :=
  ⟨5, 2, (3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1147 (h0 : 0 < 1147) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1147 : ℤ) :=
  ⟨11, 2, (-2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1148 (h0 : 0 < 1148) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1148 : ℤ) :=
  ⟨6, 0, (3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1149 (h0 : 0 < 1149) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1149 : ℤ) :=
  ⟨1, 3, (3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1150 (h0 : 0 < 1150) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1150 : ℤ) :=
  ⟨5, 6, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1151 (h0 : 0 < 1151) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1151 : ℤ) :=
  ⟨4, 2, (-4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1152 (h0 : 0 < 1152) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1152 : ℤ) :=
  ⟨2, 3, (3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1153 (h0 : 0 < 1153) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1153 : ℤ) :=
  ⟨6, 4, (-2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1154 (h0 : 0 < 1154) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1154 : ℤ) :=
  ⟨9, 7, (1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1155 (h0 : 0 < 1155) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1155 : ℤ) :=
  ⟨6, 6, (-4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1156 (h0 : 0 < 1156) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1156 : ℤ) :=
  ⟨7, 7, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_1157 (h0 : 0 < 1157) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1157 : ℤ) :=
  ⟨3, 3, (3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1158 (h0 : 0 < 1158) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1158 : ℤ) :=
  ⟨15, 6, (4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1159 (h0 : 0 < 1159) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1159 : ℤ) :=
  ⟨10, 7, (-3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1160 (h0 : 0 < 1160) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1160 : ℤ) :=
  ⟨1, 5, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1161 (h0 : 0 < 1161) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1161 : ℤ) :=
  ⟨6, 6, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1162 (h0 : 0 < 1162) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1162 : ℤ) :=
  ⟨6, 0, (-4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1163 (h0 : 0 < 1163) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1163 : ℤ) :=
  ⟨1, 3, (-4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1164 (h0 : 0 < 1164) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1164 : ℤ) :=
  ⟨4, 3, (3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1165 (h0 : 0 < 1165) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1165 : ℤ) :=
  ⟨7, 6, (-3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1166 (h0 : 0 < 1166) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1166 : ℤ) :=
  ⟨2, 3, (-4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1167 (h0 : 0 < 1167) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1167 : ℤ) :=
  ⟨12, 6, (4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_1168 (h0 : 0 < 1168) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1168 : ℤ) :=
  ⟨1, 6, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1169 (h0 : 0 < 1169) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1169 : ℤ) :=
  ⟨10, 4, (1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1170 (h0 : 0 < 1170) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1170 : ℤ) :=
  ⟨7, 2, (3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1171 (h0 : 0 < 1171) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1171 : ℤ) :=
  ⟨2, 6, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1172 (h0 : 0 < 1172) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1172 : ℤ) :=
  ⟨10, 4, (-1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1173 (h0 : 0 < 1173) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1173 : ℤ) :=
  ⟨5, 3, (3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1174 (h0 : 0 < 1174) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1174 : ℤ) :=
  ⟨7, 6, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1175 (h0 : 0 < 1175) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1175 : ℤ) :=
  ⟨4, 5, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1176 (h0 : 0 < 1176) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1176 : ℤ) :=
  ⟨3, 6, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1177 (h0 : 0 < 1177) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1177 : ℤ) :=
  ⟨8, 1, (3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1178 (h0 : 0 < 1178) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1178 : ℤ) :=
  ⟨4, 3, (-4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1179 (h0 : 0 < 1179) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1179 : ℤ) :=
  ⟨12, 6, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1180 (h0 : 0 < 1180) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1180 : ℤ) :=
  ⟨8, 6, (-3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1181 (h0 : 0 < 1181) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1181 : ℤ) :=
  ⟨8, 4, (-2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1182 (h0 : 0 < 1182) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1182 : ℤ) :=
  ⟨27, 6, (-1 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1183 (h0 : 0 < 1183) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1183 : ℤ) :=
  ⟨4, 6, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1184 (h0 : 0 < 1184) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1184 : ℤ) :=
  ⟨5, 5, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1185 (h0 : 0 < 1185) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1185 : ℤ) :=
  ⟨8, 2, (3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1186 (h0 : 0 < 1186) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1186 : ℤ) :=
  ⟨13, 0, (-2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1187 (h0 : 0 < 1187) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1187 : ℤ) :=
  ⟨5, 3, (-4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1188 (h0 : 0 < 1188) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1188 : ℤ) :=
  ⟨9, 7, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_1189 (h0 : 0 < 1189) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1189 : ℤ) :=
  ⟨8, 6, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1190 (h0 : 0 < 1190) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1190 : ℤ) :=
  ⟨1, 5, (-4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1191 (h0 : 0 < 1191) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1191 : ℤ) :=
  ⟨8, 1, (-4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1192 (h0 : 0 < 1192) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1192 : ℤ) :=
  ⟨5, 6, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1193 (h0 : 0 < 1193) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1193 : ℤ) :=
  ⟨2, 5, (-4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1194 (h0 : 0 < 1194) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1194 : ℤ) :=
  ⟨1, 0, (-3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1195 (h0 : 0 < 1195) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1195 : ℤ) :=
  ⟨1, 1, (-3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1196 (h0 : 0 < 1196) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1196 : ℤ) :=
  ⟨14, 3, (-4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1197 (h0 : 0 < 1197) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1197 : ℤ) :=
  ⟨2, 0, (-3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1198 (h0 : 0 < 1198) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1198 : ℤ) :=
  ⟨1, 5, (-1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1199 (h0 : 0 < 1199) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1199 : ℤ) :=
  ⟨8, 2, (-4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1200 (h0 : 0 < 1200) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1200 : ℤ) :=
  ⟨9, 6, (-4 : ℤ), (1 : ℤ), by norm_num, by decide⟩

private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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
private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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

private theorem of_range (n : ℕ) (hlo : 1051 ≤ n) (hN : n ≤ 1200) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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

def H1 : Prop := ∀ n : ℕ, 1050 < n → n ≤ 1200 → 0 < n → ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ)

def H2 : Prop := ∀ n : ℕ, 1200 < n → 0 < n → ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1051 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a306606_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1200
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a306606_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
