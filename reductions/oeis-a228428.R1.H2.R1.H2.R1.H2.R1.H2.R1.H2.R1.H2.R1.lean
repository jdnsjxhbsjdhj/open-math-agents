import OMAReductions.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a228428.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1200 (cases in [1051, 1200]). -/

namespace OMA.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a228428

private theorem exists_1051 (h1 : 1 < 1051) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1051 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1050, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1050 = 53972101 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1052 (h1 : 1 < 1052) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1052 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1049, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1049 = 53869591 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1053 (h1 : 1 < 1053) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1053 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨56, 997, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 56 + polygonal 100 997 = 48808021 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1054 (h1 : 1 < 1054) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1054 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1047, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1047 = 53666029 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1055 (h1 : 1 < 1055) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1055 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1039, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1039 = 52858313 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1056 (h1 : 1 < 1056) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1056 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1054, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1054 = 54384391 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1057 (h1 : 1 < 1057) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1057 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 1045, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 1045 = 53465479 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1058 (h1 : 1 < 1058) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1058 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1055, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1055 = 54487879 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1059 (h1 : 1 < 1059) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1059 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 1054, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 1054 = 54385267 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1060 (h1 : 1 < 1060) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1060 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1054, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1054 = 54385753 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1061 (h1 : 1 < 1061) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1061 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1060, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1060 = 55005521 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1062 (h1 : 1 < 1062) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1062 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1055, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1055 = 54489629 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1063 (h1 : 1 < 1063) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1063 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1062, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1062 = 55213381 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1064 (h1 : 1 < 1064) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1064 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1054, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1054 = 54388667 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1065 (h1 : 1 < 1065) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1065 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨28, 1037, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 28 + polygonal 100 1037 = 52679999 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1066 (h1 : 1 < 1066) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1066 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1059, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1059 = 54903781 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1067 (h1 : 1 < 1067) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1067 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨21, 1046, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 21 + polygonal 100 1046 = 53581867 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1068 (h1 : 1 < 1068) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1068 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨26, 1042, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 26 + polygonal 100 1042 = 53183971 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1069 (h1 : 1 < 1069) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1069 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1068, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1068 = 55839313 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1070 (h1 : 1 < 1070) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1070 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨27, 1043, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 27 + polygonal 100 1043 = 53288611 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1071 (h1 : 1 < 1071) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1071 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1067, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1067 = 55735331 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1072 (h1 : 1 < 1072) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1072 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 1054, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 1054 = 54399151 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1073 (h1 : 1 < 1073) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1073 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 1064, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 1064 = 55425133 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1074 (h1 : 1 < 1074) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1074 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨34, 1040, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 34 + polygonal 100 1040 = 53002931 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1075 (h1 : 1 < 1075) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1075 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1071, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1071 = 56154187 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1076 (h1 : 1 < 1076) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1076 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 1058, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 1058 = 54812911 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1077 (h1 : 1 < 1077) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1077 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1061, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1061 = 55121057 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1078 (h1 : 1 < 1078) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1078 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 1060, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 1060 = 55020379 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1079 (h1 : 1 < 1079) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1079 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 1067, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 1067 = 55741159 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1080 (h1 : 1 < 1080) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1080 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨34, 1046, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 34 + polygonal 100 1046 = 53615927 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1081 (h1 : 1 < 1081) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1081 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1080, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1080 = 57101761 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1082 (h1 : 1 < 1082) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1082 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1079, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1079 = 56996311 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1083 (h1 : 1 < 1083) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1083 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1079, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1079 = 56996603 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1084 (h1 : 1 < 1084) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1084 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1082, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1082 = 57313639 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1085 (h1 : 1 < 1085) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1085 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1081, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1081 = 57208187 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1086 (h1 : 1 < 1086) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1086 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1079, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1079 = 56998061 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1087 (h1 : 1 < 1087) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1087 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1086, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1086 = 57738277 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1088 (h1 : 1 < 1088) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1088 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 1070, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 1070 = 56063599 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1089 (h1 : 1 < 1089) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1089 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨29, 1060, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 29 + polygonal 100 1060 = 55044931 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1090 (h1 : 1 < 1090) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1090 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 1079, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 1079 = 57001363 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1091 (h1 : 1 < 1091) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1091 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1090, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1090 = 58164581 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1092 (h1 : 1 < 1092) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1092 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨62, 1030, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 62 + polygonal 100 1030 = 52118149 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1093 (h1 : 1 < 1093) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1093 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 1088, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 1088 = 57952207 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1094 (h1 : 1 < 1094) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1094 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1087, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1087 = 57846749 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1095 (h1 : 1 < 1095) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1095 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1094, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1094 = 58592453 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1096 (h1 : 1 < 1096) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1096 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1093, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1093 = 58485631 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1097 (h1 : 1 < 1097) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1097 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 1085, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 1085 = 57638359 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1098 (h1 : 1 < 1098) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1098 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨58, 1040, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 58 + polygonal 100 1040 = 53108879 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1099 (h1 : 1 < 1099) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1099 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1095, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1095 = 58700251 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1100 (h1 : 1 < 1100) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1100 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1097, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1097 = 58914679 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1101 (h1 : 1 < 1101) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1101 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨20, 1081, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 20 + polygonal 100 1081 = 57226051 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1102 (h1 : 1 < 1102) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1102 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1096, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1096 = 58808437 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1103 (h1 : 1 < 1103) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1103 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1102, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1102 = 59452901 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1104 (h1 : 1 < 1104) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1104 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 1082, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 1082 = 57335969 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1105 (h1 : 1 < 1105) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1105 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 1097, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 1097 = 58917109 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1106 (h1 : 1 < 1106) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1106 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1100, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1100 = 59238661 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1107 (h1 : 1 < 1107) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1107 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1103, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1103 = 59561483 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1108 (h1 : 1 < 1108) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1108 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1102, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1102 = 59454361 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1109 (h1 : 1 < 1109) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1109 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1108, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1108 = 60102353 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1110 (h1 : 1 < 1110) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1110 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1108, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1108 = 60102451 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1111 (h1 : 1 < 1111) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1111 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1095, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1095 = 58711321 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1112 (h1 : 1 < 1112) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1112 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1105, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1105 = 59779229 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1113 (h1 : 1 < 1113) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1113 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1097, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1097 = 58926041 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1114 (h1 : 1 < 1114) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1114 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1107, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1107 = 59995909 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1115 (h1 : 1 < 1115) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1115 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1114, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1114 = 60755333 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1116 (h1 : 1 < 1116) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1116 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨23, 1093, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 23 + polygonal 100 1093 = 58509901 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1117 (h1 : 1 < 1117) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1117 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1116, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1116 = 60973777 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1118 (h1 : 1 < 1118) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1118 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1115, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1115 = 60864799 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1119 (h1 : 1 < 1119) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1119 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨29, 1090, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 29 + polygonal 100 1090 = 58203991 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1120 (h1 : 1 < 1120) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1120 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 1101, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 1101 = 59361607 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1121 (h1 : 1 < 1121) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1121 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨25, 1096, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 25 + polygonal 100 1096 = 58836101 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1122 (h1 : 1 < 1122) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1122 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1115, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1115 = 60866549 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1123 (h1 : 1 < 1123) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1123 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1119, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1119 = 61302763 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1124 (h1 : 1 < 1124) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1124 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨15, 1109, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 15 + polygonal 100 1109 = 60221137 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1125 (h1 : 1 < 1125) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1125 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1124, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1124 = 61851473 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1126 (h1 : 1 < 1126) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1126 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 1107, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 1107 = 60010471 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1127 (h1 : 1 < 1127) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1127 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1111, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1111 = 60440057 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1128 (h1 : 1 < 1128) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1128 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1118, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1118 = 61196987 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1129 (h1 : 1 < 1129) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1129 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1128, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1128 = 62292673 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1130 (h1 : 1 < 1130) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1130 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 1108, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 1108 = 60124781 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1131 (h1 : 1 < 1131) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1131 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1130, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1130 = 62513861 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1132 (h1 : 1 < 1132) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1132 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1129, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1129 = 62403511 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1133 (h1 : 1 < 1133) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1133 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1132, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1132 = 62735441 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1134 (h1 : 1 < 1134) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1134 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1124, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1124 = 61855847 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1135 (h1 : 1 < 1135) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1135 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1134, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1134 = 62957413 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1136 (h1 : 1 < 1136) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1136 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1129, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1129 = 62405261 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1137 (h1 : 1 < 1137) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1137 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1133, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1133 = 62846963 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1138 (h1 : 1 < 1138) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1138 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1135, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1135 = 63068839 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1139 (h1 : 1 < 1139) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1139 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1135, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1135 = 63069131 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1140 (h1 : 1 < 1140) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1140 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1133, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1133 = 62848421 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1141 (h1 : 1 < 1141) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1141 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1137, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1137 = 63291691 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1142 (h1 : 1 < 1142) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1142 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨91, 1051, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 91 + polygonal 100 1051 = 54472307 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1143 (h1 : 1 < 1143) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1143 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1142, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1142 = 63849221 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1144 (h1 : 1 < 1144) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1144 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1142, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1142 = 63849319 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1145 (h1 : 1 < 1145) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1145 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨24, 1121, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 24 + polygonal 100 1121 = 61548397 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1146 (h1 : 1 < 1146) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1146 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨26, 1120, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 26 + polygonal 100 1120 = 61443391 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1147 (h1 : 1 < 1147) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1147 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 1135, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 1135 = 63074959 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1148 (h1 : 1 < 1148) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1148 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1145, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1145 = 64185559 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1149 (h1 : 1 < 1149) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1149 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨40, 1109, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 40 + polygonal 100 1109 = 60286637 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1150 (h1 : 1 < 1150) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1150 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1143, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1143 = 63963181 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1151 (h1 : 1 < 1151) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1151 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1147, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1147 = 64410371 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1152 (h1 : 1 < 1152) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1152 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1145, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1145 = 64187309 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1153 (h1 : 1 < 1153) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1153 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 1144, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 1144 = 64076653 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1154 (h1 : 1 < 1154) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1154 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨31, 1123, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 31 + polygonal 100 1123 = 61786553 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1155 (h1 : 1 < 1155) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1155 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨76, 1079, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 76 + polygonal 100 1079 = 57272543 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1156 (h1 : 1 < 1156) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1156 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1142, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1142 = 63858061 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1157 (h1 : 1 < 1157) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1157 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1156, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1156 = 65424977 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1158 (h1 : 1 < 1158) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1158 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨35, 1123, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 35 + polygonal 100 1123 = 61799167 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1159 (h1 : 1 < 1159) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1159 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 1147, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 1147 = 64416199 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1160 (h1 : 1 < 1160) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1160 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 1142, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 1142 = 63864079 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1161 (h1 : 1 < 1161) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1161 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨37, 1124, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 37 + polygonal 100 1124 = 61916111 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1162 (h1 : 1 < 1162) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1162 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 1151, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 1151 = 64865347 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1163 (h1 : 1 < 1163) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1163 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1162, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1162 = 66106181 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1164 (h1 : 1 < 1164) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1164 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1162, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1162 = 66106279 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1165 (h1 : 1 < 1165) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1165 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 1157, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 1157 = 65540989 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1166 (h1 : 1 < 1166) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1166 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1160, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1160 = 65880181 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1167 (h1 : 1 < 1167) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1167 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1166, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1166 = 66562277 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1168 (h1 : 1 < 1168) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1168 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1158, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1158 = 65656027 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1169 (h1 : 1 < 1169) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1169 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1153, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1153 = 65097353 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1170 (h1 : 1 < 1170) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1170 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 1148, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 1148 = 64544621 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1171 (h1 : 1 < 1171) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1171 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 1163, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 1163 = 66222781 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1172 (h1 : 1 < 1172) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1172 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1165, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1165 = 66450149 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1173 (h1 : 1 < 1173) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1173 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨20, 1153, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 20 + polygonal 100 1153 = 65104147 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1174 (h1 : 1 < 1174) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1174 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1172, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1172 = 67249459 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1175 (h1 : 1 < 1175) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1175 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1174, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1174 = 67479173 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1176 (h1 : 1 < 1176) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1176 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1166, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1166 = 66566651 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1177 (h1 : 1 < 1177) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1177 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 1165, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 1165 = 66454519 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1178 (h1 : 1 < 1178) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1178 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1175, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1175 = 67594519 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1179 (h1 : 1 < 1179) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1179 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1163, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1163 = 66231713 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1180 (h1 : 1 < 1180) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1180 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 1162, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 1162 = 66121039 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1181 (h1 : 1 < 1181) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1181 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1180, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1180 = 68170961 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1182 (h1 : 1 < 1182) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1182 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1168, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1168 = 66799753 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1183 (h1 : 1 < 1183) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1183 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 1178, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 1178 = 67940947 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1184 (h1 : 1 < 1184) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1184 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨31, 1153, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 31 + polygonal 100 1153 = 65130833 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1185 (h1 : 1 < 1185) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1185 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1184, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1184 = 68634113 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1186 (h1 : 1 < 1186) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1186 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨55, 1131, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 55 + polygonal 100 1131 = 62768701 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1187 (h1 : 1 < 1187) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1187 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1186, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1186 = 68866277 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1188 (h1 : 1 < 1188) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1188 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1178, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1178 = 67944347 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1189 (h1 : 1 < 1189) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1189 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨20, 1169, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 20 + polygonal 100 1169 = 66923827 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1190 (h1 : 1 < 1190) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1190 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1187, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1187 = 68982799 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1191 (h1 : 1 < 1191) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1191 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 1183, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 1183 = 68520901 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1192 (h1 : 1 < 1192) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1192 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1190, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1190 = 69331879 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1193 (h1 : 1 < 1193) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1193 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1189, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1189 = 69215843 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1194 (h1 : 1 < 1194) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1194 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1192, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1192 = 69565219 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1195 (h1 : 1 < 1195) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1195 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 1183, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 1183 = 68524591 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1196 (h1 : 1 < 1196) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1196 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨15, 1181, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 15 + polygonal 100 1181 = 68296801 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1197 (h1 : 1 < 1197) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1197 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1193, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1193 = 69682523 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1198 (h1 : 1 < 1198) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1198 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 1179, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 1179 = 68072023 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1199 (h1 : 1 < 1199) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1199 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1183, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1183 = 68529833 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1200 (h1 : 1 < 1200) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1200 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1193, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1193 = 69683981 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num

private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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

private theorem of_range (n : ℕ) (hlo : 1051 ≤ n) (hN : n ≤ 1200) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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

def H1 : Prop := ∀ n : ℕ, 1050 < n → n ≤ 1200 → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime

def H2 : Prop := ∀ n : ℕ, 1200 < n → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1051 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1200
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
