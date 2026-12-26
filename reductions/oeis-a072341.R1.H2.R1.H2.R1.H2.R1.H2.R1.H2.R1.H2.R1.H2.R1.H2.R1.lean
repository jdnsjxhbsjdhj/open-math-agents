import OMAReductions.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a072341.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1130 (cases in [981, 1130]). -/

namespace OMA.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a072341

private theorem exists_981 (_h1 : 1 ≤ 981) :
    ∃ k : ℕ, k ≤ 981 ∧ Nat.Prime (k * sigma 981 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 981 = 1430 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_982 (_h1 : 1 ≤ 982) :
    ∃ k : ℕ, k ≤ 982 ∧ Nat.Prime (k * sigma 982 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 982 = 1476 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_983 (_h1 : 1 ≤ 983) :
    ∃ k : ℕ, k ≤ 983 ∧ Nat.Prime (k * sigma 983 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 983 = 984 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_984 (_h1 : 1 ≤ 984) :
    ∃ k : ℕ, k ≤ 984 ∧ Nat.Prime (k * sigma 984 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 984 = 2520 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_985 (_h1 : 1 ≤ 985) :
    ∃ k : ℕ, k ≤ 985 ∧ Nat.Prime (k * sigma 985 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 985 = 1188 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_986 (_h1 : 1 ≤ 986) :
    ∃ k : ℕ, k ≤ 986 ∧ Nat.Prime (k * sigma 986 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 986 = 1620 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_987 (_h1 : 1 ≤ 987) :
    ∃ k : ℕ, k ≤ 987 ∧ Nat.Prime (k * sigma 987 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 987 = 1536 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_988 (_h1 : 1 ≤ 988) :
    ∃ k : ℕ, k ≤ 988 ∧ Nat.Prime (k * sigma 988 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 988 = 1960 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_989 (_h1 : 1 ≤ 989) :
    ∃ k : ℕ, k ≤ 989 ∧ Nat.Prime (k * sigma 989 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 989 = 1056 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_990 (_h1 : 1 ≤ 990) :
    ∃ k : ℕ, k ≤ 990 ∧ Nat.Prime (k * sigma 990 + 1) := by
  refine ⟨10, by norm_num, ?_⟩
  have hs : sigma 990 = 2808 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_991 (_h1 : 1 ≤ 991) :
    ∃ k : ℕ, k ≤ 991 ∧ Nat.Prime (k * sigma 991 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 991 = 992 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_992 (_h1 : 1 ≤ 992) :
    ∃ k : ℕ, k ≤ 992 ∧ Nat.Prime (k * sigma 992 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 992 = 2016 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_993 (_h1 : 1 ≤ 993) :
    ∃ k : ℕ, k ≤ 993 ∧ Nat.Prime (k * sigma 993 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 993 = 1328 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_994 (_h1 : 1 ≤ 994) :
    ∃ k : ℕ, k ≤ 994 ∧ Nat.Prime (k * sigma 994 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 994 = 1728 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_995 (_h1 : 1 ≤ 995) :
    ∃ k : ℕ, k ≤ 995 ∧ Nat.Prime (k * sigma 995 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 995 = 1200 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_996 (_h1 : 1 ≤ 996) :
    ∃ k : ℕ, k ≤ 996 ∧ Nat.Prime (k * sigma 996 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 996 = 2352 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_997 (_h1 : 1 ≤ 997) :
    ∃ k : ℕ, k ≤ 997 ∧ Nat.Prime (k * sigma 997 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 997 = 998 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_998 (_h1 : 1 ≤ 998) :
    ∃ k : ℕ, k ≤ 998 ∧ Nat.Prime (k * sigma 998 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 998 = 1500 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_999 (_h1 : 1 ≤ 999) :
    ∃ k : ℕ, k ≤ 999 ∧ Nat.Prime (k * sigma 999 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 999 = 1520 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1000 (_h1 : 1 ≤ 1000) :
    ∃ k : ℕ, k ≤ 1000 ∧ Nat.Prime (k * sigma 1000 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1000 = 2340 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1001 (_h1 : 1 ≤ 1001) :
    ∃ k : ℕ, k ≤ 1001 ∧ Nat.Prime (k * sigma 1001 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1001 = 1344 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1002 (_h1 : 1 ≤ 1002) :
    ∃ k : ℕ, k ≤ 1002 ∧ Nat.Prime (k * sigma 1002 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1002 = 2016 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1003 (_h1 : 1 ≤ 1003) :
    ∃ k : ℕ, k ≤ 1003 ∧ Nat.Prime (k * sigma 1003 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1003 = 1080 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1004 (_h1 : 1 ≤ 1004) :
    ∃ k : ℕ, k ≤ 1004 ∧ Nat.Prime (k * sigma 1004 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1004 = 1764 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1005 (_h1 : 1 ≤ 1005) :
    ∃ k : ℕ, k ≤ 1005 ∧ Nat.Prime (k * sigma 1005 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 1005 = 1632 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1006 (_h1 : 1 ≤ 1006) :
    ∃ k : ℕ, k ≤ 1006 ∧ Nat.Prime (k * sigma 1006 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 1006 = 1512 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1007 (_h1 : 1 ≤ 1007) :
    ∃ k : ℕ, k ≤ 1007 ∧ Nat.Prime (k * sigma 1007 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1007 = 1080 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1008 (_h1 : 1 ≤ 1008) :
    ∃ k : ℕ, k ≤ 1008 ∧ Nat.Prime (k * sigma 1008 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1008 = 3224 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1009 (_h1 : 1 ≤ 1009) :
    ∃ k : ℕ, k ≤ 1009 ∧ Nat.Prime (k * sigma 1009 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 1009 = 1010 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1010 (_h1 : 1 ≤ 1010) :
    ∃ k : ℕ, k ≤ 1010 ∧ Nat.Prime (k * sigma 1010 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1010 = 1836 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1011 (_h1 : 1 ≤ 1011) :
    ∃ k : ℕ, k ≤ 1011 ∧ Nat.Prime (k * sigma 1011 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 1011 = 1352 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1012 (_h1 : 1 ≤ 1012) :
    ∃ k : ℕ, k ≤ 1012 ∧ Nat.Prime (k * sigma 1012 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1012 = 2016 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1013 (_h1 : 1 ≤ 1013) :
    ∃ k : ℕ, k ≤ 1013 ∧ Nat.Prime (k * sigma 1013 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1013 = 1014 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1014 (_h1 : 1 ≤ 1014) :
    ∃ k : ℕ, k ≤ 1014 ∧ Nat.Prime (k * sigma 1014 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 1014 = 2196 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1015 (_h1 : 1 ≤ 1015) :
    ∃ k : ℕ, k ≤ 1015 ∧ Nat.Prime (k * sigma 1015 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 1015 = 1440 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1016 (_h1 : 1 ≤ 1016) :
    ∃ k : ℕ, k ≤ 1016 ∧ Nat.Prime (k * sigma 1016 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 1016 = 1920 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1017 (_h1 : 1 ≤ 1017) :
    ∃ k : ℕ, k ≤ 1017 ∧ Nat.Prime (k * sigma 1017 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1017 = 1482 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1018 (_h1 : 1 ≤ 1018) :
    ∃ k : ℕ, k ≤ 1018 ∧ Nat.Prime (k * sigma 1018 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1018 = 1530 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1019 (_h1 : 1 ≤ 1019) :
    ∃ k : ℕ, k ≤ 1019 ∧ Nat.Prime (k * sigma 1019 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1019 = 1020 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1020 (_h1 : 1 ≤ 1020) :
    ∃ k : ℕ, k ≤ 1020 ∧ Nat.Prime (k * sigma 1020 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 1020 = 3024 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1021 (_h1 : 1 ≤ 1021) :
    ∃ k : ℕ, k ≤ 1021 ∧ Nat.Prime (k * sigma 1021 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 1021 = 1022 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1022 (_h1 : 1 ≤ 1022) :
    ∃ k : ℕ, k ≤ 1022 ∧ Nat.Prime (k * sigma 1022 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1022 = 1776 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1023 (_h1 : 1 ≤ 1023) :
    ∃ k : ℕ, k ≤ 1023 ∧ Nat.Prime (k * sigma 1023 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 1023 = 1536 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1024 (_h1 : 1 ≤ 1024) :
    ∃ k : ℕ, k ≤ 1024 ∧ Nat.Prime (k * sigma 1024 + 1) := by
  refine ⟨18, by norm_num, ?_⟩
  have hs : sigma 1024 = 2047 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1025 (_h1 : 1 ≤ 1025) :
    ∃ k : ℕ, k ≤ 1025 ∧ Nat.Prime (k * sigma 1025 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1025 = 1302 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1026 (_h1 : 1 ≤ 1026) :
    ∃ k : ℕ, k ≤ 1026 ∧ Nat.Prime (k * sigma 1026 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1026 = 2400 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1027 (_h1 : 1 ≤ 1027) :
    ∃ k : ℕ, k ≤ 1027 ∧ Nat.Prime (k * sigma 1027 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 1027 = 1120 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1028 (_h1 : 1 ≤ 1028) :
    ∃ k : ℕ, k ≤ 1028 ∧ Nat.Prime (k * sigma 1028 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1028 = 1806 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1029 (_h1 : 1 ≤ 1029) :
    ∃ k : ℕ, k ≤ 1029 ∧ Nat.Prime (k * sigma 1029 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1029 = 1600 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1030 (_h1 : 1 ≤ 1030) :
    ∃ k : ℕ, k ≤ 1030 ∧ Nat.Prime (k * sigma 1030 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1030 = 1872 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1031 (_h1 : 1 ≤ 1031) :
    ∃ k : ℕ, k ≤ 1031 ∧ Nat.Prime (k * sigma 1031 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1031 = 1032 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1032 (_h1 : 1 ≤ 1032) :
    ∃ k : ℕ, k ≤ 1032 ∧ Nat.Prime (k * sigma 1032 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1032 = 2640 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1033 (_h1 : 1 ≤ 1033) :
    ∃ k : ℕ, k ≤ 1033 ∧ Nat.Prime (k * sigma 1033 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1033 = 1034 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1034 (_h1 : 1 ≤ 1034) :
    ∃ k : ℕ, k ≤ 1034 ∧ Nat.Prime (k * sigma 1034 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1034 = 1728 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1035 (_h1 : 1 ≤ 1035) :
    ∃ k : ℕ, k ≤ 1035 ∧ Nat.Prime (k * sigma 1035 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1035 = 1872 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1036 (_h1 : 1 ≤ 1036) :
    ∃ k : ℕ, k ≤ 1036 ∧ Nat.Prime (k * sigma 1036 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1036 = 2128 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1037 (_h1 : 1 ≤ 1037) :
    ∃ k : ℕ, k ≤ 1037 ∧ Nat.Prime (k * sigma 1037 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1037 = 1116 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1038 (_h1 : 1 ≤ 1038) :
    ∃ k : ℕ, k ≤ 1038 ∧ Nat.Prime (k * sigma 1038 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1038 = 2088 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1039 (_h1 : 1 ≤ 1039) :
    ∃ k : ℕ, k ≤ 1039 ∧ Nat.Prime (k * sigma 1039 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1039 = 1040 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1040 (_h1 : 1 ≤ 1040) :
    ∃ k : ℕ, k ≤ 1040 ∧ Nat.Prime (k * sigma 1040 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1040 = 2604 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1041 (_h1 : 1 ≤ 1041) :
    ∃ k : ℕ, k ≤ 1041 ∧ Nat.Prime (k * sigma 1041 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 1041 = 1392 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1042 (_h1 : 1 ≤ 1042) :
    ∃ k : ℕ, k ≤ 1042 ∧ Nat.Prime (k * sigma 1042 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1042 = 1566 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1043 (_h1 : 1 ≤ 1043) :
    ∃ k : ℕ, k ≤ 1043 ∧ Nat.Prime (k * sigma 1043 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1043 = 1200 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1044 (_h1 : 1 ≤ 1044) :
    ∃ k : ℕ, k ≤ 1044 ∧ Nat.Prime (k * sigma 1044 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1044 = 2730 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1045 (_h1 : 1 ≤ 1045) :
    ∃ k : ℕ, k ≤ 1045 ∧ Nat.Prime (k * sigma 1045 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 1045 = 1440 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1046 (_h1 : 1 ≤ 1046) :
    ∃ k : ℕ, k ≤ 1046 ∧ Nat.Prime (k * sigma 1046 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 1046 = 1572 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1047 (_h1 : 1 ≤ 1047) :
    ∃ k : ℕ, k ≤ 1047 ∧ Nat.Prime (k * sigma 1047 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1047 = 1400 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1048 (_h1 : 1 ≤ 1048) :
    ∃ k : ℕ, k ≤ 1048 ∧ Nat.Prime (k * sigma 1048 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 1048 = 1980 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1049 (_h1 : 1 ≤ 1049) :
    ∃ k : ℕ, k ≤ 1049 ∧ Nat.Prime (k * sigma 1049 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1049 = 1050 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1050 (_h1 : 1 ≤ 1050) :
    ∃ k : ℕ, k ≤ 1050 ∧ Nat.Prime (k * sigma 1050 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1050 = 2976 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1051 (_h1 : 1 ≤ 1051) :
    ∃ k : ℕ, k ≤ 1051 ∧ Nat.Prime (k * sigma 1051 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 1051 = 1052 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1052 (_h1 : 1 ≤ 1052) :
    ∃ k : ℕ, k ≤ 1052 ∧ Nat.Prime (k * sigma 1052 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1052 = 1848 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1053 (_h1 : 1 ≤ 1053) :
    ∃ k : ℕ, k ≤ 1053 ∧ Nat.Prime (k * sigma 1053 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1053 = 1694 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1054 (_h1 : 1 ≤ 1054) :
    ∃ k : ℕ, k ≤ 1054 ∧ Nat.Prime (k * sigma 1054 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1054 = 1728 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1055 (_h1 : 1 ≤ 1055) :
    ∃ k : ℕ, k ≤ 1055 ∧ Nat.Prime (k * sigma 1055 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 1055 = 1272 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1056 (_h1 : 1 ≤ 1056) :
    ∃ k : ℕ, k ≤ 1056 ∧ Nat.Prime (k * sigma 1056 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 1056 = 3024 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1057 (_h1 : 1 ≤ 1057) :
    ∃ k : ℕ, k ≤ 1057 ∧ Nat.Prime (k * sigma 1057 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1057 = 1216 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1058 (_h1 : 1 ≤ 1058) :
    ∃ k : ℕ, k ≤ 1058 ∧ Nat.Prime (k * sigma 1058 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1058 = 1659 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1059 (_h1 : 1 ≤ 1059) :
    ∃ k : ℕ, k ≤ 1059 ∧ Nat.Prime (k * sigma 1059 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1059 = 1416 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1060 (_h1 : 1 ≤ 1060) :
    ∃ k : ℕ, k ≤ 1060 ∧ Nat.Prime (k * sigma 1060 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1060 = 2268 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1061 (_h1 : 1 ≤ 1061) :
    ∃ k : ℕ, k ≤ 1061 ∧ Nat.Prime (k * sigma 1061 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1061 = 1062 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1062 (_h1 : 1 ≤ 1062) :
    ∃ k : ℕ, k ≤ 1062 ∧ Nat.Prime (k * sigma 1062 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1062 = 2340 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1063 (_h1 : 1 ≤ 1063) :
    ∃ k : ℕ, k ≤ 1063 ∧ Nat.Prime (k * sigma 1063 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1063 = 1064 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1064 (_h1 : 1 ≤ 1064) :
    ∃ k : ℕ, k ≤ 1064 ∧ Nat.Prime (k * sigma 1064 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1064 = 2400 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1065 (_h1 : 1 ≤ 1065) :
    ∃ k : ℕ, k ≤ 1065 ∧ Nat.Prime (k * sigma 1065 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1065 = 1728 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1066 (_h1 : 1 ≤ 1066) :
    ∃ k : ℕ, k ≤ 1066 ∧ Nat.Prime (k * sigma 1066 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1066 = 1764 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1067 (_h1 : 1 ≤ 1067) :
    ∃ k : ℕ, k ≤ 1067 ∧ Nat.Prime (k * sigma 1067 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 1067 = 1176 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1068 (_h1 : 1 ≤ 1068) :
    ∃ k : ℕ, k ≤ 1068 ∧ Nat.Prime (k * sigma 1068 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1068 = 2520 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1069 (_h1 : 1 ≤ 1069) :
    ∃ k : ℕ, k ≤ 1069 ∧ Nat.Prime (k * sigma 1069 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1069 = 1070 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1070 (_h1 : 1 ≤ 1070) :
    ∃ k : ℕ, k ≤ 1070 ∧ Nat.Prime (k * sigma 1070 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1070 = 1944 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1071 (_h1 : 1 ≤ 1071) :
    ∃ k : ℕ, k ≤ 1071 ∧ Nat.Prime (k * sigma 1071 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1071 = 1872 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1072 (_h1 : 1 ≤ 1072) :
    ∃ k : ℕ, k ≤ 1072 ∧ Nat.Prime (k * sigma 1072 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1072 = 2108 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1073 (_h1 : 1 ≤ 1073) :
    ∃ k : ℕ, k ≤ 1073 ∧ Nat.Prime (k * sigma 1073 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1073 = 1140 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1074 (_h1 : 1 ≤ 1074) :
    ∃ k : ℕ, k ≤ 1074 ∧ Nat.Prime (k * sigma 1074 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1074 = 2160 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1075 (_h1 : 1 ≤ 1075) :
    ∃ k : ℕ, k ≤ 1075 ∧ Nat.Prime (k * sigma 1075 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1075 = 1364 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1076 (_h1 : 1 ≤ 1076) :
    ∃ k : ℕ, k ≤ 1076 ∧ Nat.Prime (k * sigma 1076 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 1076 = 1890 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1077 (_h1 : 1 ≤ 1077) :
    ∃ k : ℕ, k ≤ 1077 ∧ Nat.Prime (k * sigma 1077 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 1077 = 1440 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1078 (_h1 : 1 ≤ 1078) :
    ∃ k : ℕ, k ≤ 1078 ∧ Nat.Prime (k * sigma 1078 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1078 = 2052 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1079 (_h1 : 1 ≤ 1079) :
    ∃ k : ℕ, k ≤ 1079 ∧ Nat.Prime (k * sigma 1079 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 1079 = 1176 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1080 (_h1 : 1 ≤ 1080) :
    ∃ k : ℕ, k ≤ 1080 ∧ Nat.Prime (k * sigma 1080 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 1080 = 3600 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1081 (_h1 : 1 ≤ 1081) :
    ∃ k : ℕ, k ≤ 1081 ∧ Nat.Prime (k * sigma 1081 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1081 = 1152 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1082 (_h1 : 1 ≤ 1082) :
    ∃ k : ℕ, k ≤ 1082 ∧ Nat.Prime (k * sigma 1082 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1082 = 1626 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1083 (_h1 : 1 ≤ 1083) :
    ∃ k : ℕ, k ≤ 1083 ∧ Nat.Prime (k * sigma 1083 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1083 = 1524 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1084 (_h1 : 1 ≤ 1084) :
    ∃ k : ℕ, k ≤ 1084 ∧ Nat.Prime (k * sigma 1084 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 1084 = 1904 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1085 (_h1 : 1 ≤ 1085) :
    ∃ k : ℕ, k ≤ 1085 ∧ Nat.Prime (k * sigma 1085 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 1085 = 1536 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1086 (_h1 : 1 ≤ 1086) :
    ∃ k : ℕ, k ≤ 1086 ∧ Nat.Prime (k * sigma 1086 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 1086 = 2184 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1087 (_h1 : 1 ≤ 1087) :
    ∃ k : ℕ, k ≤ 1087 ∧ Nat.Prime (k * sigma 1087 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 1087 = 1088 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1088 (_h1 : 1 ≤ 1088) :
    ∃ k : ℕ, k ≤ 1088 ∧ Nat.Prime (k * sigma 1088 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1088 = 2286 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1089 (_h1 : 1 ≤ 1089) :
    ∃ k : ℕ, k ≤ 1089 ∧ Nat.Prime (k * sigma 1089 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 1089 = 1729 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1090 (_h1 : 1 ≤ 1090) :
    ∃ k : ℕ, k ≤ 1090 ∧ Nat.Prime (k * sigma 1090 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 1090 = 1980 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1091 (_h1 : 1 ≤ 1091) :
    ∃ k : ℕ, k ≤ 1091 ∧ Nat.Prime (k * sigma 1091 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1091 = 1092 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1092 (_h1 : 1 ≤ 1092) :
    ∃ k : ℕ, k ≤ 1092 ∧ Nat.Prime (k * sigma 1092 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1092 = 3136 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1093 (_h1 : 1 ≤ 1093) :
    ∃ k : ℕ, k ≤ 1093 ∧ Nat.Prime (k * sigma 1093 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 1093 = 1094 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1094 (_h1 : 1 ≤ 1094) :
    ∃ k : ℕ, k ≤ 1094 ∧ Nat.Prime (k * sigma 1094 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 1094 = 1644 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1095 (_h1 : 1 ≤ 1095) :
    ∃ k : ℕ, k ≤ 1095 ∧ Nat.Prime (k * sigma 1095 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1095 = 1776 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1096 (_h1 : 1 ≤ 1096) :
    ∃ k : ℕ, k ≤ 1096 ∧ Nat.Prime (k * sigma 1096 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 1096 = 2070 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1097 (_h1 : 1 ≤ 1097) :
    ∃ k : ℕ, k ≤ 1097 ∧ Nat.Prime (k * sigma 1097 + 1) := by
  refine ⟨7, by norm_num, ?_⟩
  have hs : sigma 1097 = 1098 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1098 (_h1 : 1 ≤ 1098) :
    ∃ k : ℕ, k ≤ 1098 ∧ Nat.Prime (k * sigma 1098 + 1) := by
  refine ⟨7, by norm_num, ?_⟩
  have hs : sigma 1098 = 2418 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1099 (_h1 : 1 ≤ 1099) :
    ∃ k : ℕ, k ≤ 1099 ∧ Nat.Prime (k * sigma 1099 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 1099 = 1264 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1100 (_h1 : 1 ≤ 1100) :
    ∃ k : ℕ, k ≤ 1100 ∧ Nat.Prime (k * sigma 1100 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1100 = 2604 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1101 (_h1 : 1 ≤ 1101) :
    ∃ k : ℕ, k ≤ 1101 ∧ Nat.Prime (k * sigma 1101 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  have hs : sigma 1101 = 1472 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1102 (_h1 : 1 ≤ 1102) :
    ∃ k : ℕ, k ≤ 1102 ∧ Nat.Prime (k * sigma 1102 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1102 = 1800 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1103 (_h1 : 1 ≤ 1103) :
    ∃ k : ℕ, k ≤ 1103 ∧ Nat.Prime (k * sigma 1103 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 1103 = 1104 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1104 (_h1 : 1 ≤ 1104) :
    ∃ k : ℕ, k ≤ 1104 ∧ Nat.Prime (k * sigma 1104 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1104 = 2976 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1105 (_h1 : 1 ≤ 1105) :
    ∃ k : ℕ, k ≤ 1105 ∧ Nat.Prime (k * sigma 1105 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 1105 = 1512 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1106 (_h1 : 1 ≤ 1106) :
    ∃ k : ℕ, k ≤ 1106 ∧ Nat.Prime (k * sigma 1106 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 1106 = 1920 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1107 (_h1 : 1 ≤ 1107) :
    ∃ k : ℕ, k ≤ 1107 ∧ Nat.Prime (k * sigma 1107 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1107 = 1680 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1108 (_h1 : 1 ≤ 1108) :
    ∃ k : ℕ, k ≤ 1108 ∧ Nat.Prime (k * sigma 1108 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 1108 = 1946 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1109 (_h1 : 1 ≤ 1109) :
    ∃ k : ℕ, k ≤ 1109 ∧ Nat.Prime (k * sigma 1109 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1109 = 1110 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1110 (_h1 : 1 ≤ 1110) :
    ∃ k : ℕ, k ≤ 1110 ∧ Nat.Prime (k * sigma 1110 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 1110 = 2736 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1111 (_h1 : 1 ≤ 1111) :
    ∃ k : ℕ, k ≤ 1111 ∧ Nat.Prime (k * sigma 1111 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 1111 = 1224 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1112 (_h1 : 1 ≤ 1112) :
    ∃ k : ℕ, k ≤ 1112 ∧ Nat.Prime (k * sigma 1112 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1112 = 2100 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1113 (_h1 : 1 ≤ 1113) :
    ∃ k : ℕ, k ≤ 1113 ∧ Nat.Prime (k * sigma 1113 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1113 = 1728 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1114 (_h1 : 1 ≤ 1114) :
    ∃ k : ℕ, k ≤ 1114 ∧ Nat.Prime (k * sigma 1114 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 1114 = 1674 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1115 (_h1 : 1 ≤ 1115) :
    ∃ k : ℕ, k ≤ 1115 ∧ Nat.Prime (k * sigma 1115 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1115 = 1344 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1116 (_h1 : 1 ≤ 1116) :
    ∃ k : ℕ, k ≤ 1116 ∧ Nat.Prime (k * sigma 1116 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 1116 = 2912 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1117 (_h1 : 1 ≤ 1117) :
    ∃ k : ℕ, k ≤ 1117 ∧ Nat.Prime (k * sigma 1117 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1117 = 1118 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1118 (_h1 : 1 ≤ 1118) :
    ∃ k : ℕ, k ≤ 1118 ∧ Nat.Prime (k * sigma 1118 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 1118 = 1848 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1119 (_h1 : 1 ≤ 1119) :
    ∃ k : ℕ, k ≤ 1119 ∧ Nat.Prime (k * sigma 1119 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 1119 = 1496 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1120 (_h1 : 1 ≤ 1120) :
    ∃ k : ℕ, k ≤ 1120 ∧ Nat.Prime (k * sigma 1120 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 1120 = 3024 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1121 (_h1 : 1 ≤ 1121) :
    ∃ k : ℕ, k ≤ 1121 ∧ Nat.Prime (k * sigma 1121 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1121 = 1200 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1122 (_h1 : 1 ≤ 1122) :
    ∃ k : ℕ, k ≤ 1122 ∧ Nat.Prime (k * sigma 1122 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1122 = 2592 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1123 (_h1 : 1 ≤ 1123) :
    ∃ k : ℕ, k ≤ 1123 ∧ Nat.Prime (k * sigma 1123 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 1123 = 1124 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1124 (_h1 : 1 ≤ 1124) :
    ∃ k : ℕ, k ≤ 1124 ∧ Nat.Prime (k * sigma 1124 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 1124 = 1974 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1125 (_h1 : 1 ≤ 1125) :
    ∃ k : ℕ, k ≤ 1125 ∧ Nat.Prime (k * sigma 1125 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1125 = 2028 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1126 (_h1 : 1 ≤ 1126) :
    ∃ k : ℕ, k ≤ 1126 ∧ Nat.Prime (k * sigma 1126 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1126 = 1692 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1127 (_h1 : 1 ≤ 1127) :
    ∃ k : ℕ, k ≤ 1127 ∧ Nat.Prime (k * sigma 1127 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 1127 = 1368 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1128 (_h1 : 1 ≤ 1128) :
    ∃ k : ℕ, k ≤ 1128 ∧ Nat.Prime (k * sigma 1128 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 1128 = 2880 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1129 (_h1 : 1 ≤ 1129) :
    ∃ k : ℕ, k ≤ 1129 ∧ Nat.Prime (k * sigma 1129 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 1129 = 1130 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_1130 (_h1 : 1 ≤ 1130) :
    ∃ k : ℕ, k ≤ 1130 ∧ Nat.Prime (k * sigma 1130 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 1130 = 2052 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num

private theorem block_981_1005 (n : ℕ) (hlo : 981 ≤ n) (hhi : n ≤ 1005) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
  · exact exists_981 h0
  · exact exists_982 h0
  · exact exists_983 h0
  · exact exists_984 h0
  · exact exists_985 h0
  · exact exists_986 h0
  · exact exists_987 h0
  · exact exists_988 h0
  · exact exists_989 h0
  · exact exists_990 h0
  · exact exists_991 h0
  · exact exists_992 h0
  · exact exists_993 h0
  · exact exists_994 h0
  · exact exists_995 h0
  · exact exists_996 h0
  · exact exists_997 h0
  · exact exists_998 h0
  · exact exists_999 h0
  · exact exists_1000 h0
  · exact exists_1001 h0
  · exact exists_1002 h0
  · exact exists_1003 h0
  · exact exists_1004 h0
  · exact exists_1005 h0
private theorem block_1006_1030 (n : ℕ) (hlo : 1006 ≤ n) (hhi : n ≤ 1030) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
  · exact exists_1006 h0
  · exact exists_1007 h0
  · exact exists_1008 h0
  · exact exists_1009 h0
  · exact exists_1010 h0
  · exact exists_1011 h0
  · exact exists_1012 h0
  · exact exists_1013 h0
  · exact exists_1014 h0
  · exact exists_1015 h0
  · exact exists_1016 h0
  · exact exists_1017 h0
  · exact exists_1018 h0
  · exact exists_1019 h0
  · exact exists_1020 h0
  · exact exists_1021 h0
  · exact exists_1022 h0
  · exact exists_1023 h0
  · exact exists_1024 h0
  · exact exists_1025 h0
  · exact exists_1026 h0
  · exact exists_1027 h0
  · exact exists_1028 h0
  · exact exists_1029 h0
  · exact exists_1030 h0
private theorem block_1031_1055 (n : ℕ) (hlo : 1031 ≤ n) (hhi : n ≤ 1055) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
  · exact exists_1031 h0
  · exact exists_1032 h0
  · exact exists_1033 h0
  · exact exists_1034 h0
  · exact exists_1035 h0
  · exact exists_1036 h0
  · exact exists_1037 h0
  · exact exists_1038 h0
  · exact exists_1039 h0
  · exact exists_1040 h0
  · exact exists_1041 h0
  · exact exists_1042 h0
  · exact exists_1043 h0
  · exact exists_1044 h0
  · exact exists_1045 h0
  · exact exists_1046 h0
  · exact exists_1047 h0
  · exact exists_1048 h0
  · exact exists_1049 h0
  · exact exists_1050 h0
  · exact exists_1051 h0
  · exact exists_1052 h0
  · exact exists_1053 h0
  · exact exists_1054 h0
  · exact exists_1055 h0
private theorem block_1056_1080 (n : ℕ) (hlo : 1056 ≤ n) (hhi : n ≤ 1080) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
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
  · exact exists_1080 h0
private theorem block_1081_1105 (n : ℕ) (hlo : 1081 ≤ n) (hhi : n ≤ 1105) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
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
  · exact exists_1105 h0
private theorem block_1106_1130 (n : ℕ) (hlo : 1106 ≤ n) (hhi : n ≤ 1130) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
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
  · exact exists_1130 h0

private theorem of_range (n : ℕ) (hlo : 981 ≤ n) (hN : n ≤ 1130) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  rcases Nat.lt_or_ge n 1006 with h1006 | h1006
  · exact block_981_1005 n hlo (Nat.lt_succ_iff.mp h1006) h0
  rcases Nat.lt_or_ge n 1031 with h1031 | h1031
  · exact block_1006_1030 n h1006 (Nat.lt_succ_iff.mp h1031) h0
  rcases Nat.lt_or_ge n 1056 with h1056 | h1056
  · exact block_1031_1055 n h1031 (Nat.lt_succ_iff.mp h1056) h0
  rcases Nat.lt_or_ge n 1081 with h1081 | h1081
  · exact block_1056_1080 n h1056 (Nat.lt_succ_iff.mp h1081) h0
  rcases Nat.lt_or_ge n 1106 with h1106 | h1106
  · exact block_1081_1105 n h1081 (Nat.lt_succ_iff.mp h1106) h0
  exact block_1106_1130 n h1106 hN h0

def H1 : Prop := ∀ n : ℕ, 980 < n → n ≤ 1130 → 1 ≤ n → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1)

def H2 : Prop := ∀ n : ℕ, 1130 < n → 1 ≤ n → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 981 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1130
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
