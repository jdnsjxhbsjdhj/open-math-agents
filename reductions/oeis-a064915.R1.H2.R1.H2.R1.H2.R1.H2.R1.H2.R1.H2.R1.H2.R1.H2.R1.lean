import OMAReductions.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a064915.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 1130 (cases in [981, 1130]). -/

namespace OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_981 (hd : (¬ 5 ∣ 981)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 981 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_982 (hd : (¬ 5 ∣ 982)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 982 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_983 (hd : (¬ 5 ∣ 983)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 983 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_984 (hd : (¬ 5 ∣ 984)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 984 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_985 (hd : (¬ 5 ∣ 985)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 985 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_986 (hd : (¬ 5 ∣ 986)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 986 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_987 (hd : (¬ 5 ∣ 987)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 987 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_988 (hd : (¬ 5 ∣ 988)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 988 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_989 (hd : (¬ 5 ∣ 989)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 989 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_990 (hd : (¬ 5 ∣ 990)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 990 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_991 (hd : (¬ 5 ∣ 991)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 991 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_992 (hd : (¬ 5 ∣ 992)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 992 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_993 (hd : (¬ 5 ∣ 993)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 993 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_994 (hd : (¬ 5 ∣ 994)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 994 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_995 (hd : (¬ 5 ∣ 995)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 995 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_996 (hd : (¬ 5 ∣ 996)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 996 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_997 (hd : (¬ 5 ∣ 997)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 997 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_998 (hd : (¬ 5 ∣ 998)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 998 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_999 (hd : (¬ 5 ∣ 999)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 999 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1000 (hd : (¬ 5 ∣ 1000)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1000 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1001 (hd : (¬ 5 ∣ 1001)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1001 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1002 (hd : (¬ 5 ∣ 1002)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1002 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1003 (hd : (¬ 5 ∣ 1003)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1003 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1004 (hd : (¬ 5 ∣ 1004)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1004 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1005 (hd : (¬ 5 ∣ 1005)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1005 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1006 (hd : (¬ 5 ∣ 1006)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1006 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1007 (hd : (¬ 5 ∣ 1007)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1007 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1008 (hd : (¬ 5 ∣ 1008)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1008 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1009 (hd : (¬ 5 ∣ 1009)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1009 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1010 (hd : (¬ 5 ∣ 1010)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1010 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1011 (hd : (¬ 5 ∣ 1011)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1011 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1012 (hd : (¬ 5 ∣ 1012)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1012 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1013 (hd : (¬ 5 ∣ 1013)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1013 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1014 (hd : (¬ 5 ∣ 1014)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1014 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1015 (hd : (¬ 5 ∣ 1015)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1015 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1016 (hd : (¬ 5 ∣ 1016)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1016 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1017 (hd : (¬ 5 ∣ 1017)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1017 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1018 (hd : (¬ 5 ∣ 1018)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1018 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1019 (hd : (¬ 5 ∣ 1019)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1019 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1020 (hd : (¬ 5 ∣ 1020)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1020 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1021 (hd : (¬ 5 ∣ 1021)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1021 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1022 (hd : (¬ 5 ∣ 1022)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1022 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1023 (hd : (¬ 5 ∣ 1023)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1023 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1024 (hd : (¬ 5 ∣ 1024)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1024 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1025 (hd : (¬ 5 ∣ 1025)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1025 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1026 (hd : (¬ 5 ∣ 1026)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1026 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1027 (hd : (¬ 5 ∣ 1027)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1027 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1028 (hd : (¬ 5 ∣ 1028)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1028 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1029 (hd : (¬ 5 ∣ 1029)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1029 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1030 (hd : (¬ 5 ∣ 1030)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1030 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1031 (hd : (¬ 5 ∣ 1031)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1031 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1032 (hd : (¬ 5 ∣ 1032)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1032 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1033 (hd : (¬ 5 ∣ 1033)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1033 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1034 (hd : (¬ 5 ∣ 1034)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1034 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1035 (hd : (¬ 5 ∣ 1035)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1035 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1036 (hd : (¬ 5 ∣ 1036)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1036 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1037 (hd : (¬ 5 ∣ 1037)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1037 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1038 (hd : (¬ 5 ∣ 1038)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1038 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1039 (hd : (¬ 5 ∣ 1039)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1039 - q * 25).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_1040 (hd : (¬ 5 ∣ 1040)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1040 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1041 (hd : (¬ 5 ∣ 1041)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1041 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1042 (hd : (¬ 5 ∣ 1042)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1042 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1043 (hd : (¬ 5 ∣ 1043)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1043 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1044 (hd : (¬ 5 ∣ 1044)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1044 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1045 (hd : (¬ 5 ∣ 1045)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1045 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1046 (hd : (¬ 5 ∣ 1046)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1046 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1047 (hd : (¬ 5 ∣ 1047)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1047 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1048 (hd : (¬ 5 ∣ 1048)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1048 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1049 (hd : (¬ 5 ∣ 1049)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1049 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1050 (hd : (¬ 5 ∣ 1050)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1050 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1051 (hd : (¬ 5 ∣ 1051)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1051 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1052 (hd : (¬ 5 ∣ 1052)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1052 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1053 (hd : (¬ 5 ∣ 1053)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1053 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1054 (hd : (¬ 5 ∣ 1054)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1054 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1055 (hd : (¬ 5 ∣ 1055)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1055 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1056 (hd : (¬ 5 ∣ 1056)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1056 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1057 (hd : (¬ 5 ∣ 1057)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1057 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1058 (hd : (¬ 5 ∣ 1058)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1058 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1059 (hd : (¬ 5 ∣ 1059)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1059 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1060 (hd : (¬ 5 ∣ 1060)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1060 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1061 (hd : (¬ 5 ∣ 1061)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1061 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1062 (hd : (¬ 5 ∣ 1062)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1062 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1063 (hd : (¬ 5 ∣ 1063)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1063 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1064 (hd : (¬ 5 ∣ 1064)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1064 - q * 25).Prime :=
  ⟨29, by norm_num, by norm_num⟩
private theorem exists_1065 (hd : (¬ 5 ∣ 1065)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1065 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1066 (hd : (¬ 5 ∣ 1066)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1066 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1067 (hd : (¬ 5 ∣ 1067)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1067 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1068 (hd : (¬ 5 ∣ 1068)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1068 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1069 (hd : (¬ 5 ∣ 1069)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1069 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1070 (hd : (¬ 5 ∣ 1070)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1070 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1071 (hd : (¬ 5 ∣ 1071)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1071 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1072 (hd : (¬ 5 ∣ 1072)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1072 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1073 (hd : (¬ 5 ∣ 1073)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1073 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1074 (hd : (¬ 5 ∣ 1074)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1074 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1075 (hd : (¬ 5 ∣ 1075)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1075 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1076 (hd : (¬ 5 ∣ 1076)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1076 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1077 (hd : (¬ 5 ∣ 1077)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1077 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1078 (hd : (¬ 5 ∣ 1078)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1078 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1079 (hd : (¬ 5 ∣ 1079)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1079 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1080 (hd : (¬ 5 ∣ 1080)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1080 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1081 (hd : (¬ 5 ∣ 1081)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1081 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1082 (hd : (¬ 5 ∣ 1082)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1082 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1083 (hd : (¬ 5 ∣ 1083)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1083 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1084 (hd : (¬ 5 ∣ 1084)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1084 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1085 (hd : (¬ 5 ∣ 1085)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1085 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1086 (hd : (¬ 5 ∣ 1086)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1086 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1087 (hd : (¬ 5 ∣ 1087)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1087 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1088 (hd : (¬ 5 ∣ 1088)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1088 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1089 (hd : (¬ 5 ∣ 1089)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1089 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1090 (hd : (¬ 5 ∣ 1090)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1090 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1091 (hd : (¬ 5 ∣ 1091)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1091 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1092 (hd : (¬ 5 ∣ 1092)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1092 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1093 (hd : (¬ 5 ∣ 1093)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1093 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1094 (hd : (¬ 5 ∣ 1094)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1094 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1095 (hd : (¬ 5 ∣ 1095)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1095 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1096 (hd : (¬ 5 ∣ 1096)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1096 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1097 (hd : (¬ 5 ∣ 1097)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1097 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1098 (hd : (¬ 5 ∣ 1098)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1098 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1099 (hd : (¬ 5 ∣ 1099)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1099 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1100 (hd : (¬ 5 ∣ 1100)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1100 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1101 (hd : (¬ 5 ∣ 1101)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1101 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1102 (hd : (¬ 5 ∣ 1102)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1102 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1103 (hd : (¬ 5 ∣ 1103)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1103 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1104 (hd : (¬ 5 ∣ 1104)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1104 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1105 (hd : (¬ 5 ∣ 1105)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1105 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1106 (hd : (¬ 5 ∣ 1106)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1106 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1107 (hd : (¬ 5 ∣ 1107)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1107 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1108 (hd : (¬ 5 ∣ 1108)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1108 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1109 (hd : (¬ 5 ∣ 1109)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1109 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1110 (hd : (¬ 5 ∣ 1110)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1110 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1111 (hd : (¬ 5 ∣ 1111)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1111 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1112 (hd : (¬ 5 ∣ 1112)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1112 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1113 (hd : (¬ 5 ∣ 1113)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1113 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1114 (hd : (¬ 5 ∣ 1114)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1114 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1115 (hd : (¬ 5 ∣ 1115)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1115 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1116 (hd : (¬ 5 ∣ 1116)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1116 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1117 (hd : (¬ 5 ∣ 1117)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1117 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1118 (hd : (¬ 5 ∣ 1118)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1118 - q * 25).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_1119 (hd : (¬ 5 ∣ 1119)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1119 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1120 (hd : (¬ 5 ∣ 1120)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1120 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1121 (hd : (¬ 5 ∣ 1121)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1121 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1122 (hd : (¬ 5 ∣ 1122)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1122 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1123 (hd : (¬ 5 ∣ 1123)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1123 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1124 (hd : (¬ 5 ∣ 1124)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1124 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1125 (hd : (¬ 5 ∣ 1125)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1125 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1126 (hd : (¬ 5 ∣ 1126)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1126 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1127 (hd : (¬ 5 ∣ 1127)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1127 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1128 (hd : (¬ 5 ∣ 1128)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1128 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1129 (hd : (¬ 5 ∣ 1129)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1129 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1130 (hd : (¬ 5 ∣ 1130)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1130 - q * 25).Prime :=
  absurd hd (by norm_num)

private theorem block_981_1005 (m : ℕ) (hlo : 981 ≤ m) (hhi : m ≤ 1005) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
private theorem block_1006_1030 (m : ℕ) (hlo : 1006 ≤ m) (hhi : m ≤ 1030) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
private theorem block_1031_1055 (m : ℕ) (hlo : 1031 ≤ m) (hhi : m ≤ 1055) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
private theorem block_1056_1080 (m : ℕ) (hlo : 1056 ≤ m) (hhi : m ≤ 1080) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
private theorem block_1081_1105 (m : ℕ) (hlo : 1081 ≤ m) (hhi : m ≤ 1105) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
private theorem block_1106_1130 (m : ℕ) (hlo : 1106 ≤ m) (hhi : m ≤ 1130) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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

private theorem of_range (m : ℕ) (hlo : 981 ≤ m) (hN : m ≤ 1130) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  rcases Nat.lt_or_ge m 1006 with h1006 | h1006
  · exact block_981_1005 m hlo (Nat.lt_succ_iff.mp h1006) h0
  rcases Nat.lt_or_ge m 1031 with h1031 | h1031
  · exact block_1006_1030 m h1006 (Nat.lt_succ_iff.mp h1031) h0
  rcases Nat.lt_or_ge m 1056 with h1056 | h1056
  · exact block_1031_1055 m h1031 (Nat.lt_succ_iff.mp h1056) h0
  rcases Nat.lt_or_ge m 1081 with h1081 | h1081
  · exact block_1056_1080 m h1056 (Nat.lt_succ_iff.mp h1081) h0
  rcases Nat.lt_or_ge m 1106 with h1106 | h1106
  · exact block_1081_1105 m h1081 (Nat.lt_succ_iff.mp h1106) h0
  exact block_1106_1130 m h1106 hN h0

def H1 : Prop := ∀ m : ℕ, 980 < m → m ≤ 1130 → (¬ 5 ∣ m) → ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime

def H2 : Prop := ∀ m : ℕ, 1130 < m → (¬ 5 ∣ m) → ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 981 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 1130
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
