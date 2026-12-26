import OMAReductions.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a064915.R1.H2.R1.H1.R1.H2.R1.H2.R1 at m = 1100 (cases in [951, 1100]). -/

namespace OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_951 (hd : (¬ 3 ∣ 951)) : ∃ q : ℕ, q.Prime ∧ (2 * 951 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_952 (hd : (¬ 3 ∣ 952)) : ∃ q : ℕ, q.Prime ∧ (2 * 952 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_953 (hd : (¬ 3 ∣ 953)) : ∃ q : ℕ, q.Prime ∧ (2 * 953 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_954 (hd : (¬ 3 ∣ 954)) : ∃ q : ℕ, q.Prime ∧ (2 * 954 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_955 (hd : (¬ 3 ∣ 955)) : ∃ q : ℕ, q.Prime ∧ (2 * 955 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_956 (hd : (¬ 3 ∣ 956)) : ∃ q : ℕ, q.Prime ∧ (2 * 956 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_957 (hd : (¬ 3 ∣ 957)) : ∃ q : ℕ, q.Prime ∧ (2 * 957 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_958 (hd : (¬ 3 ∣ 958)) : ∃ q : ℕ, q.Prime ∧ (2 * 958 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_959 (hd : (¬ 3 ∣ 959)) : ∃ q : ℕ, q.Prime ∧ (2 * 959 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_960 (hd : (¬ 3 ∣ 960)) : ∃ q : ℕ, q.Prime ∧ (2 * 960 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_961 (hd : (¬ 3 ∣ 961)) : ∃ q : ℕ, q.Prime ∧ (2 * 961 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_962 (hd : (¬ 3 ∣ 962)) : ∃ q : ℕ, q.Prime ∧ (2 * 962 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_963 (hd : (¬ 3 ∣ 963)) : ∃ q : ℕ, q.Prime ∧ (2 * 963 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_964 (hd : (¬ 3 ∣ 964)) : ∃ q : ℕ, q.Prime ∧ (2 * 964 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_965 (hd : (¬ 3 ∣ 965)) : ∃ q : ℕ, q.Prime ∧ (2 * 965 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_966 (hd : (¬ 3 ∣ 966)) : ∃ q : ℕ, q.Prime ∧ (2 * 966 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_967 (hd : (¬ 3 ∣ 967)) : ∃ q : ℕ, q.Prime ∧ (2 * 967 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_968 (hd : (¬ 3 ∣ 968)) : ∃ q : ℕ, q.Prime ∧ (2 * 968 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_969 (hd : (¬ 3 ∣ 969)) : ∃ q : ℕ, q.Prime ∧ (2 * 969 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_970 (hd : (¬ 3 ∣ 970)) : ∃ q : ℕ, q.Prime ∧ (2 * 970 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_971 (hd : (¬ 3 ∣ 971)) : ∃ q : ℕ, q.Prime ∧ (2 * 971 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_972 (hd : (¬ 3 ∣ 972)) : ∃ q : ℕ, q.Prime ∧ (2 * 972 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_973 (hd : (¬ 3 ∣ 973)) : ∃ q : ℕ, q.Prime ∧ (2 * 973 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_974 (hd : (¬ 3 ∣ 974)) : ∃ q : ℕ, q.Prime ∧ (2 * 974 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_975 (hd : (¬ 3 ∣ 975)) : ∃ q : ℕ, q.Prime ∧ (2 * 975 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_976 (hd : (¬ 3 ∣ 976)) : ∃ q : ℕ, q.Prime ∧ (2 * 976 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_977 (hd : (¬ 3 ∣ 977)) : ∃ q : ℕ, q.Prime ∧ (2 * 977 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_978 (hd : (¬ 3 ∣ 978)) : ∃ q : ℕ, q.Prime ∧ (2 * 978 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_979 (hd : (¬ 3 ∣ 979)) : ∃ q : ℕ, q.Prime ∧ (2 * 979 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_980 (hd : (¬ 3 ∣ 980)) : ∃ q : ℕ, q.Prime ∧ (2 * 980 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_981 (hd : (¬ 3 ∣ 981)) : ∃ q : ℕ, q.Prime ∧ (2 * 981 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_982 (hd : (¬ 3 ∣ 982)) : ∃ q : ℕ, q.Prime ∧ (2 * 982 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_983 (hd : (¬ 3 ∣ 983)) : ∃ q : ℕ, q.Prime ∧ (2 * 983 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_984 (hd : (¬ 3 ∣ 984)) : ∃ q : ℕ, q.Prime ∧ (2 * 984 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_985 (hd : (¬ 3 ∣ 985)) : ∃ q : ℕ, q.Prime ∧ (2 * 985 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_986 (hd : (¬ 3 ∣ 986)) : ∃ q : ℕ, q.Prime ∧ (2 * 986 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_987 (hd : (¬ 3 ∣ 987)) : ∃ q : ℕ, q.Prime ∧ (2 * 987 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_988 (hd : (¬ 3 ∣ 988)) : ∃ q : ℕ, q.Prime ∧ (2 * 988 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_989 (hd : (¬ 3 ∣ 989)) : ∃ q : ℕ, q.Prime ∧ (2 * 989 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_990 (hd : (¬ 3 ∣ 990)) : ∃ q : ℕ, q.Prime ∧ (2 * 990 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_991 (hd : (¬ 3 ∣ 991)) : ∃ q : ℕ, q.Prime ∧ (2 * 991 - q * 9).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_992 (hd : (¬ 3 ∣ 992)) : ∃ q : ℕ, q.Prime ∧ (2 * 992 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_993 (hd : (¬ 3 ∣ 993)) : ∃ q : ℕ, q.Prime ∧ (2 * 993 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_994 (hd : (¬ 3 ∣ 994)) : ∃ q : ℕ, q.Prime ∧ (2 * 994 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_995 (hd : (¬ 3 ∣ 995)) : ∃ q : ℕ, q.Prime ∧ (2 * 995 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_996 (hd : (¬ 3 ∣ 996)) : ∃ q : ℕ, q.Prime ∧ (2 * 996 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_997 (hd : (¬ 3 ∣ 997)) : ∃ q : ℕ, q.Prime ∧ (2 * 997 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_998 (hd : (¬ 3 ∣ 998)) : ∃ q : ℕ, q.Prime ∧ (2 * 998 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_999 (hd : (¬ 3 ∣ 999)) : ∃ q : ℕ, q.Prime ∧ (2 * 999 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1000 (hd : (¬ 3 ∣ 1000)) : ∃ q : ℕ, q.Prime ∧ (2 * 1000 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1001 (hd : (¬ 3 ∣ 1001)) : ∃ q : ℕ, q.Prime ∧ (2 * 1001 - q * 9).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1002 (hd : (¬ 3 ∣ 1002)) : ∃ q : ℕ, q.Prime ∧ (2 * 1002 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1003 (hd : (¬ 3 ∣ 1003)) : ∃ q : ℕ, q.Prime ∧ (2 * 1003 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1004 (hd : (¬ 3 ∣ 1004)) : ∃ q : ℕ, q.Prime ∧ (2 * 1004 - q * 9).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_1005 (hd : (¬ 3 ∣ 1005)) : ∃ q : ℕ, q.Prime ∧ (2 * 1005 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1006 (hd : (¬ 3 ∣ 1006)) : ∃ q : ℕ, q.Prime ∧ (2 * 1006 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1007 (hd : (¬ 3 ∣ 1007)) : ∃ q : ℕ, q.Prime ∧ (2 * 1007 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1008 (hd : (¬ 3 ∣ 1008)) : ∃ q : ℕ, q.Prime ∧ (2 * 1008 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1009 (hd : (¬ 3 ∣ 1009)) : ∃ q : ℕ, q.Prime ∧ (2 * 1009 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1010 (hd : (¬ 3 ∣ 1010)) : ∃ q : ℕ, q.Prime ∧ (2 * 1010 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1011 (hd : (¬ 3 ∣ 1011)) : ∃ q : ℕ, q.Prime ∧ (2 * 1011 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1012 (hd : (¬ 3 ∣ 1012)) : ∃ q : ℕ, q.Prime ∧ (2 * 1012 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1013 (hd : (¬ 3 ∣ 1013)) : ∃ q : ℕ, q.Prime ∧ (2 * 1013 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1014 (hd : (¬ 3 ∣ 1014)) : ∃ q : ℕ, q.Prime ∧ (2 * 1014 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1015 (hd : (¬ 3 ∣ 1015)) : ∃ q : ℕ, q.Prime ∧ (2 * 1015 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1016 (hd : (¬ 3 ∣ 1016)) : ∃ q : ℕ, q.Prime ∧ (2 * 1016 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1017 (hd : (¬ 3 ∣ 1017)) : ∃ q : ℕ, q.Prime ∧ (2 * 1017 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1018 (hd : (¬ 3 ∣ 1018)) : ∃ q : ℕ, q.Prime ∧ (2 * 1018 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1019 (hd : (¬ 3 ∣ 1019)) : ∃ q : ℕ, q.Prime ∧ (2 * 1019 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1020 (hd : (¬ 3 ∣ 1020)) : ∃ q : ℕ, q.Prime ∧ (2 * 1020 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1021 (hd : (¬ 3 ∣ 1021)) : ∃ q : ℕ, q.Prime ∧ (2 * 1021 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1022 (hd : (¬ 3 ∣ 1022)) : ∃ q : ℕ, q.Prime ∧ (2 * 1022 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1023 (hd : (¬ 3 ∣ 1023)) : ∃ q : ℕ, q.Prime ∧ (2 * 1023 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1024 (hd : (¬ 3 ∣ 1024)) : ∃ q : ℕ, q.Prime ∧ (2 * 1024 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1025 (hd : (¬ 3 ∣ 1025)) : ∃ q : ℕ, q.Prime ∧ (2 * 1025 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1026 (hd : (¬ 3 ∣ 1026)) : ∃ q : ℕ, q.Prime ∧ (2 * 1026 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1027 (hd : (¬ 3 ∣ 1027)) : ∃ q : ℕ, q.Prime ∧ (2 * 1027 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1028 (hd : (¬ 3 ∣ 1028)) : ∃ q : ℕ, q.Prime ∧ (2 * 1028 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1029 (hd : (¬ 3 ∣ 1029)) : ∃ q : ℕ, q.Prime ∧ (2 * 1029 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1030 (hd : (¬ 3 ∣ 1030)) : ∃ q : ℕ, q.Prime ∧ (2 * 1030 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1031 (hd : (¬ 3 ∣ 1031)) : ∃ q : ℕ, q.Prime ∧ (2 * 1031 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1032 (hd : (¬ 3 ∣ 1032)) : ∃ q : ℕ, q.Prime ∧ (2 * 1032 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1033 (hd : (¬ 3 ∣ 1033)) : ∃ q : ℕ, q.Prime ∧ (2 * 1033 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1034 (hd : (¬ 3 ∣ 1034)) : ∃ q : ℕ, q.Prime ∧ (2 * 1034 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1035 (hd : (¬ 3 ∣ 1035)) : ∃ q : ℕ, q.Prime ∧ (2 * 1035 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1036 (hd : (¬ 3 ∣ 1036)) : ∃ q : ℕ, q.Prime ∧ (2 * 1036 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1037 (hd : (¬ 3 ∣ 1037)) : ∃ q : ℕ, q.Prime ∧ (2 * 1037 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1038 (hd : (¬ 3 ∣ 1038)) : ∃ q : ℕ, q.Prime ∧ (2 * 1038 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1039 (hd : (¬ 3 ∣ 1039)) : ∃ q : ℕ, q.Prime ∧ (2 * 1039 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1040 (hd : (¬ 3 ∣ 1040)) : ∃ q : ℕ, q.Prime ∧ (2 * 1040 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1041 (hd : (¬ 3 ∣ 1041)) : ∃ q : ℕ, q.Prime ∧ (2 * 1041 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1042 (hd : (¬ 3 ∣ 1042)) : ∃ q : ℕ, q.Prime ∧ (2 * 1042 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1043 (hd : (¬ 3 ∣ 1043)) : ∃ q : ℕ, q.Prime ∧ (2 * 1043 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1044 (hd : (¬ 3 ∣ 1044)) : ∃ q : ℕ, q.Prime ∧ (2 * 1044 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1045 (hd : (¬ 3 ∣ 1045)) : ∃ q : ℕ, q.Prime ∧ (2 * 1045 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1046 (hd : (¬ 3 ∣ 1046)) : ∃ q : ℕ, q.Prime ∧ (2 * 1046 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1047 (hd : (¬ 3 ∣ 1047)) : ∃ q : ℕ, q.Prime ∧ (2 * 1047 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1048 (hd : (¬ 3 ∣ 1048)) : ∃ q : ℕ, q.Prime ∧ (2 * 1048 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1049 (hd : (¬ 3 ∣ 1049)) : ∃ q : ℕ, q.Prime ∧ (2 * 1049 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1050 (hd : (¬ 3 ∣ 1050)) : ∃ q : ℕ, q.Prime ∧ (2 * 1050 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1051 (hd : (¬ 3 ∣ 1051)) : ∃ q : ℕ, q.Prime ∧ (2 * 1051 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1052 (hd : (¬ 3 ∣ 1052)) : ∃ q : ℕ, q.Prime ∧ (2 * 1052 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1053 (hd : (¬ 3 ∣ 1053)) : ∃ q : ℕ, q.Prime ∧ (2 * 1053 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1054 (hd : (¬ 3 ∣ 1054)) : ∃ q : ℕ, q.Prime ∧ (2 * 1054 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1055 (hd : (¬ 3 ∣ 1055)) : ∃ q : ℕ, q.Prime ∧ (2 * 1055 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1056 (hd : (¬ 3 ∣ 1056)) : ∃ q : ℕ, q.Prime ∧ (2 * 1056 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1057 (hd : (¬ 3 ∣ 1057)) : ∃ q : ℕ, q.Prime ∧ (2 * 1057 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1058 (hd : (¬ 3 ∣ 1058)) : ∃ q : ℕ, q.Prime ∧ (2 * 1058 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1059 (hd : (¬ 3 ∣ 1059)) : ∃ q : ℕ, q.Prime ∧ (2 * 1059 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1060 (hd : (¬ 3 ∣ 1060)) : ∃ q : ℕ, q.Prime ∧ (2 * 1060 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1061 (hd : (¬ 3 ∣ 1061)) : ∃ q : ℕ, q.Prime ∧ (2 * 1061 - q * 9).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1062 (hd : (¬ 3 ∣ 1062)) : ∃ q : ℕ, q.Prime ∧ (2 * 1062 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1063 (hd : (¬ 3 ∣ 1063)) : ∃ q : ℕ, q.Prime ∧ (2 * 1063 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1064 (hd : (¬ 3 ∣ 1064)) : ∃ q : ℕ, q.Prime ∧ (2 * 1064 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1065 (hd : (¬ 3 ∣ 1065)) : ∃ q : ℕ, q.Prime ∧ (2 * 1065 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1066 (hd : (¬ 3 ∣ 1066)) : ∃ q : ℕ, q.Prime ∧ (2 * 1066 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1067 (hd : (¬ 3 ∣ 1067)) : ∃ q : ℕ, q.Prime ∧ (2 * 1067 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1068 (hd : (¬ 3 ∣ 1068)) : ∃ q : ℕ, q.Prime ∧ (2 * 1068 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1069 (hd : (¬ 3 ∣ 1069)) : ∃ q : ℕ, q.Prime ∧ (2 * 1069 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1070 (hd : (¬ 3 ∣ 1070)) : ∃ q : ℕ, q.Prime ∧ (2 * 1070 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1071 (hd : (¬ 3 ∣ 1071)) : ∃ q : ℕ, q.Prime ∧ (2 * 1071 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1072 (hd : (¬ 3 ∣ 1072)) : ∃ q : ℕ, q.Prime ∧ (2 * 1072 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1073 (hd : (¬ 3 ∣ 1073)) : ∃ q : ℕ, q.Prime ∧ (2 * 1073 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1074 (hd : (¬ 3 ∣ 1074)) : ∃ q : ℕ, q.Prime ∧ (2 * 1074 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1075 (hd : (¬ 3 ∣ 1075)) : ∃ q : ℕ, q.Prime ∧ (2 * 1075 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1076 (hd : (¬ 3 ∣ 1076)) : ∃ q : ℕ, q.Prime ∧ (2 * 1076 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1077 (hd : (¬ 3 ∣ 1077)) : ∃ q : ℕ, q.Prime ∧ (2 * 1077 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1078 (hd : (¬ 3 ∣ 1078)) : ∃ q : ℕ, q.Prime ∧ (2 * 1078 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1079 (hd : (¬ 3 ∣ 1079)) : ∃ q : ℕ, q.Prime ∧ (2 * 1079 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1080 (hd : (¬ 3 ∣ 1080)) : ∃ q : ℕ, q.Prime ∧ (2 * 1080 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1081 (hd : (¬ 3 ∣ 1081)) : ∃ q : ℕ, q.Prime ∧ (2 * 1081 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1082 (hd : (¬ 3 ∣ 1082)) : ∃ q : ℕ, q.Prime ∧ (2 * 1082 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1083 (hd : (¬ 3 ∣ 1083)) : ∃ q : ℕ, q.Prime ∧ (2 * 1083 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1084 (hd : (¬ 3 ∣ 1084)) : ∃ q : ℕ, q.Prime ∧ (2 * 1084 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1085 (hd : (¬ 3 ∣ 1085)) : ∃ q : ℕ, q.Prime ∧ (2 * 1085 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1086 (hd : (¬ 3 ∣ 1086)) : ∃ q : ℕ, q.Prime ∧ (2 * 1086 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1087 (hd : (¬ 3 ∣ 1087)) : ∃ q : ℕ, q.Prime ∧ (2 * 1087 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1088 (hd : (¬ 3 ∣ 1088)) : ∃ q : ℕ, q.Prime ∧ (2 * 1088 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1089 (hd : (¬ 3 ∣ 1089)) : ∃ q : ℕ, q.Prime ∧ (2 * 1089 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1090 (hd : (¬ 3 ∣ 1090)) : ∃ q : ℕ, q.Prime ∧ (2 * 1090 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1091 (hd : (¬ 3 ∣ 1091)) : ∃ q : ℕ, q.Prime ∧ (2 * 1091 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1092 (hd : (¬ 3 ∣ 1092)) : ∃ q : ℕ, q.Prime ∧ (2 * 1092 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1093 (hd : (¬ 3 ∣ 1093)) : ∃ q : ℕ, q.Prime ∧ (2 * 1093 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1094 (hd : (¬ 3 ∣ 1094)) : ∃ q : ℕ, q.Prime ∧ (2 * 1094 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1095 (hd : (¬ 3 ∣ 1095)) : ∃ q : ℕ, q.Prime ∧ (2 * 1095 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1096 (hd : (¬ 3 ∣ 1096)) : ∃ q : ℕ, q.Prime ∧ (2 * 1096 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1097 (hd : (¬ 3 ∣ 1097)) : ∃ q : ℕ, q.Prime ∧ (2 * 1097 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1098 (hd : (¬ 3 ∣ 1098)) : ∃ q : ℕ, q.Prime ∧ (2 * 1098 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1099 (hd : (¬ 3 ∣ 1099)) : ∃ q : ℕ, q.Prime ∧ (2 * 1099 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1100 (hd : (¬ 3 ∣ 1100)) : ∃ q : ℕ, q.Prime ∧ (2 * 1100 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩

private theorem block_951_975 (m : ℕ) (hlo : 951 ≤ m) (hhi : m ≤ 975) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_951 h0
  · exact exists_952 h0
  · exact exists_953 h0
  · exact exists_954 h0
  · exact exists_955 h0
  · exact exists_956 h0
  · exact exists_957 h0
  · exact exists_958 h0
  · exact exists_959 h0
  · exact exists_960 h0
  · exact exists_961 h0
  · exact exists_962 h0
  · exact exists_963 h0
  · exact exists_964 h0
  · exact exists_965 h0
  · exact exists_966 h0
  · exact exists_967 h0
  · exact exists_968 h0
  · exact exists_969 h0
  · exact exists_970 h0
  · exact exists_971 h0
  · exact exists_972 h0
  · exact exists_973 h0
  · exact exists_974 h0
  · exact exists_975 h0
private theorem block_976_1000 (m : ℕ) (hlo : 976 ≤ m) (hhi : m ≤ 1000) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_976 h0
  · exact exists_977 h0
  · exact exists_978 h0
  · exact exists_979 h0
  · exact exists_980 h0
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
private theorem block_1001_1025 (m : ℕ) (hlo : 1001 ≤ m) (hhi : m ≤ 1025) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_1001 h0
  · exact exists_1002 h0
  · exact exists_1003 h0
  · exact exists_1004 h0
  · exact exists_1005 h0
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
private theorem block_1026_1050 (m : ℕ) (hlo : 1026 ≤ m) (hhi : m ≤ 1050) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_1026 h0
  · exact exists_1027 h0
  · exact exists_1028 h0
  · exact exists_1029 h0
  · exact exists_1030 h0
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
private theorem block_1051_1075 (m : ℕ) (hlo : 1051 ≤ m) (hhi : m ≤ 1075) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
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
private theorem block_1076_1100 (m : ℕ) (hlo : 1076 ≤ m) (hhi : m ≤ 1100) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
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

private theorem of_range (m : ℕ) (hlo : 951 ≤ m) (hN : m ≤ 1100) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  rcases Nat.lt_or_ge m 976 with h976 | h976
  · exact block_951_975 m hlo (Nat.lt_succ_iff.mp h976) h0
  rcases Nat.lt_or_ge m 1001 with h1001 | h1001
  · exact block_976_1000 m h976 (Nat.lt_succ_iff.mp h1001) h0
  rcases Nat.lt_or_ge m 1026 with h1026 | h1026
  · exact block_1001_1025 m h1001 (Nat.lt_succ_iff.mp h1026) h0
  rcases Nat.lt_or_ge m 1051 with h1051 | h1051
  · exact block_1026_1050 m h1026 (Nat.lt_succ_iff.mp h1051) h0
  rcases Nat.lt_or_ge m 1076 with h1076 | h1076
  · exact block_1051_1075 m h1051 (Nat.lt_succ_iff.mp h1076) h0
  exact block_1076_1100 m h1076 hN h0

def H1 : Prop := ∀ m : ℕ, 950 < m → m ≤ 1100 → (¬ 3 ∣ m) → ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime

def H2 : Prop := ∀ m : ℕ, 1100 < m → (¬ 3 ∣ m) → ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 951 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 1100
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
