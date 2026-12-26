import OMAReductions.R_oeis_a132399_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a132399.R2.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1116 (cases in [967, 1116]). -/

open OMA.S_oeis_a132399

namespace OMA.R_oeis_a132399_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_967 (ho : Odd 967) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 967 :=
  ⟨967, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_968 (ho : Odd 968) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 968 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_969 (ho : Odd 969) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 969 :=
  ⟨941, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_970 (ho : Odd 970) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 970 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_971 (ho : Odd 971) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 971 :=
  ⟨971, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_972 (ho : Odd 972) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 972 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_973 (ho : Odd 973) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 973 :=
  ⟨967, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_974 (ho : Odd 974) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 974 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_975 (ho : Odd 975) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 975 :=
  ⟨947, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_976 (ho : Odd 976) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 976 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_977 (ho : Odd 977) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 977 :=
  ⟨977, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_978 (ho : Odd 978) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 978 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_979 (ho : Odd 979) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 979 :=
  ⟨859, 15, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_980 (ho : Odd 980) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 980 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_981 (ho : Odd 981) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 981 :=
  ⟨971, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_982 (ho : Odd 982) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 982 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_983 (ho : Odd 983) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 983 :=
  ⟨983, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_984 (ho : Odd 984) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 984 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_985 (ho : Odd 985) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 985 :=
  ⟨919, 11, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_986 (ho : Odd 986) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 986 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_987 (ho : Odd 987) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 987 :=
  ⟨977, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_988 (ho : Odd 988) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 988 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_989 (ho : Odd 989) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 989 :=
  ⟨983, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_990 (ho : Odd 990) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 990 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_991 (ho : Odd 991) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 991 :=
  ⟨991, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_992 (ho : Odd 992) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 992 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_993 (ho : Odd 993) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 993 :=
  ⟨983, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_994 (ho : Odd 994) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 994 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_995 (ho : Odd 995) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 995 :=
  ⟨967, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_996 (ho : Odd 996) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 996 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_997 (ho : Odd 997) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 997 :=
  ⟨997, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_998 (ho : Odd 998) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 998 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_999 (ho : Odd 999) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 999 :=
  ⟨971, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1000 (ho : Odd 1000) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1000 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1001 (ho : Odd 1001) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1001 :=
  ⟨991, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1002 (ho : Odd 1002) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1002 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1003 (ho : Odd 1003) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1003 :=
  ⟨997, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1004 (ho : Odd 1004) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1004 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1005 (ho : Odd 1005) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1005 :=
  ⟨977, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1006 (ho : Odd 1006) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1006 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1007 (ho : Odd 1007) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1007 :=
  ⟨997, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1008 (ho : Odd 1008) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1008 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1009 (ho : Odd 1009) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1009 :=
  ⟨1009, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1010 (ho : Odd 1010) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1010 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1011 (ho : Odd 1011) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1011 :=
  ⟨983, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1012 (ho : Odd 1012) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1012 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1013 (ho : Odd 1013) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1013 :=
  ⟨1013, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1014 (ho : Odd 1014) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1014 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1015 (ho : Odd 1015) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1015 :=
  ⟨1009, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1016 (ho : Odd 1016) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1016 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1017 (ho : Odd 1017) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1017 :=
  ⟨881, 16, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1018 (ho : Odd 1018) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1018 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1019 (ho : Odd 1019) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1019 :=
  ⟨1019, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1020 (ho : Odd 1020) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1020 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1021 (ho : Odd 1021) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1021 :=
  ⟨1021, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1022 (ho : Odd 1022) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1022 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1023 (ho : Odd 1023) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1023 :=
  ⟨1013, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1024 (ho : Odd 1024) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1024 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1025 (ho : Odd 1025) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1025 :=
  ⟨1019, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1026 (ho : Odd 1026) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1026 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1027 (ho : Odd 1027) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1027 :=
  ⟨1021, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1028 (ho : Odd 1028) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1028 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1029 (ho : Odd 1029) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1029 :=
  ⟨1019, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1030 (ho : Odd 1030) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1030 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1031 (ho : Odd 1031) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1031 :=
  ⟨1031, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1032 (ho : Odd 1032) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1032 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1033 (ho : Odd 1033) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1033 :=
  ⟨1033, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1034 (ho : Odd 1034) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1034 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1035 (ho : Odd 1035) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1035 :=
  ⟨89, 43, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1036 (ho : Odd 1036) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1036 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1037 (ho : Odd 1037) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1037 :=
  ⟨1031, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1038 (ho : Odd 1038) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1038 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1039 (ho : Odd 1039) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1039 :=
  ⟨1039, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1040 (ho : Odd 1040) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1040 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1041 (ho : Odd 1041) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1041 :=
  ⟨1031, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1042 (ho : Odd 1042) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1042 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1043 (ho : Odd 1043) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1043 :=
  ⟨1033, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1044 (ho : Odd 1044) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1044 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1045 (ho : Odd 1045) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1045 :=
  ⟨1039, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1046 (ho : Odd 1046) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1046 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1047 (ho : Odd 1047) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1047 :=
  ⟨1019, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1048 (ho : Odd 1048) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1048 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1049 (ho : Odd 1049) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1049 :=
  ⟨1049, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1050 (ho : Odd 1050) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1050 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1051 (ho : Odd 1051) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1051 :=
  ⟨1051, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1052 (ho : Odd 1052) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1052 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1053 (ho : Odd 1053) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1053 :=
  ⟨863, 19, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1054 (ho : Odd 1054) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1054 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1055 (ho : Odd 1055) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1055 :=
  ⟨1049, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1056 (ho : Odd 1056) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1056 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1057 (ho : Odd 1057) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1057 :=
  ⟨1051, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1058 (ho : Odd 1058) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1058 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1059 (ho : Odd 1059) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1059 :=
  ⟨1049, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1060 (ho : Odd 1060) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1060 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1061 (ho : Odd 1061) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1061 :=
  ⟨1061, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1062 (ho : Odd 1062) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1062 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1063 (ho : Odd 1063) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1063 :=
  ⟨1063, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1064 (ho : Odd 1064) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1064 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1065 (ho : Odd 1065) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1065 :=
  ⟨929, 16, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1066 (ho : Odd 1066) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1066 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1067 (ho : Odd 1067) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1067 :=
  ⟨1061, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1068 (ho : Odd 1068) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1068 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1069 (ho : Odd 1069) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1069 :=
  ⟨1069, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1070 (ho : Odd 1070) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1070 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1071 (ho : Odd 1071) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1071 :=
  ⟨1061, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1072 (ho : Odd 1072) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1072 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1073 (ho : Odd 1073) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1073 :=
  ⟨1063, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1074 (ho : Odd 1074) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1074 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1075 (ho : Odd 1075) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1075 :=
  ⟨1069, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1076 (ho : Odd 1076) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1076 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1077 (ho : Odd 1077) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1077 :=
  ⟨1049, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1078 (ho : Odd 1078) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1078 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1079 (ho : Odd 1079) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1079 :=
  ⟨1069, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1080 (ho : Odd 1080) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1080 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1081 (ho : Odd 1081) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1081 :=
  ⟨0, 46, Or.inl rfl, by norm_num [T]⟩
private theorem exists_1082 (ho : Odd 1082) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1082 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1083 (ho : Odd 1083) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1083 :=
  ⟨947, 16, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1084 (ho : Odd 1084) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1084 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1085 (ho : Odd 1085) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1085 :=
  ⟨1049, 8, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1086 (ho : Odd 1086) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1086 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1087 (ho : Odd 1087) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1087 :=
  ⟨1087, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1088 (ho : Odd 1088) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1088 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1089 (ho : Odd 1089) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1089 :=
  ⟨1061, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1090 (ho : Odd 1090) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1090 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1091 (ho : Odd 1091) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1091 :=
  ⟨1091, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1092 (ho : Odd 1092) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1092 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1093 (ho : Odd 1093) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1093 :=
  ⟨1093, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1094 (ho : Odd 1094) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1094 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1095 (ho : Odd 1095) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1095 :=
  ⟨599, 31, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1096 (ho : Odd 1096) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1096 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1097 (ho : Odd 1097) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1097 :=
  ⟨1097, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1098 (ho : Odd 1098) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1098 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1099 (ho : Odd 1099) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1099 :=
  ⟨1093, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1100 (ho : Odd 1100) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1100 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1101 (ho : Odd 1101) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1101 :=
  ⟨1091, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1102 (ho : Odd 1102) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1102 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1103 (ho : Odd 1103) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1103 :=
  ⟨1103, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1104 (ho : Odd 1104) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1104 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1105 (ho : Odd 1105) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1105 :=
  ⟨1069, 8, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1106 (ho : Odd 1106) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1106 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1107 (ho : Odd 1107) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1107 :=
  ⟨1097, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1108 (ho : Odd 1108) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1108 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1109 (ho : Odd 1109) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1109 :=
  ⟨1109, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1110 (ho : Odd 1110) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1110 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1111 (ho : Odd 1111) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1111 :=
  ⟨1033, 12, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1112 (ho : Odd 1112) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1112 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1113 (ho : Odd 1113) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1113 :=
  ⟨1103, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1114 (ho : Odd 1114) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1114 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_1115 (ho : Odd 1115) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1115 :=
  ⟨1109, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_1116 (ho : Odd 1116) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 1116 :=
  by rcases ho with ⟨j, hj⟩; omega

private theorem block_967_991 (n : ℕ) (hlo : 967 ≤ n) (hhi : n ≤ 991) (h0 : Odd n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_967 h0
  · exact exists_968 h0
  · exact exists_969 h0
  · exact exists_970 h0
  · exact exists_971 h0
  · exact exists_972 h0
  · exact exists_973 h0
  · exact exists_974 h0
  · exact exists_975 h0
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
private theorem block_992_1016 (n : ℕ) (hlo : 992 ≤ n) (hhi : n ≤ 1016) (h0 : Odd n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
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
private theorem block_1017_1041 (n : ℕ) (hlo : 1017 ≤ n) (hhi : n ≤ 1041) (h0 : Odd n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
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
private theorem block_1042_1066 (n : ℕ) (hlo : 1042 ≤ n) (hhi : n ≤ 1066) (h0 : Odd n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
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
private theorem block_1067_1091 (n : ℕ) (hlo : 1067 ≤ n) (hhi : n ≤ 1091) (h0 : Odd n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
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
private theorem block_1092_1116 (n : ℕ) (hlo : 1092 ≤ n) (hhi : n ≤ 1116) (h0 : Odd n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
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
  · exact exists_1110 h0
  · exact exists_1111 h0
  · exact exists_1112 h0
  · exact exists_1113 h0
  · exact exists_1114 h0
  · exact exists_1115 h0
  · exact exists_1116 h0

private theorem of_range (n : ℕ) (hlo : 967 ≤ n) (hN : n ≤ 1116) (h0 : Odd n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  rcases Nat.lt_or_ge n 992 with h992 | h992
  · exact block_967_991 n hlo (Nat.lt_succ_iff.mp h992) h0
  rcases Nat.lt_or_ge n 1017 with h1017 | h1017
  · exact block_992_1016 n h992 (Nat.lt_succ_iff.mp h1017) h0
  rcases Nat.lt_or_ge n 1042 with h1042 | h1042
  · exact block_1017_1041 n h1017 (Nat.lt_succ_iff.mp h1042) h0
  rcases Nat.lt_or_ge n 1067 with h1067 | h1067
  · exact block_1042_1066 n h1042 (Nat.lt_succ_iff.mp h1067) h0
  rcases Nat.lt_or_ge n 1092 with h1092 | h1092
  · exact block_1067_1091 n h1067 (Nat.lt_succ_iff.mp h1092) h0
  exact block_1092_1116 n h1092 hN h0

def H1 : Prop := ∀ n : ℕ, 966 < n → n ≤ 1116 → Odd n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

def H2 : Prop := ∀ n : ℕ, 1116 < n → Odd n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 967 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a132399_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1116
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a132399_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
