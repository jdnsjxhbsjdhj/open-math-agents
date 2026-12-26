import OMAReductions.R_oeis_a243374_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a243374.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1100 (cases in [951, 1100]). -/

namespace OMA.R_oeis_a243374_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a243374

private theorem exists_951 (_hpos : 0 < 951) (hd : 951 % 10 = 1 ∨ 951 % 10 = 3 ∨ 951 % 10 = 7 ∨ 951 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 951 k).Prime ∧ (cat k 951).Prime :=
  ⟨1, by norm_num, by rw [show cat 951 1 = 9511 by decide]; norm_num, by rw [show cat 1 951 = 1951 by decide]; norm_num⟩
private theorem exists_952 (_hpos : 0 < 952) (hd : 952 % 10 = 1 ∨ 952 % 10 = 3 ∨ 952 % 10 = 7 ∨ 952 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 952 k).Prime ∧ (cat k 952).Prime :=
  by omega
private theorem exists_953 (_hpos : 0 < 953) (hd : 953 % 10 = 1 ∨ 953 % 10 = 3 ∨ 953 % 10 = 7 ∨ 953 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 953 k).Prime ∧ (cat k 953).Prime :=
  ⟨11, by norm_num, by rw [show cat 953 11 = 95311 by decide]; norm_num, by rw [show cat 11 953 = 11953 by decide]; norm_num⟩
private theorem exists_954 (_hpos : 0 < 954) (hd : 954 % 10 = 1 ∨ 954 % 10 = 3 ∨ 954 % 10 = 7 ∨ 954 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 954 k).Prime ∧ (cat k 954).Prime :=
  by omega
private theorem exists_955 (_hpos : 0 < 955) (hd : 955 % 10 = 1 ∨ 955 % 10 = 3 ∨ 955 % 10 = 7 ∨ 955 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 955 k).Prime ∧ (cat k 955).Prime :=
  by omega
private theorem exists_956 (_hpos : 0 < 956) (hd : 956 % 10 = 1 ∨ 956 % 10 = 3 ∨ 956 % 10 = 7 ∨ 956 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 956 k).Prime ∧ (cat k 956).Prime :=
  by omega
private theorem exists_957 (_hpos : 0 < 957) (hd : 957 % 10 = 1 ∨ 957 % 10 = 3 ∨ 957 % 10 = 7 ∨ 957 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 957 k).Prime ∧ (cat k 957).Prime :=
  ⟨17, by norm_num, by rw [show cat 957 17 = 95717 by decide]; norm_num, by rw [show cat 17 957 = 17957 by decide]; norm_num⟩
private theorem exists_958 (_hpos : 0 < 958) (hd : 958 % 10 = 1 ∨ 958 % 10 = 3 ∨ 958 % 10 = 7 ∨ 958 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 958 k).Prime ∧ (cat k 958).Prime :=
  by omega
private theorem exists_959 (_hpos : 0 < 959) (hd : 959 % 10 = 1 ∨ 959 % 10 = 3 ∨ 959 % 10 = 7 ∨ 959 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 959 k).Prime ∧ (cat k 959).Prime :=
  ⟨11, by norm_num, by rw [show cat 959 11 = 95911 by decide]; norm_num, by rw [show cat 11 959 = 11959 by decide]; norm_num⟩
private theorem exists_960 (_hpos : 0 < 960) (hd : 960 % 10 = 1 ∨ 960 % 10 = 3 ∨ 960 % 10 = 7 ∨ 960 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 960 k).Prime ∧ (cat k 960).Prime :=
  by omega
private theorem exists_961 (_hpos : 0 < 961) (hd : 961 % 10 = 1 ∨ 961 % 10 = 3 ∨ 961 % 10 = 7 ∨ 961 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 961 k).Prime ∧ (cat k 961).Prime :=
  ⟨67, by norm_num, by rw [show cat 961 67 = 96167 by decide]; norm_num, by rw [show cat 67 961 = 67961 by decide]; norm_num⟩
private theorem exists_962 (_hpos : 0 < 962) (hd : 962 % 10 = 1 ∨ 962 % 10 = 3 ∨ 962 % 10 = 7 ∨ 962 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 962 k).Prime ∧ (cat k 962).Prime :=
  by omega
private theorem exists_963 (_hpos : 0 < 963) (hd : 963 % 10 = 1 ∨ 963 % 10 = 3 ∨ 963 % 10 = 7 ∨ 963 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 963 k).Prime ∧ (cat k 963).Prime :=
  ⟨31, by norm_num, by rw [show cat 963 31 = 96331 by decide]; norm_num, by rw [show cat 31 963 = 31963 by decide]; norm_num⟩
private theorem exists_964 (_hpos : 0 < 964) (hd : 964 % 10 = 1 ∨ 964 % 10 = 3 ∨ 964 % 10 = 7 ∨ 964 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 964 k).Prime ∧ (cat k 964).Prime :=
  by omega
private theorem exists_965 (_hpos : 0 < 965) (hd : 965 % 10 = 1 ∨ 965 % 10 = 3 ∨ 965 % 10 = 7 ∨ 965 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 965 k).Prime ∧ (cat k 965).Prime :=
  by omega
private theorem exists_966 (_hpos : 0 < 966) (hd : 966 % 10 = 1 ∨ 966 % 10 = 3 ∨ 966 % 10 = 7 ∨ 966 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 966 k).Prime ∧ (cat k 966).Prime :=
  by omega
private theorem exists_967 (_hpos : 0 < 967) (hd : 967 % 10 = 1 ∨ 967 % 10 = 3 ∨ 967 % 10 = 7 ∨ 967 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 967 k).Prime ∧ (cat k 967).Prime :=
  ⟨9, by norm_num, by rw [show cat 967 9 = 9679 by decide]; norm_num, by rw [show cat 9 967 = 9967 by decide]; norm_num⟩
private theorem exists_968 (_hpos : 0 < 968) (hd : 968 % 10 = 1 ∨ 968 % 10 = 3 ∨ 968 % 10 = 7 ∨ 968 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 968 k).Prime ∧ (cat k 968).Prime :=
  by omega
private theorem exists_969 (_hpos : 0 < 969) (hd : 969 % 10 = 1 ∨ 969 % 10 = 3 ∨ 969 % 10 = 7 ∨ 969 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 969 k).Prime ∧ (cat k 969).Prime :=
  ⟨11, by norm_num, by rw [show cat 969 11 = 96911 by decide]; norm_num, by rw [show cat 11 969 = 11969 by decide]; norm_num⟩
private theorem exists_970 (_hpos : 0 < 970) (hd : 970 % 10 = 1 ∨ 970 % 10 = 3 ∨ 970 % 10 = 7 ∨ 970 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 970 k).Prime ∧ (cat k 970).Prime :=
  by omega
private theorem exists_971 (_hpos : 0 < 971) (hd : 971 % 10 = 1 ∨ 971 % 10 = 3 ∨ 971 % 10 = 7 ∨ 971 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 971 k).Prime ∧ (cat k 971).Prime :=
  ⟨17, by norm_num, by rw [show cat 971 17 = 97117 by decide]; norm_num, by rw [show cat 17 971 = 17971 by decide]; norm_num⟩
private theorem exists_972 (_hpos : 0 < 972) (hd : 972 % 10 = 1 ∨ 972 % 10 = 3 ∨ 972 % 10 = 7 ∨ 972 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 972 k).Prime ∧ (cat k 972).Prime :=
  by omega
private theorem exists_973 (_hpos : 0 < 973) (hd : 973 % 10 = 1 ∨ 973 % 10 = 3 ∨ 973 % 10 = 7 ∨ 973 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 973 k).Prime ∧ (cat k 973).Prime :=
  ⟨9, by norm_num, by rw [show cat 973 9 = 9739 by decide]; norm_num, by rw [show cat 9 973 = 9973 by decide]; norm_num⟩
private theorem exists_974 (_hpos : 0 < 974) (hd : 974 % 10 = 1 ∨ 974 % 10 = 3 ∨ 974 % 10 = 7 ∨ 974 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 974 k).Prime ∧ (cat k 974).Prime :=
  by omega
private theorem exists_975 (_hpos : 0 < 975) (hd : 975 % 10 = 1 ∨ 975 % 10 = 3 ∨ 975 % 10 = 7 ∨ 975 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 975 k).Prime ∧ (cat k 975).Prime :=
  by omega
private theorem exists_976 (_hpos : 0 < 976) (hd : 976 % 10 = 1 ∨ 976 % 10 = 3 ∨ 976 % 10 = 7 ∨ 976 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 976 k).Prime ∧ (cat k 976).Prime :=
  by omega
private theorem exists_977 (_hpos : 0 < 977) (hd : 977 % 10 = 1 ∨ 977 % 10 = 3 ∨ 977 % 10 = 7 ∨ 977 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 977 k).Prime ∧ (cat k 977).Prime :=
  ⟨77, by norm_num, by rw [show cat 977 77 = 97777 by decide]; norm_num, by rw [show cat 77 977 = 77977 by decide]; norm_num⟩
private theorem exists_978 (_hpos : 0 < 978) (hd : 978 % 10 = 1 ∨ 978 % 10 = 3 ∨ 978 % 10 = 7 ∨ 978 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 978 k).Prime ∧ (cat k 978).Prime :=
  by omega
private theorem exists_979 (_hpos : 0 < 979) (hd : 979 % 10 = 1 ∨ 979 % 10 = 3 ∨ 979 % 10 = 7 ∨ 979 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 979 k).Prime ∧ (cat k 979).Prime :=
  ⟨1, by norm_num, by rw [show cat 979 1 = 9791 by decide]; norm_num, by rw [show cat 1 979 = 1979 by decide]; norm_num⟩
private theorem exists_980 (_hpos : 0 < 980) (hd : 980 % 10 = 1 ∨ 980 % 10 = 3 ∨ 980 % 10 = 7 ∨ 980 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 980 k).Prime ∧ (cat k 980).Prime :=
  by omega
private theorem exists_981 (_hpos : 0 < 981) (hd : 981 % 10 = 1 ∨ 981 % 10 = 3 ∨ 981 % 10 = 7 ∨ 981 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 981 k).Prime ∧ (cat k 981).Prime :=
  ⟨23, by norm_num, by rw [show cat 981 23 = 98123 by decide]; norm_num, by rw [show cat 23 981 = 23981 by decide]; norm_num⟩
private theorem exists_982 (_hpos : 0 < 982) (hd : 982 % 10 = 1 ∨ 982 % 10 = 3 ∨ 982 % 10 = 7 ∨ 982 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 982 k).Prime ∧ (cat k 982).Prime :=
  by omega
private theorem exists_983 (_hpos : 0 < 983) (hd : 983 % 10 = 1 ∨ 983 % 10 = 3 ∨ 983 % 10 = 7 ∨ 983 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 983 k).Prime ∧ (cat k 983).Prime :=
  ⟨27, by norm_num, by rw [show cat 983 27 = 98327 by decide]; norm_num, by rw [show cat 27 983 = 27983 by decide]; norm_num⟩
private theorem exists_984 (_hpos : 0 < 984) (hd : 984 % 10 = 1 ∨ 984 % 10 = 3 ∨ 984 % 10 = 7 ∨ 984 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 984 k).Prime ∧ (cat k 984).Prime :=
  by omega
private theorem exists_985 (_hpos : 0 < 985) (hd : 985 % 10 = 1 ∨ 985 % 10 = 3 ∨ 985 % 10 = 7 ∨ 985 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 985 k).Prime ∧ (cat k 985).Prime :=
  by omega
private theorem exists_986 (_hpos : 0 < 986) (hd : 986 % 10 = 1 ∨ 986 % 10 = 3 ∨ 986 % 10 = 7 ∨ 986 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 986 k).Prime ∧ (cat k 986).Prime :=
  by omega
private theorem exists_987 (_hpos : 0 < 987) (hd : 987 % 10 = 1 ∨ 987 % 10 = 3 ∨ 987 % 10 = 7 ∨ 987 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 987 k).Prime ∧ (cat k 987).Prime :=
  ⟨1, by norm_num, by rw [show cat 987 1 = 9871 by decide]; norm_num, by rw [show cat 1 987 = 1987 by decide]; norm_num⟩
private theorem exists_988 (_hpos : 0 < 988) (hd : 988 % 10 = 1 ∨ 988 % 10 = 3 ∨ 988 % 10 = 7 ∨ 988 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 988 k).Prime ∧ (cat k 988).Prime :=
  by omega
private theorem exists_989 (_hpos : 0 < 989) (hd : 989 % 10 = 1 ∨ 989 % 10 = 3 ∨ 989 % 10 = 7 ∨ 989 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 989 k).Prime ∧ (cat k 989).Prime :=
  ⟨29, by norm_num, by rw [show cat 989 29 = 98929 by decide]; norm_num, by rw [show cat 29 989 = 29989 by decide]; norm_num⟩
private theorem exists_990 (_hpos : 0 < 990) (hd : 990 % 10 = 1 ∨ 990 % 10 = 3 ∨ 990 % 10 = 7 ∨ 990 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 990 k).Prime ∧ (cat k 990).Prime :=
  by omega
private theorem exists_991 (_hpos : 0 < 991) (hd : 991 % 10 = 1 ∨ 991 % 10 = 3 ∨ 991 % 10 = 7 ∨ 991 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 991 k).Prime ∧ (cat k 991).Prime :=
  ⟨19, by norm_num, by rw [show cat 991 19 = 99119 by decide]; norm_num, by rw [show cat 19 991 = 19991 by decide]; norm_num⟩
private theorem exists_992 (_hpos : 0 < 992) (hd : 992 % 10 = 1 ∨ 992 % 10 = 3 ∨ 992 % 10 = 7 ∨ 992 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 992 k).Prime ∧ (cat k 992).Prime :=
  by omega
private theorem exists_993 (_hpos : 0 < 993) (hd : 993 % 10 = 1 ∨ 993 % 10 = 3 ∨ 993 % 10 = 7 ∨ 993 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 993 k).Prime ∧ (cat k 993).Prime :=
  ⟨1, by norm_num, by rw [show cat 993 1 = 9931 by decide]; norm_num, by rw [show cat 1 993 = 1993 by decide]; norm_num⟩
private theorem exists_994 (_hpos : 0 < 994) (hd : 994 % 10 = 1 ∨ 994 % 10 = 3 ∨ 994 % 10 = 7 ∨ 994 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 994 k).Prime ∧ (cat k 994).Prime :=
  by omega
private theorem exists_995 (_hpos : 0 < 995) (hd : 995 % 10 = 1 ∨ 995 % 10 = 3 ∨ 995 % 10 = 7 ∨ 995 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 995 k).Prime ∧ (cat k 995).Prime :=
  by omega
private theorem exists_996 (_hpos : 0 < 996) (hd : 996 % 10 = 1 ∨ 996 % 10 = 3 ∨ 996 % 10 = 7 ∨ 996 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 996 k).Prime ∧ (cat k 996).Prime :=
  by omega
private theorem exists_997 (_hpos : 0 < 997) (hd : 997 % 10 = 1 ∨ 997 % 10 = 3 ∨ 997 % 10 = 7 ∨ 997 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 997 k).Prime ∧ (cat k 997).Prime :=
  ⟨13, by norm_num, by rw [show cat 997 13 = 99713 by decide]; norm_num, by rw [show cat 13 997 = 13997 by decide]; norm_num⟩
private theorem exists_998 (_hpos : 0 < 998) (hd : 998 % 10 = 1 ∨ 998 % 10 = 3 ∨ 998 % 10 = 7 ∨ 998 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 998 k).Prime ∧ (cat k 998).Prime :=
  by omega
private theorem exists_999 (_hpos : 0 < 999) (hd : 999 % 10 = 1 ∨ 999 % 10 = 3 ∨ 999 % 10 = 7 ∨ 999 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 999 k).Prime ∧ (cat k 999).Prime :=
  ⟨71, by norm_num, by rw [show cat 999 71 = 99971 by decide]; norm_num, by rw [show cat 71 999 = 71999 by decide]; norm_num⟩
private theorem exists_1000 (_hpos : 0 < 1000) (hd : 1000 % 10 = 1 ∨ 1000 % 10 = 3 ∨ 1000 % 10 = 7 ∨ 1000 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1000 k).Prime ∧ (cat k 1000).Prime :=
  by omega
private theorem exists_1001 (_hpos : 0 < 1001) (hd : 1001 % 10 = 1 ∨ 1001 % 10 = 3 ∨ 1001 % 10 = 7 ∨ 1001 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1001 k).Prime ∧ (cat k 1001).Prime :=
  ⟨51, by norm_num, by rw [show cat 1001 51 = 100151 by decide]; norm_num, by rw [show cat 51 1001 = 511001 by decide]; norm_num⟩
private theorem exists_1002 (_hpos : 0 < 1002) (hd : 1002 % 10 = 1 ∨ 1002 % 10 = 3 ∨ 1002 % 10 = 7 ∨ 1002 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1002 k).Prime ∧ (cat k 1002).Prime :=
  by omega
private theorem exists_1003 (_hpos : 0 < 1003) (hd : 1003 % 10 = 1 ∨ 1003 % 10 = 3 ∨ 1003 % 10 = 7 ∨ 1003 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1003 k).Prime ∧ (cat k 1003).Prime :=
  ⟨63, by norm_num, by rw [show cat 1003 63 = 100363 by decide]; norm_num, by rw [show cat 63 1003 = 631003 by decide]; norm_num⟩
private theorem exists_1004 (_hpos : 0 < 1004) (hd : 1004 % 10 = 1 ∨ 1004 % 10 = 3 ∨ 1004 % 10 = 7 ∨ 1004 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1004 k).Prime ∧ (cat k 1004).Prime :=
  by omega
private theorem exists_1005 (_hpos : 0 < 1005) (hd : 1005 % 10 = 1 ∨ 1005 % 10 = 3 ∨ 1005 % 10 = 7 ∨ 1005 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1005 k).Prime ∧ (cat k 1005).Prime :=
  by omega
private theorem exists_1006 (_hpos : 0 < 1006) (hd : 1006 % 10 = 1 ∨ 1006 % 10 = 3 ∨ 1006 % 10 = 7 ∨ 1006 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1006 k).Prime ∧ (cat k 1006).Prime :=
  by omega
private theorem exists_1007 (_hpos : 0 < 1007) (hd : 1007 % 10 = 1 ∨ 1007 % 10 = 3 ∨ 1007 % 10 = 7 ∨ 1007 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1007 k).Prime ∧ (cat k 1007).Prime :=
  ⟨41, by norm_num, by rw [show cat 1007 41 = 100741 by decide]; norm_num, by rw [show cat 41 1007 = 411007 by decide]; norm_num⟩
private theorem exists_1008 (_hpos : 0 < 1008) (hd : 1008 % 10 = 1 ∨ 1008 % 10 = 3 ∨ 1008 % 10 = 7 ∨ 1008 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1008 k).Prime ∧ (cat k 1008).Prime :=
  by omega
private theorem exists_1009 (_hpos : 0 < 1009) (hd : 1009 % 10 = 1 ∨ 1009 % 10 = 3 ∨ 1009 % 10 = 7 ∨ 1009 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1009 k).Prime ∧ (cat k 1009).Prime :=
  ⟨9, by norm_num, by rw [show cat 1009 9 = 10099 by decide]; norm_num, by rw [show cat 9 1009 = 91009 by decide]; norm_num⟩
private theorem exists_1010 (_hpos : 0 < 1010) (hd : 1010 % 10 = 1 ∨ 1010 % 10 = 3 ∨ 1010 % 10 = 7 ∨ 1010 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1010 k).Prime ∧ (cat k 1010).Prime :=
  by omega
private theorem exists_1011 (_hpos : 0 < 1011) (hd : 1011 % 10 = 1 ∨ 1011 % 10 = 3 ∨ 1011 % 10 = 7 ∨ 1011 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1011 k).Prime ∧ (cat k 1011).Prime :=
  ⟨13, by norm_num, by rw [show cat 1011 13 = 101113 by decide]; norm_num, by rw [show cat 13 1011 = 131011 by decide]; norm_num⟩
private theorem exists_1012 (_hpos : 0 < 1012) (hd : 1012 % 10 = 1 ∨ 1012 % 10 = 3 ∨ 1012 % 10 = 7 ∨ 1012 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1012 k).Prime ∧ (cat k 1012).Prime :=
  by omega
private theorem exists_1013 (_hpos : 0 < 1013) (hd : 1013 % 10 = 1 ∨ 1013 % 10 = 3 ∨ 1013 % 10 = 7 ∨ 1013 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1013 k).Prime ∧ (cat k 1013).Prime :=
  ⟨3, by norm_num, by rw [show cat 1013 3 = 10133 by decide]; norm_num, by rw [show cat 3 1013 = 31013 by decide]; norm_num⟩
private theorem exists_1014 (_hpos : 0 < 1014) (hd : 1014 % 10 = 1 ∨ 1014 % 10 = 3 ∨ 1014 % 10 = 7 ∨ 1014 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1014 k).Prime ∧ (cat k 1014).Prime :=
  by omega
private theorem exists_1015 (_hpos : 0 < 1015) (hd : 1015 % 10 = 1 ∨ 1015 % 10 = 3 ∨ 1015 % 10 = 7 ∨ 1015 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1015 k).Prime ∧ (cat k 1015).Prime :=
  by omega
private theorem exists_1016 (_hpos : 0 < 1016) (hd : 1016 % 10 = 1 ∨ 1016 % 10 = 3 ∨ 1016 % 10 = 7 ∨ 1016 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1016 k).Prime ∧ (cat k 1016).Prime :=
  by omega
private theorem exists_1017 (_hpos : 0 < 1017) (hd : 1017 % 10 = 1 ∨ 1017 % 10 = 3 ∨ 1017 % 10 = 7 ∨ 1017 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1017 k).Prime ∧ (cat k 1017).Prime :=
  ⟨23, by norm_num, by rw [show cat 1017 23 = 101723 by decide]; norm_num, by rw [show cat 23 1017 = 231017 by decide]; norm_num⟩
private theorem exists_1018 (_hpos : 0 < 1018) (hd : 1018 % 10 = 1 ∨ 1018 % 10 = 3 ∨ 1018 % 10 = 7 ∨ 1018 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1018 k).Prime ∧ (cat k 1018).Prime :=
  by omega
private theorem exists_1019 (_hpos : 0 < 1019) (hd : 1019 % 10 = 1 ∨ 1019 % 10 = 3 ∨ 1019 % 10 = 7 ∨ 1019 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1019 k).Prime ∧ (cat k 1019).Prime :=
  ⟨3, by norm_num, by rw [show cat 1019 3 = 10193 by decide]; norm_num, by rw [show cat 3 1019 = 31019 by decide]; norm_num⟩
private theorem exists_1020 (_hpos : 0 < 1020) (hd : 1020 % 10 = 1 ∨ 1020 % 10 = 3 ∨ 1020 % 10 = 7 ∨ 1020 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1020 k).Prime ∧ (cat k 1020).Prime :=
  by omega
private theorem exists_1021 (_hpos : 0 < 1021) (hd : 1021 % 10 = 1 ∨ 1021 % 10 = 3 ∨ 1021 % 10 = 7 ∨ 1021 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1021 k).Prime ∧ (cat k 1021).Prime :=
  ⟨39, by norm_num, by rw [show cat 1021 39 = 102139 by decide]; norm_num, by rw [show cat 39 1021 = 391021 by decide]; norm_num⟩
private theorem exists_1022 (_hpos : 0 < 1022) (hd : 1022 % 10 = 1 ∨ 1022 % 10 = 3 ∨ 1022 % 10 = 7 ∨ 1022 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1022 k).Prime ∧ (cat k 1022).Prime :=
  by omega
private theorem exists_1023 (_hpos : 0 < 1023) (hd : 1023 % 10 = 1 ∨ 1023 % 10 = 3 ∨ 1023 % 10 = 7 ∨ 1023 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1023 k).Prime ∧ (cat k 1023).Prime :=
  ⟨17, by norm_num, by rw [show cat 1023 17 = 102317 by decide]; norm_num, by rw [show cat 17 1023 = 171023 by decide]; norm_num⟩
private theorem exists_1024 (_hpos : 0 < 1024) (hd : 1024 % 10 = 1 ∨ 1024 % 10 = 3 ∨ 1024 % 10 = 7 ∨ 1024 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1024 k).Prime ∧ (cat k 1024).Prime :=
  by omega
private theorem exists_1025 (_hpos : 0 < 1025) (hd : 1025 % 10 = 1 ∨ 1025 % 10 = 3 ∨ 1025 % 10 = 7 ∨ 1025 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1025 k).Prime ∧ (cat k 1025).Prime :=
  by omega
private theorem exists_1026 (_hpos : 0 < 1026) (hd : 1026 % 10 = 1 ∨ 1026 % 10 = 3 ∨ 1026 % 10 = 7 ∨ 1026 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1026 k).Prime ∧ (cat k 1026).Prime :=
  by omega
private theorem exists_1027 (_hpos : 0 < 1027) (hd : 1027 % 10 = 1 ∨ 1027 % 10 = 3 ∨ 1027 % 10 = 7 ∨ 1027 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1027 k).Prime ∧ (cat k 1027).Prime :=
  ⟨1, by norm_num, by rw [show cat 1027 1 = 10271 by decide]; norm_num, by rw [show cat 1 1027 = 11027 by decide]; norm_num⟩
private theorem exists_1028 (_hpos : 0 < 1028) (hd : 1028 % 10 = 1 ∨ 1028 % 10 = 3 ∨ 1028 % 10 = 7 ∨ 1028 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1028 k).Prime ∧ (cat k 1028).Prime :=
  by omega
private theorem exists_1029 (_hpos : 0 < 1029) (hd : 1029 % 10 = 1 ∨ 1029 % 10 = 3 ∨ 1029 % 10 = 7 ∨ 1029 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1029 k).Prime ∧ (cat k 1029).Prime :=
  ⟨11, by norm_num, by rw [show cat 1029 11 = 102911 by decide]; norm_num, by rw [show cat 11 1029 = 111029 by decide]; norm_num⟩
private theorem exists_1030 (_hpos : 0 < 1030) (hd : 1030 % 10 = 1 ∨ 1030 % 10 = 3 ∨ 1030 % 10 = 7 ∨ 1030 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1030 k).Prime ∧ (cat k 1030).Prime :=
  by omega
private theorem exists_1031 (_hpos : 0 < 1031) (hd : 1031 % 10 = 1 ∨ 1031 % 10 = 3 ∨ 1031 % 10 = 7 ∨ 1031 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1031 k).Prime ∧ (cat k 1031).Prime :=
  ⟨23, by norm_num, by rw [show cat 1031 23 = 103123 by decide]; norm_num, by rw [show cat 23 1031 = 231031 by decide]; norm_num⟩
private theorem exists_1032 (_hpos : 0 < 1032) (hd : 1032 % 10 = 1 ∨ 1032 % 10 = 3 ∨ 1032 % 10 = 7 ∨ 1032 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1032 k).Prime ∧ (cat k 1032).Prime :=
  by omega
private theorem exists_1033 (_hpos : 0 < 1033) (hd : 1033 % 10 = 1 ∨ 1033 % 10 = 3 ∨ 1033 % 10 = 7 ∨ 1033 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1033 k).Prime ∧ (cat k 1033).Prime :=
  ⟨3, by norm_num, by rw [show cat 1033 3 = 10333 by decide]; norm_num, by rw [show cat 3 1033 = 31033 by decide]; norm_num⟩
private theorem exists_1034 (_hpos : 0 < 1034) (hd : 1034 % 10 = 1 ∨ 1034 % 10 = 3 ∨ 1034 % 10 = 7 ∨ 1034 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1034 k).Prime ∧ (cat k 1034).Prime :=
  by omega
private theorem exists_1035 (_hpos : 0 < 1035) (hd : 1035 % 10 = 1 ∨ 1035 % 10 = 3 ∨ 1035 % 10 = 7 ∨ 1035 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1035 k).Prime ∧ (cat k 1035).Prime :=
  by omega
private theorem exists_1036 (_hpos : 0 < 1036) (hd : 1036 % 10 = 1 ∨ 1036 % 10 = 3 ∨ 1036 % 10 = 7 ∨ 1036 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1036 k).Prime ∧ (cat k 1036).Prime :=
  by omega
private theorem exists_1037 (_hpos : 0 < 1037) (hd : 1037 % 10 = 1 ∨ 1037 % 10 = 3 ∨ 1037 % 10 = 7 ∨ 1037 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1037 k).Prime ∧ (cat k 1037).Prime :=
  ⟨69, by norm_num, by rw [show cat 1037 69 = 103769 by decide]; norm_num, by rw [show cat 69 1037 = 691037 by decide]; norm_num⟩
private theorem exists_1038 (_hpos : 0 < 1038) (hd : 1038 % 10 = 1 ∨ 1038 % 10 = 3 ∨ 1038 % 10 = 7 ∨ 1038 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1038 k).Prime ∧ (cat k 1038).Prime :=
  by omega
private theorem exists_1039 (_hpos : 0 < 1039) (hd : 1039 % 10 = 1 ∨ 1039 % 10 = 3 ∨ 1039 % 10 = 7 ∨ 1039 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1039 k).Prime ∧ (cat k 1039).Prime :=
  ⟨19, by norm_num, by rw [show cat 1039 19 = 103919 by decide]; norm_num, by rw [show cat 19 1039 = 191039 by decide]; norm_num⟩
private theorem exists_1040 (_hpos : 0 < 1040) (hd : 1040 % 10 = 1 ∨ 1040 % 10 = 3 ∨ 1040 % 10 = 7 ∨ 1040 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1040 k).Prime ∧ (cat k 1040).Prime :=
  by omega
private theorem exists_1041 (_hpos : 0 < 1041) (hd : 1041 % 10 = 1 ∨ 1041 % 10 = 3 ∨ 1041 % 10 = 7 ∨ 1041 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1041 k).Prime ∧ (cat k 1041).Prime :=
  ⟨13, by norm_num, by rw [show cat 1041 13 = 104113 by decide]; norm_num, by rw [show cat 13 1041 = 131041 by decide]; norm_num⟩
private theorem exists_1042 (_hpos : 0 < 1042) (hd : 1042 % 10 = 1 ∨ 1042 % 10 = 3 ∨ 1042 % 10 = 7 ∨ 1042 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1042 k).Prime ∧ (cat k 1042).Prime :=
  by omega
private theorem exists_1043 (_hpos : 0 < 1043) (hd : 1043 % 10 = 1 ∨ 1043 % 10 = 3 ∨ 1043 % 10 = 7 ∨ 1043 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1043 k).Prime ∧ (cat k 1043).Prime :=
  ⟨11, by norm_num, by rw [show cat 1043 11 = 104311 by decide]; norm_num, by rw [show cat 11 1043 = 111043 by decide]; norm_num⟩
private theorem exists_1044 (_hpos : 0 < 1044) (hd : 1044 % 10 = 1 ∨ 1044 % 10 = 3 ∨ 1044 % 10 = 7 ∨ 1044 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1044 k).Prime ∧ (cat k 1044).Prime :=
  by omega
private theorem exists_1045 (_hpos : 0 < 1045) (hd : 1045 % 10 = 1 ∨ 1045 % 10 = 3 ∨ 1045 % 10 = 7 ∨ 1045 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1045 k).Prime ∧ (cat k 1045).Prime :=
  by omega
private theorem exists_1046 (_hpos : 0 < 1046) (hd : 1046 % 10 = 1 ∨ 1046 % 10 = 3 ∨ 1046 % 10 = 7 ∨ 1046 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1046 k).Prime ∧ (cat k 1046).Prime :=
  by omega
private theorem exists_1047 (_hpos : 0 < 1047) (hd : 1047 % 10 = 1 ∨ 1047 % 10 = 3 ∨ 1047 % 10 = 7 ∨ 1047 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1047 k).Prime ∧ (cat k 1047).Prime :=
  ⟨17, by norm_num, by rw [show cat 1047 17 = 104717 by decide]; norm_num, by rw [show cat 17 1047 = 171047 by decide]; norm_num⟩
private theorem exists_1048 (_hpos : 0 < 1048) (hd : 1048 % 10 = 1 ∨ 1048 % 10 = 3 ∨ 1048 % 10 = 7 ∨ 1048 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1048 k).Prime ∧ (cat k 1048).Prime :=
  by omega
private theorem exists_1049 (_hpos : 0 < 1049) (hd : 1049 % 10 = 1 ∨ 1049 % 10 = 3 ∨ 1049 % 10 = 7 ∨ 1049 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1049 k).Prime ∧ (cat k 1049).Prime :=
  ⟨11, by norm_num, by rw [show cat 1049 11 = 104911 by decide]; norm_num, by rw [show cat 11 1049 = 111049 by decide]; norm_num⟩
private theorem exists_1050 (_hpos : 0 < 1050) (hd : 1050 % 10 = 1 ∨ 1050 % 10 = 3 ∨ 1050 % 10 = 7 ∨ 1050 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1050 k).Prime ∧ (cat k 1050).Prime :=
  by omega
private theorem exists_1051 (_hpos : 0 < 1051) (hd : 1051 % 10 = 1 ∨ 1051 % 10 = 3 ∨ 1051 % 10 = 7 ∨ 1051 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1051 k).Prime ∧ (cat k 1051).Prime :=
  ⟨3, by norm_num, by rw [show cat 1051 3 = 10513 by decide]; norm_num, by rw [show cat 3 1051 = 31051 by decide]; norm_num⟩
private theorem exists_1052 (_hpos : 0 < 1052) (hd : 1052 % 10 = 1 ∨ 1052 % 10 = 3 ∨ 1052 % 10 = 7 ∨ 1052 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1052 k).Prime ∧ (cat k 1052).Prime :=
  by omega
private theorem exists_1053 (_hpos : 0 < 1053) (hd : 1053 % 10 = 1 ∨ 1053 % 10 = 3 ∨ 1053 % 10 = 7 ∨ 1053 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1053 k).Prime ∧ (cat k 1053).Prime :=
  ⟨23, by norm_num, by rw [show cat 1053 23 = 105323 by decide]; norm_num, by rw [show cat 23 1053 = 231053 by decide]; norm_num⟩
private theorem exists_1054 (_hpos : 0 < 1054) (hd : 1054 % 10 = 1 ∨ 1054 % 10 = 3 ∨ 1054 % 10 = 7 ∨ 1054 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1054 k).Prime ∧ (cat k 1054).Prime :=
  by omega
private theorem exists_1055 (_hpos : 0 < 1055) (hd : 1055 % 10 = 1 ∨ 1055 % 10 = 3 ∨ 1055 % 10 = 7 ∨ 1055 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1055 k).Prime ∧ (cat k 1055).Prime :=
  by omega
private theorem exists_1056 (_hpos : 0 < 1056) (hd : 1056 % 10 = 1 ∨ 1056 % 10 = 3 ∨ 1056 % 10 = 7 ∨ 1056 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1056 k).Prime ∧ (cat k 1056).Prime :=
  by omega
private theorem exists_1057 (_hpos : 0 < 1057) (hd : 1057 % 10 = 1 ∨ 1057 % 10 = 3 ∨ 1057 % 10 = 7 ∨ 1057 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1057 k).Prime ∧ (cat k 1057).Prime :=
  ⟨27, by norm_num, by rw [show cat 1057 27 = 105727 by decide]; norm_num, by rw [show cat 27 1057 = 271057 by decide]; norm_num⟩
private theorem exists_1058 (_hpos : 0 < 1058) (hd : 1058 % 10 = 1 ∨ 1058 % 10 = 3 ∨ 1058 % 10 = 7 ∨ 1058 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1058 k).Prime ∧ (cat k 1058).Prime :=
  by omega
private theorem exists_1059 (_hpos : 0 < 1059) (hd : 1059 % 10 = 1 ∨ 1059 % 10 = 3 ∨ 1059 % 10 = 7 ∨ 1059 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1059 k).Prime ∧ (cat k 1059).Prime :=
  ⟨7, by norm_num, by rw [show cat 1059 7 = 10597 by decide]; norm_num, by rw [show cat 7 1059 = 71059 by decide]; norm_num⟩
private theorem exists_1060 (_hpos : 0 < 1060) (hd : 1060 % 10 = 1 ∨ 1060 % 10 = 3 ∨ 1060 % 10 = 7 ∨ 1060 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1060 k).Prime ∧ (cat k 1060).Prime :=
  by omega
private theorem exists_1061 (_hpos : 0 < 1061) (hd : 1061 % 10 = 1 ∨ 1061 % 10 = 3 ∨ 1061 % 10 = 7 ∨ 1061 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1061 k).Prime ∧ (cat k 1061).Prime :=
  ⟨21, by norm_num, by rw [show cat 1061 21 = 106121 by decide]; norm_num, by rw [show cat 21 1061 = 211061 by decide]; norm_num⟩
private theorem exists_1062 (_hpos : 0 < 1062) (hd : 1062 % 10 = 1 ∨ 1062 % 10 = 3 ∨ 1062 % 10 = 7 ∨ 1062 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1062 k).Prime ∧ (cat k 1062).Prime :=
  by omega
private theorem exists_1063 (_hpos : 0 < 1063) (hd : 1063 % 10 = 1 ∨ 1063 % 10 = 3 ∨ 1063 % 10 = 7 ∨ 1063 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1063 k).Prime ∧ (cat k 1063).Prime :=
  ⟨21, by norm_num, by rw [show cat 1063 21 = 106321 by decide]; norm_num, by rw [show cat 21 1063 = 211063 by decide]; norm_num⟩
private theorem exists_1064 (_hpos : 0 < 1064) (hd : 1064 % 10 = 1 ∨ 1064 % 10 = 3 ∨ 1064 % 10 = 7 ∨ 1064 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1064 k).Prime ∧ (cat k 1064).Prime :=
  by omega
private theorem exists_1065 (_hpos : 0 < 1065) (hd : 1065 % 10 = 1 ∨ 1065 % 10 = 3 ∨ 1065 % 10 = 7 ∨ 1065 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1065 k).Prime ∧ (cat k 1065).Prime :=
  by omega
private theorem exists_1066 (_hpos : 0 < 1066) (hd : 1066 % 10 = 1 ∨ 1066 % 10 = 3 ∨ 1066 % 10 = 7 ∨ 1066 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1066 k).Prime ∧ (cat k 1066).Prime :=
  by omega
private theorem exists_1067 (_hpos : 0 < 1067) (hd : 1067 % 10 = 1 ∨ 1067 % 10 = 3 ∨ 1067 % 10 = 7 ∨ 1067 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1067 k).Prime ∧ (cat k 1067).Prime :=
  ⟨21, by norm_num, by rw [show cat 1067 21 = 106721 by decide]; norm_num, by rw [show cat 21 1067 = 211067 by decide]; norm_num⟩
private theorem exists_1068 (_hpos : 0 < 1068) (hd : 1068 % 10 = 1 ∨ 1068 % 10 = 3 ∨ 1068 % 10 = 7 ∨ 1068 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1068 k).Prime ∧ (cat k 1068).Prime :=
  by omega
private theorem exists_1069 (_hpos : 0 < 1069) (hd : 1069 % 10 = 1 ∨ 1069 % 10 = 3 ∨ 1069 % 10 = 7 ∨ 1069 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1069 k).Prime ∧ (cat k 1069).Prime :=
  ⟨1, by norm_num, by rw [show cat 1069 1 = 10691 by decide]; norm_num, by rw [show cat 1 1069 = 11069 by decide]; norm_num⟩
private theorem exists_1070 (_hpos : 0 < 1070) (hd : 1070 % 10 = 1 ∨ 1070 % 10 = 3 ∨ 1070 % 10 = 7 ∨ 1070 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1070 k).Prime ∧ (cat k 1070).Prime :=
  by omega
private theorem exists_1071 (_hpos : 0 < 1071) (hd : 1071 % 10 = 1 ∨ 1071 % 10 = 3 ∨ 1071 % 10 = 7 ∨ 1071 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1071 k).Prime ∧ (cat k 1071).Prime :=
  ⟨1, by norm_num, by rw [show cat 1071 1 = 10711 by decide]; norm_num, by rw [show cat 1 1071 = 11071 by decide]; norm_num⟩
private theorem exists_1072 (_hpos : 0 < 1072) (hd : 1072 % 10 = 1 ∨ 1072 % 10 = 3 ∨ 1072 % 10 = 7 ∨ 1072 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1072 k).Prime ∧ (cat k 1072).Prime :=
  by omega
private theorem exists_1073 (_hpos : 0 < 1073) (hd : 1073 % 10 = 1 ∨ 1073 % 10 = 3 ∨ 1073 % 10 = 7 ∨ 1073 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1073 k).Prime ∧ (cat k 1073).Prime :=
  ⟨39, by norm_num, by rw [show cat 1073 39 = 107339 by decide]; norm_num, by rw [show cat 39 1073 = 391073 by decide]; norm_num⟩
private theorem exists_1074 (_hpos : 0 < 1074) (hd : 1074 % 10 = 1 ∨ 1074 % 10 = 3 ∨ 1074 % 10 = 7 ∨ 1074 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1074 k).Prime ∧ (cat k 1074).Prime :=
  by omega
private theorem exists_1075 (_hpos : 0 < 1075) (hd : 1075 % 10 = 1 ∨ 1075 % 10 = 3 ∨ 1075 % 10 = 7 ∨ 1075 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1075 k).Prime ∧ (cat k 1075).Prime :=
  by omega
private theorem exists_1076 (_hpos : 0 < 1076) (hd : 1076 % 10 = 1 ∨ 1076 % 10 = 3 ∨ 1076 % 10 = 7 ∨ 1076 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1076 k).Prime ∧ (cat k 1076).Prime :=
  by omega
private theorem exists_1077 (_hpos : 0 < 1077) (hd : 1077 % 10 = 1 ∨ 1077 % 10 = 3 ∨ 1077 % 10 = 7 ∨ 1077 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1077 k).Prime ∧ (cat k 1077).Prime :=
  ⟨17, by norm_num, by rw [show cat 1077 17 = 107717 by decide]; norm_num, by rw [show cat 17 1077 = 171077 by decide]; norm_num⟩
private theorem exists_1078 (_hpos : 0 < 1078) (hd : 1078 % 10 = 1 ∨ 1078 % 10 = 3 ∨ 1078 % 10 = 7 ∨ 1078 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1078 k).Prime ∧ (cat k 1078).Prime :=
  by omega
private theorem exists_1079 (_hpos : 0 < 1079) (hd : 1079 % 10 = 1 ∨ 1079 % 10 = 3 ∨ 1079 % 10 = 7 ∨ 1079 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1079 k).Prime ∧ (cat k 1079).Prime :=
  ⟨9, by norm_num, by rw [show cat 1079 9 = 10799 by decide]; norm_num, by rw [show cat 9 1079 = 91079 by decide]; norm_num⟩
private theorem exists_1080 (_hpos : 0 < 1080) (hd : 1080 % 10 = 1 ∨ 1080 % 10 = 3 ∨ 1080 % 10 = 7 ∨ 1080 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1080 k).Prime ∧ (cat k 1080).Prime :=
  by omega
private theorem exists_1081 (_hpos : 0 < 1081) (hd : 1081 % 10 = 1 ∨ 1081 % 10 = 3 ∨ 1081 % 10 = 7 ∨ 1081 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1081 k).Prime ∧ (cat k 1081).Prime :=
  ⟨61, by norm_num, by rw [show cat 1081 61 = 108161 by decide]; norm_num, by rw [show cat 61 1081 = 611081 by decide]; norm_num⟩
private theorem exists_1082 (_hpos : 0 < 1082) (hd : 1082 % 10 = 1 ∨ 1082 % 10 = 3 ∨ 1082 % 10 = 7 ∨ 1082 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1082 k).Prime ∧ (cat k 1082).Prime :=
  by omega
private theorem exists_1083 (_hpos : 0 < 1083) (hd : 1083 % 10 = 1 ∨ 1083 % 10 = 3 ∨ 1083 % 10 = 7 ∨ 1083 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1083 k).Prime ∧ (cat k 1083).Prime :=
  ⟨1, by norm_num, by rw [show cat 1083 1 = 10831 by decide]; norm_num, by rw [show cat 1 1083 = 11083 by decide]; norm_num⟩
private theorem exists_1084 (_hpos : 0 < 1084) (hd : 1084 % 10 = 1 ∨ 1084 % 10 = 3 ∨ 1084 % 10 = 7 ∨ 1084 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1084 k).Prime ∧ (cat k 1084).Prime :=
  by omega
private theorem exists_1085 (_hpos : 0 < 1085) (hd : 1085 % 10 = 1 ∨ 1085 % 10 = 3 ∨ 1085 % 10 = 7 ∨ 1085 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1085 k).Prime ∧ (cat k 1085).Prime :=
  by omega
private theorem exists_1086 (_hpos : 0 < 1086) (hd : 1086 % 10 = 1 ∨ 1086 % 10 = 3 ∨ 1086 % 10 = 7 ∨ 1086 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1086 k).Prime ∧ (cat k 1086).Prime :=
  by omega
private theorem exists_1087 (_hpos : 0 < 1087) (hd : 1087 % 10 = 1 ∨ 1087 % 10 = 3 ∨ 1087 % 10 = 7 ∨ 1087 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1087 k).Prime ∧ (cat k 1087).Prime :=
  ⟨51, by norm_num, by rw [show cat 1087 51 = 108751 by decide]; norm_num, by rw [show cat 51 1087 = 511087 by decide]; norm_num⟩
private theorem exists_1088 (_hpos : 0 < 1088) (hd : 1088 % 10 = 1 ∨ 1088 % 10 = 3 ∨ 1088 % 10 = 7 ∨ 1088 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1088 k).Prime ∧ (cat k 1088).Prime :=
  by omega
private theorem exists_1089 (_hpos : 0 < 1089) (hd : 1089 % 10 = 1 ∨ 1089 % 10 = 3 ∨ 1089 % 10 = 7 ∨ 1089 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1089 k).Prime ∧ (cat k 1089).Prime :=
  ⟨29, by norm_num, by rw [show cat 1089 29 = 108929 by decide]; norm_num, by rw [show cat 29 1089 = 291089 by decide]; norm_num⟩
private theorem exists_1090 (_hpos : 0 < 1090) (hd : 1090 % 10 = 1 ∨ 1090 % 10 = 3 ∨ 1090 % 10 = 7 ∨ 1090 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1090 k).Prime ∧ (cat k 1090).Prime :=
  by omega
private theorem exists_1091 (_hpos : 0 < 1091) (hd : 1091 % 10 = 1 ∨ 1091 % 10 = 3 ∨ 1091 % 10 = 7 ∨ 1091 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1091 k).Prime ∧ (cat k 1091).Prime :=
  ⟨11, by norm_num, by rw [show cat 1091 11 = 109111 by decide]; norm_num, by rw [show cat 11 1091 = 111091 by decide]; norm_num⟩
private theorem exists_1092 (_hpos : 0 < 1092) (hd : 1092 % 10 = 1 ∨ 1092 % 10 = 3 ∨ 1092 % 10 = 7 ∨ 1092 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1092 k).Prime ∧ (cat k 1092).Prime :=
  by omega
private theorem exists_1093 (_hpos : 0 < 1093) (hd : 1093 % 10 = 1 ∨ 1093 % 10 = 3 ∨ 1093 % 10 = 7 ∨ 1093 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1093 k).Prime ∧ (cat k 1093).Prime :=
  ⟨21, by norm_num, by rw [show cat 1093 21 = 109321 by decide]; norm_num, by rw [show cat 21 1093 = 211093 by decide]; norm_num⟩
private theorem exists_1094 (_hpos : 0 < 1094) (hd : 1094 % 10 = 1 ∨ 1094 % 10 = 3 ∨ 1094 % 10 = 7 ∨ 1094 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1094 k).Prime ∧ (cat k 1094).Prime :=
  by omega
private theorem exists_1095 (_hpos : 0 < 1095) (hd : 1095 % 10 = 1 ∨ 1095 % 10 = 3 ∨ 1095 % 10 = 7 ∨ 1095 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1095 k).Prime ∧ (cat k 1095).Prime :=
  by omega
private theorem exists_1096 (_hpos : 0 < 1096) (hd : 1096 % 10 = 1 ∨ 1096 % 10 = 3 ∨ 1096 % 10 = 7 ∨ 1096 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1096 k).Prime ∧ (cat k 1096).Prime :=
  by omega
private theorem exists_1097 (_hpos : 0 < 1097) (hd : 1097 % 10 = 1 ∨ 1097 % 10 = 3 ∨ 1097 % 10 = 7 ∨ 1097 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1097 k).Prime ∧ (cat k 1097).Prime :=
  ⟨9, by norm_num, by rw [show cat 1097 9 = 10979 by decide]; norm_num, by rw [show cat 9 1097 = 91097 by decide]; norm_num⟩
private theorem exists_1098 (_hpos : 0 < 1098) (hd : 1098 % 10 = 1 ∨ 1098 % 10 = 3 ∨ 1098 % 10 = 7 ∨ 1098 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1098 k).Prime ∧ (cat k 1098).Prime :=
  by omega
private theorem exists_1099 (_hpos : 0 < 1099) (hd : 1099 % 10 = 1 ∨ 1099 % 10 = 3 ∨ 1099 % 10 = 7 ∨ 1099 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1099 k).Prime ∧ (cat k 1099).Prime :=
  ⟨19, by norm_num, by rw [show cat 1099 19 = 109919 by decide]; norm_num, by rw [show cat 19 1099 = 191099 by decide]; norm_num⟩
private theorem exists_1100 (_hpos : 0 < 1100) (hd : 1100 % 10 = 1 ∨ 1100 % 10 = 3 ∨ 1100 % 10 = 7 ∨ 1100 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 1100 k).Prime ∧ (cat k 1100).Prime :=
  by omega

private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_951 h0 h1
  · exact exists_952 h0 h1
  · exact exists_953 h0 h1
  · exact exists_954 h0 h1
  · exact exists_955 h0 h1
  · exact exists_956 h0 h1
  · exact exists_957 h0 h1
  · exact exists_958 h0 h1
  · exact exists_959 h0 h1
  · exact exists_960 h0 h1
  · exact exists_961 h0 h1
  · exact exists_962 h0 h1
  · exact exists_963 h0 h1
  · exact exists_964 h0 h1
  · exact exists_965 h0 h1
  · exact exists_966 h0 h1
  · exact exists_967 h0 h1
  · exact exists_968 h0 h1
  · exact exists_969 h0 h1
  · exact exists_970 h0 h1
  · exact exists_971 h0 h1
  · exact exists_972 h0 h1
  · exact exists_973 h0 h1
  · exact exists_974 h0 h1
  · exact exists_975 h0 h1
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_976 h0 h1
  · exact exists_977 h0 h1
  · exact exists_978 h0 h1
  · exact exists_979 h0 h1
  · exact exists_980 h0 h1
  · exact exists_981 h0 h1
  · exact exists_982 h0 h1
  · exact exists_983 h0 h1
  · exact exists_984 h0 h1
  · exact exists_985 h0 h1
  · exact exists_986 h0 h1
  · exact exists_987 h0 h1
  · exact exists_988 h0 h1
  · exact exists_989 h0 h1
  · exact exists_990 h0 h1
  · exact exists_991 h0 h1
  · exact exists_992 h0 h1
  · exact exists_993 h0 h1
  · exact exists_994 h0 h1
  · exact exists_995 h0 h1
  · exact exists_996 h0 h1
  · exact exists_997 h0 h1
  · exact exists_998 h0 h1
  · exact exists_999 h0 h1
  · exact exists_1000 h0 h1
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_1001 h0 h1
  · exact exists_1002 h0 h1
  · exact exists_1003 h0 h1
  · exact exists_1004 h0 h1
  · exact exists_1005 h0 h1
  · exact exists_1006 h0 h1
  · exact exists_1007 h0 h1
  · exact exists_1008 h0 h1
  · exact exists_1009 h0 h1
  · exact exists_1010 h0 h1
  · exact exists_1011 h0 h1
  · exact exists_1012 h0 h1
  · exact exists_1013 h0 h1
  · exact exists_1014 h0 h1
  · exact exists_1015 h0 h1
  · exact exists_1016 h0 h1
  · exact exists_1017 h0 h1
  · exact exists_1018 h0 h1
  · exact exists_1019 h0 h1
  · exact exists_1020 h0 h1
  · exact exists_1021 h0 h1
  · exact exists_1022 h0 h1
  · exact exists_1023 h0 h1
  · exact exists_1024 h0 h1
  · exact exists_1025 h0 h1
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_1026 h0 h1
  · exact exists_1027 h0 h1
  · exact exists_1028 h0 h1
  · exact exists_1029 h0 h1
  · exact exists_1030 h0 h1
  · exact exists_1031 h0 h1
  · exact exists_1032 h0 h1
  · exact exists_1033 h0 h1
  · exact exists_1034 h0 h1
  · exact exists_1035 h0 h1
  · exact exists_1036 h0 h1
  · exact exists_1037 h0 h1
  · exact exists_1038 h0 h1
  · exact exists_1039 h0 h1
  · exact exists_1040 h0 h1
  · exact exists_1041 h0 h1
  · exact exists_1042 h0 h1
  · exact exists_1043 h0 h1
  · exact exists_1044 h0 h1
  · exact exists_1045 h0 h1
  · exact exists_1046 h0 h1
  · exact exists_1047 h0 h1
  · exact exists_1048 h0 h1
  · exact exists_1049 h0 h1
  · exact exists_1050 h0 h1
private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_1051 h0 h1
  · exact exists_1052 h0 h1
  · exact exists_1053 h0 h1
  · exact exists_1054 h0 h1
  · exact exists_1055 h0 h1
  · exact exists_1056 h0 h1
  · exact exists_1057 h0 h1
  · exact exists_1058 h0 h1
  · exact exists_1059 h0 h1
  · exact exists_1060 h0 h1
  · exact exists_1061 h0 h1
  · exact exists_1062 h0 h1
  · exact exists_1063 h0 h1
  · exact exists_1064 h0 h1
  · exact exists_1065 h0 h1
  · exact exists_1066 h0 h1
  · exact exists_1067 h0 h1
  · exact exists_1068 h0 h1
  · exact exists_1069 h0 h1
  · exact exists_1070 h0 h1
  · exact exists_1071 h0 h1
  · exact exists_1072 h0 h1
  · exact exists_1073 h0 h1
  · exact exists_1074 h0 h1
  · exact exists_1075 h0 h1
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_1076 h0 h1
  · exact exists_1077 h0 h1
  · exact exists_1078 h0 h1
  · exact exists_1079 h0 h1
  · exact exists_1080 h0 h1
  · exact exists_1081 h0 h1
  · exact exists_1082 h0 h1
  · exact exists_1083 h0 h1
  · exact exists_1084 h0 h1
  · exact exists_1085 h0 h1
  · exact exists_1086 h0 h1
  · exact exists_1087 h0 h1
  · exact exists_1088 h0 h1
  · exact exists_1089 h0 h1
  · exact exists_1090 h0 h1
  · exact exists_1091 h0 h1
  · exact exists_1092 h0 h1
  · exact exists_1093 h0 h1
  · exact exists_1094 h0 h1
  · exact exists_1095 h0 h1
  · exact exists_1096 h0 h1
  · exact exists_1097 h0 h1
  · exact exists_1098 h0 h1
  · exact exists_1099 h0 h1
  · exact exists_1100 h0 h1

private theorem of_range (n : ℕ) (hlo : 951 ≤ n) (hN : n ≤ 1100) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n hlo (Nat.lt_succ_iff.mp h976) h0 h1
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001) h0 h1
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026) h0 h1
  rcases Nat.lt_or_ge n 1051 with h1051 | h1051
  · exact block_1026_1050 n h1026 (Nat.lt_succ_iff.mp h1051) h0 h1
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n h1051 (Nat.lt_succ_iff.mp h1076) h0 h1
  exact block_1076_1100 n h1076 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 950 < n → n ≤ 1100 → 0 < n → n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9 → ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime

def H2 : Prop := ∀ n : ℕ, 1100 < n → 0 < n → n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9 → ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 951 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a243374_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1100
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a243374_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
