import OMAReductions.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306513.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1100 (cases in [951, 1100]). -/

namespace OMA.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_951 (he : Even 951) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 951 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 951 + 2 ∧ (p ≠ q ∨ (951 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_952 (he : Even 952) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 952 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 952 + 2 ∧ (p ≠ q ∨ (952 + 1).Prime)) :=
  Or.inl ⟨5, 1901, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_953 (he : Even 953) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 953 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 953 + 2 ∧ (p ≠ q ∨ (953 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_954 (he : Even 954) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 954 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 954 + 2 ∧ (p ≠ q ∨ (954 + 1).Prime)) :=
  Or.inl ⟨3, 1907, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_955 (he : Even 955) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 955 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 955 + 2 ∧ (p ≠ q ∨ (955 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_956 (he : Even 956) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 956 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 956 + 2 ∧ (p ≠ q ∨ (956 + 1).Prime)) :=
  Or.inl ⟨7, 1907, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 (he : Even 957) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 957 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 957 + 2 ∧ (p ≠ q ∨ (957 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_958 (he : Even 958) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 958 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 958 + 2 ∧ (p ≠ q ∨ (958 + 1).Prime)) :=
  Or.inl ⟨5, 1913, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 (he : Even 959) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 959 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 959 + 2 ∧ (p ≠ q ∨ (959 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_960 (he : Even 960) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 960 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 960 + 2 ∧ (p ≠ q ∨ (960 + 1).Prime)) :=
  Or.inl ⟨43, 1879, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_961 (he : Even 961) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 961 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 961 + 2 ∧ (p ≠ q ∨ (961 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_962 (he : Even 962) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 962 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 962 + 2 ∧ (p ≠ q ∨ (962 + 1).Prime)) :=
  Or.inl ⟨13, 1913, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_963 (he : Even 963) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 963 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 963 + 2 ∧ (p ≠ q ∨ (963 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_964 (he : Even 964) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 964 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 964 + 2 ∧ (p ≠ q ∨ (964 + 1).Prime)) :=
  Or.inl ⟨17, 1913, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_965 (he : Even 965) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 965 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 965 + 2 ∧ (p ≠ q ∨ (965 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_966 (he : Even 966) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 966 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 966 + 2 ∧ (p ≠ q ∨ (966 + 1).Prime)) :=
  Or.inl ⟨3, 1931, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_967 (he : Even 967) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 967 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 967 + 2 ∧ (p ≠ q ∨ (967 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_968 (he : Even 968) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 968 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 968 + 2 ∧ (p ≠ q ∨ (968 + 1).Prime)) :=
  Or.inl ⟨5, 1933, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_969 (he : Even 969) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 969 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 969 + 2 ∧ (p ≠ q ∨ (969 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_970 (he : Even 970) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 970 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 970 + 2 ∧ (p ≠ q ∨ (970 + 1).Prime)) :=
  Or.inl ⟨11, 1931, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 (he : Even 971) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 971 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 971 + 2 ∧ (p ≠ q ∨ (971 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_972 (he : Even 972) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 972 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 972 + 2 ∧ (p ≠ q ∨ (972 + 1).Prime)) :=
  Or.inl ⟨13, 1933, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_973 (he : Even 973) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 973 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 973 + 2 ∧ (p ≠ q ∨ (973 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_974 (he : Even 974) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 974 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 974 + 2 ∧ (p ≠ q ∨ (974 + 1).Prime)) :=
  Or.inl ⟨17, 1933, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_975 (he : Even 975) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 975 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 975 + 2 ∧ (p ≠ q ∨ (975 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_976 (he : Even 976) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 976 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 976 + 2 ∧ (p ≠ q ∨ (976 + 1).Prime)) :=
  Or.inl ⟨3, 1951, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_977 (he : Even 977) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 977 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 977 + 2 ∧ (p ≠ q ∨ (977 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_978 (he : Even 978) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 978 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 978 + 2 ∧ (p ≠ q ∨ (978 + 1).Prime)) :=
  Or.inl ⟨7, 1951, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_979 (he : Even 979) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 979 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 979 + 2 ∧ (p ≠ q ∨ (979 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_980 (he : Even 980) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 980 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 980 + 2 ∧ (p ≠ q ∨ (980 + 1).Prime)) :=
  Or.inl ⟨11, 1951, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 (he : Even 981) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 981 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 981 + 2 ∧ (p ≠ q ∨ (981 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_982 (he : Even 982) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 982 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 982 + 2 ∧ (p ≠ q ∨ (982 + 1).Prime)) :=
  Or.inl ⟨17, 1949, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 (he : Even 983) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 983 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 983 + 2 ∧ (p ≠ q ∨ (983 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_984 (he : Even 984) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 984 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 984 + 2 ∧ (p ≠ q ∨ (984 + 1).Prime)) :=
  Or.inl ⟨19, 1951, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_985 (he : Even 985) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 985 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 985 + 2 ∧ (p ≠ q ∨ (985 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_986 (he : Even 986) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 986 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 986 + 2 ∧ (p ≠ q ∨ (986 + 1).Prime)) :=
  Or.inl ⟨23, 1951, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_987 (he : Even 987) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 987 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 987 + 2 ∧ (p ≠ q ∨ (987 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_988 (he : Even 988) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 988 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 988 + 2 ∧ (p ≠ q ∨ (988 + 1).Prime)) :=
  Or.inl ⟨5, 1973, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_989 (he : Even 989) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 989 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 989 + 2 ∧ (p ≠ q ∨ (989 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_990 (he : Even 990) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 990 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 990 + 2 ∧ (p ≠ q ∨ (990 + 1).Prime)) :=
  Or.inl ⟨3, 1979, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_991 (he : Even 991) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 991 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 991 + 2 ∧ (p ≠ q ∨ (991 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_992 (he : Even 992) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 992 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 992 + 2 ∧ (p ≠ q ∨ (992 + 1).Prime)) :=
  Or.inl ⟨7, 1979, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_993 (he : Even 993) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 993 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 993 + 2 ∧ (p ≠ q ∨ (993 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_994 (he : Even 994) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 994 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 994 + 2 ∧ (p ≠ q ∨ (994 + 1).Prime)) :=
  Or.inl ⟨3, 1987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 (he : Even 995) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 995 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 995 + 2 ∧ (p ≠ q ∨ (995 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_996 (he : Even 996) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 996 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 996 + 2 ∧ (p ≠ q ∨ (996 + 1).Prime)) :=
  Or.inl ⟨7, 1987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_997 (he : Even 997) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 997 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 997 + 2 ∧ (p ≠ q ∨ (997 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_998 (he : Even 998) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 998 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 998 + 2 ∧ (p ≠ q ∨ (998 + 1).Prime)) :=
  Or.inl ⟨5, 1993, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_999 (he : Even 999) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 999 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 999 + 2 ∧ (p ≠ q ∨ (999 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1000 (he : Even 1000) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1000 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1000 + 2 ∧ (p ≠ q ∨ (1000 + 1).Prime)) :=
  Or.inl ⟨3, 1999, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001 (he : Even 1001) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1001 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1001 + 2 ∧ (p ≠ q ∨ (1001 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1002 (he : Even 1002) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1002 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1002 + 2 ∧ (p ≠ q ∨ (1002 + 1).Prime)) :=
  Or.inl ⟨3, 2003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 (he : Even 1003) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1003 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1003 + 2 ∧ (p ≠ q ∨ (1003 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1004 (he : Even 1004) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1004 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1004 + 2 ∧ (p ≠ q ∨ (1004 + 1).Prime)) :=
  Or.inl ⟨7, 2003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 (he : Even 1005) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1005 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1005 + 2 ∧ (p ≠ q ∨ (1005 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1006 (he : Even 1006) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1006 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1006 + 2 ∧ (p ≠ q ∨ (1006 + 1).Prime)) :=
  Or.inl ⟨3, 2011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 (he : Even 1007) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1007 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1007 + 2 ∧ (p ≠ q ∨ (1007 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1008 (he : Even 1008) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1008 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1008 + 2 ∧ (p ≠ q ∨ (1008 + 1).Prime)) :=
  Or.inl ⟨7, 2011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 (he : Even 1009) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1009 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1009 + 2 ∧ (p ≠ q ∨ (1009 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1010 (he : Even 1010) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1010 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1010 + 2 ∧ (p ≠ q ∨ (1010 + 1).Prime)) :=
  Or.inl ⟨5, 2017, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 (he : Even 1011) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1011 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1011 + 2 ∧ (p ≠ q ∨ (1011 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1012 (he : Even 1012) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1012 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1012 + 2 ∧ (p ≠ q ∨ (1012 + 1).Prime)) :=
  Or.inl ⟨23, 2003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 (he : Even 1013) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1013 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1013 + 2 ∧ (p ≠ q ∨ (1013 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1014 (he : Even 1014) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1014 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1014 + 2 ∧ (p ≠ q ∨ (1014 + 1).Prime)) :=
  Or.inl ⟨3, 2027, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 (he : Even 1015) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1015 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1015 + 2 ∧ (p ≠ q ∨ (1015 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1016 (he : Even 1016) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1016 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1016 + 2 ∧ (p ≠ q ∨ (1016 + 1).Prime)) :=
  Or.inl ⟨5, 2029, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 (he : Even 1017) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1017 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1017 + 2 ∧ (p ≠ q ∨ (1017 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1018 (he : Even 1018) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1018 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1018 + 2 ∧ (p ≠ q ∨ (1018 + 1).Prime)) :=
  Or.inl ⟨11, 2027, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 (he : Even 1019) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1019 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1019 + 2 ∧ (p ≠ q ∨ (1019 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1020 (he : Even 1020) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1020 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1020 + 2 ∧ (p ≠ q ∨ (1020 + 1).Prime)) :=
  Or.inl ⟨3, 2039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 (he : Even 1021) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1021 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1021 + 2 ∧ (p ≠ q ∨ (1021 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1022 (he : Even 1022) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1022 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1022 + 2 ∧ (p ≠ q ∨ (1022 + 1).Prime)) :=
  Or.inl ⟨7, 2039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 (he : Even 1023) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1023 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1023 + 2 ∧ (p ≠ q ∨ (1023 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1024 (he : Even 1024) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1024 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1024 + 2 ∧ (p ≠ q ∨ (1024 + 1).Prime)) :=
  Or.inl ⟨11, 2039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 (he : Even 1025) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1025 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1025 + 2 ∧ (p ≠ q ∨ (1025 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1026 (he : Even 1026) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1026 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1026 + 2 ∧ (p ≠ q ∨ (1026 + 1).Prime)) :=
  Or.inl ⟨37, 2017, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 (he : Even 1027) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1027 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1027 + 2 ∧ (p ≠ q ∨ (1027 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1028 (he : Even 1028) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1028 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1028 + 2 ∧ (p ≠ q ∨ (1028 + 1).Prime)) :=
  Or.inl ⟨5, 2053, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 (he : Even 1029) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1029 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1029 + 2 ∧ (p ≠ q ∨ (1029 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1030 (he : Even 1030) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1030 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1030 + 2 ∧ (p ≠ q ∨ (1030 + 1).Prime)) :=
  Or.inl ⟨23, 2039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 (he : Even 1031) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1031 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1031 + 2 ∧ (p ≠ q ∨ (1031 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1032 (he : Even 1032) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1032 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1032 + 2 ∧ (p ≠ q ∨ (1032 + 1).Prime)) :=
  Or.inl ⟨3, 2063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 (he : Even 1033) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1033 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1033 + 2 ∧ (p ≠ q ∨ (1033 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1034 (he : Even 1034) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1034 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1034 + 2 ∧ (p ≠ q ∨ (1034 + 1).Prime)) :=
  Or.inl ⟨7, 2063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 (he : Even 1035) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1035 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1035 + 2 ∧ (p ≠ q ∨ (1035 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1036 (he : Even 1036) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1036 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1036 + 2 ∧ (p ≠ q ∨ (1036 + 1).Prime)) :=
  Or.inl ⟨5, 2069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 (he : Even 1037) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1037 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1037 + 2 ∧ (p ≠ q ∨ (1037 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1038 (he : Even 1038) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1038 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1038 + 2 ∧ (p ≠ q ∨ (1038 + 1).Prime)) :=
  Or.inl ⟨61, 2017, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 (he : Even 1039) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1039 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1039 + 2 ∧ (p ≠ q ∨ (1039 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1040 (he : Even 1040) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1040 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1040 + 2 ∧ (p ≠ q ∨ (1040 + 1).Prime)) :=
  Or.inl ⟨13, 2069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 (he : Even 1041) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1041 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1041 + 2 ∧ (p ≠ q ∨ (1041 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1042 (he : Even 1042) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1042 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1042 + 2 ∧ (p ≠ q ∨ (1042 + 1).Prime)) :=
  Or.inl ⟨3, 2083, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 (he : Even 1043) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1043 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1043 + 2 ∧ (p ≠ q ∨ (1043 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1044 (he : Even 1044) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1044 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1044 + 2 ∧ (p ≠ q ∨ (1044 + 1).Prime)) :=
  Or.inl ⟨3, 2087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 (he : Even 1045) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1045 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1045 + 2 ∧ (p ≠ q ∨ (1045 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1046 (he : Even 1046) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1046 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1046 + 2 ∧ (p ≠ q ∨ (1046 + 1).Prime)) :=
  Or.inl ⟨5, 2089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 (he : Even 1047) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1047 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1047 + 2 ∧ (p ≠ q ∨ (1047 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1048 (he : Even 1048) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1048 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1048 + 2 ∧ (p ≠ q ∨ (1048 + 1).Prime)) :=
  Or.inl ⟨11, 2087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 (he : Even 1049) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1049 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1049 + 2 ∧ (p ≠ q ∨ (1049 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1050 (he : Even 1050) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1050 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1050 + 2 ∧ (p ≠ q ∨ (1050 + 1).Prime)) :=
  Or.inl ⟨3, 2099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 (he : Even 1051) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1051 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1051 + 2 ∧ (p ≠ q ∨ (1051 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1052 (he : Even 1052) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1052 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1052 + 2 ∧ (p ≠ q ∨ (1052 + 1).Prime)) :=
  Or.inl ⟨7, 2099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 (he : Even 1053) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1053 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1053 + 2 ∧ (p ≠ q ∨ (1053 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1054 (he : Even 1054) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1054 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1054 + 2 ∧ (p ≠ q ∨ (1054 + 1).Prime)) :=
  Or.inl ⟨11, 2099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 (he : Even 1055) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1055 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1055 + 2 ∧ (p ≠ q ∨ (1055 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1056 (he : Even 1056) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1056 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1056 + 2 ∧ (p ≠ q ∨ (1056 + 1).Prime)) :=
  Or.inl ⟨3, 2111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 (he : Even 1057) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1057 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1057 + 2 ∧ (p ≠ q ∨ (1057 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1058 (he : Even 1058) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1058 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1058 + 2 ∧ (p ≠ q ∨ (1058 + 1).Prime)) :=
  Or.inl ⟨5, 2113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 (he : Even 1059) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1059 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1059 + 2 ∧ (p ≠ q ∨ (1059 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1060 (he : Even 1060) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1060 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1060 + 2 ∧ (p ≠ q ∨ (1060 + 1).Prime)) :=
  Or.inl ⟨11, 2111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 (he : Even 1061) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1061 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1061 + 2 ∧ (p ≠ q ∨ (1061 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1062 (he : Even 1062) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1062 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1062 + 2 ∧ (p ≠ q ∨ (1062 + 1).Prime)) :=
  Or.inl ⟨13, 2113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 (he : Even 1063) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1063 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1063 + 2 ∧ (p ≠ q ∨ (1063 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1064 (he : Even 1064) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1064 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1064 + 2 ∧ (p ≠ q ∨ (1064 + 1).Prime)) :=
  Or.inl ⟨17, 2113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 (he : Even 1065) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1065 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1065 + 2 ∧ (p ≠ q ∨ (1065 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1066 (he : Even 1066) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1066 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1066 + 2 ∧ (p ≠ q ∨ (1066 + 1).Prime)) :=
  Or.inl ⟨3, 2131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 (he : Even 1067) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1067 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1067 + 2 ∧ (p ≠ q ∨ (1067 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1068 (he : Even 1068) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1068 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1068 + 2 ∧ (p ≠ q ∨ (1068 + 1).Prime)) :=
  Or.inl ⟨7, 2131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 (he : Even 1069) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1069 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1069 + 2 ∧ (p ≠ q ∨ (1069 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1070 (he : Even 1070) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1070 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1070 + 2 ∧ (p ≠ q ∨ (1070 + 1).Prime)) :=
  Or.inl ⟨5, 2137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 (he : Even 1071) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1071 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1071 + 2 ∧ (p ≠ q ∨ (1071 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1072 (he : Even 1072) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1072 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1072 + 2 ∧ (p ≠ q ∨ (1072 + 1).Prime)) :=
  Or.inl ⟨3, 2143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 (he : Even 1073) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1073 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1073 + 2 ∧ (p ≠ q ∨ (1073 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1074 (he : Even 1074) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1074 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1074 + 2 ∧ (p ≠ q ∨ (1074 + 1).Prime)) :=
  Or.inl ⟨7, 2143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 (he : Even 1075) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1075 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1075 + 2 ∧ (p ≠ q ∨ (1075 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1076 (he : Even 1076) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1076 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1076 + 2 ∧ (p ≠ q ∨ (1076 + 1).Prime)) :=
  Or.inl ⟨11, 2143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 (he : Even 1077) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1077 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1077 + 2 ∧ (p ≠ q ∨ (1077 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1078 (he : Even 1078) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1078 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1078 + 2 ∧ (p ≠ q ∨ (1078 + 1).Prime)) :=
  Or.inl ⟨5, 2153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 (he : Even 1079) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1079 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1079 + 2 ∧ (p ≠ q ∨ (1079 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1080 (he : Even 1080) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1080 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1080 + 2 ∧ (p ≠ q ∨ (1080 + 1).Prime)) :=
  Or.inl ⟨19, 2143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 (he : Even 1081) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1081 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1081 + 2 ∧ (p ≠ q ∨ (1081 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1082 (he : Even 1082) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1082 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1082 + 2 ∧ (p ≠ q ∨ (1082 + 1).Prime)) :=
  Or.inl ⟨5, 2161, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 (he : Even 1083) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1083 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1083 + 2 ∧ (p ≠ q ∨ (1083 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1084 (he : Even 1084) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1084 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1084 + 2 ∧ (p ≠ q ∨ (1084 + 1).Prime)) :=
  Or.inl ⟨17, 2153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 (he : Even 1085) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1085 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1085 + 2 ∧ (p ≠ q ∨ (1085 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1086 (he : Even 1086) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1086 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1086 + 2 ∧ (p ≠ q ∨ (1086 + 1).Prime)) :=
  Or.inl ⟨13, 2161, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 (he : Even 1087) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1087 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1087 + 2 ∧ (p ≠ q ∨ (1087 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1088 (he : Even 1088) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1088 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1088 + 2 ∧ (p ≠ q ∨ (1088 + 1).Prime)) :=
  Or.inl ⟨17, 2161, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 (he : Even 1089) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1089 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1089 + 2 ∧ (p ≠ q ∨ (1089 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1090 (he : Even 1090) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1090 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1090 + 2 ∧ (p ≠ q ∨ (1090 + 1).Prime)) :=
  Or.inl ⟨3, 2179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 (he : Even 1091) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1091 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1091 + 2 ∧ (p ≠ q ∨ (1091 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1092 (he : Even 1092) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1092 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1092 + 2 ∧ (p ≠ q ∨ (1092 + 1).Prime)) :=
  Or.inl ⟨7, 2179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 (he : Even 1093) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1093 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1093 + 2 ∧ (p ≠ q ∨ (1093 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1094 (he : Even 1094) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1094 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1094 + 2 ∧ (p ≠ q ∨ (1094 + 1).Prime)) :=
  Or.inl ⟨11, 2179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 (he : Even 1095) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1095 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1095 + 2 ∧ (p ≠ q ∨ (1095 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1096 (he : Even 1096) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1096 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1096 + 2 ∧ (p ≠ q ∨ (1096 + 1).Prime)) :=
  Or.inl ⟨41, 2153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 (he : Even 1097) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1097 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1097 + 2 ∧ (p ≠ q ∨ (1097 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1098 (he : Even 1098) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1098 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1098 + 2 ∧ (p ≠ q ∨ (1098 + 1).Prime)) :=
  Or.inl ⟨19, 2179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 (he : Even 1099) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1099 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1099 + 2 ∧ (p ≠ q ∨ (1099 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1100 (he : Even 1100) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1100 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1100 + 2 ∧ (p ≠ q ∨ (1100 + 1).Prime)) :=
  Or.inl ⟨23, 2179, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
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
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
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
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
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
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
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
private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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

private theorem of_range (n : ℕ) (hlo : 951 ≤ n) (hN : n ≤ 1100) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n hlo (Nat.lt_succ_iff.mp h976) h0
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001) h0
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026) h0
  rcases Nat.lt_or_ge n 1051 with h1051 | h1051
  · exact block_1026_1050 n h1026 (Nat.lt_succ_iff.mp h1051) h0
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n h1051 (Nat.lt_succ_iff.mp h1076) h0
  exact block_1076_1100 n h1076 hN h0

def H1 : Prop := ∀ n : ℕ, 950 < n → n ≤ 1100 → Even n → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime))

def H2 : Prop := ∀ n : ℕ, 1100 < n → Even n → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime))

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 951 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1100
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
