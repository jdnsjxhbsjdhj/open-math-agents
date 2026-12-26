import OMAReductions.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a391563.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1070 (cases in [921, 1070]). -/

namespace OMA.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_921 (hc1 : Even 921) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 921 :=
  by exact absurd hc1 (by decide)
private theorem exists_922 (hc1 : Even 922) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 922 :=
  by exact ⟨919, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_923 (hc1 : Even 923) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 923 :=
  by exact absurd hc1 (by decide)
private theorem exists_924 (hc1 : Even 924) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 924 :=
  by exact ⟨919, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_925 (hc1 : Even 925) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 925 :=
  by exact absurd hc1 (by decide)
private theorem exists_926 (hc1 : Even 926) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 926 :=
  by exact ⟨919, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_927 (hc1 : Even 927) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 927 :=
  by exact absurd hc1 (by decide)
private theorem exists_928 (hc1 : Even 928) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 928 :=
  by exact ⟨857, 17, by norm_num, by norm_num, by decide⟩
private theorem exists_929 (hc1 : Even 929) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 929 :=
  by exact absurd hc1 (by decide)
private theorem exists_930 (hc1 : Even 930) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 930 :=
  by exact ⟨919, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_931 (hc1 : Even 931) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 931 :=
  by exact absurd hc1 (by decide)
private theorem exists_932 (hc1 : Even 932) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 932 :=
  by exact ⟨929, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_933 (hc1 : Even 933) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 933 :=
  by exact absurd hc1 (by decide)
private theorem exists_934 (hc1 : Even 934) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 934 :=
  by exact ⟨929, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_935 (hc1 : Even 935) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 935 :=
  by exact absurd hc1 (by decide)
private theorem exists_936 (hc1 : Even 936) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 936 :=
  by exact ⟨929, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_937 (hc1 : Even 937) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 937 :=
  by exact absurd hc1 (by decide)
private theorem exists_938 (hc1 : Even 938) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 938 :=
  by exact ⟨907, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_939 (hc1 : Even 939) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 939 :=
  by exact absurd hc1 (by decide)
private theorem exists_940 (hc1 : Even 940) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 940 :=
  by exact ⟨937, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_941 (hc1 : Even 941) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 941 :=
  by exact absurd hc1 (by decide)
private theorem exists_942 (hc1 : Even 942) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 942 :=
  by exact ⟨937, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_943 (hc1 : Even 943) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 943 :=
  by exact absurd hc1 (by decide)
private theorem exists_944 (hc1 : Even 944) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 944 :=
  by exact ⟨941, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_945 (hc1 : Even 945) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 945 :=
  by exact absurd hc1 (by decide)
private theorem exists_946 (hc1 : Even 946) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 946 :=
  by exact ⟨941, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_947 (hc1 : Even 947) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 947 :=
  by exact absurd hc1 (by decide)
private theorem exists_948 (hc1 : Even 948) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 948 :=
  by exact ⟨941, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_949 (hc1 : Even 949) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 949 :=
  by exact absurd hc1 (by decide)
private theorem exists_950 (hc1 : Even 950) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 950 :=
  by exact ⟨947, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_951 (hc1 : Even 951) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 951 :=
  by exact absurd hc1 (by decide)
private theorem exists_952 (hc1 : Even 952) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 952 :=
  by exact ⟨947, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_953 (hc1 : Even 953) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 953 :=
  by exact absurd hc1 (by decide)
private theorem exists_954 (hc1 : Even 954) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 954 :=
  by exact ⟨947, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_955 (hc1 : Even 955) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 955 :=
  by exact absurd hc1 (by decide)
private theorem exists_956 (hc1 : Even 956) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 956 :=
  by exact ⟨953, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_957 (hc1 : Even 957) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 957 :=
  by exact absurd hc1 (by decide)
private theorem exists_958 (hc1 : Even 958) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 958 :=
  by exact ⟨953, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_959 (hc1 : Even 959) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 959 :=
  by exact absurd hc1 (by decide)
private theorem exists_960 (hc1 : Even 960) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 960 :=
  by exact ⟨953, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_961 (hc1 : Even 961) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 961 :=
  by exact absurd hc1 (by decide)
private theorem exists_962 (hc1 : Even 962) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 962 :=
  by exact ⟨883, 97, by norm_num, by norm_num, by decide⟩
private theorem exists_963 (hc1 : Even 963) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 963 :=
  by exact absurd hc1 (by decide)
private theorem exists_964 (hc1 : Even 964) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 964 :=
  by exact ⟨953, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_965 (hc1 : Even 965) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 965 :=
  by exact absurd hc1 (by decide)
private theorem exists_966 (hc1 : Even 966) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 966 :=
  by exact ⟨953, 31, by norm_num, by norm_num, by decide⟩
private theorem exists_967 (hc1 : Even 967) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 967 :=
  by exact absurd hc1 (by decide)
private theorem exists_968 (hc1 : Even 968) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 968 :=
  by exact ⟨937, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_969 (hc1 : Even 969) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 969 :=
  by exact absurd hc1 (by decide)
private theorem exists_970 (hc1 : Even 970) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 970 :=
  by exact ⟨967, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_971 (hc1 : Even 971) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 971 :=
  by exact absurd hc1 (by decide)
private theorem exists_972 (hc1 : Even 972) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 972 :=
  by exact ⟨967, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_973 (hc1 : Even 973) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 973 :=
  by exact absurd hc1 (by decide)
private theorem exists_974 (hc1 : Even 974) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 974 :=
  by exact ⟨971, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_975 (hc1 : Even 975) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 975 :=
  by exact absurd hc1 (by decide)
private theorem exists_976 (hc1 : Even 976) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 976 :=
  by exact ⟨971, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_977 (hc1 : Even 977) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 977 :=
  by exact absurd hc1 (by decide)
private theorem exists_978 (hc1 : Even 978) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 978 :=
  by exact ⟨971, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_979 (hc1 : Even 979) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 979 :=
  by exact absurd hc1 (by decide)
private theorem exists_980 (hc1 : Even 980) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 980 :=
  by exact ⟨977, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_981 (hc1 : Even 981) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 981 :=
  by exact absurd hc1 (by decide)
private theorem exists_982 (hc1 : Even 982) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 982 :=
  by exact ⟨977, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_983 (hc1 : Even 983) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 983 :=
  by exact absurd hc1 (by decide)
private theorem exists_984 (hc1 : Even 984) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 984 :=
  by exact ⟨977, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_985 (hc1 : Even 985) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 985 :=
  by exact absurd hc1 (by decide)
private theorem exists_986 (hc1 : Even 986) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 986 :=
  by exact ⟨983, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_987 (hc1 : Even 987) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 987 :=
  by exact absurd hc1 (by decide)
private theorem exists_988 (hc1 : Even 988) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 988 :=
  by exact ⟨983, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_989 (hc1 : Even 989) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 989 :=
  by exact absurd hc1 (by decide)
private theorem exists_990 (hc1 : Even 990) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 990 :=
  by exact ⟨983, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_991 (hc1 : Even 991) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 991 :=
  by exact absurd hc1 (by decide)
private theorem exists_992 (hc1 : Even 992) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 992 :=
  by exact ⟨919, 37, by norm_num, by norm_num, by decide⟩
private theorem exists_993 (hc1 : Even 993) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 993 :=
  by exact absurd hc1 (by decide)
private theorem exists_994 (hc1 : Even 994) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 994 :=
  by exact ⟨991, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_995 (hc1 : Even 995) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 995 :=
  by exact absurd hc1 (by decide)
private theorem exists_996 (hc1 : Even 996) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 996 :=
  by exact ⟨991, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_997 (hc1 : Even 997) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 997 :=
  by exact absurd hc1 (by decide)
private theorem exists_998 (hc1 : Even 998) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 998 :=
  by exact ⟨991, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_999 (hc1 : Even 999) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 999 :=
  by exact absurd hc1 (by decide)
private theorem exists_1000 (hc1 : Even 1000) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1000 :=
  by exact ⟨997, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1001 (hc1 : Even 1001) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1001 :=
  by exact absurd hc1 (by decide)
private theorem exists_1002 (hc1 : Even 1002) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1002 :=
  by exact ⟨997, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1003 (hc1 : Even 1003) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1003 :=
  by exact absurd hc1 (by decide)
private theorem exists_1004 (hc1 : Even 1004) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1004 :=
  by exact ⟨997, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1005 (hc1 : Even 1005) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1005 :=
  by exact absurd hc1 (by decide)
private theorem exists_1006 (hc1 : Even 1006) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1006 :=
  by exact ⟨971, 53, by norm_num, by norm_num, by decide⟩
private theorem exists_1007 (hc1 : Even 1007) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1007 :=
  by exact absurd hc1 (by decide)
private theorem exists_1008 (hc1 : Even 1008) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1008 :=
  by exact ⟨997, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_1009 (hc1 : Even 1009) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1009 :=
  by exact absurd hc1 (by decide)
private theorem exists_1010 (hc1 : Even 1010) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1010 :=
  by exact ⟨919, 19, by norm_num, by norm_num, by decide⟩
private theorem exists_1011 (hc1 : Even 1011) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1011 :=
  by exact absurd hc1 (by decide)
private theorem exists_1012 (hc1 : Even 1012) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1012 :=
  by exact ⟨1009, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1013 (hc1 : Even 1013) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1013 :=
  by exact absurd hc1 (by decide)
private theorem exists_1014 (hc1 : Even 1014) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1014 :=
  by exact ⟨1009, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1015 (hc1 : Even 1015) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1015 :=
  by exact absurd hc1 (by decide)
private theorem exists_1016 (hc1 : Even 1016) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1016 :=
  by exact ⟨1013, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1017 (hc1 : Even 1017) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1017 :=
  by exact absurd hc1 (by decide)
private theorem exists_1018 (hc1 : Even 1018) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1018 :=
  by exact ⟨1013, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1019 (hc1 : Even 1019) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1019 :=
  by exact absurd hc1 (by decide)
private theorem exists_1020 (hc1 : Even 1020) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1020 :=
  by exact ⟨1013, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1021 (hc1 : Even 1021) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1021 :=
  by exact absurd hc1 (by decide)
private theorem exists_1022 (hc1 : Even 1022) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1022 :=
  by exact ⟨1019, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1023 (hc1 : Even 1023) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1023 :=
  by exact absurd hc1 (by decide)
private theorem exists_1024 (hc1 : Even 1024) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1024 :=
  by exact ⟨1021, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1025 (hc1 : Even 1025) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1025 :=
  by exact absurd hc1 (by decide)
private theorem exists_1026 (hc1 : Even 1026) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1026 :=
  by exact ⟨1021, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1027 (hc1 : Even 1027) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1027 :=
  by exact absurd hc1 (by decide)
private theorem exists_1028 (hc1 : Even 1028) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1028 :=
  by exact ⟨1021, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1029 (hc1 : Even 1029) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1029 :=
  by exact absurd hc1 (by decide)
private theorem exists_1030 (hc1 : Even 1030) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1030 :=
  by exact ⟨1019, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_1031 (hc1 : Even 1031) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1031 :=
  by exact absurd hc1 (by decide)
private theorem exists_1032 (hc1 : Even 1032) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1032 :=
  by exact ⟨1021, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_1033 (hc1 : Even 1033) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1033 :=
  by exact absurd hc1 (by decide)
private theorem exists_1034 (hc1 : Even 1034) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1034 :=
  by exact ⟨1031, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1035 (hc1 : Even 1035) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1035 :=
  by exact absurd hc1 (by decide)
private theorem exists_1036 (hc1 : Even 1036) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1036 :=
  by exact ⟨1033, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1037 (hc1 : Even 1037) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1037 :=
  by exact absurd hc1 (by decide)
private theorem exists_1038 (hc1 : Even 1038) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1038 :=
  by exact ⟨1033, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1039 (hc1 : Even 1039) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1039 :=
  by exact absurd hc1 (by decide)
private theorem exists_1040 (hc1 : Even 1040) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1040 :=
  by exact ⟨1033, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1041 (hc1 : Even 1041) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1041 :=
  by exact absurd hc1 (by decide)
private theorem exists_1042 (hc1 : Even 1042) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1042 :=
  by exact ⟨1039, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1043 (hc1 : Even 1043) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1043 :=
  by exact absurd hc1 (by decide)
private theorem exists_1044 (hc1 : Even 1044) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1044 :=
  by exact ⟨1039, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1045 (hc1 : Even 1045) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1045 :=
  by exact absurd hc1 (by decide)
private theorem exists_1046 (hc1 : Even 1046) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1046 :=
  by exact ⟨1039, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1047 (hc1 : Even 1047) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1047 :=
  by exact absurd hc1 (by decide)
private theorem exists_1048 (hc1 : Even 1048) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1048 :=
  by exact ⟨977, 17, by norm_num, by norm_num, by decide⟩
private theorem exists_1049 (hc1 : Even 1049) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1049 :=
  by exact absurd hc1 (by decide)
private theorem exists_1050 (hc1 : Even 1050) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1050 :=
  by exact ⟨1039, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_1051 (hc1 : Even 1051) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1051 :=
  by exact absurd hc1 (by decide)
private theorem exists_1052 (hc1 : Even 1052) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1052 :=
  by exact ⟨1049, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1053 (hc1 : Even 1053) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1053 :=
  by exact absurd hc1 (by decide)
private theorem exists_1054 (hc1 : Even 1054) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1054 :=
  by exact ⟨1051, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1055 (hc1 : Even 1055) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1055 :=
  by exact absurd hc1 (by decide)
private theorem exists_1056 (hc1 : Even 1056) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1056 :=
  by exact ⟨1051, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1057 (hc1 : Even 1057) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1057 :=
  by exact absurd hc1 (by decide)
private theorem exists_1058 (hc1 : Even 1058) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1058 :=
  by exact ⟨1051, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1059 (hc1 : Even 1059) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1059 :=
  by exact absurd hc1 (by decide)
private theorem exists_1060 (hc1 : Even 1060) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1060 :=
  by exact ⟨1049, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_1061 (hc1 : Even 1061) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1061 :=
  by exact absurd hc1 (by decide)
private theorem exists_1062 (hc1 : Even 1062) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1062 :=
  by exact ⟨1051, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_1063 (hc1 : Even 1063) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1063 :=
  by exact absurd hc1 (by decide)
private theorem exists_1064 (hc1 : Even 1064) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1064 :=
  by exact ⟨1061, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1065 (hc1 : Even 1065) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1065 :=
  by exact absurd hc1 (by decide)
private theorem exists_1066 (hc1 : Even 1066) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1066 :=
  by exact ⟨1063, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1067 (hc1 : Even 1067) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1067 :=
  by exact absurd hc1 (by decide)
private theorem exists_1068 (hc1 : Even 1068) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1068 :=
  by exact ⟨1063, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1069 (hc1 : Even 1069) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1069 :=
  by exact absurd hc1 (by decide)
private theorem exists_1070 (hc1 : Even 1070) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1070 :=
  by exact ⟨1063, 7, by norm_num, by norm_num, by decide⟩

private theorem block_921_945 (n : ℕ) (hlo : 921 ≤ n) (hhi : n ≤ 945) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_921 h0
  · exact exists_922 h0
  · exact exists_923 h0
  · exact exists_924 h0
  · exact exists_925 h0
  · exact exists_926 h0
  · exact exists_927 h0
  · exact exists_928 h0
  · exact exists_929 h0
  · exact exists_930 h0
  · exact exists_931 h0
  · exact exists_932 h0
  · exact exists_933 h0
  · exact exists_934 h0
  · exact exists_935 h0
  · exact exists_936 h0
  · exact exists_937 h0
  · exact exists_938 h0
  · exact exists_939 h0
  · exact exists_940 h0
  · exact exists_941 h0
  · exact exists_942 h0
  · exact exists_943 h0
  · exact exists_944 h0
  · exact exists_945 h0
private theorem block_946_970 (n : ℕ) (hlo : 946 ≤ n) (hhi : n ≤ 970) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_946 h0
  · exact exists_947 h0
  · exact exists_948 h0
  · exact exists_949 h0
  · exact exists_950 h0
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
private theorem block_971_995 (n : ℕ) (hlo : 971 ≤ n) (hhi : n ≤ 995) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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
  · exact exists_992 h0
  · exact exists_993 h0
  · exact exists_994 h0
  · exact exists_995 h0
private theorem block_996_1020 (n : ℕ) (hlo : 996 ≤ n) (hhi : n ≤ 1020) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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
  · exact exists_1017 h0
  · exact exists_1018 h0
  · exact exists_1019 h0
  · exact exists_1020 h0
private theorem block_1021_1045 (n : ℕ) (hlo : 1021 ≤ n) (hhi : n ≤ 1045) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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
  · exact exists_1042 h0
  · exact exists_1043 h0
  · exact exists_1044 h0
  · exact exists_1045 h0
private theorem block_1046_1070 (n : ℕ) (hlo : 1046 ≤ n) (hhi : n ≤ 1070) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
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
  · exact exists_1067 h0
  · exact exists_1068 h0
  · exact exists_1069 h0
  · exact exists_1070 h0

private theorem of_range (n : ℕ) (hlo : 921 ≤ n) (hN : n ≤ 1070) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  rcases Nat.lt_or_ge n 946 with h946 | h946
  · exact block_921_945 n hlo (Nat.lt_succ_iff.mp h946) h0
  rcases Nat.lt_or_ge n 971 with h971 | h971
  · exact block_946_970 n h946 (Nat.lt_succ_iff.mp h971) h0
  rcases Nat.lt_or_ge n 996 with h996 | h996
  · exact block_971_995 n h971 (Nat.lt_succ_iff.mp h996) h0
  rcases Nat.lt_or_ge n 1021 with h1021 | h1021
  · exact block_996_1020 n h996 (Nat.lt_succ_iff.mp h1021) h0
  rcases Nat.lt_or_ge n 1046 with h1046 | h1046
  · exact block_1021_1045 n h1021 (Nat.lt_succ_iff.mp h1046) h0
  exact block_1046_1070 n h1046 hN h0

def H1 : Prop := ∀ n : ℕ, 920 < n → n ≤ 1070 → Even n → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

def H2 : Prop := ∀ n : ℕ, 1070 < n → Even n → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 921 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1070
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
