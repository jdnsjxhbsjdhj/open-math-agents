import OMAReductions.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a189025.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1053 (cases in [904, 1053]). -/

namespace OMA.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_904 (he : Even 904) : ∃ p : ℕ, p.Prime ∧ p ≤ 904 ∧ (904 - p) ^ 2 < 4 * 904 :=
  ⟨887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_905 (he : Even 905) : ∃ p : ℕ, p.Prime ∧ p ≤ 905 ∧ (905 - p) ^ 2 < 4 * 905 :=
  absurd he (by decide)
private theorem exists_906 (he : Even 906) : ∃ p : ℕ, p.Prime ∧ p ≤ 906 ∧ (906 - p) ^ 2 < 4 * 906 :=
  ⟨887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_907 (he : Even 907) : ∃ p : ℕ, p.Prime ∧ p ≤ 907 ∧ (907 - p) ^ 2 < 4 * 907 :=
  absurd he (by decide)
private theorem exists_908 (he : Even 908) : ∃ p : ℕ, p.Prime ∧ p ≤ 908 ∧ (908 - p) ^ 2 < 4 * 908 :=
  ⟨907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 (he : Even 909) : ∃ p : ℕ, p.Prime ∧ p ≤ 909 ∧ (909 - p) ^ 2 < 4 * 909 :=
  absurd he (by decide)
private theorem exists_910 (he : Even 910) : ∃ p : ℕ, p.Prime ∧ p ≤ 910 ∧ (910 - p) ^ 2 < 4 * 910 :=
  ⟨907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 (he : Even 911) : ∃ p : ℕ, p.Prime ∧ p ≤ 911 ∧ (911 - p) ^ 2 < 4 * 911 :=
  absurd he (by decide)
private theorem exists_912 (he : Even 912) : ∃ p : ℕ, p.Prime ∧ p ≤ 912 ∧ (912 - p) ^ 2 < 4 * 912 :=
  ⟨911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_913 (he : Even 913) : ∃ p : ℕ, p.Prime ∧ p ≤ 913 ∧ (913 - p) ^ 2 < 4 * 913 :=
  absurd he (by decide)
private theorem exists_914 (he : Even 914) : ∃ p : ℕ, p.Prime ∧ p ≤ 914 ∧ (914 - p) ^ 2 < 4 * 914 :=
  ⟨911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 (he : Even 915) : ∃ p : ℕ, p.Prime ∧ p ≤ 915 ∧ (915 - p) ^ 2 < 4 * 915 :=
  absurd he (by decide)
private theorem exists_916 (he : Even 916) : ∃ p : ℕ, p.Prime ∧ p ≤ 916 ∧ (916 - p) ^ 2 < 4 * 916 :=
  ⟨911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_917 (he : Even 917) : ∃ p : ℕ, p.Prime ∧ p ≤ 917 ∧ (917 - p) ^ 2 < 4 * 917 :=
  absurd he (by decide)
private theorem exists_918 (he : Even 918) : ∃ p : ℕ, p.Prime ∧ p ≤ 918 ∧ (918 - p) ^ 2 < 4 * 918 :=
  ⟨911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 (he : Even 919) : ∃ p : ℕ, p.Prime ∧ p ≤ 919 ∧ (919 - p) ^ 2 < 4 * 919 :=
  absurd he (by decide)
private theorem exists_920 (he : Even 920) : ∃ p : ℕ, p.Prime ∧ p ≤ 920 ∧ (920 - p) ^ 2 < 4 * 920 :=
  ⟨919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_921 (he : Even 921) : ∃ p : ℕ, p.Prime ∧ p ≤ 921 ∧ (921 - p) ^ 2 < 4 * 921 :=
  absurd he (by decide)
private theorem exists_922 (he : Even 922) : ∃ p : ℕ, p.Prime ∧ p ≤ 922 ∧ (922 - p) ^ 2 < 4 * 922 :=
  ⟨919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 (he : Even 923) : ∃ p : ℕ, p.Prime ∧ p ≤ 923 ∧ (923 - p) ^ 2 < 4 * 923 :=
  absurd he (by decide)
private theorem exists_924 (he : Even 924) : ∃ p : ℕ, p.Prime ∧ p ≤ 924 ∧ (924 - p) ^ 2 < 4 * 924 :=
  ⟨919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_925 (he : Even 925) : ∃ p : ℕ, p.Prime ∧ p ≤ 925 ∧ (925 - p) ^ 2 < 4 * 925 :=
  absurd he (by decide)
private theorem exists_926 (he : Even 926) : ∃ p : ℕ, p.Prime ∧ p ≤ 926 ∧ (926 - p) ^ 2 < 4 * 926 :=
  ⟨919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 (he : Even 927) : ∃ p : ℕ, p.Prime ∧ p ≤ 927 ∧ (927 - p) ^ 2 < 4 * 927 :=
  absurd he (by decide)
private theorem exists_928 (he : Even 928) : ∃ p : ℕ, p.Prime ∧ p ≤ 928 ∧ (928 - p) ^ 2 < 4 * 928 :=
  ⟨919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_929 (he : Even 929) : ∃ p : ℕ, p.Prime ∧ p ≤ 929 ∧ (929 - p) ^ 2 < 4 * 929 :=
  absurd he (by decide)
private theorem exists_930 (he : Even 930) : ∃ p : ℕ, p.Prime ∧ p ≤ 930 ∧ (930 - p) ^ 2 < 4 * 930 :=
  ⟨929, by norm_num, by norm_num, by norm_num⟩
private theorem exists_931 (he : Even 931) : ∃ p : ℕ, p.Prime ∧ p ≤ 931 ∧ (931 - p) ^ 2 < 4 * 931 :=
  absurd he (by decide)
private theorem exists_932 (he : Even 932) : ∃ p : ℕ, p.Prime ∧ p ≤ 932 ∧ (932 - p) ^ 2 < 4 * 932 :=
  ⟨929, by norm_num, by norm_num, by norm_num⟩
private theorem exists_933 (he : Even 933) : ∃ p : ℕ, p.Prime ∧ p ≤ 933 ∧ (933 - p) ^ 2 < 4 * 933 :=
  absurd he (by decide)
private theorem exists_934 (he : Even 934) : ∃ p : ℕ, p.Prime ∧ p ≤ 934 ∧ (934 - p) ^ 2 < 4 * 934 :=
  ⟨929, by norm_num, by norm_num, by norm_num⟩
private theorem exists_935 (he : Even 935) : ∃ p : ℕ, p.Prime ∧ p ≤ 935 ∧ (935 - p) ^ 2 < 4 * 935 :=
  absurd he (by decide)
private theorem exists_936 (he : Even 936) : ∃ p : ℕ, p.Prime ∧ p ≤ 936 ∧ (936 - p) ^ 2 < 4 * 936 :=
  ⟨929, by norm_num, by norm_num, by norm_num⟩
private theorem exists_937 (he : Even 937) : ∃ p : ℕ, p.Prime ∧ p ≤ 937 ∧ (937 - p) ^ 2 < 4 * 937 :=
  absurd he (by decide)
private theorem exists_938 (he : Even 938) : ∃ p : ℕ, p.Prime ∧ p ≤ 938 ∧ (938 - p) ^ 2 < 4 * 938 :=
  ⟨937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 (he : Even 939) : ∃ p : ℕ, p.Prime ∧ p ≤ 939 ∧ (939 - p) ^ 2 < 4 * 939 :=
  absurd he (by decide)
private theorem exists_940 (he : Even 940) : ∃ p : ℕ, p.Prime ∧ p ≤ 940 ∧ (940 - p) ^ 2 < 4 * 940 :=
  ⟨937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_941 (he : Even 941) : ∃ p : ℕ, p.Prime ∧ p ≤ 941 ∧ (941 - p) ^ 2 < 4 * 941 :=
  absurd he (by decide)
private theorem exists_942 (he : Even 942) : ∃ p : ℕ, p.Prime ∧ p ≤ 942 ∧ (942 - p) ^ 2 < 4 * 942 :=
  ⟨941, by norm_num, by norm_num, by norm_num⟩
private theorem exists_943 (he : Even 943) : ∃ p : ℕ, p.Prime ∧ p ≤ 943 ∧ (943 - p) ^ 2 < 4 * 943 :=
  absurd he (by decide)
private theorem exists_944 (he : Even 944) : ∃ p : ℕ, p.Prime ∧ p ≤ 944 ∧ (944 - p) ^ 2 < 4 * 944 :=
  ⟨941, by norm_num, by norm_num, by norm_num⟩
private theorem exists_945 (he : Even 945) : ∃ p : ℕ, p.Prime ∧ p ≤ 945 ∧ (945 - p) ^ 2 < 4 * 945 :=
  absurd he (by decide)
private theorem exists_946 (he : Even 946) : ∃ p : ℕ, p.Prime ∧ p ≤ 946 ∧ (946 - p) ^ 2 < 4 * 946 :=
  ⟨941, by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 (he : Even 947) : ∃ p : ℕ, p.Prime ∧ p ≤ 947 ∧ (947 - p) ^ 2 < 4 * 947 :=
  absurd he (by decide)
private theorem exists_948 (he : Even 948) : ∃ p : ℕ, p.Prime ∧ p ≤ 948 ∧ (948 - p) ^ 2 < 4 * 948 :=
  ⟨947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 (he : Even 949) : ∃ p : ℕ, p.Prime ∧ p ≤ 949 ∧ (949 - p) ^ 2 < 4 * 949 :=
  absurd he (by decide)
private theorem exists_950 (he : Even 950) : ∃ p : ℕ, p.Prime ∧ p ≤ 950 ∧ (950 - p) ^ 2 < 4 * 950 :=
  ⟨947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_951 (he : Even 951) : ∃ p : ℕ, p.Prime ∧ p ≤ 951 ∧ (951 - p) ^ 2 < 4 * 951 :=
  absurd he (by decide)
private theorem exists_952 (he : Even 952) : ∃ p : ℕ, p.Prime ∧ p ≤ 952 ∧ (952 - p) ^ 2 < 4 * 952 :=
  ⟨947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_953 (he : Even 953) : ∃ p : ℕ, p.Prime ∧ p ≤ 953 ∧ (953 - p) ^ 2 < 4 * 953 :=
  absurd he (by decide)
private theorem exists_954 (he : Even 954) : ∃ p : ℕ, p.Prime ∧ p ≤ 954 ∧ (954 - p) ^ 2 < 4 * 954 :=
  ⟨953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_955 (he : Even 955) : ∃ p : ℕ, p.Prime ∧ p ≤ 955 ∧ (955 - p) ^ 2 < 4 * 955 :=
  absurd he (by decide)
private theorem exists_956 (he : Even 956) : ∃ p : ℕ, p.Prime ∧ p ≤ 956 ∧ (956 - p) ^ 2 < 4 * 956 :=
  ⟨953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 (he : Even 957) : ∃ p : ℕ, p.Prime ∧ p ≤ 957 ∧ (957 - p) ^ 2 < 4 * 957 :=
  absurd he (by decide)
private theorem exists_958 (he : Even 958) : ∃ p : ℕ, p.Prime ∧ p ≤ 958 ∧ (958 - p) ^ 2 < 4 * 958 :=
  ⟨953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 (he : Even 959) : ∃ p : ℕ, p.Prime ∧ p ≤ 959 ∧ (959 - p) ^ 2 < 4 * 959 :=
  absurd he (by decide)
private theorem exists_960 (he : Even 960) : ∃ p : ℕ, p.Prime ∧ p ≤ 960 ∧ (960 - p) ^ 2 < 4 * 960 :=
  ⟨953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_961 (he : Even 961) : ∃ p : ℕ, p.Prime ∧ p ≤ 961 ∧ (961 - p) ^ 2 < 4 * 961 :=
  absurd he (by decide)
private theorem exists_962 (he : Even 962) : ∃ p : ℕ, p.Prime ∧ p ≤ 962 ∧ (962 - p) ^ 2 < 4 * 962 :=
  ⟨953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_963 (he : Even 963) : ∃ p : ℕ, p.Prime ∧ p ≤ 963 ∧ (963 - p) ^ 2 < 4 * 963 :=
  absurd he (by decide)
private theorem exists_964 (he : Even 964) : ∃ p : ℕ, p.Prime ∧ p ≤ 964 ∧ (964 - p) ^ 2 < 4 * 964 :=
  ⟨953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_965 (he : Even 965) : ∃ p : ℕ, p.Prime ∧ p ≤ 965 ∧ (965 - p) ^ 2 < 4 * 965 :=
  absurd he (by decide)
private theorem exists_966 (he : Even 966) : ∃ p : ℕ, p.Prime ∧ p ≤ 966 ∧ (966 - p) ^ 2 < 4 * 966 :=
  ⟨953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_967 (he : Even 967) : ∃ p : ℕ, p.Prime ∧ p ≤ 967 ∧ (967 - p) ^ 2 < 4 * 967 :=
  absurd he (by decide)
private theorem exists_968 (he : Even 968) : ∃ p : ℕ, p.Prime ∧ p ≤ 968 ∧ (968 - p) ^ 2 < 4 * 968 :=
  ⟨967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_969 (he : Even 969) : ∃ p : ℕ, p.Prime ∧ p ≤ 969 ∧ (969 - p) ^ 2 < 4 * 969 :=
  absurd he (by decide)
private theorem exists_970 (he : Even 970) : ∃ p : ℕ, p.Prime ∧ p ≤ 970 ∧ (970 - p) ^ 2 < 4 * 970 :=
  ⟨967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 (he : Even 971) : ∃ p : ℕ, p.Prime ∧ p ≤ 971 ∧ (971 - p) ^ 2 < 4 * 971 :=
  absurd he (by decide)
private theorem exists_972 (he : Even 972) : ∃ p : ℕ, p.Prime ∧ p ≤ 972 ∧ (972 - p) ^ 2 < 4 * 972 :=
  ⟨971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_973 (he : Even 973) : ∃ p : ℕ, p.Prime ∧ p ≤ 973 ∧ (973 - p) ^ 2 < 4 * 973 :=
  absurd he (by decide)
private theorem exists_974 (he : Even 974) : ∃ p : ℕ, p.Prime ∧ p ≤ 974 ∧ (974 - p) ^ 2 < 4 * 974 :=
  ⟨971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_975 (he : Even 975) : ∃ p : ℕ, p.Prime ∧ p ≤ 975 ∧ (975 - p) ^ 2 < 4 * 975 :=
  absurd he (by decide)
private theorem exists_976 (he : Even 976) : ∃ p : ℕ, p.Prime ∧ p ≤ 976 ∧ (976 - p) ^ 2 < 4 * 976 :=
  ⟨971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_977 (he : Even 977) : ∃ p : ℕ, p.Prime ∧ p ≤ 977 ∧ (977 - p) ^ 2 < 4 * 977 :=
  absurd he (by decide)
private theorem exists_978 (he : Even 978) : ∃ p : ℕ, p.Prime ∧ p ≤ 978 ∧ (978 - p) ^ 2 < 4 * 978 :=
  ⟨977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_979 (he : Even 979) : ∃ p : ℕ, p.Prime ∧ p ≤ 979 ∧ (979 - p) ^ 2 < 4 * 979 :=
  absurd he (by decide)
private theorem exists_980 (he : Even 980) : ∃ p : ℕ, p.Prime ∧ p ≤ 980 ∧ (980 - p) ^ 2 < 4 * 980 :=
  ⟨977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 (he : Even 981) : ∃ p : ℕ, p.Prime ∧ p ≤ 981 ∧ (981 - p) ^ 2 < 4 * 981 :=
  absurd he (by decide)
private theorem exists_982 (he : Even 982) : ∃ p : ℕ, p.Prime ∧ p ≤ 982 ∧ (982 - p) ^ 2 < 4 * 982 :=
  ⟨977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 (he : Even 983) : ∃ p : ℕ, p.Prime ∧ p ≤ 983 ∧ (983 - p) ^ 2 < 4 * 983 :=
  absurd he (by decide)
private theorem exists_984 (he : Even 984) : ∃ p : ℕ, p.Prime ∧ p ≤ 984 ∧ (984 - p) ^ 2 < 4 * 984 :=
  ⟨983, by norm_num, by norm_num, by norm_num⟩
private theorem exists_985 (he : Even 985) : ∃ p : ℕ, p.Prime ∧ p ≤ 985 ∧ (985 - p) ^ 2 < 4 * 985 :=
  absurd he (by decide)
private theorem exists_986 (he : Even 986) : ∃ p : ℕ, p.Prime ∧ p ≤ 986 ∧ (986 - p) ^ 2 < 4 * 986 :=
  ⟨983, by norm_num, by norm_num, by norm_num⟩
private theorem exists_987 (he : Even 987) : ∃ p : ℕ, p.Prime ∧ p ≤ 987 ∧ (987 - p) ^ 2 < 4 * 987 :=
  absurd he (by decide)
private theorem exists_988 (he : Even 988) : ∃ p : ℕ, p.Prime ∧ p ≤ 988 ∧ (988 - p) ^ 2 < 4 * 988 :=
  ⟨983, by norm_num, by norm_num, by norm_num⟩
private theorem exists_989 (he : Even 989) : ∃ p : ℕ, p.Prime ∧ p ≤ 989 ∧ (989 - p) ^ 2 < 4 * 989 :=
  absurd he (by decide)
private theorem exists_990 (he : Even 990) : ∃ p : ℕ, p.Prime ∧ p ≤ 990 ∧ (990 - p) ^ 2 < 4 * 990 :=
  ⟨983, by norm_num, by norm_num, by norm_num⟩
private theorem exists_991 (he : Even 991) : ∃ p : ℕ, p.Prime ∧ p ≤ 991 ∧ (991 - p) ^ 2 < 4 * 991 :=
  absurd he (by decide)
private theorem exists_992 (he : Even 992) : ∃ p : ℕ, p.Prime ∧ p ≤ 992 ∧ (992 - p) ^ 2 < 4 * 992 :=
  ⟨991, by norm_num, by norm_num, by norm_num⟩
private theorem exists_993 (he : Even 993) : ∃ p : ℕ, p.Prime ∧ p ≤ 993 ∧ (993 - p) ^ 2 < 4 * 993 :=
  absurd he (by decide)
private theorem exists_994 (he : Even 994) : ∃ p : ℕ, p.Prime ∧ p ≤ 994 ∧ (994 - p) ^ 2 < 4 * 994 :=
  ⟨991, by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 (he : Even 995) : ∃ p : ℕ, p.Prime ∧ p ≤ 995 ∧ (995 - p) ^ 2 < 4 * 995 :=
  absurd he (by decide)
private theorem exists_996 (he : Even 996) : ∃ p : ℕ, p.Prime ∧ p ≤ 996 ∧ (996 - p) ^ 2 < 4 * 996 :=
  ⟨991, by norm_num, by norm_num, by norm_num⟩
private theorem exists_997 (he : Even 997) : ∃ p : ℕ, p.Prime ∧ p ≤ 997 ∧ (997 - p) ^ 2 < 4 * 997 :=
  absurd he (by decide)
private theorem exists_998 (he : Even 998) : ∃ p : ℕ, p.Prime ∧ p ≤ 998 ∧ (998 - p) ^ 2 < 4 * 998 :=
  ⟨997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_999 (he : Even 999) : ∃ p : ℕ, p.Prime ∧ p ≤ 999 ∧ (999 - p) ^ 2 < 4 * 999 :=
  absurd he (by decide)
private theorem exists_1000 (he : Even 1000) : ∃ p : ℕ, p.Prime ∧ p ≤ 1000 ∧ (1000 - p) ^ 2 < 4 * 1000 :=
  ⟨997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001 (he : Even 1001) : ∃ p : ℕ, p.Prime ∧ p ≤ 1001 ∧ (1001 - p) ^ 2 < 4 * 1001 :=
  absurd he (by decide)
private theorem exists_1002 (he : Even 1002) : ∃ p : ℕ, p.Prime ∧ p ≤ 1002 ∧ (1002 - p) ^ 2 < 4 * 1002 :=
  ⟨997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 (he : Even 1003) : ∃ p : ℕ, p.Prime ∧ p ≤ 1003 ∧ (1003 - p) ^ 2 < 4 * 1003 :=
  absurd he (by decide)
private theorem exists_1004 (he : Even 1004) : ∃ p : ℕ, p.Prime ∧ p ≤ 1004 ∧ (1004 - p) ^ 2 < 4 * 1004 :=
  ⟨997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 (he : Even 1005) : ∃ p : ℕ, p.Prime ∧ p ≤ 1005 ∧ (1005 - p) ^ 2 < 4 * 1005 :=
  absurd he (by decide)
private theorem exists_1006 (he : Even 1006) : ∃ p : ℕ, p.Prime ∧ p ≤ 1006 ∧ (1006 - p) ^ 2 < 4 * 1006 :=
  ⟨997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 (he : Even 1007) : ∃ p : ℕ, p.Prime ∧ p ≤ 1007 ∧ (1007 - p) ^ 2 < 4 * 1007 :=
  absurd he (by decide)
private theorem exists_1008 (he : Even 1008) : ∃ p : ℕ, p.Prime ∧ p ≤ 1008 ∧ (1008 - p) ^ 2 < 4 * 1008 :=
  ⟨997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 (he : Even 1009) : ∃ p : ℕ, p.Prime ∧ p ≤ 1009 ∧ (1009 - p) ^ 2 < 4 * 1009 :=
  absurd he (by decide)
private theorem exists_1010 (he : Even 1010) : ∃ p : ℕ, p.Prime ∧ p ≤ 1010 ∧ (1010 - p) ^ 2 < 4 * 1010 :=
  ⟨1009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 (he : Even 1011) : ∃ p : ℕ, p.Prime ∧ p ≤ 1011 ∧ (1011 - p) ^ 2 < 4 * 1011 :=
  absurd he (by decide)
private theorem exists_1012 (he : Even 1012) : ∃ p : ℕ, p.Prime ∧ p ≤ 1012 ∧ (1012 - p) ^ 2 < 4 * 1012 :=
  ⟨1009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 (he : Even 1013) : ∃ p : ℕ, p.Prime ∧ p ≤ 1013 ∧ (1013 - p) ^ 2 < 4 * 1013 :=
  absurd he (by decide)
private theorem exists_1014 (he : Even 1014) : ∃ p : ℕ, p.Prime ∧ p ≤ 1014 ∧ (1014 - p) ^ 2 < 4 * 1014 :=
  ⟨1013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 (he : Even 1015) : ∃ p : ℕ, p.Prime ∧ p ≤ 1015 ∧ (1015 - p) ^ 2 < 4 * 1015 :=
  absurd he (by decide)
private theorem exists_1016 (he : Even 1016) : ∃ p : ℕ, p.Prime ∧ p ≤ 1016 ∧ (1016 - p) ^ 2 < 4 * 1016 :=
  ⟨1013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 (he : Even 1017) : ∃ p : ℕ, p.Prime ∧ p ≤ 1017 ∧ (1017 - p) ^ 2 < 4 * 1017 :=
  absurd he (by decide)
private theorem exists_1018 (he : Even 1018) : ∃ p : ℕ, p.Prime ∧ p ≤ 1018 ∧ (1018 - p) ^ 2 < 4 * 1018 :=
  ⟨1013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 (he : Even 1019) : ∃ p : ℕ, p.Prime ∧ p ≤ 1019 ∧ (1019 - p) ^ 2 < 4 * 1019 :=
  absurd he (by decide)
private theorem exists_1020 (he : Even 1020) : ∃ p : ℕ, p.Prime ∧ p ≤ 1020 ∧ (1020 - p) ^ 2 < 4 * 1020 :=
  ⟨1019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 (he : Even 1021) : ∃ p : ℕ, p.Prime ∧ p ≤ 1021 ∧ (1021 - p) ^ 2 < 4 * 1021 :=
  absurd he (by decide)
private theorem exists_1022 (he : Even 1022) : ∃ p : ℕ, p.Prime ∧ p ≤ 1022 ∧ (1022 - p) ^ 2 < 4 * 1022 :=
  ⟨1021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 (he : Even 1023) : ∃ p : ℕ, p.Prime ∧ p ≤ 1023 ∧ (1023 - p) ^ 2 < 4 * 1023 :=
  absurd he (by decide)
private theorem exists_1024 (he : Even 1024) : ∃ p : ℕ, p.Prime ∧ p ≤ 1024 ∧ (1024 - p) ^ 2 < 4 * 1024 :=
  ⟨1021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 (he : Even 1025) : ∃ p : ℕ, p.Prime ∧ p ≤ 1025 ∧ (1025 - p) ^ 2 < 4 * 1025 :=
  absurd he (by decide)
private theorem exists_1026 (he : Even 1026) : ∃ p : ℕ, p.Prime ∧ p ≤ 1026 ∧ (1026 - p) ^ 2 < 4 * 1026 :=
  ⟨1021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 (he : Even 1027) : ∃ p : ℕ, p.Prime ∧ p ≤ 1027 ∧ (1027 - p) ^ 2 < 4 * 1027 :=
  absurd he (by decide)
private theorem exists_1028 (he : Even 1028) : ∃ p : ℕ, p.Prime ∧ p ≤ 1028 ∧ (1028 - p) ^ 2 < 4 * 1028 :=
  ⟨1021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 (he : Even 1029) : ∃ p : ℕ, p.Prime ∧ p ≤ 1029 ∧ (1029 - p) ^ 2 < 4 * 1029 :=
  absurd he (by decide)
private theorem exists_1030 (he : Even 1030) : ∃ p : ℕ, p.Prime ∧ p ≤ 1030 ∧ (1030 - p) ^ 2 < 4 * 1030 :=
  ⟨1021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 (he : Even 1031) : ∃ p : ℕ, p.Prime ∧ p ≤ 1031 ∧ (1031 - p) ^ 2 < 4 * 1031 :=
  absurd he (by decide)
private theorem exists_1032 (he : Even 1032) : ∃ p : ℕ, p.Prime ∧ p ≤ 1032 ∧ (1032 - p) ^ 2 < 4 * 1032 :=
  ⟨1031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 (he : Even 1033) : ∃ p : ℕ, p.Prime ∧ p ≤ 1033 ∧ (1033 - p) ^ 2 < 4 * 1033 :=
  absurd he (by decide)
private theorem exists_1034 (he : Even 1034) : ∃ p : ℕ, p.Prime ∧ p ≤ 1034 ∧ (1034 - p) ^ 2 < 4 * 1034 :=
  ⟨1033, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 (he : Even 1035) : ∃ p : ℕ, p.Prime ∧ p ≤ 1035 ∧ (1035 - p) ^ 2 < 4 * 1035 :=
  absurd he (by decide)
private theorem exists_1036 (he : Even 1036) : ∃ p : ℕ, p.Prime ∧ p ≤ 1036 ∧ (1036 - p) ^ 2 < 4 * 1036 :=
  ⟨1033, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 (he : Even 1037) : ∃ p : ℕ, p.Prime ∧ p ≤ 1037 ∧ (1037 - p) ^ 2 < 4 * 1037 :=
  absurd he (by decide)
private theorem exists_1038 (he : Even 1038) : ∃ p : ℕ, p.Prime ∧ p ≤ 1038 ∧ (1038 - p) ^ 2 < 4 * 1038 :=
  ⟨1033, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 (he : Even 1039) : ∃ p : ℕ, p.Prime ∧ p ≤ 1039 ∧ (1039 - p) ^ 2 < 4 * 1039 :=
  absurd he (by decide)
private theorem exists_1040 (he : Even 1040) : ∃ p : ℕ, p.Prime ∧ p ≤ 1040 ∧ (1040 - p) ^ 2 < 4 * 1040 :=
  ⟨1039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 (he : Even 1041) : ∃ p : ℕ, p.Prime ∧ p ≤ 1041 ∧ (1041 - p) ^ 2 < 4 * 1041 :=
  absurd he (by decide)
private theorem exists_1042 (he : Even 1042) : ∃ p : ℕ, p.Prime ∧ p ≤ 1042 ∧ (1042 - p) ^ 2 < 4 * 1042 :=
  ⟨1039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 (he : Even 1043) : ∃ p : ℕ, p.Prime ∧ p ≤ 1043 ∧ (1043 - p) ^ 2 < 4 * 1043 :=
  absurd he (by decide)
private theorem exists_1044 (he : Even 1044) : ∃ p : ℕ, p.Prime ∧ p ≤ 1044 ∧ (1044 - p) ^ 2 < 4 * 1044 :=
  ⟨1039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 (he : Even 1045) : ∃ p : ℕ, p.Prime ∧ p ≤ 1045 ∧ (1045 - p) ^ 2 < 4 * 1045 :=
  absurd he (by decide)
private theorem exists_1046 (he : Even 1046) : ∃ p : ℕ, p.Prime ∧ p ≤ 1046 ∧ (1046 - p) ^ 2 < 4 * 1046 :=
  ⟨1039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 (he : Even 1047) : ∃ p : ℕ, p.Prime ∧ p ≤ 1047 ∧ (1047 - p) ^ 2 < 4 * 1047 :=
  absurd he (by decide)
private theorem exists_1048 (he : Even 1048) : ∃ p : ℕ, p.Prime ∧ p ≤ 1048 ∧ (1048 - p) ^ 2 < 4 * 1048 :=
  ⟨1039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 (he : Even 1049) : ∃ p : ℕ, p.Prime ∧ p ≤ 1049 ∧ (1049 - p) ^ 2 < 4 * 1049 :=
  absurd he (by decide)
private theorem exists_1050 (he : Even 1050) : ∃ p : ℕ, p.Prime ∧ p ≤ 1050 ∧ (1050 - p) ^ 2 < 4 * 1050 :=
  ⟨1049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 (he : Even 1051) : ∃ p : ℕ, p.Prime ∧ p ≤ 1051 ∧ (1051 - p) ^ 2 < 4 * 1051 :=
  absurd he (by decide)
private theorem exists_1052 (he : Even 1052) : ∃ p : ℕ, p.Prime ∧ p ≤ 1052 ∧ (1052 - p) ^ 2 < 4 * 1052 :=
  ⟨1051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 (he : Even 1053) : ∃ p : ℕ, p.Prime ∧ p ≤ 1053 ∧ (1053 - p) ^ 2 < 4 * 1053 :=
  absurd he (by decide)

private theorem block_904_928 (n : ℕ) (hlo : 904 ≤ n) (hhi : n ≤ 928) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_904 h0
  · exact exists_905 h0
  · exact exists_906 h0
  · exact exists_907 h0
  · exact exists_908 h0
  · exact exists_909 h0
  · exact exists_910 h0
  · exact exists_911 h0
  · exact exists_912 h0
  · exact exists_913 h0
  · exact exists_914 h0
  · exact exists_915 h0
  · exact exists_916 h0
  · exact exists_917 h0
  · exact exists_918 h0
  · exact exists_919 h0
  · exact exists_920 h0
  · exact exists_921 h0
  · exact exists_922 h0
  · exact exists_923 h0
  · exact exists_924 h0
  · exact exists_925 h0
  · exact exists_926 h0
  · exact exists_927 h0
  · exact exists_928 h0
private theorem block_929_953 (n : ℕ) (hlo : 929 ≤ n) (hhi : n ≤ 953) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_946 h0
  · exact exists_947 h0
  · exact exists_948 h0
  · exact exists_949 h0
  · exact exists_950 h0
  · exact exists_951 h0
  · exact exists_952 h0
  · exact exists_953 h0
private theorem block_954_978 (n : ℕ) (hlo : 954 ≤ n) (hhi : n ≤ 978) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_976 h0
  · exact exists_977 h0
  · exact exists_978 h0
private theorem block_979_1003 (n : ℕ) (hlo : 979 ≤ n) (hhi : n ≤ 1003) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_1001 h0
  · exact exists_1002 h0
  · exact exists_1003 h0
private theorem block_1004_1028 (n : ℕ) (hlo : 1004 ≤ n) (hhi : n ≤ 1028) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_1026 h0
  · exact exists_1027 h0
  · exact exists_1028 h0
private theorem block_1029_1053 (n : ℕ) (hlo : 1029 ≤ n) (hhi : n ≤ 1053) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_1051 h0
  · exact exists_1052 h0
  · exact exists_1053 h0

private theorem of_range (n : ℕ) (hlo : 904 ≤ n) (hN : n ≤ 1053) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  rcases Nat.lt_or_ge n 929 with h929 | h929
  · exact block_904_928 n hlo (Nat.lt_succ_iff.mp h929) h0
  rcases Nat.lt_or_ge n 954 with h954 | h954
  · exact block_929_953 n h929 (Nat.lt_succ_iff.mp h954) h0
  rcases Nat.lt_or_ge n 979 with h979 | h979
  · exact block_954_978 n h954 (Nat.lt_succ_iff.mp h979) h0
  rcases Nat.lt_or_ge n 1004 with h1004 | h1004
  · exact block_979_1003 n h979 (Nat.lt_succ_iff.mp h1004) h0
  rcases Nat.lt_or_ge n 1029 with h1029 | h1029
  · exact block_1004_1028 n h1004 (Nat.lt_succ_iff.mp h1029) h0
  exact block_1029_1053 n h1029 hN h0

def H1 : Prop := ∀ n : ℕ, 903 < n → n ≤ 1053 → Even n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n

def H2 : Prop := ∀ n : ℕ, 1053 < n → Even n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 904 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1053
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
