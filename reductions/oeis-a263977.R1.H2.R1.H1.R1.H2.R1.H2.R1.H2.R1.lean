import OMAReductions.R_oeis_a263977_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a263977.R1.H2.R1.H1.R1.H2.R1.H2.R1 at d = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a263977_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_901 (he : Even 901) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((901 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_902 (he : Even 902) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((902 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_903 (he : Even 903) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((903 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_904 (he : Even 904) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((904 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_905 (he : Even 905) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((905 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_906 (he : Even 906) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((906 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_907 (he : Even 907) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((907 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_908 (he : Even 908) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((908 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 (he : Even 909) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((909 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_910 (he : Even 910) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((910 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 (he : Even 911) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((911 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_912 (he : Even 912) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((912 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_913 (he : Even 913) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((913 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_914 (he : Even 914) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((914 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 (he : Even 915) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((915 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_916 (he : Even 916) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((916 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_917 (he : Even 917) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((917 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_918 (he : Even 918) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((918 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 (he : Even 919) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((919 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_920 (he : Even 920) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((920 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_921 (he : Even 921) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((921 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_922 (he : Even 922) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((922 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 (he : Even 923) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((923 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_924 (he : Even 924) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((924 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_925 (he : Even 925) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((925 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_926 (he : Even 926) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((926 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 (he : Even 927) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((927 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_928 (he : Even 928) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((928 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_929 (he : Even 929) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((929 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_930 (he : Even 930) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((930 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_931 (he : Even 931) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((931 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_932 (he : Even 932) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((932 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_933 (he : Even 933) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((933 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_934 (he : Even 934) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((934 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_935 (he : Even 935) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((935 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_936 (he : Even 936) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((936 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_937 (he : Even 937) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((937 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_938 (he : Even 938) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((938 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 (he : Even 939) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((939 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_940 (he : Even 940) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((940 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_941 (he : Even 941) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((941 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_942 (he : Even 942) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((942 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_943 (he : Even 943) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((943 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_944 (he : Even 944) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((944 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_945 (he : Even 945) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((945 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_946 (he : Even 946) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((946 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 (he : Even 947) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((947 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_948 (he : Even 948) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((948 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 (he : Even 949) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((949 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_950 (he : Even 950) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((950 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_951 (he : Even 951) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((951 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_952 (he : Even 952) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((952 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_953 (he : Even 953) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((953 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_954 (he : Even 954) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((954 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_955 (he : Even 955) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((955 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_956 (he : Even 956) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((956 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 (he : Even 957) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((957 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_958 (he : Even 958) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((958 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 (he : Even 959) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((959 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_960 (he : Even 960) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((960 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_961 (he : Even 961) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((961 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_962 (he : Even 962) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((962 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_963 (he : Even 963) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((963 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_964 (he : Even 964) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((964 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_965 (he : Even 965) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((965 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_966 (he : Even 966) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((966 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_967 (he : Even 967) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((967 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_968 (he : Even 968) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((968 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 71, by norm_num, by norm_num, by norm_num⟩
private theorem exists_969 (he : Even 969) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((969 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_970 (he : Even 970) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((970 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 (he : Even 971) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((971 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_972 (he : Even 972) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((972 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_973 (he : Even 973) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((973 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_974 (he : Even 974) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((974 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_975 (he : Even 975) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((975 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_976 (he : Even 976) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((976 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_977 (he : Even 977) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((977 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_978 (he : Even 978) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((978 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_979 (he : Even 979) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((979 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_980 (he : Even 980) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((980 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 (he : Even 981) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((981 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_982 (he : Even 982) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((982 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 (he : Even 983) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((983 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_984 (he : Even 984) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((984 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_985 (he : Even 985) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((985 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_986 (he : Even 986) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((986 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_987 (he : Even 987) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((987 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_988 (he : Even 988) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((988 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_989 (he : Even 989) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((989 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_990 (he : Even 990) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((990 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_991 (he : Even 991) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((991 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_992 (he : Even 992) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((992 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_993 (he : Even 993) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((993 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_994 (he : Even 994) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((994 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 (he : Even 995) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((995 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_996 (he : Even 996) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((996 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_997 (he : Even 997) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((997 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_998 (he : Even 998) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((998 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_999 (he : Even 999) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((999 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1000 (he : Even 1000) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1000 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001 (he : Even 1001) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1001 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1002 (he : Even 1002) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1002 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 (he : Even 1003) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1003 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1004 (he : Even 1004) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1004 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 (he : Even 1005) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1005 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1006 (he : Even 1006) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1006 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 (he : Even 1007) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1007 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1008 (he : Even 1008) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1008 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 (he : Even 1009) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1009 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1010 (he : Even 1010) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1010 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 (he : Even 1011) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1011 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1012 (he : Even 1012) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1012 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 (he : Even 1013) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1013 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1014 (he : Even 1014) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1014 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 (he : Even 1015) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1015 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1016 (he : Even 1016) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1016 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 (he : Even 1017) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1017 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1018 (he : Even 1018) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1018 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 (he : Even 1019) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1019 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1020 (he : Even 1020) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1020 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 (he : Even 1021) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1021 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1022 (he : Even 1022) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1022 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 (he : Even 1023) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1023 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1024 (he : Even 1024) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1024 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 (he : Even 1025) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1025 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1026 (he : Even 1026) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1026 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 (he : Even 1027) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1027 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1028 (he : Even 1028) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1028 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 (he : Even 1029) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1029 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1030 (he : Even 1030) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1030 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 (he : Even 1031) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1031 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1032 (he : Even 1032) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1032 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 (he : Even 1033) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1033 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1034 (he : Even 1034) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1034 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 (he : Even 1035) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1035 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1036 (he : Even 1036) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1036 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 (he : Even 1037) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1037 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1038 (he : Even 1038) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1038 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 (he : Even 1039) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1039 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1040 (he : Even 1040) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1040 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 (he : Even 1041) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1041 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1042 (he : Even 1042) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1042 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 (he : Even 1043) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1043 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1044 (he : Even 1044) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1044 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 (he : Even 1045) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1045 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1046 (he : Even 1046) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1046 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 (he : Even 1047) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1047 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1048 (he : Even 1048) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1048 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 (he : Even 1049) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1049 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_1050 (he : Even 1050) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((1050 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩

private theorem block_901_925 (d : ℕ) (hlo : 901 ≤ d) (hhi : d ≤ 925) (h0 : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
  · exact exists_901 h0
  · exact exists_902 h0
  · exact exists_903 h0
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
private theorem block_926_950 (d : ℕ) (hlo : 926 ≤ d) (hhi : d ≤ 950) (h0 : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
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
  · exact exists_946 h0
  · exact exists_947 h0
  · exact exists_948 h0
  · exact exists_949 h0
  · exact exists_950 h0
private theorem block_951_975 (d : ℕ) (hlo : 951 ≤ d) (hhi : d ≤ 975) (h0 : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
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
private theorem block_976_1000 (d : ℕ) (hlo : 976 ≤ d) (hhi : d ≤ 1000) (h0 : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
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
private theorem block_1001_1025 (d : ℕ) (hlo : 1001 ≤ d) (hhi : d ≤ 1025) (h0 : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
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
private theorem block_1026_1050 (d : ℕ) (hlo : 1026 ≤ d) (hhi : d ≤ 1050) (h0 : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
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

private theorem of_range (d : ℕ) (hlo : 901 ≤ d) (hN : d ≤ 1050) (h0 : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  rcases Nat.lt_or_ge d 926 with h926 | h926
  · exact block_901_925 d hlo (Nat.lt_succ_iff.mp h926) h0
  rcases Nat.lt_or_ge d 951 with h951 | h951
  · exact block_926_950 d h926 (Nat.lt_succ_iff.mp h951) h0
  rcases Nat.lt_or_ge d 976 with h976 | h976
  · exact block_951_975 d h951 (Nat.lt_succ_iff.mp h976) h0
  rcases Nat.lt_or_ge d 1001 with h1001 | h1001
  · exact block_976_1000 d h976 (Nat.lt_succ_iff.mp h1001) h0
  rcases Nat.lt_or_ge d 1026 with h1026 | h1026
  · exact block_1001_1025 d h1001 (Nat.lt_succ_iff.mp h1026) h0
  exact block_1026_1050 d h1026 hN h0

def H1 : Prop := ∀ d : ℕ, 900 < d → d ≤ 1050 → Even d → ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime

def H2 : Prop := ∀ d : ℕ, 1050 < d → Even d → ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime

theorem H1_holds : H1 := by
  intro d hlo hhi h0
  have hl : 901 ≤ d := by omega
  exact of_range d hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a263977_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 d hlo a0
  by_cases hle : d ≤ 1050
  · exact h1 d hlo hle a0
  · exact h2 d (by omega) a0

end OMA.R_oeis_a263977_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
