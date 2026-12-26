import OMAReductions.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a391563.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1070 (cases in [921, 1070]). -/

namespace OMA.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_921 (hc1 : Odd 921) (hc2 : ¬ (921 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 921 :=
  by exact absurd (by norm_num) hc2
private theorem exists_922 (hc1 : Odd 922) (hc2 : ¬ (922 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 922 :=
  by exact absurd hc1 (by decide)
private theorem exists_923 (hc1 : Odd 923) (hc2 : ¬ (923 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 923 :=
  by exact ⟨907, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_924 (hc1 : Odd 924) (hc2 : ¬ (924 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 924 :=
  by exact absurd hc1 (by decide)
private theorem exists_925 (hc1 : Odd 925) (hc2 : ¬ (925 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 925 :=
  by exact ⟨911, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_926 (hc1 : Odd 926) (hc2 : ¬ (926 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 926 :=
  by exact absurd hc1 (by decide)
private theorem exists_927 (hc1 : Odd 927) (hc2 : ¬ (927 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 927 :=
  by exact ⟨853, 47, by norm_num, by norm_num, by decide⟩
private theorem exists_928 (hc1 : Odd 928) (hc2 : ¬ (928 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 928 :=
  by exact absurd hc1 (by decide)
private theorem exists_929 (hc1 : Odd 929) (hc2 : ¬ (929 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 929 :=
  by exact ⟨853, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_930 (hc1 : Odd 930) (hc2 : ¬ (930 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 930 :=
  by exact absurd hc1 (by decide)
private theorem exists_931 (hc1 : Odd 931) (hc2 : ¬ (931 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 931 :=
  by exact absurd (by norm_num) hc2
private theorem exists_932 (hc1 : Odd 932) (hc2 : ¬ (932 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 932 :=
  by exact absurd hc1 (by decide)
private theorem exists_933 (hc1 : Odd 933) (hc2 : ¬ (933 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 933 :=
  by exact ⟨919, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_934 (hc1 : Odd 934) (hc2 : ¬ (934 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 934 :=
  by exact absurd hc1 (by decide)
private theorem exists_935 (hc1 : Odd 935) (hc2 : ¬ (935 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 935 :=
  by exact ⟨919, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_936 (hc1 : Odd 936) (hc2 : ¬ (936 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 936 :=
  by exact absurd hc1 (by decide)
private theorem exists_937 (hc1 : Odd 937) (hc2 : ¬ (937 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 937 :=
  by exact ⟨863, 47, by norm_num, by norm_num, by decide⟩
private theorem exists_938 (hc1 : Odd 938) (hc2 : ¬ (938 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 938 :=
  by exact absurd hc1 (by decide)
private theorem exists_939 (hc1 : Odd 939) (hc2 : ¬ (939 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 939 :=
  by exact absurd (by norm_num) hc2
private theorem exists_940 (hc1 : Odd 940) (hc2 : ¬ (940 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 940 :=
  by exact absurd hc1 (by decide)
private theorem exists_941 (hc1 : Odd 941) (hc2 : ¬ (941 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 941 :=
  by exact ⟨907, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_942 (hc1 : Odd 942) (hc2 : ¬ (942 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 942 :=
  by exact absurd hc1 (by decide)
private theorem exists_943 (hc1 : Odd 943) (hc2 : ¬ (943 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 943 :=
  by exact absurd (by norm_num) hc2
private theorem exists_944 (hc1 : Odd 944) (hc2 : ¬ (944 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 944 :=
  by exact absurd hc1 (by decide)
private theorem exists_945 (hc1 : Odd 945) (hc2 : ¬ (945 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 945 :=
  by exact ⟨853, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_946 (hc1 : Odd 946) (hc2 : ¬ (946 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 946 :=
  by exact absurd hc1 (by decide)
private theorem exists_947 (hc1 : Odd 947) (hc2 : ¬ (947 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 947 :=
  by exact ⟨43, 409, by norm_num, by norm_num, by decide⟩
private theorem exists_948 (hc1 : Odd 948) (hc2 : ¬ (948 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 948 :=
  by exact absurd hc1 (by decide)
private theorem exists_949 (hc1 : Odd 949) (hc2 : ¬ (949 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 949 :=
  by exact absurd (by norm_num) hc2
private theorem exists_950 (hc1 : Odd 950) (hc2 : ¬ (950 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 950 :=
  by exact absurd hc1 (by decide)
private theorem exists_951 (hc1 : Odd 951) (hc2 : ¬ (951 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 951 :=
  by exact ⟨919, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_952 (hc1 : Odd 952) (hc2 : ¬ (952 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 952 :=
  by exact absurd hc1 (by decide)
private theorem exists_953 (hc1 : Odd 953) (hc2 : ¬ (953 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 953 :=
  by exact ⟨919, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_954 (hc1 : Odd 954) (hc2 : ¬ (954 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 954 :=
  by exact absurd hc1 (by decide)
private theorem exists_955 (hc1 : Odd 955) (hc2 : ¬ (955 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 955 :=
  by exact absurd (by norm_num) hc2
private theorem exists_956 (hc1 : Odd 956) (hc2 : ¬ (956 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 956 :=
  by exact absurd hc1 (by decide)
private theorem exists_957 (hc1 : Odd 957) (hc2 : ¬ (957 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 957 :=
  by exact ⟨883, 47, by norm_num, by norm_num, by decide⟩
private theorem exists_958 (hc1 : Odd 958) (hc2 : ¬ (958 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 958 :=
  by exact absurd hc1 (by decide)
private theorem exists_959 (hc1 : Odd 959) (hc2 : ¬ (959 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 959 :=
  by exact ⟨883, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_960 (hc1 : Odd 960) (hc2 : ¬ (960 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 960 :=
  by exact absurd hc1 (by decide)
private theorem exists_961 (hc1 : Odd 961) (hc2 : ¬ (961 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 961 :=
  by exact ⟨929, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_962 (hc1 : Odd 962) (hc2 : ¬ (962 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 962 :=
  by exact absurd hc1 (by decide)
private theorem exists_963 (hc1 : Odd 963) (hc2 : ¬ (963 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 963 :=
  by exact ⟨929, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_964 (hc1 : Odd 964) (hc2 : ¬ (964 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 964 :=
  by exact absurd hc1 (by decide)
private theorem exists_965 (hc1 : Odd 965) (hc2 : ¬ (965 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 965 :=
  by exact ⟨853, 211, by norm_num, by norm_num, by decide⟩
private theorem exists_966 (hc1 : Odd 966) (hc2 : ¬ (966 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 966 :=
  by exact absurd hc1 (by decide)
private theorem exists_967 (hc1 : Odd 967) (hc2 : ¬ (967 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 967 :=
  by exact ⟨953, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_968 (hc1 : Odd 968) (hc2 : ¬ (968 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 968 :=
  by exact absurd hc1 (by decide)
private theorem exists_969 (hc1 : Odd 969) (hc2 : ¬ (969 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 969 :=
  by exact absurd (by norm_num) hc2
private theorem exists_970 (hc1 : Odd 970) (hc2 : ¬ (970 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 970 :=
  by exact absurd hc1 (by decide)
private theorem exists_971 (hc1 : Odd 971) (hc2 : ¬ (971 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 971 :=
  by exact ⟨937, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_972 (hc1 : Odd 972) (hc2 : ¬ (972 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 972 :=
  by exact absurd hc1 (by decide)
private theorem exists_973 (hc1 : Odd 973) (hc2 : ¬ (973 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 973 :=
  by exact absurd (by norm_num) hc2
private theorem exists_974 (hc1 : Odd 974) (hc2 : ¬ (974 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 974 :=
  by exact absurd hc1 (by decide)
private theorem exists_975 (hc1 : Odd 975) (hc2 : ¬ (975 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 975 :=
  by exact ⟨883, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_976 (hc1 : Odd 976) (hc2 : ¬ (976 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 976 :=
  by exact absurd hc1 (by decide)
private theorem exists_977 (hc1 : Odd 977) (hc2 : ¬ (977 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 977 :=
  by exact ⟨73, 409, by norm_num, by norm_num, by decide⟩
private theorem exists_978 (hc1 : Odd 978) (hc2 : ¬ (978 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 978 :=
  by exact absurd hc1 (by decide)
private theorem exists_979 (hc1 : Odd 979) (hc2 : ¬ (979 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 979 :=
  by exact absurd (by norm_num) hc2
private theorem exists_980 (hc1 : Odd 980) (hc2 : ¬ (980 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 980 :=
  by exact absurd hc1 (by decide)
private theorem exists_981 (hc1 : Odd 981) (hc2 : ¬ (981 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 981 :=
  by exact ⟨967, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_982 (hc1 : Odd 982) (hc2 : ¬ (982 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 982 :=
  by exact absurd hc1 (by decide)
private theorem exists_983 (hc1 : Odd 983) (hc2 : ¬ (983 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 983 :=
  by exact ⟨967, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_984 (hc1 : Odd 984) (hc2 : ¬ (984 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 984 :=
  by exact absurd hc1 (by decide)
private theorem exists_985 (hc1 : Odd 985) (hc2 : ¬ (985 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 985 :=
  by exact absurd (by norm_num) hc2
private theorem exists_986 (hc1 : Odd 986) (hc2 : ¬ (986 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 986 :=
  by exact absurd hc1 (by decide)
private theorem exists_987 (hc1 : Odd 987) (hc2 : ¬ (987 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 987 :=
  by exact ⟨953, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_988 (hc1 : Odd 988) (hc2 : ¬ (988 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 988 :=
  by exact absurd hc1 (by decide)
private theorem exists_989 (hc1 : Odd 989) (hc2 : ¬ (989 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 989 :=
  by exact ⟨877, 211, by norm_num, by norm_num, by decide⟩
private theorem exists_990 (hc1 : Odd 990) (hc2 : ¬ (990 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 990 :=
  by exact absurd hc1 (by decide)
private theorem exists_991 (hc1 : Odd 991) (hc2 : ¬ (991 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 991 :=
  by exact ⟨977, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_992 (hc1 : Odd 992) (hc2 : ¬ (992 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 992 :=
  by exact absurd hc1 (by decide)
private theorem exists_993 (hc1 : Odd 993) (hc2 : ¬ (993 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 993 :=
  by exact absurd (by norm_num) hc2
private theorem exists_994 (hc1 : Odd 994) (hc2 : ¬ (994 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 994 :=
  by exact absurd hc1 (by decide)
private theorem exists_995 (hc1 : Odd 995) (hc2 : ¬ (995 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 995 :=
  by exact ⟨919, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_996 (hc1 : Odd 996) (hc2 : ¬ (996 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 996 :=
  by exact absurd hc1 (by decide)
private theorem exists_997 (hc1 : Odd 997) (hc2 : ¬ (997 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 997 :=
  by exact ⟨983, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_998 (hc1 : Odd 998) (hc2 : ¬ (998 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 998 :=
  by exact absurd hc1 (by decide)
private theorem exists_999 (hc1 : Odd 999) (hc2 : ¬ (999 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 999 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1000 (hc1 : Odd 1000) (hc2 : ¬ (1000 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1000 :=
  by exact absurd hc1 (by decide)
private theorem exists_1001 (hc1 : Odd 1001) (hc2 : ¬ (1001 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1001 :=
  by exact ⟨967, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1002 (hc1 : Odd 1002) (hc2 : ¬ (1002 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1002 :=
  by exact absurd hc1 (by decide)
private theorem exists_1003 (hc1 : Odd 1003) (hc2 : ¬ (1003 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1003 :=
  by exact ⟨971, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1004 (hc1 : Odd 1004) (hc2 : ¬ (1004 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1004 :=
  by exact absurd hc1 (by decide)
private theorem exists_1005 (hc1 : Odd 1005) (hc2 : ¬ (1005 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1005 :=
  by exact ⟨991, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_1006 (hc1 : Odd 1006) (hc2 : ¬ (1006 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1006 :=
  by exact absurd hc1 (by decide)
private theorem exists_1007 (hc1 : Odd 1007) (hc2 : ¬ (1007 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1007 :=
  by exact ⟨991, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_1008 (hc1 : Odd 1008) (hc2 : ¬ (1008 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1008 :=
  by exact absurd hc1 (by decide)
private theorem exists_1009 (hc1 : Odd 1009) (hc2 : ¬ (1009 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1009 :=
  by exact ⟨977, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1010 (hc1 : Odd 1010) (hc2 : ¬ (1010 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1010 :=
  by exact absurd hc1 (by decide)
private theorem exists_1011 (hc1 : Odd 1011) (hc2 : ¬ (1011 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1011 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1012 (hc1 : Odd 1012) (hc2 : ¬ (1012 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1012 :=
  by exact absurd hc1 (by decide)
private theorem exists_1013 (hc1 : Odd 1013) (hc2 : ¬ (1013 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1013 :=
  by exact ⟨997, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_1014 (hc1 : Odd 1014) (hc2 : ¬ (1014 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1014 :=
  by exact absurd hc1 (by decide)
private theorem exists_1015 (hc1 : Odd 1015) (hc2 : ¬ (1015 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1015 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1016 (hc1 : Odd 1016) (hc2 : ¬ (1016 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1016 :=
  by exact absurd hc1 (by decide)
private theorem exists_1017 (hc1 : Odd 1017) (hc2 : ¬ (1017 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1017 :=
  by exact ⟨983, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1018 (hc1 : Odd 1018) (hc2 : ¬ (1018 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1018 :=
  by exact absurd hc1 (by decide)
private theorem exists_1019 (hc1 : Odd 1019) (hc2 : ¬ (1019 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1019 :=
  by exact ⟨907, 211, by norm_num, by norm_num, by decide⟩
private theorem exists_1020 (hc1 : Odd 1020) (hc2 : ¬ (1020 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1020 :=
  by exact absurd hc1 (by decide)
private theorem exists_1021 (hc1 : Odd 1021) (hc2 : ¬ (1021 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1021 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1022 (hc1 : Odd 1022) (hc2 : ¬ (1022 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1022 :=
  by exact absurd hc1 (by decide)
private theorem exists_1023 (hc1 : Odd 1023) (hc2 : ¬ (1023 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1023 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1024 (hc1 : Odd 1024) (hc2 : ¬ (1024 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1024 :=
  by exact absurd hc1 (by decide)
private theorem exists_1025 (hc1 : Odd 1025) (hc2 : ¬ (1025 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1025 :=
  by exact ⟨991, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1026 (hc1 : Odd 1026) (hc2 : ¬ (1026 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1026 :=
  by exact absurd hc1 (by decide)
private theorem exists_1027 (hc1 : Odd 1027) (hc2 : ¬ (1027 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1027 :=
  by exact ⟨1013, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_1028 (hc1 : Odd 1028) (hc2 : ¬ (1028 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1028 :=
  by exact absurd hc1 (by decide)
private theorem exists_1029 (hc1 : Odd 1029) (hc2 : ¬ (1029 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1029 :=
  by exact ⟨997, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1030 (hc1 : Odd 1030) (hc2 : ¬ (1030 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1030 :=
  by exact absurd hc1 (by decide)
private theorem exists_1031 (hc1 : Odd 1031) (hc2 : ¬ (1031 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1031 :=
  by exact ⟨997, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1032 (hc1 : Odd 1032) (hc2 : ¬ (1032 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1032 :=
  by exact absurd hc1 (by decide)
private theorem exists_1033 (hc1 : Odd 1033) (hc2 : ¬ (1033 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1033 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1034 (hc1 : Odd 1034) (hc2 : ¬ (1034 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1034 :=
  by exact absurd hc1 (by decide)
private theorem exists_1035 (hc1 : Odd 1035) (hc2 : ¬ (1035 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1035 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1036 (hc1 : Odd 1036) (hc2 : ¬ (1036 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1036 :=
  by exact absurd hc1 (by decide)
private theorem exists_1037 (hc1 : Odd 1037) (hc2 : ¬ (1037 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1037 :=
  by exact ⟨1021, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_1038 (hc1 : Odd 1038) (hc2 : ¬ (1038 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1038 :=
  by exact absurd hc1 (by decide)
private theorem exists_1039 (hc1 : Odd 1039) (hc2 : ¬ (1039 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1039 :=
  by exact ⟨947, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_1040 (hc1 : Odd 1040) (hc2 : ¬ (1040 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1040 :=
  by exact absurd hc1 (by decide)
private theorem exists_1041 (hc1 : Odd 1041) (hc2 : ¬ (1041 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1041 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1042 (hc1 : Odd 1042) (hc2 : ¬ (1042 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1042 :=
  by exact absurd hc1 (by decide)
private theorem exists_1043 (hc1 : Odd 1043) (hc2 : ¬ (1043 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1043 :=
  by exact ⟨1009, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1044 (hc1 : Odd 1044) (hc2 : ¬ (1044 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1044 :=
  by exact absurd hc1 (by decide)
private theorem exists_1045 (hc1 : Odd 1045) (hc2 : ¬ (1045 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1045 :=
  by exact ⟨1013, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1046 (hc1 : Odd 1046) (hc2 : ¬ (1046 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1046 :=
  by exact absurd hc1 (by decide)
private theorem exists_1047 (hc1 : Odd 1047) (hc2 : ¬ (1047 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1047 :=
  by exact ⟨1033, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_1048 (hc1 : Odd 1048) (hc2 : ¬ (1048 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1048 :=
  by exact absurd hc1 (by decide)
private theorem exists_1049 (hc1 : Odd 1049) (hc2 : ¬ (1049 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1049 :=
  by exact ⟨1033, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_1050 (hc1 : Odd 1050) (hc2 : ¬ (1050 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1050 :=
  by exact absurd hc1 (by decide)
private theorem exists_1051 (hc1 : Odd 1051) (hc2 : ¬ (1051 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1051 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1052 (hc1 : Odd 1052) (hc2 : ¬ (1052 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1052 :=
  by exact absurd hc1 (by decide)
private theorem exists_1053 (hc1 : Odd 1053) (hc2 : ¬ (1053 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1053 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1054 (hc1 : Odd 1054) (hc2 : ¬ (1054 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1054 :=
  by exact absurd hc1 (by decide)
private theorem exists_1055 (hc1 : Odd 1055) (hc2 : ¬ (1055 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1055 :=
  by exact ⟨1021, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1056 (hc1 : Odd 1056) (hc2 : ¬ (1056 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1056 :=
  by exact absurd hc1 (by decide)
private theorem exists_1057 (hc1 : Odd 1057) (hc2 : ¬ (1057 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1057 :=
  by exact ⟨983, 47, by norm_num, by norm_num, by decide⟩
private theorem exists_1058 (hc1 : Odd 1058) (hc2 : ¬ (1058 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1058 :=
  by exact absurd hc1 (by decide)
private theorem exists_1059 (hc1 : Odd 1059) (hc2 : ¬ (1059 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1059 :=
  by exact ⟨967, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_1060 (hc1 : Odd 1060) (hc2 : ¬ (1060 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1060 :=
  by exact absurd hc1 (by decide)
private theorem exists_1061 (hc1 : Odd 1061) (hc2 : ¬ (1061 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1061 :=
  by exact ⟨739, 223, by norm_num, by norm_num, by decide⟩
private theorem exists_1062 (hc1 : Odd 1062) (hc2 : ¬ (1062 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1062 :=
  by exact absurd hc1 (by decide)
private theorem exists_1063 (hc1 : Odd 1063) (hc2 : ¬ (1063 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1063 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1064 (hc1 : Odd 1064) (hc2 : ¬ (1064 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1064 :=
  by exact absurd hc1 (by decide)
private theorem exists_1065 (hc1 : Odd 1065) (hc2 : ¬ (1065 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1065 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1066 (hc1 : Odd 1066) (hc2 : ¬ (1066 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1066 :=
  by exact absurd hc1 (by decide)
private theorem exists_1067 (hc1 : Odd 1067) (hc2 : ¬ (1067 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1067 :=
  by exact ⟨1033, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1068 (hc1 : Odd 1068) (hc2 : ¬ (1068 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1068 :=
  by exact absurd hc1 (by decide)
private theorem exists_1069 (hc1 : Odd 1069) (hc2 : ¬ (1069 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1069 :=
  by exact ⟨977, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_1070 (hc1 : Odd 1070) (hc2 : ¬ (1070 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1070 :=
  by exact absurd hc1 (by decide)

private theorem block_921_945 (n : ℕ) (hlo : 921 ≤ n) (hhi : n ≤ 945) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_921 h0 h1
  · exact exists_922 h0 h1
  · exact exists_923 h0 h1
  · exact exists_924 h0 h1
  · exact exists_925 h0 h1
  · exact exists_926 h0 h1
  · exact exists_927 h0 h1
  · exact exists_928 h0 h1
  · exact exists_929 h0 h1
  · exact exists_930 h0 h1
  · exact exists_931 h0 h1
  · exact exists_932 h0 h1
  · exact exists_933 h0 h1
  · exact exists_934 h0 h1
  · exact exists_935 h0 h1
  · exact exists_936 h0 h1
  · exact exists_937 h0 h1
  · exact exists_938 h0 h1
  · exact exists_939 h0 h1
  · exact exists_940 h0 h1
  · exact exists_941 h0 h1
  · exact exists_942 h0 h1
  · exact exists_943 h0 h1
  · exact exists_944 h0 h1
  · exact exists_945 h0 h1
private theorem block_946_970 (n : ℕ) (hlo : 946 ≤ n) (hhi : n ≤ 970) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_946 h0 h1
  · exact exists_947 h0 h1
  · exact exists_948 h0 h1
  · exact exists_949 h0 h1
  · exact exists_950 h0 h1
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
private theorem block_971_995 (n : ℕ) (hlo : 971 ≤ n) (hhi : n ≤ 995) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_971 h0 h1
  · exact exists_972 h0 h1
  · exact exists_973 h0 h1
  · exact exists_974 h0 h1
  · exact exists_975 h0 h1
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
private theorem block_996_1020 (n : ℕ) (hlo : 996 ≤ n) (hhi : n ≤ 1020) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_996 h0 h1
  · exact exists_997 h0 h1
  · exact exists_998 h0 h1
  · exact exists_999 h0 h1
  · exact exists_1000 h0 h1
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
private theorem block_1021_1045 (n : ℕ) (hlo : 1021 ≤ n) (hhi : n ≤ 1045) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_1021 h0 h1
  · exact exists_1022 h0 h1
  · exact exists_1023 h0 h1
  · exact exists_1024 h0 h1
  · exact exists_1025 h0 h1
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
private theorem block_1046_1070 (n : ℕ) (hlo : 1046 ≤ n) (hhi : n ≤ 1070) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_1046 h0 h1
  · exact exists_1047 h0 h1
  · exact exists_1048 h0 h1
  · exact exists_1049 h0 h1
  · exact exists_1050 h0 h1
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

private theorem of_range (n : ℕ) (hlo : 921 ≤ n) (hN : n ≤ 1070) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  rcases Nat.lt_or_ge n 946 with h946 | h946
  · exact block_921_945 n hlo (Nat.lt_succ_iff.mp h946) h0 h1
  rcases Nat.lt_or_ge n 971 with h971 | h971
  · exact block_946_970 n h946 (Nat.lt_succ_iff.mp h971) h0 h1
  rcases Nat.lt_or_ge n 996 with h996 | h996
  · exact block_971_995 n h971 (Nat.lt_succ_iff.mp h996) h0 h1
  rcases Nat.lt_or_ge n 1021 with h1021 | h1021
  · exact block_996_1020 n h996 (Nat.lt_succ_iff.mp h1021) h0 h1
  rcases Nat.lt_or_ge n 1046 with h1046 | h1046
  · exact block_1021_1045 n h1021 (Nat.lt_succ_iff.mp h1046) h0 h1
  exact block_1046_1070 n h1046 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 920 < n → n ≤ 1070 → Odd n → ¬ (n - 2).Prime → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

def H2 : Prop := ∀ n : ℕ, 1070 < n → Odd n → ¬ (n - 2).Prime → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 921 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1070
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
