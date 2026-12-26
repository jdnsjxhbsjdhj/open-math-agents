import OMAReductions.R_oeis_a098700_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a098700.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1062 (cases in [913, 1062]). -/

namespace OMA.R_oeis_a098700_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a098700
private lemma ad_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : arithDeriv (p*q) = p + q := by
  have hpq : p * q ≠ 0 := Nat.mul_ne_zero hp.ne_zero hq.ne_zero
  unfold arithDeriv
  rw [if_neg hpq, Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  rw [Finset.sum_union (by simpa [Finset.disjoint_singleton] using hne), Finset.sum_singleton, Finset.sum_singleton, Nat.factorization_mul hp.ne_zero hq.ne_zero]
  simp [hp.factorization, hq.factorization, hne, hne.symm, Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel _ hq.pos]
  omega

private lemma ad_sq {p : ℕ} (hp : p.Prime) : arithDeriv (p*p) = 2*p := by
  have hpq : p * p ≠ 0 := Nat.mul_ne_zero hp.ne_zero hp.ne_zero
  unfold arithDeriv
  rw [if_neg hpq, Nat.primeFactors_mul hp.ne_zero hp.ne_zero, hp.primeFactors]
  simp [Nat.factorization_mul hp.ne_zero hp.ne_zero, hp.factorization, Nat.mul_div_cancel _ hp.pos]

private theorem exists_913 (he : Even 913) :
    ∃ x : ℕ, arithDeriv x = 913 :=
  absurd he (by decide)
private theorem exists_914 (he : Even 914) :
    ∃ x : ℕ, arithDeriv x = 914 :=
  ⟨2733, by rw [show (2733:ℕ) = 3*911 by norm_num, ad_semiprime (p := 3) (q := 911) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_915 (he : Even 915) :
    ∃ x : ℕ, arithDeriv x = 915 :=
  absurd he (by decide)
private theorem exists_916 (he : Even 916) :
    ∃ x : ℕ, arithDeriv x = 916 :=
  ⟨4555, by rw [show (4555:ℕ) = 5*911 by norm_num, ad_semiprime (p := 5) (q := 911) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_917 (he : Even 917) :
    ∃ x : ℕ, arithDeriv x = 917 :=
  absurd he (by decide)
private theorem exists_918 (he : Even 918) :
    ∃ x : ℕ, arithDeriv x = 918 :=
  ⟨6377, by rw [show (6377:ℕ) = 7*911 by norm_num, ad_semiprime (p := 7) (q := 911) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_919 (he : Even 919) :
    ∃ x : ℕ, arithDeriv x = 919 :=
  absurd he (by decide)
private theorem exists_920 (he : Even 920) :
    ∃ x : ℕ, arithDeriv x = 920 :=
  ⟨11791, by rw [show (11791:ℕ) = 13*907 by norm_num, ad_semiprime (p := 13) (q := 907) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_921 (he : Even 921) :
    ∃ x : ℕ, arithDeriv x = 921 :=
  absurd he (by decide)
private theorem exists_922 (he : Even 922) :
    ∃ x : ℕ, arithDeriv x = 922 :=
  ⟨2757, by rw [show (2757:ℕ) = 3*919 by norm_num, ad_semiprime (p := 3) (q := 919) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_923 (he : Even 923) :
    ∃ x : ℕ, arithDeriv x = 923 :=
  absurd he (by decide)
private theorem exists_924 (he : Even 924) :
    ∃ x : ℕ, arithDeriv x = 924 :=
  ⟨4595, by rw [show (4595:ℕ) = 5*919 by norm_num, ad_semiprime (p := 5) (q := 919) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_925 (he : Even 925) :
    ∃ x : ℕ, arithDeriv x = 925 :=
  absurd he (by decide)
private theorem exists_926 (he : Even 926) :
    ∃ x : ℕ, arithDeriv x = 926 :=
  ⟨6433, by rw [show (6433:ℕ) = 7*919 by norm_num, ad_semiprime (p := 7) (q := 919) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_927 (he : Even 927) :
    ∃ x : ℕ, arithDeriv x = 927 :=
  absurd he (by decide)
private theorem exists_928 (he : Even 928) :
    ∃ x : ℕ, arithDeriv x = 928 :=
  ⟨15487, by rw [show (15487:ℕ) = 17*911 by norm_num, ad_semiprime (p := 17) (q := 911) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_929 (he : Even 929) :
    ∃ x : ℕ, arithDeriv x = 929 :=
  absurd he (by decide)
private theorem exists_930 (he : Even 930) :
    ∃ x : ℕ, arithDeriv x = 930 :=
  ⟨10109, by rw [show (10109:ℕ) = 11*919 by norm_num, ad_semiprime (p := 11) (q := 919) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_931 (he : Even 931) :
    ∃ x : ℕ, arithDeriv x = 931 :=
  absurd he (by decide)
private theorem exists_932 (he : Even 932) :
    ∃ x : ℕ, arithDeriv x = 932 :=
  ⟨2787, by rw [show (2787:ℕ) = 3*929 by norm_num, ad_semiprime (p := 3) (q := 929) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_933 (he : Even 933) :
    ∃ x : ℕ, arithDeriv x = 933 :=
  absurd he (by decide)
private theorem exists_934 (he : Even 934) :
    ∃ x : ℕ, arithDeriv x = 934 :=
  ⟨4645, by rw [show (4645:ℕ) = 5*929 by norm_num, ad_semiprime (p := 5) (q := 929) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_935 (he : Even 935) :
    ∃ x : ℕ, arithDeriv x = 935 :=
  absurd he (by decide)
private theorem exists_936 (he : Even 936) :
    ∃ x : ℕ, arithDeriv x = 936 :=
  ⟨6503, by rw [show (6503:ℕ) = 7*929 by norm_num, ad_semiprime (p := 7) (q := 929) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_937 (he : Even 937) :
    ∃ x : ℕ, arithDeriv x = 937 :=
  absurd he (by decide)
private theorem exists_938 (he : Even 938) :
    ∃ x : ℕ, arithDeriv x = 938 :=
  ⟨17461, by rw [show (17461:ℕ) = 19*919 by norm_num, ad_semiprime (p := 19) (q := 919) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_939 (he : Even 939) :
    ∃ x : ℕ, arithDeriv x = 939 :=
  absurd he (by decide)
private theorem exists_940 (he : Even 940) :
    ∃ x : ℕ, arithDeriv x = 940 :=
  ⟨2811, by rw [show (2811:ℕ) = 3*937 by norm_num, ad_semiprime (p := 3) (q := 937) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_941 (he : Even 941) :
    ∃ x : ℕ, arithDeriv x = 941 :=
  absurd he (by decide)
private theorem exists_942 (he : Even 942) :
    ∃ x : ℕ, arithDeriv x = 942 :=
  ⟨4685, by rw [show (4685:ℕ) = 5*937 by norm_num, ad_semiprime (p := 5) (q := 937) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_943 (he : Even 943) :
    ∃ x : ℕ, arithDeriv x = 943 :=
  absurd he (by decide)
private theorem exists_944 (he : Even 944) :
    ∃ x : ℕ, arithDeriv x = 944 :=
  ⟨2823, by rw [show (2823:ℕ) = 3*941 by norm_num, ad_semiprime (p := 3) (q := 941) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_945 (he : Even 945) :
    ∃ x : ℕ, arithDeriv x = 945 :=
  absurd he (by decide)
private theorem exists_946 (he : Even 946) :
    ∃ x : ℕ, arithDeriv x = 946 :=
  ⟨4705, by rw [show (4705:ℕ) = 5*941 by norm_num, ad_semiprime (p := 5) (q := 941) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_947 (he : Even 947) :
    ∃ x : ℕ, arithDeriv x = 947 :=
  absurd he (by decide)
private theorem exists_948 (he : Even 948) :
    ∃ x : ℕ, arithDeriv x = 948 :=
  ⟨6587, by rw [show (6587:ℕ) = 7*941 by norm_num, ad_semiprime (p := 7) (q := 941) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_949 (he : Even 949) :
    ∃ x : ℕ, arithDeriv x = 949 :=
  absurd he (by decide)
private theorem exists_950 (he : Even 950) :
    ∃ x : ℕ, arithDeriv x = 950 :=
  ⟨2841, by rw [show (2841:ℕ) = 3*947 by norm_num, ad_semiprime (p := 3) (q := 947) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_951 (he : Even 951) :
    ∃ x : ℕ, arithDeriv x = 951 :=
  absurd he (by decide)
private theorem exists_952 (he : Even 952) :
    ∃ x : ℕ, arithDeriv x = 952 :=
  ⟨4735, by rw [show (4735:ℕ) = 5*947 by norm_num, ad_semiprime (p := 5) (q := 947) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_953 (he : Even 953) :
    ∃ x : ℕ, arithDeriv x = 953 :=
  absurd he (by decide)
private theorem exists_954 (he : Even 954) :
    ∃ x : ℕ, arithDeriv x = 954 :=
  ⟨6629, by rw [show (6629:ℕ) = 7*947 by norm_num, ad_semiprime (p := 7) (q := 947) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_955 (he : Even 955) :
    ∃ x : ℕ, arithDeriv x = 955 :=
  absurd he (by decide)
private theorem exists_956 (he : Even 956) :
    ∃ x : ℕ, arithDeriv x = 956 :=
  ⟨2859, by rw [show (2859:ℕ) = 3*953 by norm_num, ad_semiprime (p := 3) (q := 953) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_957 (he : Even 957) :
    ∃ x : ℕ, arithDeriv x = 957 :=
  absurd he (by decide)
private theorem exists_958 (he : Even 958) :
    ∃ x : ℕ, arithDeriv x = 958 :=
  ⟨4765, by rw [show (4765:ℕ) = 5*953 by norm_num, ad_semiprime (p := 5) (q := 953) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_959 (he : Even 959) :
    ∃ x : ℕ, arithDeriv x = 959 :=
  absurd he (by decide)
private theorem exists_960 (he : Even 960) :
    ∃ x : ℕ, arithDeriv x = 960 :=
  ⟨6671, by rw [show (6671:ℕ) = 7*953 by norm_num, ad_semiprime (p := 7) (q := 953) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_961 (he : Even 961) :
    ∃ x : ℕ, arithDeriv x = 961 :=
  absurd he (by decide)
private theorem exists_962 (he : Even 962) :
    ∃ x : ℕ, arithDeriv x = 962 :=
  ⟨39517, by rw [show (39517:ℕ) = 43*919 by norm_num, ad_semiprime (p := 43) (q := 919) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_963 (he : Even 963) :
    ∃ x : ℕ, arithDeriv x = 963 :=
  absurd he (by decide)
private theorem exists_964 (he : Even 964) :
    ∃ x : ℕ, arithDeriv x = 964 :=
  ⟨10483, by rw [show (10483:ℕ) = 11*953 by norm_num, ad_semiprime (p := 11) (q := 953) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_965 (he : Even 965) :
    ∃ x : ℕ, arithDeriv x = 965 :=
  absurd he (by decide)
private theorem exists_966 (he : Even 966) :
    ∃ x : ℕ, arithDeriv x = 966 :=
  ⟨12389, by rw [show (12389:ℕ) = 13*953 by norm_num, ad_semiprime (p := 13) (q := 953) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_967 (he : Even 967) :
    ∃ x : ℕ, arithDeriv x = 967 :=
  absurd he (by decide)
private theorem exists_968 (he : Even 968) :
    ∃ x : ℕ, arithDeriv x = 968 :=
  ⟨29047, by rw [show (29047:ℕ) = 31*937 by norm_num, ad_semiprime (p := 31) (q := 937) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_969 (he : Even 969) :
    ∃ x : ℕ, arithDeriv x = 969 :=
  absurd he (by decide)
private theorem exists_970 (he : Even 970) :
    ∃ x : ℕ, arithDeriv x = 970 :=
  ⟨2901, by rw [show (2901:ℕ) = 3*967 by norm_num, ad_semiprime (p := 3) (q := 967) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_971 (he : Even 971) :
    ∃ x : ℕ, arithDeriv x = 971 :=
  absurd he (by decide)
private theorem exists_972 (he : Even 972) :
    ∃ x : ℕ, arithDeriv x = 972 :=
  ⟨4835, by rw [show (4835:ℕ) = 5*967 by norm_num, ad_semiprime (p := 5) (q := 967) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_973 (he : Even 973) :
    ∃ x : ℕ, arithDeriv x = 973 :=
  absurd he (by decide)
private theorem exists_974 (he : Even 974) :
    ∃ x : ℕ, arithDeriv x = 974 :=
  ⟨2913, by rw [show (2913:ℕ) = 3*971 by norm_num, ad_semiprime (p := 3) (q := 971) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_975 (he : Even 975) :
    ∃ x : ℕ, arithDeriv x = 975 :=
  absurd he (by decide)
private theorem exists_976 (he : Even 976) :
    ∃ x : ℕ, arithDeriv x = 976 :=
  ⟨4855, by rw [show (4855:ℕ) = 5*971 by norm_num, ad_semiprime (p := 5) (q := 971) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_977 (he : Even 977) :
    ∃ x : ℕ, arithDeriv x = 977 :=
  absurd he (by decide)
private theorem exists_978 (he : Even 978) :
    ∃ x : ℕ, arithDeriv x = 978 :=
  ⟨6797, by rw [show (6797:ℕ) = 7*971 by norm_num, ad_semiprime (p := 7) (q := 971) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_979 (he : Even 979) :
    ∃ x : ℕ, arithDeriv x = 979 :=
  absurd he (by decide)
private theorem exists_980 (he : Even 980) :
    ∃ x : ℕ, arithDeriv x = 980 :=
  ⟨2931, by rw [show (2931:ℕ) = 3*977 by norm_num, ad_semiprime (p := 3) (q := 977) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_981 (he : Even 981) :
    ∃ x : ℕ, arithDeriv x = 981 :=
  absurd he (by decide)
private theorem exists_982 (he : Even 982) :
    ∃ x : ℕ, arithDeriv x = 982 :=
  ⟨4885, by rw [show (4885:ℕ) = 5*977 by norm_num, ad_semiprime (p := 5) (q := 977) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_983 (he : Even 983) :
    ∃ x : ℕ, arithDeriv x = 983 :=
  absurd he (by decide)
private theorem exists_984 (he : Even 984) :
    ∃ x : ℕ, arithDeriv x = 984 :=
  ⟨6839, by rw [show (6839:ℕ) = 7*977 by norm_num, ad_semiprime (p := 7) (q := 977) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_985 (he : Even 985) :
    ∃ x : ℕ, arithDeriv x = 985 :=
  absurd he (by decide)
private theorem exists_986 (he : Even 986) :
    ∃ x : ℕ, arithDeriv x = 986 :=
  ⟨2949, by rw [show (2949:ℕ) = 3*983 by norm_num, ad_semiprime (p := 3) (q := 983) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_987 (he : Even 987) :
    ∃ x : ℕ, arithDeriv x = 987 :=
  absurd he (by decide)
private theorem exists_988 (he : Even 988) :
    ∃ x : ℕ, arithDeriv x = 988 :=
  ⟨4915, by rw [show (4915:ℕ) = 5*983 by norm_num, ad_semiprime (p := 5) (q := 983) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_989 (he : Even 989) :
    ∃ x : ℕ, arithDeriv x = 989 :=
  absurd he (by decide)
private theorem exists_990 (he : Even 990) :
    ∃ x : ℕ, arithDeriv x = 990 :=
  ⟨6881, by rw [show (6881:ℕ) = 7*983 by norm_num, ad_semiprime (p := 7) (q := 983) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_991 (he : Even 991) :
    ∃ x : ℕ, arithDeriv x = 991 :=
  absurd he (by decide)
private theorem exists_992 (he : Even 992) :
    ∃ x : ℕ, arithDeriv x = 992 :=
  ⟨67087, by rw [show (67087:ℕ) = 73*919 by norm_num, ad_semiprime (p := 73) (q := 919) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_993 (he : Even 993) :
    ∃ x : ℕ, arithDeriv x = 993 :=
  absurd he (by decide)
private theorem exists_994 (he : Even 994) :
    ∃ x : ℕ, arithDeriv x = 994 :=
  ⟨2973, by rw [show (2973:ℕ) = 3*991 by norm_num, ad_semiprime (p := 3) (q := 991) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_995 (he : Even 995) :
    ∃ x : ℕ, arithDeriv x = 995 :=
  absurd he (by decide)
private theorem exists_996 (he : Even 996) :
    ∃ x : ℕ, arithDeriv x = 996 :=
  ⟨4955, by rw [show (4955:ℕ) = 5*991 by norm_num, ad_semiprime (p := 5) (q := 991) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_997 (he : Even 997) :
    ∃ x : ℕ, arithDeriv x = 997 :=
  absurd he (by decide)
private theorem exists_998 (he : Even 998) :
    ∃ x : ℕ, arithDeriv x = 998 :=
  ⟨6937, by rw [show (6937:ℕ) = 7*991 by norm_num, ad_semiprime (p := 7) (q := 991) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_999 (he : Even 999) :
    ∃ x : ℕ, arithDeriv x = 999 :=
  absurd he (by decide)
private theorem exists_1000 (he : Even 1000) :
    ∃ x : ℕ, arithDeriv x = 1000 :=
  ⟨2991, by rw [show (2991:ℕ) = 3*997 by norm_num, ad_semiprime (p := 3) (q := 997) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1001 (he : Even 1001) :
    ∃ x : ℕ, arithDeriv x = 1001 :=
  absurd he (by decide)
private theorem exists_1002 (he : Even 1002) :
    ∃ x : ℕ, arithDeriv x = 1002 :=
  ⟨4985, by rw [show (4985:ℕ) = 5*997 by norm_num, ad_semiprime (p := 5) (q := 997) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1003 (he : Even 1003) :
    ∃ x : ℕ, arithDeriv x = 1003 :=
  absurd he (by decide)
private theorem exists_1004 (he : Even 1004) :
    ∃ x : ℕ, arithDeriv x = 1004 :=
  ⟨6979, by rw [show (6979:ℕ) = 7*997 by norm_num, ad_semiprime (p := 7) (q := 997) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1005 (he : Even 1005) :
    ∃ x : ℕ, arithDeriv x = 1005 :=
  absurd he (by decide)
private theorem exists_1006 (he : Even 1006) :
    ∃ x : ℕ, arithDeriv x = 1006 :=
  ⟨22609, by rw [show (22609:ℕ) = 23*983 by norm_num, ad_semiprime (p := 23) (q := 983) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1007 (he : Even 1007) :
    ∃ x : ℕ, arithDeriv x = 1007 :=
  absurd he (by decide)
private theorem exists_1008 (he : Even 1008) :
    ∃ x : ℕ, arithDeriv x = 1008 :=
  ⟨10967, by rw [show (10967:ℕ) = 11*997 by norm_num, ad_semiprime (p := 11) (q := 997) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1009 (he : Even 1009) :
    ∃ x : ℕ, arithDeriv x = 1009 :=
  absurd he (by decide)
private theorem exists_1010 (he : Even 1010) :
    ∃ x : ℕ, arithDeriv x = 1010 :=
  ⟨12961, by rw [show (12961:ℕ) = 13*997 by norm_num, ad_semiprime (p := 13) (q := 997) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1011 (he : Even 1011) :
    ∃ x : ℕ, arithDeriv x = 1011 :=
  absurd he (by decide)
private theorem exists_1012 (he : Even 1012) :
    ∃ x : ℕ, arithDeriv x = 1012 :=
  ⟨3027, by rw [show (3027:ℕ) = 3*1009 by norm_num, ad_semiprime (p := 3) (q := 1009) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1013 (he : Even 1013) :
    ∃ x : ℕ, arithDeriv x = 1013 :=
  absurd he (by decide)
private theorem exists_1014 (he : Even 1014) :
    ∃ x : ℕ, arithDeriv x = 1014 :=
  ⟨5045, by rw [show (5045:ℕ) = 5*1009 by norm_num, ad_semiprime (p := 5) (q := 1009) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1015 (he : Even 1015) :
    ∃ x : ℕ, arithDeriv x = 1015 :=
  absurd he (by decide)
private theorem exists_1016 (he : Even 1016) :
    ∃ x : ℕ, arithDeriv x = 1016 :=
  ⟨3039, by rw [show (3039:ℕ) = 3*1013 by norm_num, ad_semiprime (p := 3) (q := 1013) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1017 (he : Even 1017) :
    ∃ x : ℕ, arithDeriv x = 1017 :=
  absurd he (by decide)
private theorem exists_1018 (he : Even 1018) :
    ∃ x : ℕ, arithDeriv x = 1018 :=
  ⟨5065, by rw [show (5065:ℕ) = 5*1013 by norm_num, ad_semiprime (p := 5) (q := 1013) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1019 (he : Even 1019) :
    ∃ x : ℕ, arithDeriv x = 1019 :=
  absurd he (by decide)
private theorem exists_1020 (he : Even 1020) :
    ∃ x : ℕ, arithDeriv x = 1020 :=
  ⟨7091, by rw [show (7091:ℕ) = 7*1013 by norm_num, ad_semiprime (p := 7) (q := 1013) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1021 (he : Even 1021) :
    ∃ x : ℕ, arithDeriv x = 1021 :=
  absurd he (by decide)
private theorem exists_1022 (he : Even 1022) :
    ∃ x : ℕ, arithDeriv x = 1022 :=
  ⟨3057, by rw [show (3057:ℕ) = 3*1019 by norm_num, ad_semiprime (p := 3) (q := 1019) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1023 (he : Even 1023) :
    ∃ x : ℕ, arithDeriv x = 1023 :=
  absurd he (by decide)
private theorem exists_1024 (he : Even 1024) :
    ∃ x : ℕ, arithDeriv x = 1024 :=
  ⟨3063, by rw [show (3063:ℕ) = 3*1021 by norm_num, ad_semiprime (p := 3) (q := 1021) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1025 (he : Even 1025) :
    ∃ x : ℕ, arithDeriv x = 1025 :=
  absurd he (by decide)
private theorem exists_1026 (he : Even 1026) :
    ∃ x : ℕ, arithDeriv x = 1026 :=
  ⟨5105, by rw [show (5105:ℕ) = 5*1021 by norm_num, ad_semiprime (p := 5) (q := 1021) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1027 (he : Even 1027) :
    ∃ x : ℕ, arithDeriv x = 1027 :=
  absurd he (by decide)
private theorem exists_1028 (he : Even 1028) :
    ∃ x : ℕ, arithDeriv x = 1028 :=
  ⟨7147, by rw [show (7147:ℕ) = 7*1021 by norm_num, ad_semiprime (p := 7) (q := 1021) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1029 (he : Even 1029) :
    ∃ x : ℕ, arithDeriv x = 1029 :=
  absurd he (by decide)
private theorem exists_1030 (he : Even 1030) :
    ∃ x : ℕ, arithDeriv x = 1030 :=
  ⟨11209, by rw [show (11209:ℕ) = 11*1019 by norm_num, ad_semiprime (p := 11) (q := 1019) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1031 (he : Even 1031) :
    ∃ x : ℕ, arithDeriv x = 1031 :=
  absurd he (by decide)
private theorem exists_1032 (he : Even 1032) :
    ∃ x : ℕ, arithDeriv x = 1032 :=
  ⟨11231, by rw [show (11231:ℕ) = 11*1021 by norm_num, ad_semiprime (p := 11) (q := 1021) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1033 (he : Even 1033) :
    ∃ x : ℕ, arithDeriv x = 1033 :=
  absurd he (by decide)
private theorem exists_1034 (he : Even 1034) :
    ∃ x : ℕ, arithDeriv x = 1034 :=
  ⟨3093, by rw [show (3093:ℕ) = 3*1031 by norm_num, ad_semiprime (p := 3) (q := 1031) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1035 (he : Even 1035) :
    ∃ x : ℕ, arithDeriv x = 1035 :=
  absurd he (by decide)
private theorem exists_1036 (he : Even 1036) :
    ∃ x : ℕ, arithDeriv x = 1036 :=
  ⟨3099, by rw [show (3099:ℕ) = 3*1033 by norm_num, ad_semiprime (p := 3) (q := 1033) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1037 (he : Even 1037) :
    ∃ x : ℕ, arithDeriv x = 1037 :=
  absurd he (by decide)
private theorem exists_1038 (he : Even 1038) :
    ∃ x : ℕ, arithDeriv x = 1038 :=
  ⟨5165, by rw [show (5165:ℕ) = 5*1033 by norm_num, ad_semiprime (p := 5) (q := 1033) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1039 (he : Even 1039) :
    ∃ x : ℕ, arithDeriv x = 1039 :=
  absurd he (by decide)
private theorem exists_1040 (he : Even 1040) :
    ∃ x : ℕ, arithDeriv x = 1040 :=
  ⟨7231, by rw [show (7231:ℕ) = 7*1033 by norm_num, ad_semiprime (p := 7) (q := 1033) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1041 (he : Even 1041) :
    ∃ x : ℕ, arithDeriv x = 1041 :=
  absurd he (by decide)
private theorem exists_1042 (he : Even 1042) :
    ∃ x : ℕ, arithDeriv x = 1042 :=
  ⟨3117, by rw [show (3117:ℕ) = 3*1039 by norm_num, ad_semiprime (p := 3) (q := 1039) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1043 (he : Even 1043) :
    ∃ x : ℕ, arithDeriv x = 1043 :=
  absurd he (by decide)
private theorem exists_1044 (he : Even 1044) :
    ∃ x : ℕ, arithDeriv x = 1044 :=
  ⟨5195, by rw [show (5195:ℕ) = 5*1039 by norm_num, ad_semiprime (p := 5) (q := 1039) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1045 (he : Even 1045) :
    ∃ x : ℕ, arithDeriv x = 1045 :=
  absurd he (by decide)
private theorem exists_1046 (he : Even 1046) :
    ∃ x : ℕ, arithDeriv x = 1046 :=
  ⟨7273, by rw [show (7273:ℕ) = 7*1039 by norm_num, ad_semiprime (p := 7) (q := 1039) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1047 (he : Even 1047) :
    ∃ x : ℕ, arithDeriv x = 1047 :=
  absurd he (by decide)
private theorem exists_1048 (he : Even 1048) :
    ∃ x : ℕ, arithDeriv x = 1048 :=
  ⟨17527, by rw [show (17527:ℕ) = 17*1031 by norm_num, ad_semiprime (p := 17) (q := 1031) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1049 (he : Even 1049) :
    ∃ x : ℕ, arithDeriv x = 1049 :=
  absurd he (by decide)
private theorem exists_1050 (he : Even 1050) :
    ∃ x : ℕ, arithDeriv x = 1050 :=
  ⟨11429, by rw [show (11429:ℕ) = 11*1039 by norm_num, ad_semiprime (p := 11) (q := 1039) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1051 (he : Even 1051) :
    ∃ x : ℕ, arithDeriv x = 1051 :=
  absurd he (by decide)
private theorem exists_1052 (he : Even 1052) :
    ∃ x : ℕ, arithDeriv x = 1052 :=
  ⟨3147, by rw [show (3147:ℕ) = 3*1049 by norm_num, ad_semiprime (p := 3) (q := 1049) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1053 (he : Even 1053) :
    ∃ x : ℕ, arithDeriv x = 1053 :=
  absurd he (by decide)
private theorem exists_1054 (he : Even 1054) :
    ∃ x : ℕ, arithDeriv x = 1054 :=
  ⟨3153, by rw [show (3153:ℕ) = 3*1051 by norm_num, ad_semiprime (p := 3) (q := 1051) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1055 (he : Even 1055) :
    ∃ x : ℕ, arithDeriv x = 1055 :=
  absurd he (by decide)
private theorem exists_1056 (he : Even 1056) :
    ∃ x : ℕ, arithDeriv x = 1056 :=
  ⟨5255, by rw [show (5255:ℕ) = 5*1051 by norm_num, ad_semiprime (p := 5) (q := 1051) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1057 (he : Even 1057) :
    ∃ x : ℕ, arithDeriv x = 1057 :=
  absurd he (by decide)
private theorem exists_1058 (he : Even 1058) :
    ∃ x : ℕ, arithDeriv x = 1058 :=
  ⟨7357, by rw [show (7357:ℕ) = 7*1051 by norm_num, ad_semiprime (p := 7) (q := 1051) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1059 (he : Even 1059) :
    ∃ x : ℕ, arithDeriv x = 1059 :=
  absurd he (by decide)
private theorem exists_1060 (he : Even 1060) :
    ∃ x : ℕ, arithDeriv x = 1060 :=
  ⟨11539, by rw [show (11539:ℕ) = 11*1049 by norm_num, ad_semiprime (p := 11) (q := 1049) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_1061 (he : Even 1061) :
    ∃ x : ℕ, arithDeriv x = 1061 :=
  absurd he (by decide)
private theorem exists_1062 (he : Even 1062) :
    ∃ x : ℕ, arithDeriv x = 1062 :=
  ⟨11561, by rw [show (11561:ℕ) = 11*1051 by norm_num, ad_semiprime (p := 11) (q := 1051) (by norm_num) (by norm_num) (by norm_num)]⟩

private theorem block_913_937 (k : ℕ) (hlo : 913 ≤ k) (hhi : k ≤ 937) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
  · exact exists_929 h0
  · exact exists_930 h0
  · exact exists_931 h0
  · exact exists_932 h0
  · exact exists_933 h0
  · exact exists_934 h0
  · exact exists_935 h0
  · exact exists_936 h0
  · exact exists_937 h0
private theorem block_938_962 (k : ℕ) (hlo : 938 ≤ k) (hhi : k ≤ 962) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
  · exact exists_954 h0
  · exact exists_955 h0
  · exact exists_956 h0
  · exact exists_957 h0
  · exact exists_958 h0
  · exact exists_959 h0
  · exact exists_960 h0
  · exact exists_961 h0
  · exact exists_962 h0
private theorem block_963_987 (k : ℕ) (hlo : 963 ≤ k) (hhi : k ≤ 987) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
  · exact exists_979 h0
  · exact exists_980 h0
  · exact exists_981 h0
  · exact exists_982 h0
  · exact exists_983 h0
  · exact exists_984 h0
  · exact exists_985 h0
  · exact exists_986 h0
  · exact exists_987 h0
private theorem block_988_1012 (k : ℕ) (hlo : 988 ≤ k) (hhi : k ≤ 1012) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
  · exact exists_1006 h0
  · exact exists_1007 h0
  · exact exists_1008 h0
  · exact exists_1009 h0
  · exact exists_1010 h0
  · exact exists_1011 h0
  · exact exists_1012 h0
private theorem block_1013_1037 (k : ℕ) (hlo : 1013 ≤ k) (hhi : k ≤ 1037) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
  · exact exists_1031 h0
  · exact exists_1032 h0
  · exact exists_1033 h0
  · exact exists_1034 h0
  · exact exists_1035 h0
  · exact exists_1036 h0
  · exact exists_1037 h0
private theorem block_1038_1062 (k : ℕ) (hlo : 1038 ≤ k) (hhi : k ≤ 1062) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
  · exact exists_1056 h0
  · exact exists_1057 h0
  · exact exists_1058 h0
  · exact exists_1059 h0
  · exact exists_1060 h0
  · exact exists_1061 h0
  · exact exists_1062 h0

private theorem of_range (k : ℕ) (hlo : 913 ≤ k) (hN : k ≤ 1062) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  rcases Nat.lt_or_ge k 938 with h938 | h938
  · exact block_913_937 k hlo (Nat.lt_succ_iff.mp h938) h0
  rcases Nat.lt_or_ge k 963 with h963 | h963
  · exact block_938_962 k h938 (Nat.lt_succ_iff.mp h963) h0
  rcases Nat.lt_or_ge k 988 with h988 | h988
  · exact block_963_987 k h963 (Nat.lt_succ_iff.mp h988) h0
  rcases Nat.lt_or_ge k 1013 with h1013 | h1013
  · exact block_988_1012 k h988 (Nat.lt_succ_iff.mp h1013) h0
  rcases Nat.lt_or_ge k 1038 with h1038 | h1038
  · exact block_1013_1037 k h1013 (Nat.lt_succ_iff.mp h1038) h0
  exact block_1038_1062 k h1038 hN h0

def H1 : Prop := ∀ k : ℕ, 912 < k → k ≤ 1062 → Even k → ∃ x : ℕ, arithDeriv x = k

def H2 : Prop := ∀ k : ℕ, 1062 < k → Even k → ∃ x : ℕ, arithDeriv x = k

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 913 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a098700_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 1062
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a098700_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
