import OMAReductions.R_oeis_a248568_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a248568.R1.H2.R1.H2.R1.H2.R1 at p = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a248568_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_901 (hp : Nat.Prime 901) (hnp : ¬ (2 * 901 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 901 :=
  by exact absurd hp (by norm_num)
private theorem exists_902 (hp : Nat.Prime 902) (hnp : ¬ (2 * 902 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 902 :=
  by exact absurd hp (by norm_num)
private theorem exists_903 (hp : Nat.Prime 903) (hnp : ¬ (2 * 903 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 903 :=
  by exact absurd hp (by norm_num)
private theorem exists_904 (hp : Nat.Prime 904) (hnp : ¬ (2 * 904 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 904 :=
  by exact absurd hp (by norm_num)
private theorem exists_905 (hp : Nat.Prime 905) (hnp : ¬ (2 * 905 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 905 :=
  by exact absurd hp (by norm_num)
private theorem exists_906 (hp : Nat.Prime 906) (hnp : ¬ (2 * 906 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 906 :=
  by exact absurd hp (by norm_num)
private theorem exists_907 (hp : Nat.Prime 907) (hnp : ¬ (2 * 907 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 907 :=
  ⟨3, 1811, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_908 (hp : Nat.Prime 908) (hnp : ¬ (2 * 908 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 908 :=
  by exact absurd hp (by norm_num)
private theorem exists_909 (hp : Nat.Prime 909) (hnp : ¬ (2 * 909 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 909 :=
  by exact absurd hp (by norm_num)
private theorem exists_910 (hp : Nat.Prime 910) (hnp : ¬ (2 * 910 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 910 :=
  by exact absurd hp (by norm_num)
private theorem exists_911 (hp : Nat.Prime 911) (hnp : ¬ (2 * 911 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 911 :=
  ⟨11, 1811, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_912 (hp : Nat.Prime 912) (hnp : ¬ (2 * 912 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 912 :=
  by exact absurd hp (by norm_num)
private theorem exists_913 (hp : Nat.Prime 913) (hnp : ¬ (2 * 913 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 913 :=
  by exact absurd hp (by norm_num)
private theorem exists_914 (hp : Nat.Prime 914) (hnp : ¬ (2 * 914 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 914 :=
  by exact absurd hp (by norm_num)
private theorem exists_915 (hp : Nat.Prime 915) (hnp : ¬ (2 * 915 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 915 :=
  by exact absurd hp (by norm_num)
private theorem exists_916 (hp : Nat.Prime 916) (hnp : ¬ (2 * 916 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 916 :=
  by exact absurd hp (by norm_num)
private theorem exists_917 (hp : Nat.Prime 917) (hnp : ¬ (2 * 917 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 917 :=
  by exact absurd hp (by norm_num)
private theorem exists_918 (hp : Nat.Prime 918) (hnp : ¬ (2 * 918 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 918 :=
  by exact absurd hp (by norm_num)
private theorem exists_919 (hp : Nat.Prime 919) (hnp : ¬ (2 * 919 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 919 :=
  ⟨7, 1831, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_920 (hp : Nat.Prime 920) (hnp : ¬ (2 * 920 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 920 :=
  by exact absurd hp (by norm_num)
private theorem exists_921 (hp : Nat.Prime 921) (hnp : ¬ (2 * 921 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 921 :=
  by exact absurd hp (by norm_num)
private theorem exists_922 (hp : Nat.Prime 922) (hnp : ¬ (2 * 922 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 922 :=
  by exact absurd hp (by norm_num)
private theorem exists_923 (hp : Nat.Prime 923) (hnp : ¬ (2 * 923 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 923 :=
  by exact absurd hp (by norm_num)
private theorem exists_924 (hp : Nat.Prime 924) (hnp : ¬ (2 * 924 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 924 :=
  by exact absurd hp (by norm_num)
private theorem exists_925 (hp : Nat.Prime 925) (hnp : ¬ (2 * 925 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 925 :=
  by exact absurd hp (by norm_num)
private theorem exists_926 (hp : Nat.Prime 926) (hnp : ¬ (2 * 926 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 926 :=
  by exact absurd hp (by norm_num)
private theorem exists_927 (hp : Nat.Prime 927) (hnp : ¬ (2 * 927 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 927 :=
  by exact absurd hp (by norm_num)
private theorem exists_928 (hp : Nat.Prime 928) (hnp : ¬ (2 * 928 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 928 :=
  by exact absurd hp (by norm_num)
private theorem exists_929 (hp : Nat.Prime 929) (hnp : ¬ (2 * 929 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 929 :=
  ⟨11, 1847, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_930 (hp : Nat.Prime 930) (hnp : ¬ (2 * 930 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 930 :=
  by exact absurd hp (by norm_num)
private theorem exists_931 (hp : Nat.Prime 931) (hnp : ¬ (2 * 931 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 931 :=
  by exact absurd hp (by norm_num)
private theorem exists_932 (hp : Nat.Prime 932) (hnp : ¬ (2 * 932 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 932 :=
  by exact absurd hp (by norm_num)
private theorem exists_933 (hp : Nat.Prime 933) (hnp : ¬ (2 * 933 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 933 :=
  by exact absurd hp (by norm_num)
private theorem exists_934 (hp : Nat.Prime 934) (hnp : ¬ (2 * 934 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 934 :=
  by exact absurd hp (by norm_num)
private theorem exists_935 (hp : Nat.Prime 935) (hnp : ¬ (2 * 935 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 935 :=
  by exact absurd hp (by norm_num)
private theorem exists_936 (hp : Nat.Prime 936) (hnp : ¬ (2 * 936 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 936 :=
  by exact absurd hp (by norm_num)
private theorem exists_937 (hp : Nat.Prime 937) (hnp : ¬ (2 * 937 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 937 :=
  by exact absurd (by norm_num : Nat.Prime 1873) hnp
private theorem exists_938 (hp : Nat.Prime 938) (hnp : ¬ (2 * 938 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 938 :=
  by exact absurd hp (by norm_num)
private theorem exists_939 (hp : Nat.Prime 939) (hnp : ¬ (2 * 939 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 939 :=
  by exact absurd hp (by norm_num)
private theorem exists_940 (hp : Nat.Prime 940) (hnp : ¬ (2 * 940 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 940 :=
  by exact absurd hp (by norm_num)
private theorem exists_941 (hp : Nat.Prime 941) (hnp : ¬ (2 * 941 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 941 :=
  ⟨3, 1879, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_942 (hp : Nat.Prime 942) (hnp : ¬ (2 * 942 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 942 :=
  by exact absurd hp (by norm_num)
private theorem exists_943 (hp : Nat.Prime 943) (hnp : ¬ (2 * 943 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 943 :=
  by exact absurd hp (by norm_num)
private theorem exists_944 (hp : Nat.Prime 944) (hnp : ¬ (2 * 944 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 944 :=
  by exact absurd hp (by norm_num)
private theorem exists_945 (hp : Nat.Prime 945) (hnp : ¬ (2 * 945 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 945 :=
  by exact absurd hp (by norm_num)
private theorem exists_946 (hp : Nat.Prime 946) (hnp : ¬ (2 * 946 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 946 :=
  by exact absurd hp (by norm_num)
private theorem exists_947 (hp : Nat.Prime 947) (hnp : ¬ (2 * 947 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 947 :=
  ⟨5, 1889, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_948 (hp : Nat.Prime 948) (hnp : ¬ (2 * 948 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 948 :=
  by exact absurd hp (by norm_num)
private theorem exists_949 (hp : Nat.Prime 949) (hnp : ¬ (2 * 949 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 949 :=
  by exact absurd hp (by norm_num)
private theorem exists_950 (hp : Nat.Prime 950) (hnp : ¬ (2 * 950 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 950 :=
  by exact absurd hp (by norm_num)
private theorem exists_951 (hp : Nat.Prime 951) (hnp : ¬ (2 * 951 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 951 :=
  by exact absurd hp (by norm_num)
private theorem exists_952 (hp : Nat.Prime 952) (hnp : ¬ (2 * 952 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 952 :=
  by exact absurd hp (by norm_num)
private theorem exists_953 (hp : Nat.Prime 953) (hnp : ¬ (2 * 953 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 953 :=
  ⟨5, 1901, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_954 (hp : Nat.Prime 954) (hnp : ¬ (2 * 954 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 954 :=
  by exact absurd hp (by norm_num)
private theorem exists_955 (hp : Nat.Prime 955) (hnp : ¬ (2 * 955 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 955 :=
  by exact absurd hp (by norm_num)
private theorem exists_956 (hp : Nat.Prime 956) (hnp : ¬ (2 * 956 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 956 :=
  by exact absurd hp (by norm_num)
private theorem exists_957 (hp : Nat.Prime 957) (hnp : ¬ (2 * 957 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 957 :=
  by exact absurd hp (by norm_num)
private theorem exists_958 (hp : Nat.Prime 958) (hnp : ¬ (2 * 958 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 958 :=
  by exact absurd hp (by norm_num)
private theorem exists_959 (hp : Nat.Prime 959) (hnp : ¬ (2 * 959 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 959 :=
  by exact absurd hp (by norm_num)
private theorem exists_960 (hp : Nat.Prime 960) (hnp : ¬ (2 * 960 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 960 :=
  by exact absurd hp (by norm_num)
private theorem exists_961 (hp : Nat.Prime 961) (hnp : ¬ (2 * 961 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 961 :=
  by exact absurd hp (by norm_num)
private theorem exists_962 (hp : Nat.Prime 962) (hnp : ¬ (2 * 962 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 962 :=
  by exact absurd hp (by norm_num)
private theorem exists_963 (hp : Nat.Prime 963) (hnp : ¬ (2 * 963 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 963 :=
  by exact absurd hp (by norm_num)
private theorem exists_964 (hp : Nat.Prime 964) (hnp : ¬ (2 * 964 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 964 :=
  by exact absurd hp (by norm_num)
private theorem exists_965 (hp : Nat.Prime 965) (hnp : ¬ (2 * 965 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 965 :=
  by exact absurd hp (by norm_num)
private theorem exists_966 (hp : Nat.Prime 966) (hnp : ¬ (2 * 966 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 966 :=
  by exact absurd hp (by norm_num)
private theorem exists_967 (hp : Nat.Prime 967) (hnp : ¬ (2 * 967 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 967 :=
  by exact absurd (by norm_num : Nat.Prime 1933) hnp
private theorem exists_968 (hp : Nat.Prime 968) (hnp : ¬ (2 * 968 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 968 :=
  by exact absurd hp (by norm_num)
private theorem exists_969 (hp : Nat.Prime 969) (hnp : ¬ (2 * 969 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 969 :=
  by exact absurd hp (by norm_num)
private theorem exists_970 (hp : Nat.Prime 970) (hnp : ¬ (2 * 970 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 970 :=
  by exact absurd hp (by norm_num)
private theorem exists_971 (hp : Nat.Prime 971) (hnp : ¬ (2 * 971 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 971 :=
  ⟨11, 1931, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_972 (hp : Nat.Prime 972) (hnp : ¬ (2 * 972 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 972 :=
  by exact absurd hp (by norm_num)
private theorem exists_973 (hp : Nat.Prime 973) (hnp : ¬ (2 * 973 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 973 :=
  by exact absurd hp (by norm_num)
private theorem exists_974 (hp : Nat.Prime 974) (hnp : ¬ (2 * 974 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 974 :=
  by exact absurd hp (by norm_num)
private theorem exists_975 (hp : Nat.Prime 975) (hnp : ¬ (2 * 975 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 975 :=
  by exact absurd hp (by norm_num)
private theorem exists_976 (hp : Nat.Prime 976) (hnp : ¬ (2 * 976 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 976 :=
  by exact absurd hp (by norm_num)
private theorem exists_977 (hp : Nat.Prime 977) (hnp : ¬ (2 * 977 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 977 :=
  ⟨3, 1951, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_978 (hp : Nat.Prime 978) (hnp : ¬ (2 * 978 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 978 :=
  by exact absurd hp (by norm_num)
private theorem exists_979 (hp : Nat.Prime 979) (hnp : ¬ (2 * 979 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 979 :=
  by exact absurd hp (by norm_num)
private theorem exists_980 (hp : Nat.Prime 980) (hnp : ¬ (2 * 980 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 980 :=
  by exact absurd hp (by norm_num)
private theorem exists_981 (hp : Nat.Prime 981) (hnp : ¬ (2 * 981 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 981 :=
  by exact absurd hp (by norm_num)
private theorem exists_982 (hp : Nat.Prime 982) (hnp : ¬ (2 * 982 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 982 :=
  by exact absurd hp (by norm_num)
private theorem exists_983 (hp : Nat.Prime 983) (hnp : ¬ (2 * 983 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 983 :=
  ⟨17, 1949, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_984 (hp : Nat.Prime 984) (hnp : ¬ (2 * 984 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 984 :=
  by exact absurd hp (by norm_num)
private theorem exists_985 (hp : Nat.Prime 985) (hnp : ¬ (2 * 985 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 985 :=
  by exact absurd hp (by norm_num)
private theorem exists_986 (hp : Nat.Prime 986) (hnp : ¬ (2 * 986 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 986 :=
  by exact absurd hp (by norm_num)
private theorem exists_987 (hp : Nat.Prime 987) (hnp : ¬ (2 * 987 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 987 :=
  by exact absurd hp (by norm_num)
private theorem exists_988 (hp : Nat.Prime 988) (hnp : ¬ (2 * 988 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 988 :=
  by exact absurd hp (by norm_num)
private theorem exists_989 (hp : Nat.Prime 989) (hnp : ¬ (2 * 989 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 989 :=
  by exact absurd hp (by norm_num)
private theorem exists_990 (hp : Nat.Prime 990) (hnp : ¬ (2 * 990 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 990 :=
  by exact absurd hp (by norm_num)
private theorem exists_991 (hp : Nat.Prime 991) (hnp : ¬ (2 * 991 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 991 :=
  ⟨3, 1979, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_992 (hp : Nat.Prime 992) (hnp : ¬ (2 * 992 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 992 :=
  by exact absurd hp (by norm_num)
private theorem exists_993 (hp : Nat.Prime 993) (hnp : ¬ (2 * 993 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 993 :=
  by exact absurd hp (by norm_num)
private theorem exists_994 (hp : Nat.Prime 994) (hnp : ¬ (2 * 994 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 994 :=
  by exact absurd hp (by norm_num)
private theorem exists_995 (hp : Nat.Prime 995) (hnp : ¬ (2 * 995 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 995 :=
  by exact absurd hp (by norm_num)
private theorem exists_996 (hp : Nat.Prime 996) (hnp : ¬ (2 * 996 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 996 :=
  by exact absurd hp (by norm_num)
private theorem exists_997 (hp : Nat.Prime 997) (hnp : ¬ (2 * 997 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 997 :=
  by exact absurd (by norm_num : Nat.Prime 1993) hnp
private theorem exists_998 (hp : Nat.Prime 998) (hnp : ¬ (2 * 998 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 998 :=
  by exact absurd hp (by norm_num)
private theorem exists_999 (hp : Nat.Prime 999) (hnp : ¬ (2 * 999 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 999 :=
  by exact absurd hp (by norm_num)
private theorem exists_1000 (hp : Nat.Prime 1000) (hnp : ¬ (2 * 1000 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1000 :=
  by exact absurd hp (by norm_num)
private theorem exists_1001 (hp : Nat.Prime 1001) (hnp : ¬ (2 * 1001 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1001 :=
  by exact absurd hp (by norm_num)
private theorem exists_1002 (hp : Nat.Prime 1002) (hnp : ¬ (2 * 1002 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1002 :=
  by exact absurd hp (by norm_num)
private theorem exists_1003 (hp : Nat.Prime 1003) (hnp : ¬ (2 * 1003 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1003 :=
  by exact absurd hp (by norm_num)
private theorem exists_1004 (hp : Nat.Prime 1004) (hnp : ¬ (2 * 1004 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1004 :=
  by exact absurd hp (by norm_num)
private theorem exists_1005 (hp : Nat.Prime 1005) (hnp : ¬ (2 * 1005 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1005 :=
  by exact absurd hp (by norm_num)
private theorem exists_1006 (hp : Nat.Prime 1006) (hnp : ¬ (2 * 1006 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1006 :=
  by exact absurd hp (by norm_num)
private theorem exists_1007 (hp : Nat.Prime 1007) (hnp : ¬ (2 * 1007 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1007 :=
  by exact absurd hp (by norm_num)
private theorem exists_1008 (hp : Nat.Prime 1008) (hnp : ¬ (2 * 1008 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1008 :=
  by exact absurd hp (by norm_num)
private theorem exists_1009 (hp : Nat.Prime 1009) (hnp : ¬ (2 * 1009 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1009 :=
  by exact absurd (by norm_num : Nat.Prime 2017) hnp
private theorem exists_1010 (hp : Nat.Prime 1010) (hnp : ¬ (2 * 1010 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1010 :=
  by exact absurd hp (by norm_num)
private theorem exists_1011 (hp : Nat.Prime 1011) (hnp : ¬ (2 * 1011 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1011 :=
  by exact absurd hp (by norm_num)
private theorem exists_1012 (hp : Nat.Prime 1012) (hnp : ¬ (2 * 1012 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1012 :=
  by exact absurd hp (by norm_num)
private theorem exists_1013 (hp : Nat.Prime 1013) (hnp : ¬ (2 * 1013 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1013 :=
  ⟨23, 2003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 (hp : Nat.Prime 1014) (hnp : ¬ (2 * 1014 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1014 :=
  by exact absurd hp (by norm_num)
private theorem exists_1015 (hp : Nat.Prime 1015) (hnp : ¬ (2 * 1015 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1015 :=
  by exact absurd hp (by norm_num)
private theorem exists_1016 (hp : Nat.Prime 1016) (hnp : ¬ (2 * 1016 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1016 :=
  by exact absurd hp (by norm_num)
private theorem exists_1017 (hp : Nat.Prime 1017) (hnp : ¬ (2 * 1017 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1017 :=
  by exact absurd hp (by norm_num)
private theorem exists_1018 (hp : Nat.Prime 1018) (hnp : ¬ (2 * 1018 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1018 :=
  by exact absurd hp (by norm_num)
private theorem exists_1019 (hp : Nat.Prime 1019) (hnp : ¬ (2 * 1019 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1019 :=
  ⟨11, 2027, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 (hp : Nat.Prime 1020) (hnp : ¬ (2 * 1020 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1020 :=
  by exact absurd hp (by norm_num)
private theorem exists_1021 (hp : Nat.Prime 1021) (hnp : ¬ (2 * 1021 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1021 :=
  ⟨3, 2039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 (hp : Nat.Prime 1022) (hnp : ¬ (2 * 1022 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1022 :=
  by exact absurd hp (by norm_num)
private theorem exists_1023 (hp : Nat.Prime 1023) (hnp : ¬ (2 * 1023 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1023 :=
  by exact absurd hp (by norm_num)
private theorem exists_1024 (hp : Nat.Prime 1024) (hnp : ¬ (2 * 1024 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1024 :=
  by exact absurd hp (by norm_num)
private theorem exists_1025 (hp : Nat.Prime 1025) (hnp : ¬ (2 * 1025 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1025 :=
  by exact absurd hp (by norm_num)
private theorem exists_1026 (hp : Nat.Prime 1026) (hnp : ¬ (2 * 1026 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1026 :=
  by exact absurd hp (by norm_num)
private theorem exists_1027 (hp : Nat.Prime 1027) (hnp : ¬ (2 * 1027 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1027 :=
  by exact absurd hp (by norm_num)
private theorem exists_1028 (hp : Nat.Prime 1028) (hnp : ¬ (2 * 1028 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1028 :=
  by exact absurd hp (by norm_num)
private theorem exists_1029 (hp : Nat.Prime 1029) (hnp : ¬ (2 * 1029 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1029 :=
  by exact absurd hp (by norm_num)
private theorem exists_1030 (hp : Nat.Prime 1030) (hnp : ¬ (2 * 1030 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1030 :=
  by exact absurd hp (by norm_num)
private theorem exists_1031 (hp : Nat.Prime 1031) (hnp : ¬ (2 * 1031 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1031 :=
  ⟨23, 2039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 (hp : Nat.Prime 1032) (hnp : ¬ (2 * 1032 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1032 :=
  by exact absurd hp (by norm_num)
private theorem exists_1033 (hp : Nat.Prime 1033) (hnp : ¬ (2 * 1033 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1033 :=
  ⟨3, 2063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 (hp : Nat.Prime 1034) (hnp : ¬ (2 * 1034 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1034 :=
  by exact absurd hp (by norm_num)
private theorem exists_1035 (hp : Nat.Prime 1035) (hnp : ¬ (2 * 1035 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1035 :=
  by exact absurd hp (by norm_num)
private theorem exists_1036 (hp : Nat.Prime 1036) (hnp : ¬ (2 * 1036 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1036 :=
  by exact absurd hp (by norm_num)
private theorem exists_1037 (hp : Nat.Prime 1037) (hnp : ¬ (2 * 1037 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1037 :=
  by exact absurd hp (by norm_num)
private theorem exists_1038 (hp : Nat.Prime 1038) (hnp : ¬ (2 * 1038 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1038 :=
  by exact absurd hp (by norm_num)
private theorem exists_1039 (hp : Nat.Prime 1039) (hnp : ¬ (2 * 1039 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1039 :=
  ⟨61, 2017, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 (hp : Nat.Prime 1040) (hnp : ¬ (2 * 1040 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1040 :=
  by exact absurd hp (by norm_num)
private theorem exists_1041 (hp : Nat.Prime 1041) (hnp : ¬ (2 * 1041 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1041 :=
  by exact absurd hp (by norm_num)
private theorem exists_1042 (hp : Nat.Prime 1042) (hnp : ¬ (2 * 1042 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1042 :=
  by exact absurd hp (by norm_num)
private theorem exists_1043 (hp : Nat.Prime 1043) (hnp : ¬ (2 * 1043 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1043 :=
  by exact absurd hp (by norm_num)
private theorem exists_1044 (hp : Nat.Prime 1044) (hnp : ¬ (2 * 1044 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1044 :=
  by exact absurd hp (by norm_num)
private theorem exists_1045 (hp : Nat.Prime 1045) (hnp : ¬ (2 * 1045 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1045 :=
  by exact absurd hp (by norm_num)
private theorem exists_1046 (hp : Nat.Prime 1046) (hnp : ¬ (2 * 1046 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1046 :=
  by exact absurd hp (by norm_num)
private theorem exists_1047 (hp : Nat.Prime 1047) (hnp : ¬ (2 * 1047 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1047 :=
  by exact absurd hp (by norm_num)
private theorem exists_1048 (hp : Nat.Prime 1048) (hnp : ¬ (2 * 1048 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1048 :=
  by exact absurd hp (by norm_num)
private theorem exists_1049 (hp : Nat.Prime 1049) (hnp : ¬ (2 * 1049 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1049 :=
  ⟨11, 2087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (hp : Nat.Prime 1050) (hnp : ¬ (2 * 1050 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 1050 :=
  by exact absurd hp (by norm_num)

private theorem block_901_925 (p : ℕ) (hlo : 901 ≤ p) (hhi : p ≤ 925) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_901 h0 h1
  · exact exists_902 h0 h1
  · exact exists_903 h0 h1
  · exact exists_904 h0 h1
  · exact exists_905 h0 h1
  · exact exists_906 h0 h1
  · exact exists_907 h0 h1
  · exact exists_908 h0 h1
  · exact exists_909 h0 h1
  · exact exists_910 h0 h1
  · exact exists_911 h0 h1
  · exact exists_912 h0 h1
  · exact exists_913 h0 h1
  · exact exists_914 h0 h1
  · exact exists_915 h0 h1
  · exact exists_916 h0 h1
  · exact exists_917 h0 h1
  · exact exists_918 h0 h1
  · exact exists_919 h0 h1
  · exact exists_920 h0 h1
  · exact exists_921 h0 h1
  · exact exists_922 h0 h1
  · exact exists_923 h0 h1
  · exact exists_924 h0 h1
  · exact exists_925 h0 h1
private theorem block_926_950 (p : ℕ) (hlo : 926 ≤ p) (hhi : p ≤ 950) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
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
  · exact exists_946 h0 h1
  · exact exists_947 h0 h1
  · exact exists_948 h0 h1
  · exact exists_949 h0 h1
  · exact exists_950 h0 h1
private theorem block_951_975 (p : ℕ) (hlo : 951 ≤ p) (hhi : p ≤ 975) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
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
private theorem block_976_1000 (p : ℕ) (hlo : 976 ≤ p) (hhi : p ≤ 1000) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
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
private theorem block_1001_1025 (p : ℕ) (hlo : 1001 ≤ p) (hhi : p ≤ 1025) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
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
private theorem block_1026_1050 (p : ℕ) (hlo : 1026 ≤ p) (hhi : p ≤ 1050) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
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

private theorem of_range (p : ℕ) (hlo : 901 ≤ p) (hN : p ≤ 1050) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  rcases Nat.lt_or_ge p 926 with h926 | h926
  · exact block_901_925 p hlo (Nat.lt_succ_iff.mp h926) h0 h1
  rcases Nat.lt_or_ge p 951 with h951 | h951
  · exact block_926_950 p h926 (Nat.lt_succ_iff.mp h951) h0 h1
  rcases Nat.lt_or_ge p 976 with h976 | h976
  · exact block_951_975 p h951 (Nat.lt_succ_iff.mp h976) h0 h1
  rcases Nat.lt_or_ge p 1001 with h1001 | h1001
  · exact block_976_1000 p h976 (Nat.lt_succ_iff.mp h1001) h0 h1
  rcases Nat.lt_or_ge p 1026 with h1026 | h1026
  · exact block_1001_1025 p h1001 (Nat.lt_succ_iff.mp h1026) h0 h1
  exact block_1026_1050 p h1026 hN h0 h1

def H1 : Prop := ∀ p : ℕ, 900 < p → p ≤ 1050 → p.Prime → ¬ (2 * p - 1).Prime → ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p

def H2 : Prop := ∀ p : ℕ, 1050 < p → p.Prime → ¬ (2 * p - 1).Prime → ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p

theorem H1_holds : H1 := by
  intro p hlo hhi h0 h1
  have hl : 901 ≤ p := by omega
  exact of_range p hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a248568_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo a0 a1
  by_cases hle : p ≤ 1050
  · exact h1 p hlo hle a0 a1
  · exact h2 p (by omega) a0 a1

end OMA.R_oeis_a248568_R1_H2_R1_H2_R1_H2_R1_H2_R1
