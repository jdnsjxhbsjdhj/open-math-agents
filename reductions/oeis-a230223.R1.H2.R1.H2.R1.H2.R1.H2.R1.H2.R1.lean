import OMAReductions.R_oeis_a230223_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230223.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a230223_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a230223

private theorem exists_901 (h35 : 35 < 901) (he : Even 901) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 901 :=
  absurd he (by decide)
private theorem exists_902 (h35 : 35 < 902) (he : Even 902) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 902 :=
  by refine ⟨7, 7, 367, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_903 (h35 : 35 < 903) (he : Even 903) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 903 :=
  absurd he (by decide)
private theorem exists_904 (h35 : 35 < 904) (he : Even 904) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 904 :=
  by refine ⟨7, 7, 151, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_905 (h35 : 35 < 905) (he : Even 905) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 905 :=
  absurd he (by decide)
private theorem exists_906 (h35 : 35 < 906) (he : Even 906) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 906 :=
  by refine ⟨7, 11, 367, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_907 (h35 : 35 < 907) (he : Even 907) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 907 :=
  absurd he (by decide)
private theorem exists_908 (h35 : 35 < 908) (he : Even 908) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 908 :=
  by refine ⟨7, 7, 107, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_909 (h35 : 35 < 909) (he : Even 909) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 909 :=
  absurd he (by decide)
private theorem exists_910 (h35 : 35 < 910) (he : Even 910) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 910 :=
  by refine ⟨7, 7, 157, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_911 (h35 : 35 < 911) (he : Even 911) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 911 :=
  absurd he (by decide)
private theorem exists_912 (h35 : 35 < 912) (he : Even 912) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 912 :=
  by refine ⟨7, 11, 107, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_913 (h35 : 35 < 913) (he : Even 913) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 913 :=
  absurd he (by decide)
private theorem exists_914 (h35 : 35 < 914) (he : Even 914) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 914 :=
  by refine ⟨7, 11, 157, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_915 (h35 : 35 < 915) (he : Even 915) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 915 :=
  absurd he (by decide)
private theorem exists_916 (h35 : 35 < 916) (he : Even 916) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 916 :=
  by refine ⟨7, 19, 151, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_917 (h35 : 35 < 917) (he : Even 917) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 917 :=
  absurd he (by decide)
private theorem exists_918 (h35 : 35 < 918) (he : Even 918) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 918 :=
  by refine ⟨7, 17, 107, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_919 (h35 : 35 < 919) (he : Even 919) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 919 :=
  absurd he (by decide)
private theorem exists_920 (h35 : 35 < 920) (he : Even 920) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 920 :=
  by refine ⟨7, 17, 157, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_921 (h35 : 35 < 921) (he : Even 921) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 921 :=
  absurd he (by decide)
private theorem exists_922 (h35 : 35 < 922) (he : Even 922) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 922 :=
  by refine ⟨7, 7, 367, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_923 (h35 : 35 < 923) (he : Even 923) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 923 :=
  absurd he (by decide)
private theorem exists_924 (h35 : 35 < 924) (he : Even 924) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 924 :=
  by refine ⟨7, 7, 431, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_925 (h35 : 35 < 925) (he : Even 925) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 925 :=
  absurd he (by decide)
private theorem exists_926 (h35 : 35 < 926) (he : Even 926) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 926 :=
  by refine ⟨7, 11, 367, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_927 (h35 : 35 < 927) (he : Even 927) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 927 :=
  absurd he (by decide)
private theorem exists_928 (h35 : 35 < 928) (he : Even 928) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 928 :=
  by refine ⟨7, 11, 431, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_929 (h35 : 35 < 929) (he : Even 929) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 929 :=
  absurd he (by decide)
private theorem exists_930 (h35 : 35 < 930) (he : Even 930) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 930 :=
  by refine ⟨7, 107, 317, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_931 (h35 : 35 < 931) (he : Even 931) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 931 :=
  absurd he (by decide)
private theorem exists_932 (h35 : 35 < 932) (he : Even 932) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 932 :=
  by refine ⟨7, 7, 131, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_933 (h35 : 35 < 933) (he : Even 933) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 933 :=
  absurd he (by decide)
private theorem exists_934 (h35 : 35 < 934) (he : Even 934) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 934 :=
  by refine ⟨7, 17, 431, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_935 (h35 : 35 < 935) (he : Even 935) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 935 :=
  absurd he (by decide)
private theorem exists_936 (h35 : 35 < 936) (he : Even 936) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 936 :=
  by refine ⟨7, 11, 131, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_937 (h35 : 35 < 937) (he : Even 937) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 937 :=
  absurd he (by decide)
private theorem exists_938 (h35 : 35 < 938) (he : Even 938) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 938 :=
  by refine ⟨7, 37, 107, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_939 (h35 : 35 < 939) (he : Even 939) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 939 :=
  absurd he (by decide)
private theorem exists_940 (h35 : 35 < 940) (he : Even 940) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 940 :=
  by refine ⟨7, 37, 157, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_941 (h35 : 35 < 941) (he : Even 941) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 941 :=
  absurd he (by decide)
private theorem exists_942 (h35 : 35 < 942) (he : Even 942) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 942 :=
  by refine ⟨7, 17, 131, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_943 (h35 : 35 < 943) (he : Even 943) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 943 :=
  absurd he (by decide)
private theorem exists_944 (h35 : 35 < 944) (he : Even 944) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 944 :=
  by refine ⟨7, 7, 409, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_945 (h35 : 35 < 945) (he : Even 945) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 945 :=
  absurd he (by decide)
private theorem exists_946 (h35 : 35 < 946) (he : Even 946) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 946 :=
  by refine ⟨7, 31, 367, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_947 (h35 : 35 < 947) (he : Even 947) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 947 :=
  absurd he (by decide)
private theorem exists_948 (h35 : 35 < 948) (he : Even 948) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 948 :=
  by refine ⟨7, 11, 409, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_949 (h35 : 35 < 949) (he : Even 949) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 949 :=
  absurd he (by decide)
private theorem exists_950 (h35 : 35 < 950) (he : Even 950) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 950 :=
  by refine ⟨7, 47, 157, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_951 (h35 : 35 < 951) (he : Even 951) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 951 :=
  absurd he (by decide)
private theorem exists_952 (h35 : 35 < 952) (he : Even 952) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 952 :=
  by refine ⟨7, 7, 151, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_953 (h35 : 35 < 953) (he : Even 953) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 953 :=
  absurd he (by decide)
private theorem exists_954 (h35 : 35 < 954) (he : Even 954) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 954 :=
  by refine ⟨7, 17, 409, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_955 (h35 : 35 < 955) (he : Even 955) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 955 :=
  absurd he (by decide)
private theorem exists_956 (h35 : 35 < 956) (he : Even 956) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 956 :=
  by refine ⟨7, 11, 151, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_957 (h35 : 35 < 957) (he : Even 957) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 957 :=
  absurd he (by decide)
private theorem exists_958 (h35 : 35 < 958) (he : Even 958) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 958 :=
  by refine ⟨7, 7, 157, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_959 (h35 : 35 < 959) (he : Even 959) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 959 :=
  absurd he (by decide)
private theorem exists_960 (h35 : 35 < 960) (he : Even 960) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 960 :=
  by refine ⟨7, 59, 107, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_961 (h35 : 35 < 961) (he : Even 961) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 961 :=
  absurd he (by decide)
private theorem exists_962 (h35 : 35 < 962) (he : Even 962) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 962 :=
  by refine ⟨7, 11, 157, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_963 (h35 : 35 < 963) (he : Even 963) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 963 :=
  absurd he (by decide)
private theorem exists_964 (h35 : 35 < 964) (he : Even 964) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 964 :=
  by refine ⟨7, 7, 409, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_965 (h35 : 35 < 965) (he : Even 965) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 965 :=
  absurd he (by decide)
private theorem exists_966 (h35 : 35 < 966) (he : Even 966) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 966 :=
  by refine ⟨7, 7, 431, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_967 (h35 : 35 < 967) (he : Even 967) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 967 :=
  absurd he (by decide)
private theorem exists_968 (h35 : 35 < 968) (he : Even 968) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 968 :=
  by refine ⟨7, 11, 409, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_969 (h35 : 35 < 969) (he : Even 969) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 969 :=
  absurd he (by decide)
private theorem exists_970 (h35 : 35 < 970) (he : Even 970) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 970 :=
  by refine ⟨7, 11, 431, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_971 (h35 : 35 < 971) (he : Even 971) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 971 :=
  absurd he (by decide)
private theorem exists_972 (h35 : 35 < 972) (he : Even 972) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 972 :=
  by refine ⟨7, 7, 479, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_973 (h35 : 35 < 973) (he : Even 973) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 973 :=
  absurd he (by decide)
private theorem exists_974 (h35 : 35 < 974) (he : Even 974) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 974 :=
  by refine ⟨7, 17, 409, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_975 (h35 : 35 < 975) (he : Even 975) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 975 :=
  absurd he (by decide)
private theorem exists_976 (h35 : 35 < 976) (he : Even 976) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 976 :=
  by refine ⟨7, 11, 479, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_977 (h35 : 35 < 977) (he : Even 977) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 977 :=
  absurd he (by decide)
private theorem exists_978 (h35 : 35 < 978) (he : Even 978) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 978 :=
  by refine ⟨7, 19, 431, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_979 (h35 : 35 < 979) (he : Even 979) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 979 :=
  absurd he (by decide)
private theorem exists_980 (h35 : 35 < 980) (he : Even 980) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 980 :=
  by refine ⟨7, 79, 107, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_981 (h35 : 35 < 981) (he : Even 981) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 981 :=
  absurd he (by decide)
private theorem exists_982 (h35 : 35 < 982) (he : Even 982) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 982 :=
  by refine ⟨7, 7, 229, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_983 (h35 : 35 < 983) (he : Even 983) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 983 :=
  absurd he (by decide)
private theorem exists_984 (h35 : 35 < 984) (he : Even 984) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 984 :=
  by refine ⟨7, 19, 479, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_985 (h35 : 35 < 985) (he : Even 985) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 985 :=
  absurd he (by decide)
private theorem exists_986 (h35 : 35 < 986) (he : Even 986) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 986 :=
  by refine ⟨7, 7, 431, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_987 (h35 : 35 < 987) (he : Even 987) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 987 :=
  absurd he (by decide)
private theorem exists_988 (h35 : 35 < 988) (he : Even 988) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 988 :=
  by refine ⟨7, 31, 409, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_989 (h35 : 35 < 989) (he : Even 989) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 989 :=
  absurd he (by decide)
private theorem exists_990 (h35 : 35 < 990) (he : Even 990) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 990 :=
  by refine ⟨7, 11, 431, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_991 (h35 : 35 < 991) (he : Even 991) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 991 :=
  absurd he (by decide)
private theorem exists_992 (h35 : 35 < 992) (he : Even 992) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 992 :=
  by refine ⟨7, 7, 479, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_993 (h35 : 35 < 993) (he : Even 993) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 993 :=
  absurd he (by decide)
private theorem exists_994 (h35 : 35 < 994) (he : Even 994) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 994 :=
  by refine ⟨7, 19, 229, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_995 (h35 : 35 < 995) (he : Even 995) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 995 :=
  absurd he (by decide)
private theorem exists_996 (h35 : 35 < 996) (he : Even 996) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 996 :=
  by refine ⟨7, 11, 479, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_997 (h35 : 35 < 997) (he : Even 997) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 997 :=
  absurd he (by decide)
private theorem exists_998 (h35 : 35 < 998) (he : Even 998) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 998 :=
  by refine ⟨7, 19, 431, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_999 (h35 : 35 < 999) (he : Even 999) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 999 :=
  absurd he (by decide)
private theorem exists_1000 (h35 : 35 < 1000) (he : Even 1000) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1000 :=
  by refine ⟨7, 131, 431, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1001 (h35 : 35 < 1001) (he : Even 1001) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1001 :=
  absurd he (by decide)
private theorem exists_1002 (h35 : 35 < 1002) (he : Even 1002) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1002 :=
  by refine ⟨7, 17, 479, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1003 (h35 : 35 < 1003) (he : Even 1003) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1003 :=
  absurd he (by decide)
private theorem exists_1004 (h35 : 35 < 1004) (he : Even 1004) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1004 :=
  by refine ⟨7, 19, 479, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1005 (h35 : 35 < 1005) (he : Even 1005) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1005 :=
  absurd he (by decide)
private theorem exists_1006 (h35 : 35 < 1006) (he : Even 1006) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1006 :=
  by refine ⟨7, 31, 229, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1007 (h35 : 35 < 1007) (he : Even 1007) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1007 :=
  absurd he (by decide)
private theorem exists_1008 (h35 : 35 < 1008) (he : Even 1008) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1008 :=
  by refine ⟨7, 107, 107, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1009 (h35 : 35 < 1009) (he : Even 1009) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1009 :=
  absurd he (by decide)
private theorem exists_1010 (h35 : 35 < 1010) (he : Even 1010) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1010 :=
  by refine ⟨7, 31, 431, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1011 (h35 : 35 < 1011) (he : Even 1011) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1011 :=
  absurd he (by decide)
private theorem exists_1012 (h35 : 35 < 1012) (he : Even 1012) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1012 :=
  by refine ⟨7, 7, 499, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1013 (h35 : 35 < 1013) (he : Even 1013) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1013 :=
  absurd he (by decide)
private theorem exists_1014 (h35 : 35 < 1014) (he : Even 1014) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1014 :=
  by refine ⟨7, 7, 479, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1015 (h35 : 35 < 1015) (he : Even 1015) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1015 :=
  absurd he (by decide)
private theorem exists_1016 (h35 : 35 < 1016) (he : Even 1016) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1016 :=
  by refine ⟨7, 11, 499, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1017 (h35 : 35 < 1017) (he : Even 1017) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1017 :=
  absurd he (by decide)
private theorem exists_1018 (h35 : 35 < 1018) (he : Even 1018) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1018 :=
  by refine ⟨7, 11, 479, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1019 (h35 : 35 < 1019) (he : Even 1019) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1019 :=
  absurd he (by decide)
private theorem exists_1020 (h35 : 35 < 1020) (he : Even 1020) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1020 :=
  by refine ⟨7, 151, 431, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1021 (h35 : 35 < 1021) (he : Even 1021) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1021 :=
  absurd he (by decide)
private theorem exists_1022 (h35 : 35 < 1022) (he : Even 1022) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1022 :=
  by refine ⟨7, 17, 499, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1023 (h35 : 35 < 1023) (he : Even 1023) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1023 :=
  absurd he (by decide)
private theorem exists_1024 (h35 : 35 < 1024) (he : Even 1024) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1024 :=
  by refine ⟨7, 17, 479, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1025 (h35 : 35 < 1025) (he : Even 1025) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1025 :=
  absurd he (by decide)
private theorem exists_1026 (h35 : 35 < 1026) (he : Even 1026) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1026 :=
  by refine ⟨7, 19, 479, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1027 (h35 : 35 < 1027) (he : Even 1027) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1027 :=
  absurd he (by decide)
private theorem exists_1028 (h35 : 35 < 1028) (he : Even 1028) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1028 :=
  by refine ⟨7, 131, 151, 739, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1029 (h35 : 35 < 1029) (he : Even 1029) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1029 :=
  absurd he (by decide)
private theorem exists_1030 (h35 : 35 < 1030) (he : Even 1030) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1030 :=
  by refine ⟨7, 7, 229, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1031 (h35 : 35 < 1031) (he : Even 1031) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1031 :=
  absurd he (by decide)
private theorem exists_1032 (h35 : 35 < 1032) (he : Even 1032) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1032 :=
  by refine ⟨7, 47, 479, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1033 (h35 : 35 < 1033) (he : Even 1033) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1033 :=
  absurd he (by decide)
private theorem exists_1034 (h35 : 35 < 1034) (he : Even 1034) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1034 :=
  by refine ⟨7, 7, 479, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1035 (h35 : 35 < 1035) (he : Even 1035) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1035 :=
  absurd he (by decide)
private theorem exists_1036 (h35 : 35 < 1036) (he : Even 1036) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1036 :=
  by refine ⟨7, 31, 499, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1037 (h35 : 35 < 1037) (he : Even 1037) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1037 :=
  absurd he (by decide)
private theorem exists_1038 (h35 : 35 < 1038) (he : Even 1038) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1038 :=
  by refine ⟨7, 11, 479, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1039 (h35 : 35 < 1039) (he : Even 1039) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1039 :=
  absurd he (by decide)
private theorem exists_1040 (h35 : 35 < 1040) (he : Even 1040) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1040 :=
  by refine ⟨7, 17, 229, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1041 (h35 : 35 < 1041) (he : Even 1041) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1041 :=
  absurd he (by decide)
private theorem exists_1042 (h35 : 35 < 1042) (he : Even 1042) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1042 :=
  by refine ⟨7, 19, 229, 787, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1043 (h35 : 35 < 1043) (he : Even 1043) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1043 :=
  absurd he (by decide)
private theorem exists_1044 (h35 : 35 < 1044) (he : Even 1044) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1044 :=
  by refine ⟨7, 17, 479, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1045 (h35 : 35 < 1045) (he : Even 1045) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1045 :=
  absurd he (by decide)
private theorem exists_1046 (h35 : 35 < 1046) (he : Even 1046) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1046 :=
  by refine ⟨7, 19, 479, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1047 (h35 : 35 < 1047) (he : Even 1047) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1047 :=
  absurd he (by decide)
private theorem exists_1048 (h35 : 35 < 1048) (he : Even 1048) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1048 :=
  by refine ⟨7, 131, 431, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_1049 (h35 : 35 < 1049) (he : Even 1049) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1049 :=
  absurd he (by decide)
private theorem exists_1050 (h35 : 35 < 1050) (he : Even 1050) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 1050 :=
  by refine ⟨7, 317, 317, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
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
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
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
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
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
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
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
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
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
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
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

private theorem of_range (n : ℕ) (hlo : 901 ≤ n) (hN : n ≤ 1050) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n hlo (Nat.lt_succ_iff.mp h926) h0 h1
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact block_926_950 n h926 (Nat.lt_succ_iff.mp h951) h0 h1
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n h951 (Nat.lt_succ_iff.mp h976) h0 h1
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001) h0 h1
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026) h0 h1
  exact block_1026_1050 n h1026 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → 35 < n → Even n → ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n

def H2 : Prop := ∀ n : ℕ, 1050 < n → 35 < n → Even n → ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a230223_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a230223_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
