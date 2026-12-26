import OMAReductions.R_oeis_a259940_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a259940.R1.H2.R1.H2.R1.H2.R1.H2.R1 at a = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a259940_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a259940

private theorem exists_901 (ha : InA 901) (_h1a : 1 < 901) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 901 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=405901) (n:=811802) (by norm_num) (by norm_num) (by norm_num) : ¬InA 901)
private theorem exists_902 (ha : InA 902) (_h1a : 1 < 902) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 902 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=162721) (n:=813605) (by norm_num) (by norm_num) (by norm_num) : ¬InA 902)
private theorem exists_903 (ha : InA 903) (_h1a : 1 < 903) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 903 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=407705) (n:=815410) (by norm_num) (by norm_num) (by norm_num) : ¬InA 903)
private theorem exists_904 (ha : InA 904) (_h1a : 1 < 904) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 904 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=61) (b:=13397) (n:=817217) (by norm_num) (by norm_num) (by norm_num) : ¬InA 904)
private theorem exists_905 (ha : InA 905) (_h1a : 1 < 905) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 905 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=409513) (n:=819026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 905)
private theorem exists_906 (ha : InA 906) (_h1a : 1 < 906) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 906 = b + c :=
  ⟨16, 890, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_907 (ha : InA 907) (_h1a : 1 < 907) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 907 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=411325) (n:=822650) (by norm_num) (by norm_num) (by norm_num) : ¬InA 907)
private theorem exists_908 (ha : InA 908) (_h1a : 1 < 908) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 908 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=164893) (n:=824465) (by norm_num) (by norm_num) (by norm_num) : ¬InA 908)
private theorem exists_909 (ha : InA 909) (_h1a : 1 < 909) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 909 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=413141) (n:=826282) (by norm_num) (by norm_num) (by norm_num) : ¬InA 909)
private theorem exists_910 (ha : InA 910) (_h1a : 1 < 910) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 910 = b + c :=
  ⟨4, 906, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_911 (ha : InA 911) (_h1a : 1 < 911) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 911 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=414961) (n:=829922) (by norm_num) (by norm_num) (by norm_num) : ¬InA 911)
private theorem exists_912 (ha : InA 912) (_h1a : 1 < 912) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 912 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=166349) (n:=831745) (by norm_num) (by norm_num) (by norm_num) : ¬InA 912)
private theorem exists_913 (ha : InA 913) (_h1a : 1 < 913) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 913 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=416785) (n:=833570) (by norm_num) (by norm_num) (by norm_num) : ¬InA 913)
private theorem exists_914 (ha : InA 914) (_h1a : 1 < 914) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 914 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=49141) (n:=835397) (by norm_num) (by norm_num) (by norm_num) : ¬InA 914)
private theorem exists_915 (ha : InA 915) (_h1a : 1 < 915) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 915 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=418613) (n:=837226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 915)
private theorem exists_916 (ha : InA 916) (_h1a : 1 < 916) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 916 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=29) (b:=28933) (n:=839057) (by norm_num) (by norm_num) (by norm_num) : ¬InA 916)
private theorem exists_917 (ha : InA 917) (_h1a : 1 < 917) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 917 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=420445) (n:=840890) (by norm_num) (by norm_num) (by norm_num) : ¬InA 917)
private theorem exists_918 (ha : InA 918) (_h1a : 1 < 918) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 918 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=168545) (n:=842725) (by norm_num) (by norm_num) (by norm_num) : ¬InA 918)
private theorem exists_919 (ha : InA 919) (_h1a : 1 < 919) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 919 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=422281) (n:=844562) (by norm_num) (by norm_num) (by norm_num) : ¬InA 919)
private theorem exists_920 (ha : InA 920) (_h1a : 1 < 920) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 920 = b + c :=
  ⟨10, 910, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_921 (ha : InA 921) (_h1a : 1 < 921) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 921 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=424121) (n:=848242) (by norm_num) (by norm_num) (by norm_num) : ¬InA 921)
private theorem exists_922 (ha : InA 922) (_h1a : 1 < 922) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 922 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=170017) (n:=850085) (by norm_num) (by norm_num) (by norm_num) : ¬InA 922)
private theorem exists_923 (ha : InA 923) (_h1a : 1 < 923) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 923 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=425965) (n:=851930) (by norm_num) (by norm_num) (by norm_num) : ¬InA 923)
private theorem exists_924 (ha : InA 924) (_h1a : 1 < 924) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 924 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=53) (b:=16109) (n:=853777) (by norm_num) (by norm_num) (by norm_num) : ¬InA 924)
private theorem exists_925 (ha : InA 925) (_h1a : 1 < 925) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 925 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=427813) (n:=855626) (by norm_num) (by norm_num) (by norm_num) : ¬InA 925)
private theorem exists_926 (ha : InA 926) (_h1a : 1 < 926) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 926 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=61) (b:=14057) (n:=857477) (by norm_num) (by norm_num) (by norm_num) : ¬InA 926)
private theorem exists_927 (ha : InA 927) (_h1a : 1 < 927) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 927 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=429665) (n:=859330) (by norm_num) (by norm_num) (by norm_num) : ¬InA 927)
private theorem exists_928 (ha : InA 928) (_h1a : 1 < 928) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 928 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=172237) (n:=861185) (by norm_num) (by norm_num) (by norm_num) : ¬InA 928)
private theorem exists_929 (ha : InA 929) (_h1a : 1 < 929) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 929 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=431521) (n:=863042) (by norm_num) (by norm_num) (by norm_num) : ¬InA 929)
private theorem exists_930 (ha : InA 930) (_h1a : 1 < 930) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 930 = b + c :=
  ⟨10, 920, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_931 (ha : InA 931) (_h1a : 1 < 931) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 931 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=433381) (n:=866762) (by norm_num) (by norm_num) (by norm_num) : ¬InA 931)
private theorem exists_932 (ha : InA 932) (_h1a : 1 < 932) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 932 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=173725) (n:=868625) (by norm_num) (by norm_num) (by norm_num) : ¬InA 932)
private theorem exists_933 (ha : InA 933) (_h1a : 1 < 933) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 933 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=435245) (n:=870490) (by norm_num) (by norm_num) (by norm_num) : ¬InA 933)
private theorem exists_934 (ha : InA 934) (_h1a : 1 < 934) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 934 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=41) (b:=21277) (n:=872357) (by norm_num) (by norm_num) (by norm_num) : ¬InA 934)
private theorem exists_935 (ha : InA 935) (_h1a : 1 < 935) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 935 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=437113) (n:=874226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 935)
private theorem exists_936 (ha : InA 936) (_h1a : 1 < 936) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 936 = b + c :=
  ⟨6, 930, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_937 (ha : InA 937) (_h1a : 1 < 937) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 937 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=438985) (n:=877970) (by norm_num) (by norm_num) (by norm_num) : ¬InA 937)
private theorem exists_938 (ha : InA 938) (_h1a : 1 < 938) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 938 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=175969) (n:=879845) (by norm_num) (by norm_num) (by norm_num) : ¬InA 938)
private theorem exists_939 (ha : InA 939) (_h1a : 1 < 939) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 939 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=440861) (n:=881722) (by norm_num) (by norm_num) (by norm_num) : ¬InA 939)
private theorem exists_940 (ha : InA 940) (_h1a : 1 < 940) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 940 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=29) (b:=30469) (n:=883601) (by norm_num) (by norm_num) (by norm_num) : ¬InA 940)
private theorem exists_941 (ha : InA 941) (_h1a : 1 < 941) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 941 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=442741) (n:=885482) (by norm_num) (by norm_num) (by norm_num) : ¬InA 941)
private theorem exists_942 (ha : InA 942) (_h1a : 1 < 942) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 942 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=177473) (n:=887365) (by norm_num) (by norm_num) (by norm_num) : ¬InA 942)
private theorem exists_943 (ha : InA 943) (_h1a : 1 < 943) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 943 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=444625) (n:=889250) (by norm_num) (by norm_num) (by norm_num) : ¬InA 943)
private theorem exists_944 (ha : InA 944) (_h1a : 1 < 944) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 944 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=68549) (n:=891137) (by norm_num) (by norm_num) (by norm_num) : ¬InA 944)
private theorem exists_945 (ha : InA 945) (_h1a : 1 < 945) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 945 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=446513) (n:=893026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 945)
private theorem exists_946 (ha : InA 946) (_h1a : 1 < 946) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 946 = b + c :=
  ⟨10, 936, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_947 (ha : InA 947) (_h1a : 1 < 947) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 947 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=448405) (n:=896810) (by norm_num) (by norm_num) (by norm_num) : ¬InA 947)
private theorem exists_948 (ha : InA 948) (_h1a : 1 < 948) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 948 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=179741) (n:=898705) (by norm_num) (by norm_num) (by norm_num) : ¬InA 948)
private theorem exists_949 (ha : InA 949) (_h1a : 1 < 949) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 949 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=450301) (n:=900602) (by norm_num) (by norm_num) (by norm_num) : ¬InA 949)
private theorem exists_950 (ha : InA 950) (_h1a : 1 < 950) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 950 = b + c :=
  ⟨4, 946, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_951 (ha : InA 951) (_h1a : 1 < 951) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 951 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=452201) (n:=904402) (by norm_num) (by norm_num) (by norm_num) : ¬InA 951)
private theorem exists_952 (ha : InA 952) (_h1a : 1 < 952) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 952 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=181261) (n:=906305) (by norm_num) (by norm_num) (by norm_num) : ¬InA 952)
private theorem exists_953 (ha : InA 953) (_h1a : 1 < 953) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 953 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=454105) (n:=908210) (by norm_num) (by norm_num) (by norm_num) : ¬InA 953)
private theorem exists_954 (ha : InA 954) (_h1a : 1 < 954) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 954 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=70009) (n:=910117) (by norm_num) (by norm_num) (by norm_num) : ¬InA 954)
private theorem exists_955 (ha : InA 955) (_h1a : 1 < 955) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 955 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=456013) (n:=912026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 955)
private theorem exists_956 (ha : InA 956) (_h1a : 1 < 956) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 956 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=53761) (n:=913937) (by norm_num) (by norm_num) (by norm_num) : ¬InA 956)
private theorem exists_957 (ha : InA 957) (_h1a : 1 < 957) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 957 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=457925) (n:=915850) (by norm_num) (by norm_num) (by norm_num) : ¬InA 957)
private theorem exists_958 (ha : InA 958) (_h1a : 1 < 958) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 958 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=183553) (n:=917765) (by norm_num) (by norm_num) (by norm_num) : ¬InA 958)
private theorem exists_959 (ha : InA 959) (_h1a : 1 < 959) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 959 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=459841) (n:=919682) (by norm_num) (by norm_num) (by norm_num) : ¬InA 959)
private theorem exists_960 (ha : InA 960) (_h1a : 1 < 960) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 960 = b + c :=
  ⟨10, 950, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_961 (ha : InA 961) (_h1a : 1 < 961) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 961 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=461761) (n:=923522) (by norm_num) (by norm_num) (by norm_num) : ¬InA 961)
private theorem exists_962 (ha : InA 962) (_h1a : 1 < 962) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 962 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=185089) (n:=925445) (by norm_num) (by norm_num) (by norm_num) : ¬InA 962)
private theorem exists_963 (ha : InA 963) (_h1a : 1 < 963) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 963 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=463685) (n:=927370) (by norm_num) (by norm_num) (by norm_num) : ¬InA 963)
private theorem exists_964 (ha : InA 964) (_h1a : 1 < 964) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 964 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=313) (b:=2969) (n:=929297) (by norm_num) (by norm_num) (by norm_num) : ¬InA 964)
private theorem exists_965 (ha : InA 965) (_h1a : 1 < 965) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 965 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=465613) (n:=931226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 965)
private theorem exists_966 (ha : InA 966) (_h1a : 1 < 966) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 966 = b + c :=
  ⟨6, 960, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_967 (ha : InA 967) (_h1a : 1 < 967) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 967 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=467545) (n:=935090) (by norm_num) (by norm_num) (by norm_num) : ¬InA 967)
private theorem exists_968 (ha : InA 968) (_h1a : 1 < 968) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 968 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=187405) (n:=937025) (by norm_num) (by norm_num) (by norm_num) : ¬InA 968)
private theorem exists_969 (ha : InA 969) (_h1a : 1 < 969) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 969 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=469481) (n:=938962) (by norm_num) (by norm_num) (by norm_num) : ¬InA 969)
private theorem exists_970 (ha : InA 970) (_h1a : 1 < 970) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 970 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=72377) (n:=940901) (by norm_num) (by norm_num) (by norm_num) : ¬InA 970)
private theorem exists_971 (ha : InA 971) (_h1a : 1 < 971) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 971 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=471421) (n:=942842) (by norm_num) (by norm_num) (by norm_num) : ¬InA 971)
private theorem exists_972 (ha : InA 972) (_h1a : 1 < 972) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 972 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=188957) (n:=944785) (by norm_num) (by norm_num) (by norm_num) : ¬InA 972)
private theorem exists_973 (ha : InA 973) (_h1a : 1 < 973) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 973 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=473365) (n:=946730) (by norm_num) (by norm_num) (by norm_num) : ¬InA 973)
private theorem exists_974 (ha : InA 974) (_h1a : 1 < 974) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 974 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=29) (b:=32713) (n:=948677) (by norm_num) (by norm_num) (by norm_num) : ¬InA 974)
private theorem exists_975 (ha : InA 975) (_h1a : 1 < 975) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 975 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=475313) (n:=950626) (by norm_num) (by norm_num) (by norm_num) : ¬InA 975)
private theorem exists_976 (ha : InA 976) (_h1a : 1 < 976) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 976 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=73) (b:=13049) (n:=952577) (by norm_num) (by norm_num) (by norm_num) : ¬InA 976)
private theorem exists_977 (ha : InA 977) (_h1a : 1 < 977) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 977 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=477265) (n:=954530) (by norm_num) (by norm_num) (by norm_num) : ¬InA 977)
private theorem exists_978 (ha : InA 978) (_h1a : 1 < 978) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 978 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=191297) (n:=956485) (by norm_num) (by norm_num) (by norm_num) : ¬InA 978)
private theorem exists_979 (ha : InA 979) (_h1a : 1 < 979) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 979 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=479221) (n:=958442) (by norm_num) (by norm_num) (by norm_num) : ¬InA 979)
private theorem exists_980 (ha : InA 980) (_h1a : 1 < 980) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 980 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=73877) (n:=960401) (by norm_num) (by norm_num) (by norm_num) : ¬InA 980)
private theorem exists_981 (ha : InA 981) (_h1a : 1 < 981) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 981 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=481181) (n:=962362) (by norm_num) (by norm_num) (by norm_num) : ¬InA 981)
private theorem exists_982 (ha : InA 982) (_h1a : 1 < 982) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 982 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=192865) (n:=964325) (by norm_num) (by norm_num) (by norm_num) : ¬InA 982)
private theorem exists_983 (ha : InA 983) (_h1a : 1 < 983) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 983 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=483145) (n:=966290) (by norm_num) (by norm_num) (by norm_num) : ¬InA 983)
private theorem exists_984 (ha : InA 984) (_h1a : 1 < 984) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 984 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=53) (b:=18269) (n:=968257) (by norm_num) (by norm_num) (by norm_num) : ¬InA 984)
private theorem exists_985 (ha : InA 985) (_h1a : 1 < 985) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 985 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=485113) (n:=970226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 985)
private theorem exists_986 (ha : InA 986) (_h1a : 1 < 986) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 986 = b + c :=
  ⟨20, 966, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_987 (ha : InA 987) (_h1a : 1 < 987) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 987 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=487085) (n:=974170) (by norm_num) (by norm_num) (by norm_num) : ¬InA 987)
private theorem exists_988 (ha : InA 988) (_h1a : 1 < 988) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 988 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=195229) (n:=976145) (by norm_num) (by norm_num) (by norm_num) : ¬InA 988)
private theorem exists_989 (ha : InA 989) (_h1a : 1 < 989) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 989 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=489061) (n:=978122) (by norm_num) (by norm_num) (by norm_num) : ¬InA 989)
private theorem exists_990 (ha : InA 990) (_h1a : 1 < 990) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 990 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=57653) (n:=980101) (by norm_num) (by norm_num) (by norm_num) : ¬InA 990)
private theorem exists_991 (ha : InA 991) (_h1a : 1 < 991) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 991 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=491041) (n:=982082) (by norm_num) (by norm_num) (by norm_num) : ¬InA 991)
private theorem exists_992 (ha : InA 992) (_h1a : 1 < 992) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 992 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=196813) (n:=984065) (by norm_num) (by norm_num) (by norm_num) : ¬InA 992)
private theorem exists_993 (ha : InA 993) (_h1a : 1 < 993) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 993 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=493025) (n:=986050) (by norm_num) (by norm_num) (by norm_num) : ¬InA 993)
private theorem exists_994 (ha : InA 994) (_h1a : 1 < 994) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 994 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=269) (b:=3673) (n:=988037) (by norm_num) (by norm_num) (by norm_num) : ¬InA 994)
private theorem exists_995 (ha : InA 995) (_h1a : 1 < 995) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 995 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=495013) (n:=990026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 995)
private theorem exists_996 (ha : InA 996) (_h1a : 1 < 996) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 996 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=76309) (n:=992017) (by norm_num) (by norm_num) (by norm_num) : ¬InA 996)
private theorem exists_997 (ha : InA 997) (_h1a : 1 < 997) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 997 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=497005) (n:=994010) (by norm_num) (by norm_num) (by norm_num) : ¬InA 997)
private theorem exists_998 (ha : InA 998) (_h1a : 1 < 998) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 998 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=199201) (n:=996005) (by norm_num) (by norm_num) (by norm_num) : ¬InA 998)
private theorem exists_999 (ha : InA 999) (_h1a : 1 < 999) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 999 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=499001) (n:=998002) (by norm_num) (by norm_num) (by norm_num) : ¬InA 999)
private theorem exists_1000 (ha : InA 1000) (_h1a : 1 < 1000) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1000 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=101) (b:=9901) (n:=1000001) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1000)
private theorem exists_1001 (ha : InA 1001) (_h1a : 1 < 1001) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1001 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=501001) (n:=1002002) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1001)
private theorem exists_1002 (ha : InA 1002) (_h1a : 1 < 1002) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1002 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=200801) (n:=1004005) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1002)
private theorem exists_1003 (ha : InA 1003) (_h1a : 1 < 1003) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1003 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=503005) (n:=1006010) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1003)
private theorem exists_1004 (ha : InA 1004) (_h1a : 1 < 1004) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1004 = b + c :=
  ⟨54, 950, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_1005 (ha : InA 1005) (_h1a : 1 < 1005) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1005 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=505013) (n:=1010026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1005)
private theorem exists_1006 (ha : InA 1006) (_h1a : 1 < 1006) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1006 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=77849) (n:=1012037) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1006)
private theorem exists_1007 (ha : InA 1007) (_h1a : 1 < 1007) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1007 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=507025) (n:=1014050) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1007)
private theorem exists_1008 (ha : InA 1008) (_h1a : 1 < 1008) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1008 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=203213) (n:=1016065) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1008)
private theorem exists_1009 (ha : InA 1009) (_h1a : 1 < 1009) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1009 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=509041) (n:=1018082) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1009)
private theorem exists_1010 (ha : InA 1010) (_h1a : 1 < 1010) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1010 = b + c :=
  ⟨6, 1004, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_1011 (ha : InA 1011) (_h1a : 1 < 1011) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1011 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=511061) (n:=1022122) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1011)
private theorem exists_1012 (ha : InA 1012) (_h1a : 1 < 1012) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1012 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=204829) (n:=1024145) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1012)
private theorem exists_1013 (ha : InA 1013) (_h1a : 1 < 1013) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1013 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=513085) (n:=1026170) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1013)
private theorem exists_1014 (ha : InA 1014) (_h1a : 1 < 1014) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1014 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=109) (b:=9433) (n:=1028197) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1014)
private theorem exists_1015 (ha : InA 1015) (_h1a : 1 < 1015) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1015 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=515113) (n:=1030226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1015)
private theorem exists_1016 (ha : InA 1016) (_h1a : 1 < 1016) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1016 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=60721) (n:=1032257) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1016)
private theorem exists_1017 (ha : InA 1017) (_h1a : 1 < 1017) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1017 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=517145) (n:=1034290) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1017)
private theorem exists_1018 (ha : InA 1018) (_h1a : 1 < 1018) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1018 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=207265) (n:=1036325) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1018)
private theorem exists_1019 (ha : InA 1019) (_h1a : 1 < 1019) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1019 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=519181) (n:=1038362) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1019)
private theorem exists_1020 (ha : InA 1020) (_h1a : 1 < 1020) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1020 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=101) (b:=10301) (n:=1040401) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1020)
private theorem exists_1021 (ha : InA 1021) (_h1a : 1 < 1021) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1021 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=521221) (n:=1042442) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1021)
private theorem exists_1022 (ha : InA 1022) (_h1a : 1 < 1022) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1022 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=208897) (n:=1044485) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1022)
private theorem exists_1023 (ha : InA 1023) (_h1a : 1 < 1023) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1023 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=523265) (n:=1046530) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1023)
private theorem exists_1024 (ha : InA 1024) (_h1a : 1 < 1024) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1024 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=61681) (n:=1048577) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1024)
private theorem exists_1025 (ha : InA 1025) (_h1a : 1 < 1025) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1025 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=525313) (n:=1050626) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1025)
private theorem exists_1026 (ha : InA 1026) (_h1a : 1 < 1026) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1026 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=61) (b:=17257) (n:=1052677) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1026)
private theorem exists_1027 (ha : InA 1027) (_h1a : 1 < 1027) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1027 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=527365) (n:=1054730) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1027)
private theorem exists_1028 (ha : InA 1028) (_h1a : 1 < 1028) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1028 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=211357) (n:=1056785) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1028)
private theorem exists_1029 (ha : InA 1029) (_h1a : 1 < 1029) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1029 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=529421) (n:=1058842) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1029)
private theorem exists_1030 (ha : InA 1030) (_h1a : 1 < 1030) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1030 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=37) (b:=28673) (n:=1060901) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1030)
private theorem exists_1031 (ha : InA 1031) (_h1a : 1 < 1031) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1031 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=531481) (n:=1062962) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1031)
private theorem exists_1032 (ha : InA 1032) (_h1a : 1 < 1032) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1032 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=213005) (n:=1065025) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1032)
private theorem exists_1033 (ha : InA 1033) (_h1a : 1 < 1033) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1033 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=533545) (n:=1067090) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1033)
private theorem exists_1034 (ha : InA 1034) (_h1a : 1 < 1034) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1034 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=41) (b:=26077) (n:=1069157) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1034)
private theorem exists_1035 (ha : InA 1035) (_h1a : 1 < 1035) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1035 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=535613) (n:=1071226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1035)
private theorem exists_1036 (ha : InA 1036) (_h1a : 1 < 1036) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1036 = b + c :=
  ⟨26, 1010, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_1037 (ha : InA 1037) (_h1a : 1 < 1037) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1037 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=537685) (n:=1075370) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1037)
private theorem exists_1038 (ha : InA 1038) (_h1a : 1 < 1038) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1038 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=215489) (n:=1077445) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1038)
private theorem exists_1039 (ha : InA 1039) (_h1a : 1 < 1039) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1039 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=539761) (n:=1079522) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1039)
private theorem exists_1040 (ha : InA 1040) (_h1a : 1 < 1040) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1040 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=617) (b:=1753) (n:=1081601) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1040)
private theorem exists_1041 (ha : InA 1041) (_h1a : 1 < 1041) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1041 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=541841) (n:=1083682) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1041)
private theorem exists_1042 (ha : InA 1042) (_h1a : 1 < 1042) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1042 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=217153) (n:=1085765) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1042)
private theorem exists_1043 (ha : InA 1043) (_h1a : 1 < 1043) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1043 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=543925) (n:=1087850) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1043)
private theorem exists_1044 (ha : InA 1044) (_h1a : 1 < 1044) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1044 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=257) (b:=4241) (n:=1089937) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1044)
private theorem exists_1045 (ha : InA 1045) (_h1a : 1 < 1045) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1045 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=546013) (n:=1092026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1045)
private theorem exists_1046 (ha : InA 1046) (_h1a : 1 < 1046) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1046 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=193) (b:=5669) (n:=1094117) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1046)
private theorem exists_1047 (ha : InA 1047) (_h1a : 1 < 1047) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1047 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=548105) (n:=1096210) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1047)
private theorem exists_1048 (ha : InA 1048) (_h1a : 1 < 1048) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1048 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=219661) (n:=1098305) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1048)
private theorem exists_1049 (ha : InA 1049) (_h1a : 1 < 1049) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1049 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=550201) (n:=1100402) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1049)
private theorem exists_1050 (ha : InA 1050) (_h1a : 1 < 1050) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 1050 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=64853) (n:=1102501) (by norm_num) (by norm_num) (by norm_num) : ¬InA 1050)

private theorem block_901_925 (a : ℕ) (hlo : 901 ≤ a) (hhi : a ≤ 925) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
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
private theorem block_926_950 (a : ℕ) (hlo : 926 ≤ a) (hhi : a ≤ 950) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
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
private theorem block_951_975 (a : ℕ) (hlo : 951 ≤ a) (hhi : a ≤ 975) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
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
private theorem block_976_1000 (a : ℕ) (hlo : 976 ≤ a) (hhi : a ≤ 1000) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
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
private theorem block_1001_1025 (a : ℕ) (hlo : 1001 ≤ a) (hhi : a ≤ 1025) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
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
private theorem block_1026_1050 (a : ℕ) (hlo : 1026 ≤ a) (hhi : a ≤ 1050) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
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

private theorem of_range (a : ℕ) (hlo : 901 ≤ a) (hN : a ≤ 1050) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  rcases Nat.lt_or_ge a 926 with h926 | h926
  · exact block_901_925 a hlo (Nat.lt_succ_iff.mp h926) h0 h1
  rcases Nat.lt_or_ge a 951 with h951 | h951
  · exact block_926_950 a h926 (Nat.lt_succ_iff.mp h951) h0 h1
  rcases Nat.lt_or_ge a 976 with h976 | h976
  · exact block_951_975 a h951 (Nat.lt_succ_iff.mp h976) h0 h1
  rcases Nat.lt_or_ge a 1001 with h1001 | h1001
  · exact block_976_1000 a h976 (Nat.lt_succ_iff.mp h1001) h0 h1
  rcases Nat.lt_or_ge a 1026 with h1026 | h1026
  · exact block_1001_1025 a h1001 (Nat.lt_succ_iff.mp h1026) h0 h1
  exact block_1026_1050 a h1026 hN h0 h1

def H1 : Prop := ∀ a : ℕ, 900 < a → a ≤ 1050 → InA a → 1 < a → ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c

def H2 : Prop := ∀ a : ℕ, 1050 < a → InA a → 1 < a → ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c

theorem H1_holds : H1 := by
  intro a hlo hhi h0 h1
  have hl : 901 ≤ a := by omega
  exact of_range a hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a259940_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 a hlo a0 a1
  by_cases hle : a ≤ 1050
  · exact h1 a hlo hle a0 a1
  · exact h2 a (by omega) a0 a1

end OMA.R_oeis_a259940_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
