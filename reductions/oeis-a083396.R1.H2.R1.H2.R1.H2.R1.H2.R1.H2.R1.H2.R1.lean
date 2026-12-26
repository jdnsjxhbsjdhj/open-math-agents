import OMAReductions.R_oeis_a083396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a083396.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a083396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_901 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 901) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_902 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 902) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_903 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 903) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_904 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 904) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_905 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 905) :=
  ⟨391, ⟨17, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_906 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 906) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_907 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 907) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_908 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 908) :=
  ⟨943, ⟨23, 41, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_909 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 909) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_910 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 910) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_911 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 911) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_912 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 912) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_913 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 913) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_914 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 914) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_915 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 915) :=
  ⟨247, ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_916 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 916) :=
  ⟨341, ⟨11, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_917 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 917) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_918 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 918) :=
  ⟨583, ⟨11, 53, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_919 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 919) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_920 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 920) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_921 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 921) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_922 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 922) :=
  ⟨737, ⟨11, 67, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_923 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 923) :=
  ⟨781, ⟨11, 71, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_924 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 924) :=
  ⟨361, ⟨19, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_925 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 925) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_926 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 926) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_927 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 927) :=
  ⟨319, ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_928 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 928) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_929 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 929) :=
  ⟨901, ⟨17, 53, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_930 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 930) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_931 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 931) :=
  ⟨629, ⟨17, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_932 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 932) :=
  ⟨253, ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_933 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 933) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_934 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 934) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_935 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 935) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_936 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 936) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_937 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 937) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_938 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 938) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_939 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 939) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_940 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 940) :=
  ⟨377, ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_941 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 941) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_942 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 942) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_943 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 943) :=
  ⟨323, ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_944 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 944) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_945 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 945) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_946 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 946) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_947 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 947) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_948 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 948) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_949 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 949) :=
  ⟨551, ⟨19, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_950 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 950) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_951 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 951) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_952 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 952) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_953 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 953) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_954 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 954) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_955 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 955) :=
  ⟨299, ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_956 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 956) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_957 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 957) :=
  ⟨377, ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_958 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 958) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_959 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 959) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_960 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 960) :=
  ⟨253, ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_961 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 961) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_962 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 962) :=
  ⟨649, ⟨11, 59, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_963 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 963) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_964 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 964) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_965 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 965) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_966 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 966) :=
  ⟨299, ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_967 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 967) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_968 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 968) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_969 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 969) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_970 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 970) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_971 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 971) :=
  ⟨289, ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_972 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 972) :=
  ⟨319, ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_973 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 973) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_974 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 974) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_975 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 975) :=
  ⟨341, ⟨11, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_976 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 976) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_977 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 977) :=
  ⟨247, ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_978 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 978) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_979 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 979) :=
  ⟨299, ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_980 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 980) :=
  ⟨319, ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_981 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 981) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_982 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 982) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_983 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 983) :=
  ⟨781, ⟨11, 71, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_984 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 984) :=
  ⟨289, ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_985 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 985) :=
  ⟨437, ⟨19, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_986 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 986) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_987 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 987) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_988 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 988) :=
  ⟨473, ⟨11, 43, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_989 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 989) :=
  ⟨253, ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_990 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 990) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_991 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 991) :=
  ⟨437, ⟨19, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_992 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 992) :=
  ⟨247, ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_993 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 993) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_994 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 994) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_995 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 995) :=
  ⟨289, ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_996 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 996) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_997 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 997) :=
  ⟨629, ⟨17, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_998 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 998) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_999 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 999) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1000 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1000) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1001 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1001) :=
  ⟨289, ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1002 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1002) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1003 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1003) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1004 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1004) :=
  ⟨493, ⟨17, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1005 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1005) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1006 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1006) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1007 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1007) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1008 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1008) :=
  ⟨247, ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1009 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1009) :=
  ⟨473, ⟨11, 43, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1010 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1010) :=
  ⟨481, ⟨13, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1011 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1011) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1012 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1012) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1013 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1013) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1014 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1014) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1015 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1015) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1016 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1016) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1017 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1017) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1018 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1018) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1019 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1019) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1020 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1020) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1021 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1021) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1022 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1022) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1023 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1023) :=
  ⟨361, ⟨19, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1024 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1024) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1025 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1025) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1026 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1026) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1027 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1027) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1028 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1028) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1029 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1029) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1030 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1030) :=
  ⟨713, ⟨23, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1031 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1031) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1032 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1032) :=
  ⟨437, ⟨19, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1033 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1033) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1034 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1034) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1035 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1035) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1036 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1036) :=
  ⟨377, ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1037 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1037) :=
  ⟨793, ⟨13, 61, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1038 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1038) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1039 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1039) :=
  ⟨341, ⟨11, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1040 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1040) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1041 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1041) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1042 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1042) :=
  ⟨323, ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1043 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1043) :=
  ⟨451, ⟨11, 41, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1044 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1044) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1045 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1045) :=
  ⟨533, ⟨13, 41, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1046 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1046) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1047 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1047) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1048 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1048) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1049 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1049) :=
  ⟨403, ⟨13, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1050 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1050) :=
  ⟨319, ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩

private theorem block_901_925 (k : ℕ) (hlo : 901 ≤ k) (hhi : k ≤ 925) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
  · exact exists_901
  · exact exists_902
  · exact exists_903
  · exact exists_904
  · exact exists_905
  · exact exists_906
  · exact exists_907
  · exact exists_908
  · exact exists_909
  · exact exists_910
  · exact exists_911
  · exact exists_912
  · exact exists_913
  · exact exists_914
  · exact exists_915
  · exact exists_916
  · exact exists_917
  · exact exists_918
  · exact exists_919
  · exact exists_920
  · exact exists_921
  · exact exists_922
  · exact exists_923
  · exact exists_924
  · exact exists_925
private theorem block_926_950 (k : ℕ) (hlo : 926 ≤ k) (hhi : k ≤ 950) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
  · exact exists_926
  · exact exists_927
  · exact exists_928
  · exact exists_929
  · exact exists_930
  · exact exists_931
  · exact exists_932
  · exact exists_933
  · exact exists_934
  · exact exists_935
  · exact exists_936
  · exact exists_937
  · exact exists_938
  · exact exists_939
  · exact exists_940
  · exact exists_941
  · exact exists_942
  · exact exists_943
  · exact exists_944
  · exact exists_945
  · exact exists_946
  · exact exists_947
  · exact exists_948
  · exact exists_949
  · exact exists_950
private theorem block_951_975 (k : ℕ) (hlo : 951 ≤ k) (hhi : k ≤ 975) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
  · exact exists_951
  · exact exists_952
  · exact exists_953
  · exact exists_954
  · exact exists_955
  · exact exists_956
  · exact exists_957
  · exact exists_958
  · exact exists_959
  · exact exists_960
  · exact exists_961
  · exact exists_962
  · exact exists_963
  · exact exists_964
  · exact exists_965
  · exact exists_966
  · exact exists_967
  · exact exists_968
  · exact exists_969
  · exact exists_970
  · exact exists_971
  · exact exists_972
  · exact exists_973
  · exact exists_974
  · exact exists_975
private theorem block_976_1000 (k : ℕ) (hlo : 976 ≤ k) (hhi : k ≤ 1000) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
  · exact exists_976
  · exact exists_977
  · exact exists_978
  · exact exists_979
  · exact exists_980
  · exact exists_981
  · exact exists_982
  · exact exists_983
  · exact exists_984
  · exact exists_985
  · exact exists_986
  · exact exists_987
  · exact exists_988
  · exact exists_989
  · exact exists_990
  · exact exists_991
  · exact exists_992
  · exact exists_993
  · exact exists_994
  · exact exists_995
  · exact exists_996
  · exact exists_997
  · exact exists_998
  · exact exists_999
  · exact exists_1000
private theorem block_1001_1025 (k : ℕ) (hlo : 1001 ≤ k) (hhi : k ≤ 1025) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
  · exact exists_1001
  · exact exists_1002
  · exact exists_1003
  · exact exists_1004
  · exact exists_1005
  · exact exists_1006
  · exact exists_1007
  · exact exists_1008
  · exact exists_1009
  · exact exists_1010
  · exact exists_1011
  · exact exists_1012
  · exact exists_1013
  · exact exists_1014
  · exact exists_1015
  · exact exists_1016
  · exact exists_1017
  · exact exists_1018
  · exact exists_1019
  · exact exists_1020
  · exact exists_1021
  · exact exists_1022
  · exact exists_1023
  · exact exists_1024
  · exact exists_1025
private theorem block_1026_1050 (k : ℕ) (hlo : 1026 ≤ k) (hhi : k ≤ 1050) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
  · exact exists_1026
  · exact exists_1027
  · exact exists_1028
  · exact exists_1029
  · exact exists_1030
  · exact exists_1031
  · exact exists_1032
  · exact exists_1033
  · exact exists_1034
  · exact exists_1035
  · exact exists_1036
  · exact exists_1037
  · exact exists_1038
  · exact exists_1039
  · exact exists_1040
  · exact exists_1041
  · exact exists_1042
  · exact exists_1043
  · exact exists_1044
  · exact exists_1045
  · exact exists_1046
  · exact exists_1047
  · exact exists_1048
  · exact exists_1049
  · exact exists_1050

private theorem of_range (k : ℕ) (hlo : 901 ≤ k) (hN : k ≤ 1050) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  rcases Nat.lt_or_ge k 926 with h926 | h926
  · exact block_901_925 k hlo (Nat.lt_succ_iff.mp h926)
  rcases Nat.lt_or_ge k 951 with h951 | h951
  · exact block_926_950 k h926 (Nat.lt_succ_iff.mp h951)
  rcases Nat.lt_or_ge k 976 with h976 | h976
  · exact block_951_975 k h951 (Nat.lt_succ_iff.mp h976)
  rcases Nat.lt_or_ge k 1001 with h1001 | h1001
  · exact block_976_1000 k h976 (Nat.lt_succ_iff.mp h1001)
  rcases Nat.lt_or_ge k 1026 with h1026 | h1026
  · exact block_1001_1025 k h1001 (Nat.lt_succ_iff.mp h1026)
  exact block_1026_1050 k h1026 hN

def H1 : Prop := ∀ k : ℕ, 900 < k → k ≤ 1050 → ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k)

def H2 : Prop := ∀ k : ℕ, 1050 < k → ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k)

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 901 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a083396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1050
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a083396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
