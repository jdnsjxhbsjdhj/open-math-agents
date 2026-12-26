import OMAReductions.R_oeis_a217157_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a217157.R3.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1052 (cases in [903, 1052]). -/

namespace OMA.R_oeis_a217157_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a217157

private theorem exists_903 (h5 : ¬ 5 ∣ 903) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (903^k) :=
  ⟨4, by norm_num, by norm_num, ⟨10, by decide, by decide⟩⟩
private theorem exists_904 (h5 : ¬ 5 ∣ 904) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (904^k) :=
  ⟨4, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_905 (h5 : ¬ 5 ∣ 905) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (905^k) :=
  absurd (by decide) h5
private theorem exists_906 (h5 : ¬ 5 ∣ 906) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (906^k) :=
  ⟨3, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_907 (h5 : ¬ 5 ∣ 907) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (907^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_908 (h5 : ¬ 5 ∣ 908) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (908^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_909 (h5 : ¬ 5 ∣ 909) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (909^k) :=
  ⟨5, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_910 (h5 : ¬ 5 ∣ 910) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (910^k) :=
  absurd (by decide) h5
private theorem exists_911 (h5 : ¬ 5 ∣ 911) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (911^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_912 (h5 : ¬ 5 ∣ 912) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (912^k) :=
  ⟨2, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_913 (h5 : ¬ 5 ∣ 913) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (913^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_914 (h5 : ¬ 5 ∣ 914) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (914^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_915 (h5 : ¬ 5 ∣ 915) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (915^k) :=
  absurd (by decide) h5
private theorem exists_916 (h5 : ¬ 5 ∣ 916) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (916^k) :=
  ⟨4, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_917 (h5 : ¬ 5 ∣ 917) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (917^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_918 (h5 : ¬ 5 ∣ 918) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (918^k) :=
  ⟨3, by norm_num, by norm_num, ⟨7, by decide, by decide⟩⟩
private theorem exists_919 (h5 : ¬ 5 ∣ 919) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (919^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_920 (h5 : ¬ 5 ∣ 920) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (920^k) :=
  absurd (by decide) h5
private theorem exists_921 (h5 : ¬ 5 ∣ 921) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (921^k) :=
  ⟨3, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_922 (h5 : ¬ 5 ∣ 922) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (922^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_923 (h5 : ¬ 5 ∣ 923) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (923^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_924 (h5 : ¬ 5 ∣ 924) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (924^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_925 (h5 : ¬ 5 ∣ 925) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (925^k) :=
  absurd (by decide) h5
private theorem exists_926 (h5 : ¬ 5 ∣ 926) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (926^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_927 (h5 : ¬ 5 ∣ 927) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (927^k) :=
  ⟨4, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_928 (h5 : ¬ 5 ∣ 928) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (928^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_929 (h5 : ¬ 5 ∣ 929) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (929^k) :=
  ⟨4, by norm_num, by norm_num, ⟨9, by decide, by decide⟩⟩
private theorem exists_930 (h5 : ¬ 5 ∣ 930) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (930^k) :=
  absurd (by decide) h5
private theorem exists_931 (h5 : ¬ 5 ∣ 931) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (931^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_932 (h5 : ¬ 5 ∣ 932) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (932^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_933 (h5 : ¬ 5 ∣ 933) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (933^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_934 (h5 : ¬ 5 ∣ 934) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (934^k) :=
  ⟨4, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_935 (h5 : ¬ 5 ∣ 935) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (935^k) :=
  absurd (by decide) h5
private theorem exists_936 (h5 : ¬ 5 ∣ 936) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (936^k) :=
  ⟨3, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_937 (h5 : ¬ 5 ∣ 937) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (937^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_938 (h5 : ¬ 5 ∣ 938) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (938^k) :=
  ⟨2, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_939 (h5 : ¬ 5 ∣ 939) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (939^k) :=
  ⟨2, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_940 (h5 : ¬ 5 ∣ 940) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (940^k) :=
  absurd (by decide) h5
private theorem exists_941 (h5 : ¬ 5 ∣ 941) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (941^k) :=
  ⟨2, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_942 (h5 : ¬ 5 ∣ 942) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (942^k) :=
  ⟨2, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_943 (h5 : ¬ 5 ∣ 943) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (943^k) :=
  ⟨2, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_944 (h5 : ¬ 5 ∣ 944) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (944^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_945 (h5 : ¬ 5 ∣ 945) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (945^k) :=
  absurd (by decide) h5
private theorem exists_946 (h5 : ¬ 5 ∣ 946) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (946^k) :=
  ⟨4, by norm_num, by norm_num, ⟨9, by decide, by decide⟩⟩
private theorem exists_947 (h5 : ¬ 5 ∣ 947) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (947^k) :=
  ⟨4, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_948 (h5 : ¬ 5 ∣ 948) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (948^k) :=
  ⟨4, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_949 (h5 : ¬ 5 ∣ 949) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (949^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_950 (h5 : ¬ 5 ∣ 950) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (950^k) :=
  absurd (by decide) h5
private theorem exists_951 (h5 : ¬ 5 ∣ 951) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (951^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_952 (h5 : ¬ 5 ∣ 952) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (952^k) :=
  ⟨6, by norm_num, by norm_num, ⟨14, by decide, by decide⟩⟩
private theorem exists_953 (h5 : ¬ 5 ∣ 953) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (953^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_954 (h5 : ¬ 5 ∣ 954) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (954^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_955 (h5 : ¬ 5 ∣ 955) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (955^k) :=
  absurd (by decide) h5
private theorem exists_956 (h5 : ¬ 5 ∣ 956) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (956^k) :=
  ⟨3, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_957 (h5 : ¬ 5 ∣ 957) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (957^k) :=
  ⟨4, by norm_num, by norm_num, ⟨7, by decide, by decide⟩⟩
private theorem exists_958 (h5 : ¬ 5 ∣ 958) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (958^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_959 (h5 : ¬ 5 ∣ 959) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (959^k) :=
  ⟨3, by norm_num, by norm_num, ⟨7, by decide, by decide⟩⟩
private theorem exists_960 (h5 : ¬ 5 ∣ 960) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (960^k) :=
  absurd (by decide) h5
private theorem exists_961 (h5 : ¬ 5 ∣ 961) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (961^k) :=
  ⟨3, by norm_num, by norm_num, ⟨7, by decide, by decide⟩⟩
private theorem exists_962 (h5 : ¬ 5 ∣ 962) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (962^k) :=
  ⟨2, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_963 (h5 : ¬ 5 ∣ 963) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (963^k) :=
  ⟨4, by norm_num, by norm_num, ⟨8, by decide, by decide⟩⟩
private theorem exists_964 (h5 : ¬ 5 ∣ 964) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (964^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_965 (h5 : ¬ 5 ∣ 965) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (965^k) :=
  absurd (by decide) h5
private theorem exists_966 (h5 : ¬ 5 ∣ 966) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (966^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_967 (h5 : ¬ 5 ∣ 967) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (967^k) :=
  ⟨5, by norm_num, by norm_num, ⟨11, by decide, by decide⟩⟩
private theorem exists_968 (h5 : ¬ 5 ∣ 968) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (968^k) :=
  ⟨5, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_969 (h5 : ¬ 5 ∣ 969) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (969^k) :=
  ⟨4, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_970 (h5 : ¬ 5 ∣ 970) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (970^k) :=
  absurd (by decide) h5
private theorem exists_971 (h5 : ¬ 5 ∣ 971) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (971^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_972 (h5 : ¬ 5 ∣ 972) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (972^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_973 (h5 : ¬ 5 ∣ 973) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (973^k) :=
  ⟨3, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_974 (h5 : ¬ 5 ∣ 974) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (974^k) :=
  ⟨4, by norm_num, by norm_num, ⟨8, by decide, by decide⟩⟩
private theorem exists_975 (h5 : ¬ 5 ∣ 975) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (975^k) :=
  absurd (by decide) h5
private theorem exists_976 (h5 : ¬ 5 ∣ 976) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (976^k) :=
  ⟨4, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_977 (h5 : ¬ 5 ∣ 977) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (977^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_978 (h5 : ¬ 5 ∣ 978) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (978^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_979 (h5 : ¬ 5 ∣ 979) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (979^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_980 (h5 : ¬ 5 ∣ 980) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (980^k) :=
  absurd (by decide) h5
private theorem exists_981 (h5 : ¬ 5 ∣ 981) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (981^k) :=
  ⟨3, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_982 (h5 : ¬ 5 ∣ 982) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (982^k) :=
  ⟨3, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_983 (h5 : ¬ 5 ∣ 983) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (983^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_984 (h5 : ¬ 5 ∣ 984) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (984^k) :=
  ⟨5, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_985 (h5 : ¬ 5 ∣ 985) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (985^k) :=
  absurd (by decide) h5
private theorem exists_986 (h5 : ¬ 5 ∣ 986) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (986^k) :=
  ⟨6, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_987 (h5 : ¬ 5 ∣ 987) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (987^k) :=
  ⟨4, by norm_num, by norm_num, ⟨7, by decide, by decide⟩⟩
private theorem exists_988 (h5 : ¬ 5 ∣ 988) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (988^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_989 (h5 : ¬ 5 ∣ 989) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (989^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_990 (h5 : ¬ 5 ∣ 990) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (990^k) :=
  absurd (by decide) h5
private theorem exists_991 (h5 : ¬ 5 ∣ 991) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (991^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_992 (h5 : ¬ 5 ∣ 992) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (992^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_993 (h5 : ¬ 5 ∣ 993) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (993^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_994 (h5 : ¬ 5 ∣ 994) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (994^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_995 (h5 : ¬ 5 ∣ 995) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (995^k) :=
  absurd (by decide) h5
private theorem exists_996 (h5 : ¬ 5 ∣ 996) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (996^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_997 (h5 : ¬ 5 ∣ 997) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (997^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_998 (h5 : ¬ 5 ∣ 998) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (998^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_999 (h5 : ¬ 5 ∣ 999) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (999^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_1000 (h5 : ¬ 5 ∣ 1000) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1000^k) :=
  absurd (by decide) h5
private theorem exists_1001 (h5 : ¬ 5 ∣ 1001) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1001^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_1002 (h5 : ¬ 5 ∣ 1002) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1002^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_1003 (h5 : ¬ 5 ∣ 1003) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1003^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_1004 (h5 : ¬ 5 ∣ 1004) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1004^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_1005 (h5 : ¬ 5 ∣ 1005) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1005^k) :=
  absurd (by decide) h5
private theorem exists_1006 (h5 : ¬ 5 ∣ 1006) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1006^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_1007 (h5 : ¬ 5 ∣ 1007) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1007^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_1008 (h5 : ¬ 5 ∣ 1008) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1008^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_1009 (h5 : ¬ 5 ∣ 1009) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1009^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_1010 (h5 : ¬ 5 ∣ 1010) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1010^k) :=
  absurd (by decide) h5
private theorem exists_1011 (h5 : ¬ 5 ∣ 1011) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1011^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_1012 (h5 : ¬ 5 ∣ 1012) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1012^k) :=
  ⟨2, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_1013 (h5 : ¬ 5 ∣ 1013) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1013^k) :=
  ⟨4, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_1014 (h5 : ¬ 5 ∣ 1014) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1014^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_1015 (h5 : ¬ 5 ∣ 1015) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1015^k) :=
  absurd (by decide) h5
private theorem exists_1016 (h5 : ¬ 5 ∣ 1016) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1016^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_1017 (h5 : ¬ 5 ∣ 1017) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1017^k) :=
  ⟨4, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_1018 (h5 : ¬ 5 ∣ 1018) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1018^k) :=
  ⟨3, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_1019 (h5 : ¬ 5 ∣ 1019) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1019^k) :=
  ⟨4, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_1020 (h5 : ¬ 5 ∣ 1020) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1020^k) :=
  absurd (by decide) h5
private theorem exists_1021 (h5 : ¬ 5 ∣ 1021) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1021^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_1022 (h5 : ¬ 5 ∣ 1022) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1022^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_1023 (h5 : ¬ 5 ∣ 1023) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1023^k) :=
  ⟨3, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_1024 (h5 : ¬ 5 ∣ 1024) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1024^k) :=
  ⟨4, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_1025 (h5 : ¬ 5 ∣ 1025) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1025^k) :=
  absurd (by decide) h5
private theorem exists_1026 (h5 : ¬ 5 ∣ 1026) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1026^k) :=
  ⟨3, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_1027 (h5 : ¬ 5 ∣ 1027) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1027^k) :=
  ⟨3, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_1028 (h5 : ¬ 5 ∣ 1028) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1028^k) :=
  ⟨4, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_1029 (h5 : ¬ 5 ∣ 1029) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1029^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_1030 (h5 : ¬ 5 ∣ 1030) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1030^k) :=
  absurd (by decide) h5
private theorem exists_1031 (h5 : ¬ 5 ∣ 1031) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1031^k) :=
  ⟨4, by norm_num, by norm_num, ⟨7, by decide, by decide⟩⟩
private theorem exists_1032 (h5 : ¬ 5 ∣ 1032) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1032^k) :=
  ⟨3, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_1033 (h5 : ¬ 5 ∣ 1033) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1033^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_1034 (h5 : ¬ 5 ∣ 1034) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1034^k) :=
  ⟨3, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_1035 (h5 : ¬ 5 ∣ 1035) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1035^k) :=
  absurd (by decide) h5
private theorem exists_1036 (h5 : ¬ 5 ∣ 1036) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1036^k) :=
  ⟨3, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_1037 (h5 : ¬ 5 ∣ 1037) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1037^k) :=
  ⟨3, by norm_num, by norm_num, ⟨7, by decide, by decide⟩⟩
private theorem exists_1038 (h5 : ¬ 5 ∣ 1038) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1038^k) :=
  ⟨2, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_1039 (h5 : ¬ 5 ∣ 1039) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1039^k) :=
  ⟨3, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_1040 (h5 : ¬ 5 ∣ 1040) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1040^k) :=
  absurd (by decide) h5
private theorem exists_1041 (h5 : ¬ 5 ∣ 1041) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1041^k) :=
  ⟨3, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_1042 (h5 : ¬ 5 ∣ 1042) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1042^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_1043 (h5 : ¬ 5 ∣ 1043) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1043^k) :=
  ⟨3, by norm_num, by norm_num, ⟨8, by decide, by decide⟩⟩
private theorem exists_1044 (h5 : ¬ 5 ∣ 1044) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1044^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_1045 (h5 : ¬ 5 ∣ 1045) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1045^k) :=
  absurd (by decide) h5
private theorem exists_1046 (h5 : ¬ 5 ∣ 1046) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1046^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_1047 (h5 : ¬ 5 ∣ 1047) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1047^k) :=
  ⟨3, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_1048 (h5 : ¬ 5 ∣ 1048) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1048^k) :=
  ⟨3, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_1049 (h5 : ¬ 5 ∣ 1049) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1049^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_1050 (h5 : ¬ 5 ∣ 1050) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1050^k) :=
  absurd (by decide) h5
private theorem exists_1051 (h5 : ¬ 5 ∣ 1051) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1051^k) :=
  ⟨2, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_1052 (h5 : ¬ 5 ∣ 1052) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (1052^k) :=
  ⟨2, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩

private theorem block_903_927 (n : ℕ) (hlo : 903 ≤ n) (hhi : n ≤ 927) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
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
  · exact exists_926 h0
  · exact exists_927 h0
private theorem block_928_952 (n : ℕ) (hlo : 928 ≤ n) (hhi : n ≤ 952) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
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
  · exact exists_951 h0
  · exact exists_952 h0
private theorem block_953_977 (n : ℕ) (hlo : 953 ≤ n) (hhi : n ≤ 977) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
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
  · exact exists_976 h0
  · exact exists_977 h0
private theorem block_978_1002 (n : ℕ) (hlo : 978 ≤ n) (hhi : n ≤ 1002) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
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
  · exact exists_1001 h0
  · exact exists_1002 h0
private theorem block_1003_1027 (n : ℕ) (hlo : 1003 ≤ n) (hhi : n ≤ 1027) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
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
  · exact exists_1026 h0
  · exact exists_1027 h0
private theorem block_1028_1052 (n : ℕ) (hlo : 1028 ≤ n) (hhi : n ≤ 1052) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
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
  · exact exists_1051 h0
  · exact exists_1052 h0

private theorem of_range (n : ℕ) (hlo : 903 ≤ n) (hN : n ≤ 1052) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  rcases Nat.lt_or_ge n 928 with h928 | h928
  · exact block_903_927 n hlo (Nat.lt_succ_iff.mp h928) h0
  rcases Nat.lt_or_ge n 953 with h953 | h953
  · exact block_928_952 n h928 (Nat.lt_succ_iff.mp h953) h0
  rcases Nat.lt_or_ge n 978 with h978 | h978
  · exact block_953_977 n h953 (Nat.lt_succ_iff.mp h978) h0
  rcases Nat.lt_or_ge n 1003 with h1003 | h1003
  · exact block_978_1002 n h978 (Nat.lt_succ_iff.mp h1003) h0
  rcases Nat.lt_or_ge n 1028 with h1028 | h1028
  · exact block_1003_1027 n h1003 (Nat.lt_succ_iff.mp h1028) h0
  exact block_1028_1052 n h1028 hN h0

def H1 : Prop := ∀ n : ℕ, 902 < n → n ≤ 1052 → ¬ 5 ∣ n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k)

def H2 : Prop := ∀ n : ℕ, 1052 < n → ¬ 5 ∣ n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 903 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a217157_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1052
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a217157_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
