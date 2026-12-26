import OMAReductions.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a071636.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1061 (cases in [912, 1061]). -/

namespace OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_912 : ∃ a ≤ 912, (24 * a + 17).Prime ∧ (24 * (912 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_913 : ∃ a ≤ 913, (24 * a + 17).Prime ∧ (24 * (913 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_914 : ∃ a ≤ 914, (24 * a + 17).Prime ∧ (24 * (914 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 : ∃ a ≤ 915, (24 * a + 17).Prime ∧ (24 * (915 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_916 : ∃ a ≤ 916, (24 * a + 17).Prime ∧ (24 * (916 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_917 : ∃ a ≤ 917, (24 * a + 17).Prime ∧ (24 * (917 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_918 : ∃ a ≤ 918, (24 * a + 17).Prime ∧ (24 * (918 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 : ∃ a ≤ 919, (24 * a + 17).Prime ∧ (24 * (919 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_920 : ∃ a ≤ 920, (24 * a + 17).Prime ∧ (24 * (920 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_921 : ∃ a ≤ 921, (24 * a + 17).Prime ∧ (24 * (921 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_922 : ∃ a ≤ 922, (24 * a + 17).Prime ∧ (24 * (922 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 : ∃ a ≤ 923, (24 * a + 17).Prime ∧ (24 * (923 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_924 : ∃ a ≤ 924, (24 * a + 17).Prime ∧ (24 * (924 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_925 : ∃ a ≤ 925, (24 * a + 17).Prime ∧ (24 * (925 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_926 : ∃ a ≤ 926, (24 * a + 17).Prime ∧ (24 * (926 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 : ∃ a ≤ 927, (24 * a + 17).Prime ∧ (24 * (927 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_928 : ∃ a ≤ 928, (24 * a + 17).Prime ∧ (24 * (928 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_929 : ∃ a ≤ 929, (24 * a + 17).Prime ∧ (24 * (929 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_930 : ∃ a ≤ 930, (24 * a + 17).Prime ∧ (24 * (930 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_931 : ∃ a ≤ 931, (24 * a + 17).Prime ∧ (24 * (931 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_932 : ∃ a ≤ 932, (24 * a + 17).Prime ∧ (24 * (932 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_933 : ∃ a ≤ 933, (24 * a + 17).Prime ∧ (24 * (933 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_934 : ∃ a ≤ 934, (24 * a + 17).Prime ∧ (24 * (934 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_935 : ∃ a ≤ 935, (24 * a + 17).Prime ∧ (24 * (935 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_936 : ∃ a ≤ 936, (24 * a + 17).Prime ∧ (24 * (936 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_937 : ∃ a ≤ 937, (24 * a + 17).Prime ∧ (24 * (937 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_938 : ∃ a ≤ 938, (24 * a + 17).Prime ∧ (24 * (938 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 : ∃ a ≤ 939, (24 * a + 17).Prime ∧ (24 * (939 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_940 : ∃ a ≤ 940, (24 * a + 17).Prime ∧ (24 * (940 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_941 : ∃ a ≤ 941, (24 * a + 17).Prime ∧ (24 * (941 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_942 : ∃ a ≤ 942, (24 * a + 17).Prime ∧ (24 * (942 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_943 : ∃ a ≤ 943, (24 * a + 17).Prime ∧ (24 * (943 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_944 : ∃ a ≤ 944, (24 * a + 17).Prime ∧ (24 * (944 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_945 : ∃ a ≤ 945, (24 * a + 17).Prime ∧ (24 * (945 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_946 : ∃ a ≤ 946, (24 * a + 17).Prime ∧ (24 * (946 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 : ∃ a ≤ 947, (24 * a + 17).Prime ∧ (24 * (947 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_948 : ∃ a ≤ 948, (24 * a + 17).Prime ∧ (24 * (948 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 : ∃ a ≤ 949, (24 * a + 17).Prime ∧ (24 * (949 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_950 : ∃ a ≤ 950, (24 * a + 17).Prime ∧ (24 * (950 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_951 : ∃ a ≤ 951, (24 * a + 17).Prime ∧ (24 * (951 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_952 : ∃ a ≤ 952, (24 * a + 17).Prime ∧ (24 * (952 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_953 : ∃ a ≤ 953, (24 * a + 17).Prime ∧ (24 * (953 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_954 : ∃ a ≤ 954, (24 * a + 17).Prime ∧ (24 * (954 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_955 : ∃ a ≤ 955, (24 * a + 17).Prime ∧ (24 * (955 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_956 : ∃ a ≤ 956, (24 * a + 17).Prime ∧ (24 * (956 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 : ∃ a ≤ 957, (24 * a + 17).Prime ∧ (24 * (957 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_958 : ∃ a ≤ 958, (24 * a + 17).Prime ∧ (24 * (958 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 : ∃ a ≤ 959, (24 * a + 17).Prime ∧ (24 * (959 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_960 : ∃ a ≤ 960, (24 * a + 17).Prime ∧ (24 * (960 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_961 : ∃ a ≤ 961, (24 * a + 17).Prime ∧ (24 * (961 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_962 : ∃ a ≤ 962, (24 * a + 17).Prime ∧ (24 * (962 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_963 : ∃ a ≤ 963, (24 * a + 17).Prime ∧ (24 * (963 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_964 : ∃ a ≤ 964, (24 * a + 17).Prime ∧ (24 * (964 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_965 : ∃ a ≤ 965, (24 * a + 17).Prime ∧ (24 * (965 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_966 : ∃ a ≤ 966, (24 * a + 17).Prime ∧ (24 * (966 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_967 : ∃ a ≤ 967, (24 * a + 17).Prime ∧ (24 * (967 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_968 : ∃ a ≤ 968, (24 * a + 17).Prime ∧ (24 * (968 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_969 : ∃ a ≤ 969, (24 * a + 17).Prime ∧ (24 * (969 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_970 : ∃ a ≤ 970, (24 * a + 17).Prime ∧ (24 * (970 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 : ∃ a ≤ 971, (24 * a + 17).Prime ∧ (24 * (971 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_972 : ∃ a ≤ 972, (24 * a + 17).Prime ∧ (24 * (972 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_973 : ∃ a ≤ 973, (24 * a + 17).Prime ∧ (24 * (973 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_974 : ∃ a ≤ 974, (24 * a + 17).Prime ∧ (24 * (974 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_975 : ∃ a ≤ 975, (24 * a + 17).Prime ∧ (24 * (975 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_976 : ∃ a ≤ 976, (24 * a + 17).Prime ∧ (24 * (976 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_977 : ∃ a ≤ 977, (24 * a + 17).Prime ∧ (24 * (977 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_978 : ∃ a ≤ 978, (24 * a + 17).Prime ∧ (24 * (978 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_979 : ∃ a ≤ 979, (24 * a + 17).Prime ∧ (24 * (979 - a) + 5).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_980 : ∃ a ≤ 980, (24 * a + 17).Prime ∧ (24 * (980 - a) + 5).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 : ∃ a ≤ 981, (24 * a + 17).Prime ∧ (24 * (981 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_982 : ∃ a ≤ 982, (24 * a + 17).Prime ∧ (24 * (982 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 : ∃ a ≤ 983, (24 * a + 17).Prime ∧ (24 * (983 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_984 : ∃ a ≤ 984, (24 * a + 17).Prime ∧ (24 * (984 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_985 : ∃ a ≤ 985, (24 * a + 17).Prime ∧ (24 * (985 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_986 : ∃ a ≤ 986, (24 * a + 17).Prime ∧ (24 * (986 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_987 : ∃ a ≤ 987, (24 * a + 17).Prime ∧ (24 * (987 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_988 : ∃ a ≤ 988, (24 * a + 17).Prime ∧ (24 * (988 - a) + 5).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_989 : ∃ a ≤ 989, (24 * a + 17).Prime ∧ (24 * (989 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_990 : ∃ a ≤ 990, (24 * a + 17).Prime ∧ (24 * (990 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_991 : ∃ a ≤ 991, (24 * a + 17).Prime ∧ (24 * (991 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_992 : ∃ a ≤ 992, (24 * a + 17).Prime ∧ (24 * (992 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_993 : ∃ a ≤ 993, (24 * a + 17).Prime ∧ (24 * (993 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_994 : ∃ a ≤ 994, (24 * a + 17).Prime ∧ (24 * (994 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 : ∃ a ≤ 995, (24 * a + 17).Prime ∧ (24 * (995 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_996 : ∃ a ≤ 996, (24 * a + 17).Prime ∧ (24 * (996 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_997 : ∃ a ≤ 997, (24 * a + 17).Prime ∧ (24 * (997 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_998 : ∃ a ≤ 998, (24 * a + 17).Prime ∧ (24 * (998 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_999 : ∃ a ≤ 999, (24 * a + 17).Prime ∧ (24 * (999 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000 : ∃ a ≤ 1000, (24 * a + 17).Prime ∧ (24 * (1000 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001 : ∃ a ≤ 1001, (24 * a + 17).Prime ∧ (24 * (1001 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 : ∃ a ≤ 1002, (24 * a + 17).Prime ∧ (24 * (1002 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 : ∃ a ≤ 1003, (24 * a + 17).Prime ∧ (24 * (1003 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 : ∃ a ≤ 1004, (24 * a + 17).Prime ∧ (24 * (1004 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 : ∃ a ≤ 1005, (24 * a + 17).Prime ∧ (24 * (1005 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 : ∃ a ≤ 1006, (24 * a + 17).Prime ∧ (24 * (1006 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 : ∃ a ≤ 1007, (24 * a + 17).Prime ∧ (24 * (1007 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 : ∃ a ≤ 1008, (24 * a + 17).Prime ∧ (24 * (1008 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 : ∃ a ≤ 1009, (24 * a + 17).Prime ∧ (24 * (1009 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 : ∃ a ≤ 1010, (24 * a + 17).Prime ∧ (24 * (1010 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 : ∃ a ≤ 1011, (24 * a + 17).Prime ∧ (24 * (1011 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 : ∃ a ≤ 1012, (24 * a + 17).Prime ∧ (24 * (1012 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 : ∃ a ≤ 1013, (24 * a + 17).Prime ∧ (24 * (1013 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 : ∃ a ≤ 1014, (24 * a + 17).Prime ∧ (24 * (1014 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 : ∃ a ≤ 1015, (24 * a + 17).Prime ∧ (24 * (1015 - a) + 5).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 : ∃ a ≤ 1016, (24 * a + 17).Prime ∧ (24 * (1016 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 : ∃ a ≤ 1017, (24 * a + 17).Prime ∧ (24 * (1017 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 : ∃ a ≤ 1018, (24 * a + 17).Prime ∧ (24 * (1018 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 : ∃ a ≤ 1019, (24 * a + 17).Prime ∧ (24 * (1019 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 : ∃ a ≤ 1020, (24 * a + 17).Prime ∧ (24 * (1020 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 : ∃ a ≤ 1021, (24 * a + 17).Prime ∧ (24 * (1021 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 : ∃ a ≤ 1022, (24 * a + 17).Prime ∧ (24 * (1022 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 : ∃ a ≤ 1023, (24 * a + 17).Prime ∧ (24 * (1023 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 : ∃ a ≤ 1024, (24 * a + 17).Prime ∧ (24 * (1024 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 : ∃ a ≤ 1025, (24 * a + 17).Prime ∧ (24 * (1025 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 : ∃ a ≤ 1026, (24 * a + 17).Prime ∧ (24 * (1026 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 : ∃ a ≤ 1027, (24 * a + 17).Prime ∧ (24 * (1027 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 : ∃ a ≤ 1028, (24 * a + 17).Prime ∧ (24 * (1028 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 : ∃ a ≤ 1029, (24 * a + 17).Prime ∧ (24 * (1029 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 : ∃ a ≤ 1030, (24 * a + 17).Prime ∧ (24 * (1030 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 : ∃ a ≤ 1031, (24 * a + 17).Prime ∧ (24 * (1031 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 : ∃ a ≤ 1032, (24 * a + 17).Prime ∧ (24 * (1032 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 : ∃ a ≤ 1033, (24 * a + 17).Prime ∧ (24 * (1033 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 : ∃ a ≤ 1034, (24 * a + 17).Prime ∧ (24 * (1034 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 : ∃ a ≤ 1035, (24 * a + 17).Prime ∧ (24 * (1035 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 : ∃ a ≤ 1036, (24 * a + 17).Prime ∧ (24 * (1036 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 : ∃ a ≤ 1037, (24 * a + 17).Prime ∧ (24 * (1037 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 : ∃ a ≤ 1038, (24 * a + 17).Prime ∧ (24 * (1038 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 : ∃ a ≤ 1039, (24 * a + 17).Prime ∧ (24 * (1039 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 : ∃ a ≤ 1040, (24 * a + 17).Prime ∧ (24 * (1040 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 : ∃ a ≤ 1041, (24 * a + 17).Prime ∧ (24 * (1041 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 : ∃ a ≤ 1042, (24 * a + 17).Prime ∧ (24 * (1042 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 : ∃ a ≤ 1043, (24 * a + 17).Prime ∧ (24 * (1043 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 : ∃ a ≤ 1044, (24 * a + 17).Prime ∧ (24 * (1044 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 : ∃ a ≤ 1045, (24 * a + 17).Prime ∧ (24 * (1045 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 : ∃ a ≤ 1046, (24 * a + 17).Prime ∧ (24 * (1046 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 : ∃ a ≤ 1047, (24 * a + 17).Prime ∧ (24 * (1047 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 : ∃ a ≤ 1048, (24 * a + 17).Prime ∧ (24 * (1048 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 : ∃ a ≤ 1049, (24 * a + 17).Prime ∧ (24 * (1049 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 : ∃ a ≤ 1050, (24 * a + 17).Prime ∧ (24 * (1050 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 : ∃ a ≤ 1051, (24 * a + 17).Prime ∧ (24 * (1051 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 : ∃ a ≤ 1052, (24 * a + 17).Prime ∧ (24 * (1052 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 : ∃ a ≤ 1053, (24 * a + 17).Prime ∧ (24 * (1053 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 : ∃ a ≤ 1054, (24 * a + 17).Prime ∧ (24 * (1054 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 : ∃ a ≤ 1055, (24 * a + 17).Prime ∧ (24 * (1055 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 : ∃ a ≤ 1056, (24 * a + 17).Prime ∧ (24 * (1056 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 : ∃ a ≤ 1057, (24 * a + 17).Prime ∧ (24 * (1057 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 : ∃ a ≤ 1058, (24 * a + 17).Prime ∧ (24 * (1058 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 : ∃ a ≤ 1059, (24 * a + 17).Prime ∧ (24 * (1059 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 : ∃ a ≤ 1060, (24 * a + 17).Prime ∧ (24 * (1060 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 : ∃ a ≤ 1061, (24 * a + 17).Prime ∧ (24 * (1061 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩

private theorem block_912_936 (k : ℕ) (hlo : 912 ≤ k) (hhi : k ≤ 936) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem block_937_961 (k : ℕ) (hlo : 937 ≤ k) (hhi : k ≤ 961) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem block_962_986 (k : ℕ) (hlo : 962 ≤ k) (hhi : k ≤ 986) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem block_987_1011 (k : ℕ) (hlo : 987 ≤ k) (hhi : k ≤ 1011) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem block_1012_1036 (k : ℕ) (hlo : 1012 ≤ k) (hhi : k ≤ 1036) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem block_1037_1061 (k : ℕ) (hlo : 1037 ≤ k) (hhi : k ≤ 1061) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
  · exact exists_1051
  · exact exists_1052
  · exact exists_1053
  · exact exists_1054
  · exact exists_1055
  · exact exists_1056
  · exact exists_1057
  · exact exists_1058
  · exact exists_1059
  · exact exists_1060
  · exact exists_1061

private theorem of_range (k : ℕ) (hlo : 912 ≤ k) (hN : k ≤ 1061) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  rcases Nat.lt_or_ge k 937 with h937 | h937
  · exact block_912_936 k hlo (Nat.lt_succ_iff.mp h937)
  rcases Nat.lt_or_ge k 962 with h962 | h962
  · exact block_937_961 k h937 (Nat.lt_succ_iff.mp h962)
  rcases Nat.lt_or_ge k 987 with h987 | h987
  · exact block_962_986 k h962 (Nat.lt_succ_iff.mp h987)
  rcases Nat.lt_or_ge k 1012 with h1012 | h1012
  · exact block_987_1011 k h987 (Nat.lt_succ_iff.mp h1012)
  rcases Nat.lt_or_ge k 1037 with h1037 | h1037
  · exact block_1012_1036 k h1012 (Nat.lt_succ_iff.mp h1037)
  exact block_1037_1061 k h1037 hN

def H1 : Prop := ∀ k : ℕ, 911 < k → k ≤ 1061 → ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime

def H2 : Prop := ∀ k : ℕ, 1061 < k → ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 912 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1061
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
