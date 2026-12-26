import OMAReductions.R_oeis_a258140_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a258140.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1170 (cases in [1021, 1170]). -/

namespace OMA.R_oeis_a258140_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1021 (hnex : 1021 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1021 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 6079, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 (hnex : 1022 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1022 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨71, 1093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 (hnex : 1023 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1023 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 (hnex : 1024 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1024 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 (hnex : 1025 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1025 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 (hnex : 1026 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1026 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 (hnex : 1027 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1027 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 6043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 (hnex : 1028 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1028 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 6121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 (hnex : 1029 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1029 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 (hnex : 1030 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1030 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 (hnex : 1031 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1031 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 (hnex : 1032 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1032 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 6073, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 (hnex : 1033 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1033 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 6151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 (hnex : 1034 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1034 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 (hnex : 1035 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1035 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 (hnex : 1036 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1036 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 5857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 (hnex : 1037 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1037 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6199, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 (hnex : 1038 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1038 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 (hnex : 1039 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1039 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 (hnex : 1040 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1040 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 (hnex : 1041 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1041 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 6199, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 (hnex : 1042 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1042 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 (hnex : 1043 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1043 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 6211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 (hnex : 1044 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1044 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 (hnex : 1045 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1045 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6263, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 (hnex : 1046 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1046 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 (hnex : 1047 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1047 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 6163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 (hnex : 1048 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1048 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 6121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 (hnex : 1049 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1049 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (hnex : 1050 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1050 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 (hnex : 1051 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1051 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6299, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 (hnex : 1052 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1052 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 5953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 (hnex : 1053 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1053 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 (hnex : 1054 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1054 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 (hnex : 1055 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1055 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6323, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 (hnex : 1056 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1056 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6329, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 (hnex : 1057 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1057 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨29, 5503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 (hnex : 1058 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1058 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 6301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 (hnex : 1059 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1059 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨17, 6067, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 (hnex : 1060 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1060 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6353, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 (hnex : 1061 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1061 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6359, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 (hnex : 1062 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1062 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨31, 5413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 (hnex : 1063 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1063 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 6211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 (hnex : 1064 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1064 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 (hnex : 1065 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1065 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 (hnex : 1066 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1066 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 (hnex : 1067 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1067 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6379, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 (hnex : 1068 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1068 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 6361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 (hnex : 1069 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1069 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 6367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 (hnex : 1070 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1070 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 (hnex : 1071 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1071 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 6379, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 (hnex : 1072 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1072 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 6073, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 (hnex : 1073 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1073 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 6271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 (hnex : 1074 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1074 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 (hnex : 1075 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1075 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6427, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 (hnex : 1076 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1076 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 (hnex : 1077 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1077 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 6343, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 (hnex : 1078 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1078 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 6421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 (hnex : 1079 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1079 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 (hnex : 1080 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1080 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6473, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 (hnex : 1081 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1081 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 6367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 (hnex : 1082 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1082 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 (hnex : 1083 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1083 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6491, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 (hnex : 1084 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1084 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6481, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 (hnex : 1085 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1085 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 6343, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 (hnex : 1086 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1086 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 6469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 (hnex : 1087 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1087 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 6163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 (hnex : 1088 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1088 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 (hnex : 1089 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1089 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 6367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 (hnex : 1090 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1090 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 6421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 (hnex : 1091 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1091 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 6427, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 (hnex : 1092 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1092 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6529, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 (hnex : 1093 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1093 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 (hnex : 1094 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1094 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 6397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 (hnex : 1095 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1095 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 (hnex : 1096 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1096 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6569, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 (hnex : 1097 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1097 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨29, 5743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 (hnex : 1098 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1098 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 (hnex : 1099 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1099 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 (hnex : 1100 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1100 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 (hnex : 1101 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1101 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6599, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 (hnex : 1102 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1102 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨31, 5653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 (hnex : 1103 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1103 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 6571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 (hnex : 1104 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1104 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 6577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 (hnex : 1105 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1105 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 (hnex : 1106 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1106 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 6469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 (hnex : 1107 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1107 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 (hnex : 1108 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1108 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 6529, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 (hnex : 1109 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1109 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 6607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 (hnex : 1110 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1110 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 (hnex : 1111 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1111 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 (hnex : 1112 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1112 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 6553, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 (hnex : 1113 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1113 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨23, 6151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 (hnex : 1114 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1114 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6661, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 (hnex : 1115 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1115 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 6571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 (hnex : 1116 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1116 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6689, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 (hnex : 1117 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1117 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6679, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 (hnex : 1118 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1118 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 (hnex : 1119 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1119 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 (hnex : 1120 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1120 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 6673, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 (hnex : 1121 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1121 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6719, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 (hnex : 1122 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1122 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 (hnex : 1123 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1123 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 6691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 (hnex : 1124 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1124 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 (hnex : 1125 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1125 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 6703, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 (hnex : 1126 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1126 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 (hnex : 1127 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1127 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨29, 5923, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 (hnex : 1128 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1128 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 (hnex : 1129 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1129 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 6607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 (hnex : 1130 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1130 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 6733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 (hnex : 1131 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1131 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6779, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 (hnex : 1132 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1132 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 6673, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 (hnex : 1133 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1133 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 (hnex : 1134 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1134 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 (hnex : 1135 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1135 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 (hnex : 1136 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1136 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6793, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 (hnex : 1137 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1137 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 6703, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 (hnex : 1138 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1138 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 6781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 (hnex : 1139 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1139 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6827, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 (hnex : 1140 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1140 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6833, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 (hnex : 1141 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1141 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6823, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 (hnex : 1142 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1142 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6829, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 (hnex : 1143 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1143 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 6691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 (hnex : 1144 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1144 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 (hnex : 1145 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1145 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6863, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 (hnex : 1146 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1146 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6869, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 (hnex : 1147 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1147 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 6763, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 (hnex : 1148 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1148 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 6841, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 (hnex : 1149 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1149 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6871, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 (hnex : 1150 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1150 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 6781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 (hnex : 1151 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1151 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6899, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 (hnex : 1152 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1152 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 6793, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 (hnex : 1153 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1153 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 (hnex : 1154 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1154 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 (hnex : 1155 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1155 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 (hnex : 1156 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1156 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 6577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 (hnex : 1157 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1157 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 6823, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 (hnex : 1158 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1158 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 6829, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 (hnex : 1159 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1159 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 (hnex : 1160 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1160 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 6841, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 (hnex : 1161 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1161 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6959, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 (hnex : 1162 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1162 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6949, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 (hnex : 1163 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1163 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 (hnex : 1164 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1164 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 (hnex : 1165 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1165 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 6983, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 (hnex : 1166 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1166 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 6949, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 (hnex : 1167 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1167 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 6883, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 (hnex : 1168 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1168 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 7001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 (hnex : 1169 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1169 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 6991, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 (hnex : 1170 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 1170 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 7013, by norm_num, by norm_num, by norm_num⟩

private theorem block_1021_1045 (n : ℕ) (hlo : 1021 ≤ n) (hhi : n ≤ 1045) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  interval_cases n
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
  · exact exists_1038 h0
  · exact exists_1039 h0
  · exact exists_1040 h0
  · exact exists_1041 h0
  · exact exists_1042 h0
  · exact exists_1043 h0
  · exact exists_1044 h0
  · exact exists_1045 h0
private theorem block_1046_1070 (n : ℕ) (hlo : 1046 ≤ n) (hhi : n ≤ 1070) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  interval_cases n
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
  · exact exists_1063 h0
  · exact exists_1064 h0
  · exact exists_1065 h0
  · exact exists_1066 h0
  · exact exists_1067 h0
  · exact exists_1068 h0
  · exact exists_1069 h0
  · exact exists_1070 h0
private theorem block_1071_1095 (n : ℕ) (hlo : 1071 ≤ n) (hhi : n ≤ 1095) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  interval_cases n
  · exact exists_1071 h0
  · exact exists_1072 h0
  · exact exists_1073 h0
  · exact exists_1074 h0
  · exact exists_1075 h0
  · exact exists_1076 h0
  · exact exists_1077 h0
  · exact exists_1078 h0
  · exact exists_1079 h0
  · exact exists_1080 h0
  · exact exists_1081 h0
  · exact exists_1082 h0
  · exact exists_1083 h0
  · exact exists_1084 h0
  · exact exists_1085 h0
  · exact exists_1086 h0
  · exact exists_1087 h0
  · exact exists_1088 h0
  · exact exists_1089 h0
  · exact exists_1090 h0
  · exact exists_1091 h0
  · exact exists_1092 h0
  · exact exists_1093 h0
  · exact exists_1094 h0
  · exact exists_1095 h0
private theorem block_1096_1120 (n : ℕ) (hlo : 1096 ≤ n) (hhi : n ≤ 1120) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  interval_cases n
  · exact exists_1096 h0
  · exact exists_1097 h0
  · exact exists_1098 h0
  · exact exists_1099 h0
  · exact exists_1100 h0
  · exact exists_1101 h0
  · exact exists_1102 h0
  · exact exists_1103 h0
  · exact exists_1104 h0
  · exact exists_1105 h0
  · exact exists_1106 h0
  · exact exists_1107 h0
  · exact exists_1108 h0
  · exact exists_1109 h0
  · exact exists_1110 h0
  · exact exists_1111 h0
  · exact exists_1112 h0
  · exact exists_1113 h0
  · exact exists_1114 h0
  · exact exists_1115 h0
  · exact exists_1116 h0
  · exact exists_1117 h0
  · exact exists_1118 h0
  · exact exists_1119 h0
  · exact exists_1120 h0
private theorem block_1121_1145 (n : ℕ) (hlo : 1121 ≤ n) (hhi : n ≤ 1145) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  interval_cases n
  · exact exists_1121 h0
  · exact exists_1122 h0
  · exact exists_1123 h0
  · exact exists_1124 h0
  · exact exists_1125 h0
  · exact exists_1126 h0
  · exact exists_1127 h0
  · exact exists_1128 h0
  · exact exists_1129 h0
  · exact exists_1130 h0
  · exact exists_1131 h0
  · exact exists_1132 h0
  · exact exists_1133 h0
  · exact exists_1134 h0
  · exact exists_1135 h0
  · exact exists_1136 h0
  · exact exists_1137 h0
  · exact exists_1138 h0
  · exact exists_1139 h0
  · exact exists_1140 h0
  · exact exists_1141 h0
  · exact exists_1142 h0
  · exact exists_1143 h0
  · exact exists_1144 h0
  · exact exists_1145 h0
private theorem block_1146_1170 (n : ℕ) (hlo : 1146 ≤ n) (hhi : n ≤ 1170) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  interval_cases n
  · exact exists_1146 h0
  · exact exists_1147 h0
  · exact exists_1148 h0
  · exact exists_1149 h0
  · exact exists_1150 h0
  · exact exists_1151 h0
  · exact exists_1152 h0
  · exact exists_1153 h0
  · exact exists_1154 h0
  · exact exists_1155 h0
  · exact exists_1156 h0
  · exact exists_1157 h0
  · exact exists_1158 h0
  · exact exists_1159 h0
  · exact exists_1160 h0
  · exact exists_1161 h0
  · exact exists_1162 h0
  · exact exists_1163 h0
  · exact exists_1164 h0
  · exact exists_1165 h0
  · exact exists_1166 h0
  · exact exists_1167 h0
  · exact exists_1168 h0
  · exact exists_1169 h0
  · exact exists_1170 h0

private theorem of_range (n : ℕ) (hlo : 1021 ≤ n) (hN : n ≤ 1170) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  rcases Nat.lt_or_ge n 1046 with h1046 | h1046
  · exact block_1021_1045 n hlo (Nat.lt_succ_iff.mp h1046) h0
  rcases Nat.lt_or_ge n 1071 with h1071 | h1071
  · exact block_1046_1070 n h1046 (Nat.lt_succ_iff.mp h1071) h0
  rcases Nat.lt_or_ge n 1096 with h1096 | h1096
  · exact block_1071_1095 n h1071 (Nat.lt_succ_iff.mp h1096) h0
  rcases Nat.lt_or_ge n 1121 with h1121 | h1121
  · exact block_1096_1120 n h1096 (Nat.lt_succ_iff.mp h1121) h0
  rcases Nat.lt_or_ge n 1146 with h1146 | h1146
  · exact block_1121_1145 n h1121 (Nat.lt_succ_iff.mp h1146) h0
  exact block_1146_1170 n h1146 hN h0

def H1 : Prop := ∀ n : ℕ, 1020 < n → n ≤ 1170 → n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q

def H2 : Prop := ∀ n : ℕ, 1170 < n → n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1021 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a258140_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1170
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a258140_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
