import OMAReductions.R_oeis_a353313_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a353313.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1 at n = 1150 (cases in [1001, 1150]). -/

namespace OMA.R_oeis_a353313_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_1001 (hr : 1001 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1001 ∧ step^[p] (step^[t] 1001) = step^[t] 1001 :=
  absurd hr (by decide)
private theorem exists_1002 (hr : 1002 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1002 ∧ step^[p] (step^[t] 1002) = step^[t] 1002 :=
  absurd hr (by decide)
private theorem exists_1003 (hr : 1003 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1003 ∧ step^[p] (step^[t] 1003) = step^[t] 1003 :=
  absurd hr (by decide)
private theorem exists_1004 (hr : 1004 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1004 ∧ step^[p] (step^[t] 1004) = step^[t] 1004 :=
  absurd hr (by decide)
private theorem exists_1005 (hr : 1005 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1005 ∧ step^[p] (step^[t] 1005) = step^[t] 1005 :=
  absurd hr (by decide)
private theorem exists_1006 (hr : 1006 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1006 ∧ step^[p] (step^[t] 1006) = step^[t] 1006 :=
  absurd hr (by decide)
private theorem exists_1007 (hr : 1007 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1007 ∧ step^[p] (step^[t] 1007) = step^[t] 1007 :=
  absurd hr (by decide)
private theorem exists_1008 (hr : 1008 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1008 ∧ step^[p] (step^[t] 1008) = step^[t] 1008 :=
  absurd hr (by decide)
private theorem exists_1009 (hr : 1009 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1009 ∧ step^[p] (step^[t] 1009) = step^[t] 1009 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1009 = 3460) (by decide : step^[15] 3460 = 2394)) (step_trans (by decide : step^[15] 2394 = 333) (by decide : step^[15] 333 = 60))) (by decide : step^[3] 60 = 60)
private theorem exists_1010 (hr : 1010 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1010 ∧ step^[p] (step^[t] 1010) = step^[t] 1010 :=
  absurd hr (by decide)
private theorem exists_1011 (hr : 1011 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1011 ∧ step^[p] (step^[t] 1011) = step^[t] 1011 :=
  absurd hr (by decide)
private theorem exists_1012 (hr : 1012 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1012 ∧ step^[p] (step^[t] 1012) = step^[t] 1012 :=
  absurd hr (by decide)
private theorem exists_1013 (hr : 1013 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1013 ∧ step^[p] (step^[t] 1013) = step^[t] 1013 :=
  absurd hr (by decide)
private theorem exists_1014 (hr : 1014 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1014 ∧ step^[p] (step^[t] 1014) = step^[t] 1014 :=
  absurd hr (by decide)
private theorem exists_1015 (hr : 1015 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1015 ∧ step^[p] (step^[t] 1015) = step^[t] 1015 :=
  absurd hr (by decide)
private theorem exists_1016 (hr : 1016 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1016 ∧ step^[p] (step^[t] 1016) = step^[t] 1016 :=
  absurd hr (by decide)
private theorem exists_1017 (hr : 1017 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1017 ∧ step^[p] (step^[t] 1017) = step^[t] 1017 :=
  absurd hr (by decide)
private theorem exists_1018 (hr : 1018 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1018 ∧ step^[p] (step^[t] 1018) = step^[t] 1018 :=
  absurd hr (by decide)
private theorem exists_1019 (hr : 1019 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1019 ∧ step^[p] (step^[t] 1019) = step^[t] 1019 :=
  absurd hr (by decide)
private theorem exists_1020 (hr : 1020 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1020 ∧ step^[p] (step^[t] 1020) = step^[t] 1020 :=
  absurd hr (by decide)
private theorem exists_1021 (hr : 1021 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1021 ∧ step^[p] (step^[t] 1021) = step^[t] 1021 :=
  absurd hr (by decide)
private theorem exists_1022 (hr : 1022 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1022 ∧ step^[p] (step^[t] 1022) = step^[t] 1022 :=
  absurd hr (by decide)
private theorem exists_1023 (hr : 1023 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1023 ∧ step^[p] (step^[t] 1023) = step^[t] 1023 :=
  absurd hr (by decide)
private theorem exists_1024 (hr : 1024 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1024 ∧ step^[p] (step^[t] 1024) = step^[t] 1024 :=
  absurd hr (by decide)
private theorem exists_1025 (hr : 1025 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1025 ∧ step^[p] (step^[t] 1025) = step^[t] 1025 :=
  absurd hr (by decide)
private theorem exists_1026 (hr : 1026 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1026 ∧ step^[p] (step^[t] 1026) = step^[t] 1026 :=
  absurd hr (by decide)
private theorem exists_1027 (hr : 1027 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1027 ∧ step^[p] (step^[t] 1027) = step^[t] 1027 :=
  absurd hr (by decide)
private theorem exists_1028 (hr : 1028 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1028 ∧ step^[p] (step^[t] 1028) = step^[t] 1028 :=
  absurd hr (by decide)
private theorem exists_1029 (hr : 1029 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1029 ∧ step^[p] (step^[t] 1029) = step^[t] 1029 :=
  absurd hr (by decide)
private theorem exists_1030 (hr : 1030 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1030 ∧ step^[p] (step^[t] 1030) = step^[t] 1030 :=
  absurd hr (by decide)
private theorem exists_1031 (hr : 1031 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1031 ∧ step^[p] (step^[t] 1031) = step^[t] 1031 :=
  absurd hr (by decide)
private theorem exists_1032 (hr : 1032 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1032 ∧ step^[p] (step^[t] 1032) = step^[t] 1032 :=
  absurd hr (by decide)
private theorem exists_1033 (hr : 1033 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1033 ∧ step^[p] (step^[t] 1033) = step^[t] 1033 :=
  absurd hr (by decide)
private theorem exists_1034 (hr : 1034 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1034 ∧ step^[p] (step^[t] 1034) = step^[t] 1034 :=
  absurd hr (by decide)
private theorem exists_1035 (hr : 1035 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1035 ∧ step^[p] (step^[t] 1035) = step^[t] 1035 :=
  absurd hr (by decide)
private theorem exists_1036 (hr : 1036 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1036 ∧ step^[p] (step^[t] 1036) = step^[t] 1036 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1036 = 3553) (by decide : step^[15] 3553 = 302590)) (step_trans (by decide : step^[15] 302590 = 8244) (by decide : step^[15] 8244 = 1135))) (by decide : step^[10] 1135 = 15)) (step_trans (step_trans (step_trans (by decide : step^[15] 15 = 2048) (by decide : step^[15] 2048 = 174935)) (step_trans (by decide : step^[15] 174935 = 595300) (by decide : step^[15] 595300 = 81185))) (step_trans (step_trans (by decide : step^[15] 81185 = 276294) (by decide : step^[15] 276294 = 7534)) (by decide : step^[13] 7534 = 15)))
private theorem exists_1037 (hr : 1037 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1037 ∧ step^[p] (step^[t] 1037) = step^[t] 1037 :=
  absurd hr (by decide)
private theorem exists_1038 (hr : 1038 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1038 ∧ step^[p] (step^[t] 1038) = step^[t] 1038 :=
  absurd hr (by decide)
private theorem exists_1039 (hr : 1039 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1039 ∧ step^[p] (step^[t] 1039) = step^[t] 1039 :=
  absurd hr (by decide)
private theorem exists_1040 (hr : 1040 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1040 ∧ step^[p] (step^[t] 1040) = step^[t] 1040 :=
  absurd hr (by decide)
private theorem exists_1041 (hr : 1041 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1041 ∧ step^[p] (step^[t] 1041) = step^[t] 1041 :=
  absurd hr (by decide)
private theorem exists_1042 (hr : 1042 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1042 ∧ step^[p] (step^[t] 1042) = step^[t] 1042 :=
  absurd hr (by decide)
private theorem exists_1043 (hr : 1043 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1043 ∧ step^[p] (step^[t] 1043) = step^[t] 1043 :=
  absurd hr (by decide)
private theorem exists_1044 (hr : 1044 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1044 ∧ step^[p] (step^[t] 1044) = step^[t] 1044 :=
  absurd hr (by decide)
private theorem exists_1045 (hr : 1045 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1045 ∧ step^[p] (step^[t] 1045) = step^[t] 1045 :=
  absurd hr (by decide)
private theorem exists_1046 (hr : 1046 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1046 ∧ step^[p] (step^[t] 1046) = step^[t] 1046 :=
  absurd hr (by decide)
private theorem exists_1047 (hr : 1047 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1047 ∧ step^[p] (step^[t] 1047) = step^[t] 1047 :=
  absurd hr (by decide)
private theorem exists_1048 (hr : 1048 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1048 ∧ step^[p] (step^[t] 1048) = step^[t] 1048 :=
  absurd hr (by decide)
private theorem exists_1049 (hr : 1049 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1049 ∧ step^[p] (step^[t] 1049) = step^[t] 1049 :=
  absurd hr (by decide)
private theorem exists_1050 (hr : 1050 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1050 ∧ step^[p] (step^[t] 1050) = step^[t] 1050 :=
  absurd hr (by decide)
private theorem exists_1051 (hr : 1051 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1051 ∧ step^[p] (step^[t] 1051) = step^[t] 1051 :=
  absurd hr (by decide)
private theorem exists_1052 (hr : 1052 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1052 ∧ step^[p] (step^[t] 1052) = step^[t] 1052 :=
  absurd hr (by decide)
private theorem exists_1053 (hr : 1053 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1053 ∧ step^[p] (step^[t] 1053) = step^[t] 1053 :=
  absurd hr (by decide)
private theorem exists_1054 (hr : 1054 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1054 ∧ step^[p] (step^[t] 1054) = step^[t] 1054 :=
  absurd hr (by decide)
private theorem exists_1055 (hr : 1055 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1055 ∧ step^[p] (step^[t] 1055) = step^[t] 1055 :=
  absurd hr (by decide)
private theorem exists_1056 (hr : 1056 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1056 ∧ step^[p] (step^[t] 1056) = step^[t] 1056 :=
  absurd hr (by decide)
private theorem exists_1057 (hr : 1057 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1057 ∧ step^[p] (step^[t] 1057) = step^[t] 1057 :=
  absurd hr (by decide)
private theorem exists_1058 (hr : 1058 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1058 ∧ step^[p] (step^[t] 1058) = step^[t] 1058 :=
  absurd hr (by decide)
private theorem exists_1059 (hr : 1059 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1059 ∧ step^[p] (step^[t] 1059) = step^[t] 1059 :=
  absurd hr (by decide)
private theorem exists_1060 (hr : 1060 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1060 ∧ step^[p] (step^[t] 1060) = step^[t] 1060 :=
  absurd hr (by decide)
private theorem exists_1061 (hr : 1061 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1061 ∧ step^[p] (step^[t] 1061) = step^[t] 1061 :=
  absurd hr (by decide)
private theorem exists_1062 (hr : 1062 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1062 ∧ step^[p] (step^[t] 1062) = step^[t] 1062 :=
  absurd hr (by decide)
private theorem exists_1063 (hr : 1063 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1063 ∧ step^[p] (step^[t] 1063) = step^[t] 1063 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1063 = 18153) (by decide : step^[15] 18153 = 2476)) (step_trans (by decide : step^[15] 2476 = 70) (by decide : step^[15] 70 = 31144))) (step_trans (step_trans (by decide : step^[15] 31144 = 4249) (by decide : step^[15] 4249 = 580)) (by decide : step^[5] 580 = 60))) (by decide : step^[3] 60 = 60)
private theorem exists_1064 (hr : 1064 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1064 ∧ step^[p] (step^[t] 1064) = step^[t] 1064 :=
  absurd hr (by decide)
private theorem exists_1065 (hr : 1065 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1065 ∧ step^[p] (step^[t] 1065) = step^[t] 1065 :=
  absurd hr (by decide)
private theorem exists_1066 (hr : 1066 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1066 ∧ step^[p] (step^[t] 1066) = step^[t] 1066 :=
  absurd hr (by decide)
private theorem exists_1067 (hr : 1067 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1067 ∧ step^[p] (step^[t] 1067) = step^[t] 1067 :=
  absurd hr (by decide)
private theorem exists_1068 (hr : 1068 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1068 ∧ step^[p] (step^[t] 1068) = step^[t] 1068 :=
  absurd hr (by decide)
private theorem exists_1069 (hr : 1069 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1069 ∧ step^[p] (step^[t] 1069) = step^[t] 1069 :=
  absurd hr (by decide)
private theorem exists_1070 (hr : 1070 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1070 ∧ step^[p] (step^[t] 1070) = step^[t] 1070 :=
  absurd hr (by decide)
private theorem exists_1071 (hr : 1071 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1071 ∧ step^[p] (step^[t] 1071) = step^[t] 1071 :=
  absurd hr (by decide)
private theorem exists_1072 (hr : 1072 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1072 ∧ step^[p] (step^[t] 1072) = step^[t] 1072 :=
  absurd hr (by decide)
private theorem exists_1073 (hr : 1073 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1073 ∧ step^[p] (step^[t] 1073) = step^[t] 1073 :=
  absurd hr (by decide)
private theorem exists_1074 (hr : 1074 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1074 ∧ step^[p] (step^[t] 1074) = step^[t] 1074 :=
  absurd hr (by decide)
private theorem exists_1075 (hr : 1075 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1075 ∧ step^[p] (step^[t] 1075) = step^[t] 1075 :=
  absurd hr (by decide)
private theorem exists_1076 (hr : 1076 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1076 ∧ step^[p] (step^[t] 1076) = step^[t] 1076 :=
  absurd hr (by decide)
private theorem exists_1077 (hr : 1077 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1077 ∧ step^[p] (step^[t] 1077) = step^[t] 1077 :=
  absurd hr (by decide)
private theorem exists_1078 (hr : 1078 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1078 ∧ step^[p] (step^[t] 1078) = step^[t] 1078 :=
  absurd hr (by decide)
private theorem exists_1079 (hr : 1079 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1079 ∧ step^[p] (step^[t] 1079) = step^[t] 1079 :=
  absurd hr (by decide)
private theorem exists_1080 (hr : 1080 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1080 ∧ step^[p] (step^[t] 1080) = step^[t] 1080 :=
  absurd hr (by decide)
private theorem exists_1081 (hr : 1081 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1081 ∧ step^[p] (step^[t] 1081) = step^[t] 1081 :=
  absurd hr (by decide)
private theorem exists_1082 (hr : 1082 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1082 ∧ step^[p] (step^[t] 1082) = step^[t] 1082 :=
  absurd hr (by decide)
private theorem exists_1083 (hr : 1083 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1083 ∧ step^[p] (step^[t] 1083) = step^[t] 1083 :=
  absurd hr (by decide)
private theorem exists_1084 (hr : 1084 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1084 ∧ step^[p] (step^[t] 1084) = step^[t] 1084 :=
  absurd hr (by decide)
private theorem exists_1085 (hr : 1085 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1085 ∧ step^[p] (step^[t] 1085) = step^[t] 1085 :=
  absurd hr (by decide)
private theorem exists_1086 (hr : 1086 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1086 ∧ step^[p] (step^[t] 1086) = step^[t] 1086 :=
  absurd hr (by decide)
private theorem exists_1087 (hr : 1087 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1087 ∧ step^[p] (step^[t] 1087) = step^[t] 1087 :=
  absurd hr (by decide)
private theorem exists_1088 (hr : 1088 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1088 ∧ step^[p] (step^[t] 1088) = step^[t] 1088 :=
  absurd hr (by decide)
private theorem exists_1089 (hr : 1089 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1089 ∧ step^[p] (step^[t] 1089) = step^[t] 1089 :=
  absurd hr (by decide)
private theorem exists_1090 (hr : 1090 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1090 ∧ step^[p] (step^[t] 1090) = step^[t] 1090 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1090 = 93035) (by decide : step^[15] 93035 = 2533)) (by decide : step^[10] 2533 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_1091 (hr : 1091 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1091 ∧ step^[p] (step^[t] 1091) = step^[t] 1091 :=
  absurd hr (by decide)
private theorem exists_1092 (hr : 1092 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1092 ∧ step^[p] (step^[t] 1092) = step^[t] 1092 :=
  absurd hr (by decide)
private theorem exists_1093 (hr : 1093 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1093 ∧ step^[p] (step^[t] 1093) = step^[t] 1093 :=
  absurd hr (by decide)
private theorem exists_1094 (hr : 1094 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1094 ∧ step^[p] (step^[t] 1094) = step^[t] 1094 :=
  absurd hr (by decide)
private theorem exists_1095 (hr : 1095 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1095 ∧ step^[p] (step^[t] 1095) = step^[t] 1095 :=
  absurd hr (by decide)
private theorem exists_1096 (hr : 1096 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1096 ∧ step^[p] (step^[t] 1096) = step^[t] 1096 :=
  absurd hr (by decide)
private theorem exists_1097 (hr : 1097 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1097 ∧ step^[p] (step^[t] 1097) = step^[t] 1097 :=
  absurd hr (by decide)
private theorem exists_1098 (hr : 1098 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1098 ∧ step^[p] (step^[t] 1098) = step^[t] 1098 :=
  absurd hr (by decide)
private theorem exists_1099 (hr : 1099 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1099 ∧ step^[p] (step^[t] 1099) = step^[t] 1099 :=
  absurd hr (by decide)
private theorem exists_1100 (hr : 1100 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1100 ∧ step^[p] (step^[t] 1100) = step^[t] 1100 :=
  absurd hr (by decide)
private theorem exists_1101 (hr : 1101 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1101 ∧ step^[p] (step^[t] 1101) = step^[t] 1101 :=
  absurd hr (by decide)
private theorem exists_1102 (hr : 1102 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1102 ∧ step^[p] (step^[t] 1102) = step^[t] 1102 :=
  absurd hr (by decide)
private theorem exists_1103 (hr : 1103 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1103 ∧ step^[p] (step^[t] 1103) = step^[t] 1103 :=
  absurd hr (by decide)
private theorem exists_1104 (hr : 1104 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1104 ∧ step^[p] (step^[t] 1104) = step^[t] 1104 :=
  absurd hr (by decide)
private theorem exists_1105 (hr : 1105 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1105 ∧ step^[p] (step^[t] 1105) = step^[t] 1105 :=
  absurd hr (by decide)
private theorem exists_1106 (hr : 1106 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1106 ∧ step^[p] (step^[t] 1106) = step^[t] 1106 :=
  absurd hr (by decide)
private theorem exists_1107 (hr : 1107 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1107 ∧ step^[p] (step^[t] 1107) = step^[t] 1107 :=
  absurd hr (by decide)
private theorem exists_1108 (hr : 1108 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1108 ∧ step^[p] (step^[t] 1108) = step^[t] 1108 :=
  absurd hr (by decide)
private theorem exists_1109 (hr : 1109 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1109 ∧ step^[p] (step^[t] 1109) = step^[t] 1109 :=
  absurd hr (by decide)
private theorem exists_1110 (hr : 1110 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1110 ∧ step^[p] (step^[t] 1110) = step^[t] 1110 :=
  absurd hr (by decide)
private theorem exists_1111 (hr : 1111 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1111 ∧ step^[p] (step^[t] 1111) = step^[t] 1111 :=
  absurd hr (by decide)
private theorem exists_1112 (hr : 1112 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1112 ∧ step^[p] (step^[t] 1112) = step^[t] 1112 :=
  absurd hr (by decide)
private theorem exists_1113 (hr : 1113 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1113 ∧ step^[p] (step^[t] 1113) = step^[t] 1113 :=
  absurd hr (by decide)
private theorem exists_1114 (hr : 1114 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1114 ∧ step^[p] (step^[t] 1114) = step^[t] 1114 :=
  absurd hr (by decide)
private theorem exists_1115 (hr : 1115 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1115 ∧ step^[p] (step^[t] 1115) = step^[t] 1115 :=
  absurd hr (by decide)
private theorem exists_1116 (hr : 1116 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1116 ∧ step^[p] (step^[t] 1116) = step^[t] 1116 :=
  absurd hr (by decide)
private theorem exists_1117 (hr : 1117 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1117 ∧ step^[p] (step^[t] 1117) = step^[t] 1117 :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 1117 = 33) (by decide : step^[4] 33 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_1118 (hr : 1118 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1118 ∧ step^[p] (step^[t] 1118) = step^[t] 1118 :=
  absurd hr (by decide)
private theorem exists_1119 (hr : 1119 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1119 ∧ step^[p] (step^[t] 1119) = step^[t] 1119 :=
  absurd hr (by decide)
private theorem exists_1120 (hr : 1120 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1120 ∧ step^[p] (step^[t] 1120) = step^[t] 1120 :=
  absurd hr (by decide)
private theorem exists_1121 (hr : 1121 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1121 ∧ step^[p] (step^[t] 1121) = step^[t] 1121 :=
  absurd hr (by decide)
private theorem exists_1122 (hr : 1122 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1122 ∧ step^[p] (step^[t] 1122) = step^[t] 1122 :=
  absurd hr (by decide)
private theorem exists_1123 (hr : 1123 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1123 ∧ step^[p] (step^[t] 1123) = step^[t] 1123 :=
  absurd hr (by decide)
private theorem exists_1124 (hr : 1124 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1124 ∧ step^[p] (step^[t] 1124) = step^[t] 1124 :=
  absurd hr (by decide)
private theorem exists_1125 (hr : 1125 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1125 ∧ step^[p] (step^[t] 1125) = step^[t] 1125 :=
  absurd hr (by decide)
private theorem exists_1126 (hr : 1126 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1126 ∧ step^[p] (step^[t] 1126) = step^[t] 1126 :=
  absurd hr (by decide)
private theorem exists_1127 (hr : 1127 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1127 ∧ step^[p] (step^[t] 1127) = step^[t] 1127 :=
  absurd hr (by decide)
private theorem exists_1128 (hr : 1128 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1128 ∧ step^[p] (step^[t] 1128) = step^[t] 1128 :=
  absurd hr (by decide)
private theorem exists_1129 (hr : 1129 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1129 ∧ step^[p] (step^[t] 1129) = step^[t] 1129 :=
  absurd hr (by decide)
private theorem exists_1130 (hr : 1130 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1130 ∧ step^[p] (step^[t] 1130) = step^[t] 1130 :=
  absurd hr (by decide)
private theorem exists_1131 (hr : 1131 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1131 ∧ step^[p] (step^[t] 1131) = step^[t] 1131 :=
  absurd hr (by decide)
private theorem exists_1132 (hr : 1132 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1132 ∧ step^[p] (step^[t] 1132) = step^[t] 1132 :=
  absurd hr (by decide)
private theorem exists_1133 (hr : 1133 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1133 ∧ step^[p] (step^[t] 1133) = step^[t] 1133 :=
  absurd hr (by decide)
private theorem exists_1134 (hr : 1134 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1134 ∧ step^[p] (step^[t] 1134) = step^[t] 1134 :=
  absurd hr (by decide)
private theorem exists_1135 (hr : 1135 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1135 ∧ step^[p] (step^[t] 1135) = step^[t] 1135 :=
  absurd hr (by decide)
private theorem exists_1136 (hr : 1136 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1136 ∧ step^[p] (step^[t] 1136) = step^[t] 1136 :=
  absurd hr (by decide)
private theorem exists_1137 (hr : 1137 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1137 ∧ step^[p] (step^[t] 1137) = step^[t] 1137 :=
  absurd hr (by decide)
private theorem exists_1138 (hr : 1138 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1138 ∧ step^[p] (step^[t] 1138) = step^[t] 1138 :=
  absurd hr (by decide)
private theorem exists_1139 (hr : 1139 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1139 ∧ step^[p] (step^[t] 1139) = step^[t] 1139 :=
  absurd hr (by decide)
private theorem exists_1140 (hr : 1140 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1140 ∧ step^[p] (step^[t] 1140) = step^[t] 1140 :=
  absurd hr (by decide)
private theorem exists_1141 (hr : 1141 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1141 ∧ step^[p] (step^[t] 1141) = step^[t] 1141 :=
  absurd hr (by decide)
private theorem exists_1142 (hr : 1142 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1142 ∧ step^[p] (step^[t] 1142) = step^[t] 1142 :=
  absurd hr (by decide)
private theorem exists_1143 (hr : 1143 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1143 ∧ step^[p] (step^[t] 1143) = step^[t] 1143 :=
  absurd hr (by decide)
private theorem exists_1144 (hr : 1144 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1144 ∧ step^[p] (step^[t] 1144) = step^[t] 1144 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1144 = 97685) (by decide : step^[15] 97685 = 544)) (by decide : step^[13] 544 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_1145 (hr : 1145 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1145 ∧ step^[p] (step^[t] 1145) = step^[t] 1145 :=
  absurd hr (by decide)
private theorem exists_1146 (hr : 1146 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1146 ∧ step^[p] (step^[t] 1146) = step^[t] 1146 :=
  absurd hr (by decide)
private theorem exists_1147 (hr : 1147 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1147 ∧ step^[p] (step^[t] 1147) = step^[t] 1147 :=
  absurd hr (by decide)
private theorem exists_1148 (hr : 1148 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1148 ∧ step^[p] (step^[t] 1148) = step^[t] 1148 :=
  absurd hr (by decide)
private theorem exists_1149 (hr : 1149 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1149 ∧ step^[p] (step^[t] 1149) = step^[t] 1149 :=
  absurd hr (by decide)
private theorem exists_1150 (hr : 1150 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1150 ∧ step^[p] (step^[t] 1150) = step^[t] 1150 :=
  absurd hr (by decide)

private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1071 h0
  · exact exists_1072 h0
  · exact exists_1073 h0
  · exact exists_1074 h0
  · exact exists_1075 h0
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1096 h0
  · exact exists_1097 h0
  · exact exists_1098 h0
  · exact exists_1099 h0
  · exact exists_1100 h0
private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1121 h0
  · exact exists_1122 h0
  · exact exists_1123 h0
  · exact exists_1124 h0
  · exact exists_1125 h0
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1146 h0
  · exact exists_1147 h0
  · exact exists_1148 h0
  · exact exists_1149 h0
  · exact exists_1150 h0

private theorem of_range (n : ℕ) (hlo : 1001 ≤ n) (hN : n ≤ 1150) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n hlo (Nat.lt_succ_iff.mp h1026) h0
  rcases Nat.lt_or_ge n 1051 with h1051 | h1051
  · exact block_1026_1050 n h1026 (Nat.lt_succ_iff.mp h1051) h0
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n h1051 (Nat.lt_succ_iff.mp h1076) h0
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact block_1076_1100 n h1076 (Nat.lt_succ_iff.mp h1101) h0
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n h1101 (Nat.lt_succ_iff.mp h1126) h0
  exact block_1126_1150 n h1126 hN h0

def H1 : Prop := ∀ n : ℕ, 1000 < n → n ≤ 1150 → n % 27 = 10 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop := ∀ n : ℕ, 1150 < n → n % 27 = 10 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1001 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1150
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a353313_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
