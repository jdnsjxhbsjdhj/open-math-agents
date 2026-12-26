import OMAReductions.R_OeisA236998_conjecture_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of OeisA236998.conjecture_3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 1159 (cases in [1010, 1159]). -/

namespace OMA.R_OeisA236998_conjecture_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1010 (ho : Odd 1010) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1010 ∧ 2 ∣ b ∧ IsSquare ((1010 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1010 ∧ Odd b ∧ IsSquare ((2 * (1010 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1011 (ho : Odd 1011) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1011 ∧ 2 ∣ b ∧ IsSquare ((1011 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1011 ∧ Odd b ∧ IsSquare ((2 * (1011 - b)) * b.totient) :=
  absurd ⟨144, by norm_num, by norm_num, by norm_num, ⟨204, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1012 (ho : Odd 1012) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1012 ∧ 2 ∣ b ∧ IsSquare ((1012 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1012 ∧ Odd b ∧ IsSquare ((2 * (1012 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1013 (ho : Odd 1013) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1013 ∧ 2 ∣ b ∧ IsSquare ((1013 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1013 ∧ Odd b ∧ IsSquare ((2 * (1013 - b)) * b.totient) :=
  absurd ⟨652, by norm_num, by norm_num, by norm_num, ⟨342, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1014 (ho : Odd 1014) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1014 ∧ 2 ∣ b ∧ IsSquare ((1014 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1014 ∧ Odd b ∧ IsSquare ((2 * (1014 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1015 (ho : Odd 1015) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1015 ∧ 2 ∣ b ∧ IsSquare ((1015 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1015 ∧ Odd b ∧ IsSquare ((2 * (1015 - b)) * b.totient) :=
  absurd ⟨988, by norm_num, by norm_num, by norm_num, ⟨108, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1016 (ho : Odd 1016) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1016 ∧ 2 ∣ b ∧ IsSquare ((1016 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1016 ∧ Odd b ∧ IsSquare ((2 * (1016 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1017 (ho : Odd 1017) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1017 ∧ 2 ∣ b ∧ IsSquare ((1017 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1017 ∧ Odd b ∧ IsSquare ((2 * (1017 - b)) * b.totient) :=
  absurd ⟨342, by norm_num, by norm_num, by norm_num, ⟨270, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1018 (ho : Odd 1018) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1018 ∧ 2 ∣ b ∧ IsSquare ((1018 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1018 ∧ Odd b ∧ IsSquare ((2 * (1018 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1019 (ho : Odd 1019) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1019 ∧ 2 ∣ b ∧ IsSquare ((1019 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1019 ∧ Odd b ∧ IsSquare ((2 * (1019 - b)) * b.totient) :=
  absurd ⟨394, by norm_num, by norm_num, by norm_num, ⟨350, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1020 (ho : Odd 1020) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1020 ∧ 2 ∣ b ∧ IsSquare ((1020 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1020 ∧ Odd b ∧ IsSquare ((2 * (1020 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1021 (ho : Odd 1021) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1021 ∧ 2 ∣ b ∧ IsSquare ((1021 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1021 ∧ Odd b ∧ IsSquare ((2 * (1021 - b)) * b.totient) :=
  absurd ⟨60, by norm_num, by norm_num, by norm_num, ⟨124, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1022 (ho : Odd 1022) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1022 ∧ 2 ∣ b ∧ IsSquare ((1022 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1022 ∧ Odd b ∧ IsSquare ((2 * (1022 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1023 (ho : Odd 1023) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1023 ∧ 2 ∣ b ∧ IsSquare ((1023 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1023 ∧ Odd b ∧ IsSquare ((2 * (1023 - b)) * b.totient) :=
  absurd ⟨156, by norm_num, by norm_num, by norm_num, ⟨204, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1024 (ho : Odd 1024) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1024 ∧ 2 ∣ b ∧ IsSquare ((1024 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1024 ∧ Odd b ∧ IsSquare ((2 * (1024 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1025 (ho : Odd 1025) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1025 ∧ 2 ∣ b ∧ IsSquare ((1025 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1025 ∧ Odd b ∧ IsSquare ((2 * (1025 - b)) * b.totient) :=
  absurd ⟨296, by norm_num, by norm_num, by norm_num, ⟨324, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1026 (ho : Odd 1026) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1026 ∧ 2 ∣ b ∧ IsSquare ((1026 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1026 ∧ Odd b ∧ IsSquare ((2 * (1026 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1027 (ho : Odd 1027) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1027 ∧ 2 ∣ b ∧ IsSquare ((1027 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1027 ∧ Odd b ∧ IsSquare ((2 * (1027 - b)) * b.totient) :=
  absurd ⟨520, by norm_num, by norm_num, by norm_num, ⟨312, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1028 (ho : Odd 1028) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1028 ∧ 2 ∣ b ∧ IsSquare ((1028 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1028 ∧ Odd b ∧ IsSquare ((2 * (1028 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1029 (ho : Odd 1029) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1029 ∧ 2 ∣ b ∧ IsSquare ((1029 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1029 ∧ Odd b ∧ IsSquare ((2 * (1029 - b)) * b.totient) :=
  absurd ⟨138, by norm_num, by norm_num, by norm_num, ⟨198, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1030 (ho : Odd 1030) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1030 ∧ 2 ∣ b ∧ IsSquare ((1030 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1030 ∧ Odd b ∧ IsSquare ((2 * (1030 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1031 (ho : Odd 1031) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1031 ∧ 2 ∣ b ∧ IsSquare ((1031 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1031 ∧ Odd b ∧ IsSquare ((2 * (1031 - b)) * b.totient) :=
  ⟨63, by norm_num, by norm_num, ⟨31, by decide⟩, ⟨264, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_1032 (ho : Odd 1032) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1032 ∧ 2 ∣ b ∧ IsSquare ((1032 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1032 ∧ Odd b ∧ IsSquare ((2 * (1032 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1033 (ho : Odd 1033) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1033 ∧ 2 ∣ b ∧ IsSquare ((1033 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1033 ∧ Odd b ∧ IsSquare ((2 * (1033 - b)) * b.totient) :=
  absurd ⟨192, by norm_num, by norm_num, by norm_num, ⟨232, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1034 (ho : Odd 1034) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1034 ∧ 2 ∣ b ∧ IsSquare ((1034 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1034 ∧ Odd b ∧ IsSquare ((2 * (1034 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1035 (ho : Odd 1035) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1035 ∧ 2 ∣ b ∧ IsSquare ((1035 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1035 ∧ Odd b ∧ IsSquare ((2 * (1035 - b)) * b.totient) :=
  absurd ⟨74, by norm_num, by norm_num, by norm_num, ⟨186, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1036 (ho : Odd 1036) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1036 ∧ 2 ∣ b ∧ IsSquare ((1036 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1036 ∧ Odd b ∧ IsSquare ((2 * (1036 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1037 (ho : Odd 1037) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1037 ∧ 2 ∣ b ∧ IsSquare ((1037 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1037 ∧ Odd b ∧ IsSquare ((2 * (1037 - b)) * b.totient) :=
  absurd ⟨76, by norm_num, by norm_num, by norm_num, ⟨186, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1038 (ho : Odd 1038) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1038 ∧ 2 ∣ b ∧ IsSquare ((1038 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1038 ∧ Odd b ∧ IsSquare ((2 * (1038 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1039 (ho : Odd 1039) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1039 ∧ 2 ∣ b ∧ IsSquare ((1039 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1039 ∧ Odd b ∧ IsSquare ((2 * (1039 - b)) * b.totient) :=
  absurd ⟨434, by norm_num, by norm_num, by norm_num, ⟨330, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1040 (ho : Odd 1040) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1040 ∧ 2 ∣ b ∧ IsSquare ((1040 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1040 ∧ Odd b ∧ IsSquare ((2 * (1040 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1041 (ho : Odd 1041) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1041 ∧ 2 ∣ b ∧ IsSquare ((1041 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1041 ∧ Odd b ∧ IsSquare ((2 * (1041 - b)) * b.totient) :=
  absurd ⟨512, by norm_num, by norm_num, by norm_num, ⟨368, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1042 (ho : Odd 1042) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1042 ∧ 2 ∣ b ∧ IsSquare ((1042 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1042 ∧ Odd b ∧ IsSquare ((2 * (1042 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1043 (ho : Odd 1043) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1043 ∧ 2 ∣ b ∧ IsSquare ((1043 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1043 ∧ Odd b ∧ IsSquare ((2 * (1043 - b)) * b.totient) :=
  absurd ⟨202, by norm_num, by norm_num, by norm_num, ⟨290, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1044 (ho : Odd 1044) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1044 ∧ 2 ∣ b ∧ IsSquare ((1044 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1044 ∧ Odd b ∧ IsSquare ((2 * (1044 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1045 (ho : Odd 1045) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1045 ∧ 2 ∣ b ∧ IsSquare ((1045 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1045 ∧ Odd b ∧ IsSquare ((2 * (1045 - b)) * b.totient) :=
  absurd ⟨200, by norm_num, by norm_num, by norm_num, ⟨260, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1046 (ho : Odd 1046) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1046 ∧ 2 ∣ b ∧ IsSquare ((1046 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1046 ∧ Odd b ∧ IsSquare ((2 * (1046 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1047 (ho : Odd 1047) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1047 ∧ 2 ∣ b ∧ IsSquare ((1047 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1047 ∧ Odd b ∧ IsSquare ((2 * (1047 - b)) * b.totient) :=
  absurd ⟨180, by norm_num, by norm_num, by norm_num, ⟨204, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1048 (ho : Odd 1048) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1048 ∧ 2 ∣ b ∧ IsSquare ((1048 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1048 ∧ Odd b ∧ IsSquare ((2 * (1048 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1049 (ho : Odd 1049) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1049 ∧ 2 ∣ b ∧ IsSquare ((1049 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1049 ∧ Odd b ∧ IsSquare ((2 * (1049 - b)) * b.totient) :=
  absurd ⟨860, by norm_num, by norm_num, by norm_num, ⟨252, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1050 (ho : Odd 1050) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1050 ∧ 2 ∣ b ∧ IsSquare ((1050 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1050 ∧ Odd b ∧ IsSquare ((2 * (1050 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1051 (ho : Odd 1051) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1051 ∧ 2 ∣ b ∧ IsSquare ((1051 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1051 ∧ Odd b ∧ IsSquare ((2 * (1051 - b)) * b.totient) :=
  absurd ⟨946, by norm_num, by norm_num, by norm_num, ⟨210, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1052 (ho : Odd 1052) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1052 ∧ 2 ∣ b ∧ IsSquare ((1052 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1052 ∧ Odd b ∧ IsSquare ((2 * (1052 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1053 (ho : Odd 1053) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1053 ∧ 2 ∣ b ∧ IsSquare ((1053 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1053 ∧ Odd b ∧ IsSquare ((2 * (1053 - b)) * b.totient) :=
  absurd ⟨378, by norm_num, by norm_num, by norm_num, ⟨270, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1054 (ho : Odd 1054) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1054 ∧ 2 ∣ b ∧ IsSquare ((1054 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1054 ∧ Odd b ∧ IsSquare ((2 * (1054 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1055 (ho : Odd 1055) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1055 ∧ 2 ∣ b ∧ IsSquare ((1055 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1055 ∧ Odd b ∧ IsSquare ((2 * (1055 - b)) * b.totient) :=
  ⟨75, by norm_num, by norm_num, ⟨37, by decide⟩, ⟨280, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_1056 (ho : Odd 1056) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1056 ∧ 2 ∣ b ∧ IsSquare ((1056 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1056 ∧ Odd b ∧ IsSquare ((2 * (1056 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1057 (ho : Odd 1057) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1057 ∧ 2 ∣ b ∧ IsSquare ((1057 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1057 ∧ Odd b ∧ IsSquare ((2 * (1057 - b)) * b.totient) :=
  absurd ⟨432, by norm_num, by norm_num, by norm_num, ⟨300, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1058 (ho : Odd 1058) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1058 ∧ 2 ∣ b ∧ IsSquare ((1058 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1058 ∧ Odd b ∧ IsSquare ((2 * (1058 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1059 (ho : Odd 1059) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1059 ∧ 2 ∣ b ∧ IsSquare ((1059 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1059 ∧ Odd b ∧ IsSquare ((2 * (1059 - b)) * b.totient) :=
  absurd ⟨924, by norm_num, by norm_num, by norm_num, ⟨180, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1060 (ho : Odd 1060) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1060 ∧ 2 ∣ b ∧ IsSquare ((1060 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1060 ∧ Odd b ∧ IsSquare ((2 * (1060 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1061 (ho : Odd 1061) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1061 ∧ 2 ∣ b ∧ IsSquare ((1061 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1061 ∧ Odd b ∧ IsSquare ((2 * (1061 - b)) * b.totient) :=
  absurd ⟨386, by norm_num, by norm_num, by norm_num, ⟨360, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1062 (ho : Odd 1062) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1062 ∧ 2 ∣ b ∧ IsSquare ((1062 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1062 ∧ Odd b ∧ IsSquare ((2 * (1062 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1063 (ho : Odd 1063) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1063 ∧ 2 ∣ b ∧ IsSquare ((1063 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1063 ∧ Odd b ∧ IsSquare ((2 * (1063 - b)) * b.totient) :=
  absurd ⟨388, by norm_num, by norm_num, by norm_num, ⟨360, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1064 (ho : Odd 1064) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1064 ∧ 2 ∣ b ∧ IsSquare ((1064 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1064 ∧ Odd b ∧ IsSquare ((2 * (1064 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1065 (ho : Odd 1065) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1065 ∧ 2 ∣ b ∧ IsSquare ((1065 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1065 ∧ Odd b ∧ IsSquare ((2 * (1065 - b)) * b.totient) :=
  absurd ⟨220, by norm_num, by norm_num, by norm_num, ⟨260, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1066 (ho : Odd 1066) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1066 ∧ 2 ∣ b ∧ IsSquare ((1066 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1066 ∧ Odd b ∧ IsSquare ((2 * (1066 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1067 (ho : Odd 1067) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1067 ∧ 2 ∣ b ∧ IsSquare ((1067 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1067 ∧ Odd b ∧ IsSquare ((2 * (1067 - b)) * b.totient) :=
  absurd ⟨560, by norm_num, by norm_num, by norm_num, ⟨312, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1068 (ho : Odd 1068) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1068 ∧ 2 ∣ b ∧ IsSquare ((1068 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1068 ∧ Odd b ∧ IsSquare ((2 * (1068 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1069 (ho : Odd 1069) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1069 ∧ 2 ∣ b ∧ IsSquare ((1069 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1069 ∧ Odd b ∧ IsSquare ((2 * (1069 - b)) * b.totient) :=
  absurd ⟨108, by norm_num, by norm_num, by norm_num, ⟨186, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1070 (ho : Odd 1070) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1070 ∧ 2 ∣ b ∧ IsSquare ((1070 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1070 ∧ Odd b ∧ IsSquare ((2 * (1070 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1071 (ho : Odd 1071) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1071 ∧ 2 ∣ b ∧ IsSquare ((1071 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1071 ∧ Odd b ∧ IsSquare ((2 * (1071 - b)) * b.totient) :=
  absurd ⟨630, by norm_num, by norm_num, by norm_num, ⟨252, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1072 (ho : Odd 1072) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1072 ∧ 2 ∣ b ∧ IsSquare ((1072 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1072 ∧ Odd b ∧ IsSquare ((2 * (1072 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1073 (ho : Odd 1073) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1073 ∧ 2 ∣ b ∧ IsSquare ((1073 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1073 ∧ Odd b ∧ IsSquare ((2 * (1073 - b)) * b.totient) :=
  absurd ⟨226, by norm_num, by norm_num, by norm_num, ⟨308, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1074 (ho : Odd 1074) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1074 ∧ 2 ∣ b ∧ IsSquare ((1074 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1074 ∧ Odd b ∧ IsSquare ((2 * (1074 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1075 (ho : Odd 1075) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1075 ∧ 2 ∣ b ∧ IsSquare ((1075 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1075 ∧ Odd b ∧ IsSquare ((2 * (1075 - b)) * b.totient) :=
  absurd ⟨114, by norm_num, by norm_num, by norm_num, ⟨186, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1076 (ho : Odd 1076) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1076 ∧ 2 ∣ b ∧ IsSquare ((1076 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1076 ∧ Odd b ∧ IsSquare ((2 * (1076 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1077 (ho : Odd 1077) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1077 ∧ 2 ∣ b ∧ IsSquare ((1077 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1077 ∧ Odd b ∧ IsSquare ((2 * (1077 - b)) * b.totient) :=
  absurd ⟨210, by norm_num, by norm_num, by norm_num, ⟨204, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1078 (ho : Odd 1078) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1078 ∧ 2 ∣ b ∧ IsSquare ((1078 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1078 ∧ Odd b ∧ IsSquare ((2 * (1078 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1079 (ho : Odd 1079) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1079 ∧ 2 ∣ b ∧ IsSquare ((1079 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1079 ∧ Odd b ∧ IsSquare ((2 * (1079 - b)) * b.totient) :=
  absurd ⟨232, by norm_num, by norm_num, by norm_num, ⟨308, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1080 (ho : Odd 1080) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1080 ∧ 2 ∣ b ∧ IsSquare ((1080 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1080 ∧ Odd b ∧ IsSquare ((2 * (1080 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1081 (ho : Odd 1081) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1081 ∧ 2 ∣ b ∧ IsSquare ((1081 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1081 ∧ Odd b ∧ IsSquare ((2 * (1081 - b)) * b.totient) :=
  absurd ⟨240, by norm_num, by norm_num, by norm_num, ⟨232, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1082 (ho : Odd 1082) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1082 ∧ 2 ∣ b ∧ IsSquare ((1082 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1082 ∧ Odd b ∧ IsSquare ((2 * (1082 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1083 (ho : Odd 1083) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1083 ∧ 2 ∣ b ∧ IsSquare ((1083 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1083 ∧ Odd b ∧ IsSquare ((2 * (1083 - b)) * b.totient) :=
  absurd ⟨576, by norm_num, by norm_num, by norm_num, ⟨312, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1084 (ho : Odd 1084) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1084 ∧ 2 ∣ b ∧ IsSquare ((1084 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1084 ∧ Odd b ∧ IsSquare ((2 * (1084 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1085 (ho : Odd 1085) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1085 ∧ 2 ∣ b ∧ IsSquare ((1085 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1085 ∧ Odd b ∧ IsSquare ((2 * (1085 - b)) * b.totient) :=
  absurd ⟨218, by norm_num, by norm_num, by norm_num, ⟨306, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1086 (ho : Odd 1086) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1086 ∧ 2 ∣ b ∧ IsSquare ((1086 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1086 ∧ Odd b ∧ IsSquare ((2 * (1086 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1087 (ho : Odd 1087) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1087 ∧ 2 ∣ b ∧ IsSquare ((1087 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1087 ∧ Odd b ∧ IsSquare ((2 * (1087 - b)) * b.totient) :=
  absurd ⟨126, by norm_num, by norm_num, by norm_num, ⟨186, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1088 (ho : Odd 1088) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1088 ∧ 2 ∣ b ∧ IsSquare ((1088 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1088 ∧ Odd b ∧ IsSquare ((2 * (1088 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1089 (ho : Odd 1089) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1089 ∧ 2 ∣ b ∧ IsSquare ((1089 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1089 ∧ Odd b ∧ IsSquare ((2 * (1089 - b)) * b.totient) :=
  absurd ⟨128, by norm_num, by norm_num, by norm_num, ⟨248, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1090 (ho : Odd 1090) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1090 ∧ 2 ∣ b ∧ IsSquare ((1090 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1090 ∧ Odd b ∧ IsSquare ((2 * (1090 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1091 (ho : Odd 1091) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1091 ∧ 2 ∣ b ∧ IsSquare ((1091 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1091 ∧ Odd b ∧ IsSquare ((2 * (1091 - b)) * b.totient) :=
  absurd ⟨2, by norm_num, by norm_num, by norm_num, ⟨33, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1092 (ho : Odd 1092) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1092 ∧ 2 ∣ b ∧ IsSquare ((1092 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1092 ∧ Odd b ∧ IsSquare ((2 * (1092 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1093 (ho : Odd 1093) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1093 ∧ 2 ∣ b ∧ IsSquare ((1093 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1093 ∧ Odd b ∧ IsSquare ((2 * (1093 - b)) * b.totient) :=
  absurd ⟨268, by norm_num, by norm_num, by norm_num, ⟨330, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1094 (ho : Odd 1094) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1094 ∧ 2 ∣ b ∧ IsSquare ((1094 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1094 ∧ Odd b ∧ IsSquare ((2 * (1094 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1095 (ho : Odd 1095) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1095 ∧ 2 ∣ b ∧ IsSquare ((1095 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1095 ∧ Odd b ∧ IsSquare ((2 * (1095 - b)) * b.totient) :=
  absurd ⟨850, by norm_num, by norm_num, by norm_num, ⟨280, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1096 (ho : Odd 1096) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1096 ∧ 2 ∣ b ∧ IsSquare ((1096 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1096 ∧ Odd b ∧ IsSquare ((2 * (1096 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1097 (ho : Odd 1097) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1097 ∧ 2 ∣ b ∧ IsSquare ((1097 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1097 ∧ Odd b ∧ IsSquare ((2 * (1097 - b)) * b.totient) :=
  absurd ⟨8, by norm_num, by norm_num, by norm_num, ⟨66, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1098 (ho : Odd 1098) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1098 ∧ 2 ∣ b ∧ IsSquare ((1098 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1098 ∧ Odd b ∧ IsSquare ((2 * (1098 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1099 (ho : Odd 1099) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1099 ∧ 2 ∣ b ∧ IsSquare ((1099 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1099 ∧ Odd b ∧ IsSquare ((2 * (1099 - b)) * b.totient) :=
  absurd ⟨10, by norm_num, by norm_num, by norm_num, ⟨66, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1100 (ho : Odd 1100) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1100 ∧ 2 ∣ b ∧ IsSquare ((1100 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1100 ∧ Odd b ∧ IsSquare ((2 * (1100 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1101 (ho : Odd 1101) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1101 ∧ 2 ∣ b ∧ IsSquare ((1101 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1101 ∧ Odd b ∧ IsSquare ((2 * (1101 - b)) * b.totient) :=
  absurd ⟨12, by norm_num, by norm_num, by norm_num, ⟨66, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1102 (ho : Odd 1102) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1102 ∧ 2 ∣ b ∧ IsSquare ((1102 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1102 ∧ Odd b ∧ IsSquare ((2 * (1102 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1103 (ho : Odd 1103) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1103 ∧ 2 ∣ b ∧ IsSquare ((1103 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1103 ∧ Odd b ∧ IsSquare ((2 * (1103 - b)) * b.totient) :=
  absurd ⟨928, by norm_num, by norm_num, by norm_num, ⟨280, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1104 (ho : Odd 1104) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1104 ∧ 2 ∣ b ∧ IsSquare ((1104 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1104 ∧ Odd b ∧ IsSquare ((2 * (1104 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1105 (ho : Odd 1105) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1105 ∧ 2 ∣ b ∧ IsSquare ((1105 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1105 ∧ Odd b ∧ IsSquare ((2 * (1105 - b)) * b.totient) :=
  absurd ⟨762, by norm_num, by norm_num, by norm_num, ⟨294, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1106 (ho : Odd 1106) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1106 ∧ 2 ∣ b ∧ IsSquare ((1106 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1106 ∧ Odd b ∧ IsSquare ((2 * (1106 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1107 (ho : Odd 1107) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1107 ∧ 2 ∣ b ∧ IsSquare ((1107 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1107 ∧ Odd b ∧ IsSquare ((2 * (1107 - b)) * b.totient) :=
  absurd ⟨732, by norm_num, by norm_num, by norm_num, ⟨300, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1108 (ho : Odd 1108) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1108 ∧ 2 ∣ b ∧ IsSquare ((1108 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1108 ∧ Odd b ∧ IsSquare ((2 * (1108 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1109 (ho : Odd 1109) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1109 ∧ 2 ∣ b ∧ IsSquare ((1109 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1109 ∧ Odd b ∧ IsSquare ((2 * (1109 - b)) * b.totient) :=
  absurd ⟨26, by norm_num, by norm_num, by norm_num, ⟨114, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1110 (ho : Odd 1110) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1110 ∧ 2 ∣ b ∧ IsSquare ((1110 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1110 ∧ Odd b ∧ IsSquare ((2 * (1110 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1111 (ho : Odd 1111) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1111 ∧ 2 ∣ b ∧ IsSquare ((1111 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1111 ∧ Odd b ∧ IsSquare ((2 * (1111 - b)) * b.totient) :=
  absurd ⟨28, by norm_num, by norm_num, by norm_num, ⟨114, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1112 (ho : Odd 1112) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1112 ∧ 2 ∣ b ∧ IsSquare ((1112 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1112 ∧ Odd b ∧ IsSquare ((2 * (1112 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1113 (ho : Odd 1113) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1113 ∧ 2 ∣ b ∧ IsSquare ((1113 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1113 ∧ Odd b ∧ IsSquare ((2 * (1113 - b)) * b.totient) :=
  absurd ⟨738, by norm_num, by norm_num, by norm_num, ⟨300, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1114 (ho : Odd 1114) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1114 ∧ 2 ∣ b ∧ IsSquare ((1114 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1114 ∧ Odd b ∧ IsSquare ((2 * (1114 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1115 (ho : Odd 1115) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1115 ∧ 2 ∣ b ∧ IsSquare ((1115 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1115 ∧ Odd b ∧ IsSquare ((2 * (1115 - b)) * b.totient) :=
  absurd ⟨872, by norm_num, by norm_num, by norm_num, ⟨324, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1116 (ho : Odd 1116) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1116 ∧ 2 ∣ b ∧ IsSquare ((1116 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1116 ∧ Odd b ∧ IsSquare ((2 * (1116 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1117 (ho : Odd 1117) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1117 ∧ 2 ∣ b ∧ IsSquare ((1117 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1117 ∧ Odd b ∧ IsSquare ((2 * (1117 - b)) * b.totient) :=
  absurd ⟨442, by norm_num, by norm_num, by norm_num, ⟨360, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1118 (ho : Odd 1118) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1118 ∧ 2 ∣ b ∧ IsSquare ((1118 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1118 ∧ Odd b ∧ IsSquare ((2 * (1118 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1119 (ho : Odd 1119) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1119 ∧ 2 ∣ b ∧ IsSquare ((1119 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1119 ∧ Odd b ∧ IsSquare ((2 * (1119 - b)) * b.totient) :=
  absurd ⟨36, by norm_num, by norm_num, by norm_num, ⟨114, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1120 (ho : Odd 1120) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1120 ∧ 2 ∣ b ∧ IsSquare ((1120 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1120 ∧ Odd b ∧ IsSquare ((2 * (1120 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1121 (ho : Odd 1121) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1121 ∧ 2 ∣ b ∧ IsSquare ((1121 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1121 ∧ Odd b ∧ IsSquare ((2 * (1121 - b)) * b.totient) :=
  absurd ⟨32, by norm_num, by norm_num, by norm_num, ⟨132, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1122 (ho : Odd 1122) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1122 ∧ 2 ∣ b ∧ IsSquare ((1122 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1122 ∧ Odd b ∧ IsSquare ((2 * (1122 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1123 (ho : Odd 1123) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1123 ∧ 2 ∣ b ∧ IsSquare ((1123 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1123 ∧ Odd b ∧ IsSquare ((2 * (1123 - b)) * b.totient) :=
  absurd ⟨34, by norm_num, by norm_num, by norm_num, ⟨132, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1124 (ho : Odd 1124) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1124 ∧ 2 ∣ b ∧ IsSquare ((1124 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1124 ∧ Odd b ∧ IsSquare ((2 * (1124 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1125 (ho : Odd 1125) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1125 ∧ 2 ∣ b ∧ IsSquare ((1125 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1125 ∧ Odd b ∧ IsSquare ((2 * (1125 - b)) * b.totient) :=
  absurd ⟨42, by norm_num, by norm_num, by norm_num, ⟨114, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1126 (ho : Odd 1126) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1126 ∧ 2 ∣ b ∧ IsSquare ((1126 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1126 ∧ Odd b ∧ IsSquare ((2 * (1126 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1127 (ho : Odd 1127) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1127 ∧ 2 ∣ b ∧ IsSquare ((1127 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1127 ∧ Odd b ∧ IsSquare ((2 * (1127 - b)) * b.totient) :=
  absurd ⟨902, by norm_num, by norm_num, by norm_num, ⟨300, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1128 (ho : Odd 1128) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1128 ∧ 2 ∣ b ∧ IsSquare ((1128 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1128 ∧ Odd b ∧ IsSquare ((2 * (1128 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1129 (ho : Odd 1129) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1129 ∧ 2 ∣ b ∧ IsSquare ((1129 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1129 ∧ Odd b ∧ IsSquare ((2 * (1129 - b)) * b.totient) :=
  absurd ⟨40, by norm_num, by norm_num, by norm_num, ⟨132, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1130 (ho : Odd 1130) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1130 ∧ 2 ∣ b ∧ IsSquare ((1130 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1130 ∧ Odd b ∧ IsSquare ((2 * (1130 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1131 (ho : Odd 1131) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1131 ∧ 2 ∣ b ∧ IsSquare ((1131 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1131 ∧ Odd b ∧ IsSquare ((2 * (1131 - b)) * b.totient) :=
  absurd ⟨170, by norm_num, by norm_num, by norm_num, ⟨248, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1132 (ho : Odd 1132) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1132 ∧ 2 ∣ b ∧ IsSquare ((1132 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1132 ∧ Odd b ∧ IsSquare ((2 * (1132 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1133 (ho : Odd 1133) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1133 ∧ 2 ∣ b ∧ IsSquare ((1133 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1133 ∧ Odd b ∧ IsSquare ((2 * (1133 - b)) * b.totient) :=
  absurd ⟨266, by norm_num, by norm_num, by norm_num, ⟨306, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1134 (ho : Odd 1134) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1134 ∧ 2 ∣ b ∧ IsSquare ((1134 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1134 ∧ Odd b ∧ IsSquare ((2 * (1134 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1135 (ho : Odd 1135) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1135 ∧ 2 ∣ b ∧ IsSquare ((1135 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1135 ∧ Odd b ∧ IsSquare ((2 * (1135 - b)) * b.totient) :=
  absurd ⟨988, by norm_num, by norm_num, by norm_num, ⟨252, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1136 (ho : Odd 1136) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1136 ∧ 2 ∣ b ∧ IsSquare ((1136 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1136 ∧ Odd b ∧ IsSquare ((2 * (1136 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1137 (ho : Odd 1137) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1137 ∧ 2 ∣ b ∧ IsSquare ((1137 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1137 ∧ Odd b ∧ IsSquare ((2 * (1137 - b)) * b.totient) :=
  absurd ⟨48, by norm_num, by norm_num, by norm_num, ⟨132, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1138 (ho : Odd 1138) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1138 ∧ 2 ∣ b ∧ IsSquare ((1138 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1138 ∧ Odd b ∧ IsSquare ((2 * (1138 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1139 (ho : Odd 1139) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1139 ∧ 2 ∣ b ∧ IsSquare ((1139 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1139 ∧ Odd b ∧ IsSquare ((2 * (1139 - b)) * b.totient) :=
  absurd ⟨514, by norm_num, by norm_num, by norm_num, ⟨400, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1140 (ho : Odd 1140) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1140 ∧ 2 ∣ b ∧ IsSquare ((1140 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1140 ∧ Odd b ∧ IsSquare ((2 * (1140 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1141 (ho : Odd 1141) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1141 ∧ 2 ∣ b ∧ IsSquare ((1141 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1141 ∧ Odd b ∧ IsSquare ((2 * (1141 - b)) * b.totient) :=
  absurd ⟨538, by norm_num, by norm_num, by norm_num, ⟨402, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1142 (ho : Odd 1142) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1142 ∧ 2 ∣ b ∧ IsSquare ((1142 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1142 ∧ Odd b ∧ IsSquare ((2 * (1142 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1143 (ho : Odd 1143) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1143 ∧ 2 ∣ b ∧ IsSquare ((1143 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1143 ∧ Odd b ∧ IsSquare ((2 * (1143 - b)) * b.totient) :=
  absurd ⟨780, by norm_num, by norm_num, by norm_num, ⟨264, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1144 (ho : Odd 1144) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1144 ∧ 2 ∣ b ∧ IsSquare ((1144 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1144 ∧ Odd b ∧ IsSquare ((2 * (1144 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1145 (ho : Odd 1145) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1145 ∧ 2 ∣ b ∧ IsSquare ((1145 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1145 ∧ Odd b ∧ IsSquare ((2 * (1145 - b)) * b.totient) :=
  absurd ⟨300, by norm_num, by norm_num, by norm_num, ⟨260, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1146 (ho : Odd 1146) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1146 ∧ 2 ∣ b ∧ IsSquare ((1146 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1146 ∧ Odd b ∧ IsSquare ((2 * (1146 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1147 (ho : Odd 1147) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1147 ∧ 2 ∣ b ∧ IsSquare ((1147 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1147 ∧ Odd b ∧ IsSquare ((2 * (1147 - b)) * b.totient) :=
  absurd ⟨322, by norm_num, by norm_num, by norm_num, ⟨330, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1148 (ho : Odd 1148) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1148 ∧ 2 ∣ b ∧ IsSquare ((1148 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1148 ∧ Odd b ∧ IsSquare ((2 * (1148 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1149 (ho : Odd 1149) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1149 ∧ 2 ∣ b ∧ IsSquare ((1149 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1149 ∧ Odd b ∧ IsSquare ((2 * (1149 - b)) * b.totient) :=
  absurd ⟨60, by norm_num, by norm_num, by norm_num, ⟨132, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1150 (ho : Odd 1150) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1150 ∧ 2 ∣ b ∧ IsSquare ((1150 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1150 ∧ Odd b ∧ IsSquare ((2 * (1150 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1151 (ho : Odd 1151) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1151 ∧ 2 ∣ b ∧ IsSquare ((1151 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1151 ∧ Odd b ∧ IsSquare ((2 * (1151 - b)) * b.totient) :=
  absurd ⟨476, by norm_num, by norm_num, by norm_num, ⟨360, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1152 (ho : Odd 1152) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1152 ∧ 2 ∣ b ∧ IsSquare ((1152 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1152 ∧ Odd b ∧ IsSquare ((2 * (1152 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1153 (ho : Odd 1153) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1153 ∧ 2 ∣ b ∧ IsSquare ((1153 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1153 ∧ Odd b ∧ IsSquare ((2 * (1153 - b)) * b.totient) :=
  absurd ⟨192, by norm_num, by norm_num, by norm_num, ⟨248, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1154 (ho : Odd 1154) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1154 ∧ 2 ∣ b ∧ IsSquare ((1154 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1154 ∧ Odd b ∧ IsSquare ((2 * (1154 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1155 (ho : Odd 1155) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1155 ∧ 2 ∣ b ∧ IsSquare ((1155 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1155 ∧ Odd b ∧ IsSquare ((2 * (1155 - b)) * b.totient) :=
  absurd ⟨1154, by norm_num, by norm_num, by norm_num, ⟨24, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_1156 (ho : Odd 1156) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1156 ∧ 2 ∣ b ∧ IsSquare ((1156 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1156 ∧ Odd b ∧ IsSquare ((2 * (1156 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1157 (ho : Odd 1157) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1157 ∧ 2 ∣ b ∧ IsSquare ((1157 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1157 ∧ Odd b ∧ IsSquare ((2 * (1157 - b)) * b.totient) :=
  ⟨5, by norm_num, by norm_num, ⟨2, by decide⟩, ⟨96, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_1158 (ho : Odd 1158) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1158 ∧ 2 ∣ b ∧ IsSquare ((1158 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1158 ∧ Odd b ∧ IsSquare ((2 * (1158 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_1159 (ho : Odd 1159) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 1159 ∧ 2 ∣ b ∧ IsSquare ((1159 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 1159 ∧ Odd b ∧ IsSquare ((2 * (1159 - b)) * b.totient) :=
  absurd ⟨106, by norm_num, by norm_num, by norm_num, ⟨234, by set_option maxRecDepth 100000 in decide⟩⟩ hc

private theorem block_1010_1034 (m : ℕ) (hlo : 1010 ≤ m) (hhi : m ≤ 1034) (h0 : Odd m) (h1 : (¬ ∃ b : ℕ, 0 < b ∧ b < m ∧ 2 ∣ b ∧ IsSquare ((m - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < m ∧ Odd b ∧ IsSquare ((2 * (m - b)) * b.totient) := by
  interval_cases m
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
  · exact exists_1026 h0 h1
  · exact exists_1027 h0 h1
  · exact exists_1028 h0 h1
  · exact exists_1029 h0 h1
  · exact exists_1030 h0 h1
  · exact exists_1031 h0 h1
  · exact exists_1032 h0 h1
  · exact exists_1033 h0 h1
  · exact exists_1034 h0 h1
private theorem block_1035_1059 (m : ℕ) (hlo : 1035 ≤ m) (hhi : m ≤ 1059) (h0 : Odd m) (h1 : (¬ ∃ b : ℕ, 0 < b ∧ b < m ∧ 2 ∣ b ∧ IsSquare ((m - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < m ∧ Odd b ∧ IsSquare ((2 * (m - b)) * b.totient) := by
  interval_cases m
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
  · exact exists_1051 h0 h1
  · exact exists_1052 h0 h1
  · exact exists_1053 h0 h1
  · exact exists_1054 h0 h1
  · exact exists_1055 h0 h1
  · exact exists_1056 h0 h1
  · exact exists_1057 h0 h1
  · exact exists_1058 h0 h1
  · exact exists_1059 h0 h1
private theorem block_1060_1084 (m : ℕ) (hlo : 1060 ≤ m) (hhi : m ≤ 1084) (h0 : Odd m) (h1 : (¬ ∃ b : ℕ, 0 < b ∧ b < m ∧ 2 ∣ b ∧ IsSquare ((m - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < m ∧ Odd b ∧ IsSquare ((2 * (m - b)) * b.totient) := by
  interval_cases m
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
  · exact exists_1071 h0 h1
  · exact exists_1072 h0 h1
  · exact exists_1073 h0 h1
  · exact exists_1074 h0 h1
  · exact exists_1075 h0 h1
  · exact exists_1076 h0 h1
  · exact exists_1077 h0 h1
  · exact exists_1078 h0 h1
  · exact exists_1079 h0 h1
  · exact exists_1080 h0 h1
  · exact exists_1081 h0 h1
  · exact exists_1082 h0 h1
  · exact exists_1083 h0 h1
  · exact exists_1084 h0 h1
private theorem block_1085_1109 (m : ℕ) (hlo : 1085 ≤ m) (hhi : m ≤ 1109) (h0 : Odd m) (h1 : (¬ ∃ b : ℕ, 0 < b ∧ b < m ∧ 2 ∣ b ∧ IsSquare ((m - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < m ∧ Odd b ∧ IsSquare ((2 * (m - b)) * b.totient) := by
  interval_cases m
  · exact exists_1085 h0 h1
  · exact exists_1086 h0 h1
  · exact exists_1087 h0 h1
  · exact exists_1088 h0 h1
  · exact exists_1089 h0 h1
  · exact exists_1090 h0 h1
  · exact exists_1091 h0 h1
  · exact exists_1092 h0 h1
  · exact exists_1093 h0 h1
  · exact exists_1094 h0 h1
  · exact exists_1095 h0 h1
  · exact exists_1096 h0 h1
  · exact exists_1097 h0 h1
  · exact exists_1098 h0 h1
  · exact exists_1099 h0 h1
  · exact exists_1100 h0 h1
  · exact exists_1101 h0 h1
  · exact exists_1102 h0 h1
  · exact exists_1103 h0 h1
  · exact exists_1104 h0 h1
  · exact exists_1105 h0 h1
  · exact exists_1106 h0 h1
  · exact exists_1107 h0 h1
  · exact exists_1108 h0 h1
  · exact exists_1109 h0 h1
private theorem block_1110_1134 (m : ℕ) (hlo : 1110 ≤ m) (hhi : m ≤ 1134) (h0 : Odd m) (h1 : (¬ ∃ b : ℕ, 0 < b ∧ b < m ∧ 2 ∣ b ∧ IsSquare ((m - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < m ∧ Odd b ∧ IsSquare ((2 * (m - b)) * b.totient) := by
  interval_cases m
  · exact exists_1110 h0 h1
  · exact exists_1111 h0 h1
  · exact exists_1112 h0 h1
  · exact exists_1113 h0 h1
  · exact exists_1114 h0 h1
  · exact exists_1115 h0 h1
  · exact exists_1116 h0 h1
  · exact exists_1117 h0 h1
  · exact exists_1118 h0 h1
  · exact exists_1119 h0 h1
  · exact exists_1120 h0 h1
  · exact exists_1121 h0 h1
  · exact exists_1122 h0 h1
  · exact exists_1123 h0 h1
  · exact exists_1124 h0 h1
  · exact exists_1125 h0 h1
  · exact exists_1126 h0 h1
  · exact exists_1127 h0 h1
  · exact exists_1128 h0 h1
  · exact exists_1129 h0 h1
  · exact exists_1130 h0 h1
  · exact exists_1131 h0 h1
  · exact exists_1132 h0 h1
  · exact exists_1133 h0 h1
  · exact exists_1134 h0 h1
private theorem block_1135_1159 (m : ℕ) (hlo : 1135 ≤ m) (hhi : m ≤ 1159) (h0 : Odd m) (h1 : (¬ ∃ b : ℕ, 0 < b ∧ b < m ∧ 2 ∣ b ∧ IsSquare ((m - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < m ∧ Odd b ∧ IsSquare ((2 * (m - b)) * b.totient) := by
  interval_cases m
  · exact exists_1135 h0 h1
  · exact exists_1136 h0 h1
  · exact exists_1137 h0 h1
  · exact exists_1138 h0 h1
  · exact exists_1139 h0 h1
  · exact exists_1140 h0 h1
  · exact exists_1141 h0 h1
  · exact exists_1142 h0 h1
  · exact exists_1143 h0 h1
  · exact exists_1144 h0 h1
  · exact exists_1145 h0 h1
  · exact exists_1146 h0 h1
  · exact exists_1147 h0 h1
  · exact exists_1148 h0 h1
  · exact exists_1149 h0 h1
  · exact exists_1150 h0 h1
  · exact exists_1151 h0 h1
  · exact exists_1152 h0 h1
  · exact exists_1153 h0 h1
  · exact exists_1154 h0 h1
  · exact exists_1155 h0 h1
  · exact exists_1156 h0 h1
  · exact exists_1157 h0 h1
  · exact exists_1158 h0 h1
  · exact exists_1159 h0 h1

private theorem of_range (m : ℕ) (hlo : 1010 ≤ m) (hN : m ≤ 1159) (h0 : Odd m) (h1 : (¬ ∃ b : ℕ, 0 < b ∧ b < m ∧ 2 ∣ b ∧ IsSquare ((m - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < m ∧ Odd b ∧ IsSquare ((2 * (m - b)) * b.totient) := by
  rcases Nat.lt_or_ge m 1035 with h1035 | h1035
  · exact block_1010_1034 m hlo (Nat.lt_succ_iff.mp h1035) h0 h1
  rcases Nat.lt_or_ge m 1060 with h1060 | h1060
  · exact block_1035_1059 m h1035 (Nat.lt_succ_iff.mp h1060) h0 h1
  rcases Nat.lt_or_ge m 1085 with h1085 | h1085
  · exact block_1060_1084 m h1060 (Nat.lt_succ_iff.mp h1085) h0 h1
  rcases Nat.lt_or_ge m 1110 with h1110 | h1110
  · exact block_1085_1109 m h1085 (Nat.lt_succ_iff.mp h1110) h0 h1
  rcases Nat.lt_or_ge m 1135 with h1135 | h1135
  · exact block_1110_1134 m h1110 (Nat.lt_succ_iff.mp h1135) h0 h1
  exact block_1135_1159 m h1135 hN h0 h1

def H1 : Prop := ∀ m : ℕ, 1009 < m → m ≤ 1159 → Odd m → (¬ ∃ b : ℕ, 0 < b ∧ b < m ∧ 2 ∣ b ∧ IsSquare ((m - b) * b.totient)) → ∃ b : ℕ, 0 < b ∧ b < m ∧ Odd b ∧ IsSquare ((2 * (m - b)) * b.totient)

def H2 : Prop := ∀ m : ℕ, 1159 < m → Odd m → (¬ ∃ b : ℕ, 0 < b ∧ b < m ∧ 2 ∣ b ∧ IsSquare ((m - b) * b.totient)) → ∃ b : ℕ, 0 < b ∧ b < m ∧ Odd b ∧ IsSquare ((2 * (m - b)) * b.totient)

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1
  have hl : 1010 ≤ m := by omega
  exact of_range m hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_OeisA236998_conjecture_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0 a1
  by_cases hle : m ≤ 1159
  · exact h1 m hlo hle a0 a1
  · exact h2 m (by omega) a0 a1

end OMA.R_OeisA236998_conjecture_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
