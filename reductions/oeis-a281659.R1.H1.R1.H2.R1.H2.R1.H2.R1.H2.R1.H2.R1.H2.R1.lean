import OMAReductions.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a281659.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at core = 1135 (cases in [986, 1135]). -/

namespace OMA.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a281659

private theorem exists_986 (hp1 : Odd 986) (hp2 : Squarefree 986) (hp3 : (∀ first second : ℕ, 986 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 986) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_987 (hp1 : Odd 987) (hp2 : Squarefree 987) (hp3 : (∀ first second : ℕ, 987 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 987) x y z w :=
  by exact ⟨1, 21, 59, 5, ⟨303, by decide⟩, by decide⟩
private theorem exists_988 (hp1 : Odd 988) (hp2 : Squarefree 988) (hp3 : (∀ first second : ℕ, 988 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 988) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_989 (hp1 : Odd 989) (hp2 : Squarefree 989) (hp3 : (∀ first second : ℕ, 989 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 989) x y z w :=
  by exact ⟨6, 40, 4, 48, ⟨370, by decide⟩, by decide⟩
private theorem exists_990 (hp1 : Odd 990) (hp2 : Squarefree 990) (hp3 : (∀ first second : ℕ, 990 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 990) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_991 (hp1 : Odd 991) (hp2 : Squarefree 991) (hp3 : (∀ first second : ℕ, 991 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 991) x y z w :=
  by exact ⟨1, 37, 37, 35, ⟨337, by decide⟩, by decide⟩
private theorem exists_992 (hp1 : Odd 992) (hp2 : Squarefree 992) (hp3 : (∀ first second : ℕ, 992 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 992) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_993 (hp1 : Odd 993) (hp2 : Squarefree 993) (hp3 : (∀ first second : ℕ, 993 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 993) x y z w :=
  by exact ⟨1, 21, 41, 43, ⟨369, by decide⟩, by decide⟩
private theorem exists_994 (hp1 : Odd 994) (hp2 : Squarefree 994) (hp3 : (∀ first second : ℕ, 994 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 994) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_995 (hp1 : Odd 995) (hp2 : Squarefree 995) (hp3 : (∀ first second : ℕ, 995 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 995) x y z w :=
  by exact ⟨3, 9, 13, 61, ⟨429, by decide⟩, by decide⟩
private theorem exists_996 (hp1 : Odd 996) (hp2 : Squarefree 996) (hp3 : (∀ first second : ℕ, 996 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 996) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_997 (hp1 : Odd 997) (hp2 : Squarefree 997) (hp3 : (∀ first second : ℕ, 997 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 997) x y z w :=
  by exact ⟨2, 52, 16, 32, ⟨314, by decide⟩, by decide⟩
private theorem exists_998 (hp1 : Odd 998) (hp2 : Squarefree 998) (hp3 : (∀ first second : ℕ, 998 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 998) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_999 (hp1 : Odd 999) (hp2 : Squarefree 999) (hp3 : (∀ first second : ℕ, 999 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 999) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1000 (hp1 : Odd 1000) (hp2 : Squarefree 1000) (hp3 : (∀ first second : ℕ, 1000 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1000) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1001 (hp1 : Odd 1001) (hp2 : Squarefree 1001) (hp3 : (∀ first second : ℕ, 1001 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1001) x y z w :=
  by exact ⟨0, 54, 8, 32, ⟨312, by decide⟩, by decide⟩
private theorem exists_1002 (hp1 : Odd 1002) (hp2 : Squarefree 1002) (hp3 : (∀ first second : ℕ, 1002 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1002) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1003 (hp1 : Odd 1003) (hp2 : Squarefree 1003) (hp3 : (∀ first second : ℕ, 1003 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1003) x y z w :=
  by exact ⟨1, 19, 29, 53, ⟨401, by decide⟩, by decide⟩
private theorem exists_1004 (hp1 : Odd 1004) (hp2 : Squarefree 1004) (hp3 : (∀ first second : ℕ, 1004 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1004) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1005 (hp1 : Odd 1005) (hp2 : Squarefree 1005) (hp3 : (∀ first second : ℕ, 1005 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1005) x y z w :=
  by exact ⟨2, 36, 52, 4, ⟨294, by decide⟩, by decide⟩
private theorem exists_1006 (hp1 : Odd 1006) (hp2 : Squarefree 1006) (hp3 : (∀ first second : ℕ, 1006 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1006) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1007 (hp1 : Odd 1007) (hp2 : Squarefree 1007) (hp3 : (∀ first second : ℕ, 1007 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1007) x y z w :=
  by exact ⟨6, 2, 12, 62, ⟨434, by decide⟩, by decide⟩
private theorem exists_1008 (hp1 : Odd 1008) (hp2 : Squarefree 1008) (hp3 : (∀ first second : ℕ, 1008 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1008) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1009 (hp1 : Odd 1009) (hp2 : Squarefree 1009) (hp3 : (∀ first second : ℕ, 1009 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1009) x y z w :=
  by exact ⟨3, 61, 9, 15, ⟨269, by decide⟩, by decide⟩
private theorem exists_1010 (hp1 : Odd 1010) (hp2 : Squarefree 1010) (hp3 : (∀ first second : ℕ, 1010 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1010) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1011 (hp1 : Odd 1011) (hp2 : Squarefree 1011) (hp3 : (∀ first second : ℕ, 1011 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1011) x y z w :=
  by exact ⟨1, 17, 55, 27, ⟨335, by decide⟩, by decide⟩
private theorem exists_1012 (hp1 : Odd 1012) (hp2 : Squarefree 1012) (hp3 : (∀ first second : ℕ, 1012 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1012) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1013 (hp1 : Odd 1013) (hp2 : Squarefree 1013) (hp3 : (∀ first second : ℕ, 1013 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1013) x y z w :=
  by exact ⟨6, 28, 36, 44, ⟨370, by decide⟩, by decide⟩
private theorem exists_1014 (hp1 : Odd 1014) (hp2 : Squarefree 1014) (hp3 : (∀ first second : ℕ, 1014 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1014) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1015 (hp1 : Odd 1015) (hp2 : Squarefree 1015) (hp3 : (∀ first second : ℕ, 1015 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1015) x y z w :=
  by exact ⟨5, 5, 59, 23, ⟨331, by decide⟩, by decide⟩
private theorem exists_1016 (hp1 : Odd 1016) (hp2 : Squarefree 1016) (hp3 : (∀ first second : ℕ, 1016 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1016) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1017 (hp1 : Odd 1017) (hp2 : Squarefree 1017) (hp3 : (∀ first second : ℕ, 1017 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1017) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1018 (hp1 : Odd 1018) (hp2 : Squarefree 1018) (hp3 : (∀ first second : ℕ, 1018 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1018) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1019 (hp1 : Odd 1019) (hp2 : Squarefree 1019) (hp3 : (∀ first second : ℕ, 1019 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1019) x y z w :=
  by exact ⟨6, 32, 30, 46, ⟨374, by decide⟩, by decide⟩
private theorem exists_1020 (hp1 : Odd 1020) (hp2 : Squarefree 1020) (hp3 : (∀ first second : ℕ, 1020 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1020) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1021 (hp1 : Odd 1021) (hp2 : Squarefree 1021) (hp3 : (∀ first second : ℕ, 1021 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1021) x y z w :=
  by exact ⟨5, 19, 43, 43, ⟨373, by decide⟩, by decide⟩
private theorem exists_1022 (hp1 : Odd 1022) (hp2 : Squarefree 1022) (hp3 : (∀ first second : ℕ, 1022 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1022) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1023 (hp1 : Odd 1023) (hp2 : Squarefree 1023) (hp3 : (∀ first second : ℕ, 1023 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1023) x y z w :=
  by exact ⟨6, 14, 4, 62, ⟨434, by decide⟩, by decide⟩
private theorem exists_1024 (hp1 : Odd 1024) (hp2 : Squarefree 1024) (hp3 : (∀ first second : ℕ, 1024 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1024) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1025 (hp1 : Odd 1025) (hp2 : Squarefree 1025) (hp3 : (∀ first second : ℕ, 1025 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1025) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_1026 (hp1 : Odd 1026) (hp2 : Squarefree 1026) (hp3 : (∀ first second : ℕ, 1026 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1026) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1027 (hp1 : Odd 1027) (hp2 : Squarefree 1027) (hp3 : (∀ first second : ℕ, 1027 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1027) x y z w :=
  by exact ⟨1, 1, 59, 25, ⟨337, by decide⟩, by decide⟩
private theorem exists_1028 (hp1 : Odd 1028) (hp2 : Squarefree 1028) (hp3 : (∀ first second : ℕ, 1028 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1028) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1029 (hp1 : Odd 1029) (hp2 : Squarefree 1029) (hp3 : (∀ first second : ℕ, 1029 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1029) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 7 (by decide))
private theorem exists_1030 (hp1 : Odd 1030) (hp2 : Squarefree 1030) (hp3 : (∀ first second : ℕ, 1030 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1030) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1031 (hp1 : Odd 1031) (hp2 : Squarefree 1031) (hp3 : (∀ first second : ℕ, 1031 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1031) x y z w :=
  by exact ⟨9, 7, 63, 5, ⟨313, by decide⟩, by decide⟩
private theorem exists_1032 (hp1 : Odd 1032) (hp2 : Squarefree 1032) (hp3 : (∀ first second : ℕ, 1032 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1032) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1033 (hp1 : Odd 1033) (hp2 : Squarefree 1033) (hp3 : (∀ first second : ℕ, 1033 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1033) x y z w :=
  by exact ⟨1, 11, 17, 61, ⟨433, by decide⟩, by decide⟩
private theorem exists_1034 (hp1 : Odd 1034) (hp2 : Squarefree 1034) (hp3 : (∀ first second : ℕ, 1034 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1034) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1035 (hp1 : Odd 1035) (hp2 : Squarefree 1035) (hp3 : (∀ first second : ℕ, 1035 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1035) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1036 (hp1 : Odd 1036) (hp2 : Squarefree 1036) (hp3 : (∀ first second : ℕ, 1036 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1036) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1037 (hp1 : Odd 1037) (hp2 : Squarefree 1037) (hp3 : (∀ first second : ℕ, 1037 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1037) x y z w :=
  by exact ⟨1, 41, 21, 45, ⟨367, by decide⟩, by decide⟩
private theorem exists_1038 (hp1 : Odd 1038) (hp2 : Squarefree 1038) (hp3 : (∀ first second : ℕ, 1038 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1038) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1039 (hp1 : Odd 1039) (hp2 : Squarefree 1039) (hp3 : (∀ first second : ℕ, 1039 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1039) x y z w :=
  by exact ⟨5, 45, 9, 45, ⟨363, by decide⟩, by decide⟩
private theorem exists_1040 (hp1 : Odd 1040) (hp2 : Squarefree 1040) (hp3 : (∀ first second : ℕ, 1040 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1040) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1041 (hp1 : Odd 1041) (hp2 : Squarefree 1041) (hp3 : (∀ first second : ℕ, 1041 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1041) x y z w :=
  by exact ⟨0, 46, 32, 32, ⟨328, by decide⟩, by decide⟩
private theorem exists_1042 (hp1 : Odd 1042) (hp2 : Squarefree 1042) (hp3 : (∀ first second : ℕ, 1042 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1042) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1043 (hp1 : Odd 1043) (hp2 : Squarefree 1043) (hp3 : (∀ first second : ℕ, 1043 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1043) x y z w :=
  by exact ⟨1, 47, 39, 21, ⟨305, by decide⟩, by decide⟩
private theorem exists_1044 (hp1 : Odd 1044) (hp2 : Squarefree 1044) (hp3 : (∀ first second : ℕ, 1044 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1044) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1045 (hp1 : Odd 1045) (hp2 : Squarefree 1045) (hp3 : (∀ first second : ℕ, 1045 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1045) x y z w :=
  by exact ⟨8, 14, 28, 56, ⟨416, by decide⟩, by decide⟩
private theorem exists_1046 (hp1 : Odd 1046) (hp2 : Squarefree 1046) (hp3 : (∀ first second : ℕ, 1046 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1046) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1047 (hp1 : Odd 1047) (hp2 : Squarefree 1047) (hp3 : (∀ first second : ℕ, 1047 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1047) x y z w :=
  by exact ⟨1, 33, 17, 53, ⟨399, by decide⟩, by decide⟩
private theorem exists_1048 (hp1 : Odd 1048) (hp2 : Squarefree 1048) (hp3 : (∀ first second : ℕ, 1048 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1048) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1049 (hp1 : Odd 1049) (hp2 : Squarefree 1049) (hp3 : (∀ first second : ℕ, 1049 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1049) x y z w :=
  by exact ⟨0, 58, 16, 24, ⟨296, by decide⟩, by decide⟩
private theorem exists_1050 (hp1 : Odd 1050) (hp2 : Squarefree 1050) (hp3 : (∀ first second : ℕ, 1050 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1050) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1051 (hp1 : Odd 1051) (hp2 : Squarefree 1051) (hp3 : (∀ first second : ℕ, 1051 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1051) x y z w :=
  by exact ⟨1, 63, 3, 15, ⟨273, by decide⟩, by decide⟩
private theorem exists_1052 (hp1 : Odd 1052) (hp2 : Squarefree 1052) (hp3 : (∀ first second : ℕ, 1052 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1052) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1053 (hp1 : Odd 1053) (hp2 : Squarefree 1053) (hp3 : (∀ first second : ℕ, 1053 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1053) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1054 (hp1 : Odd 1054) (hp2 : Squarefree 1054) (hp3 : (∀ first second : ℕ, 1054 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1054) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1055 (hp1 : Odd 1055) (hp2 : Squarefree 1055) (hp3 : (∀ first second : ℕ, 1055 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1055) x y z w :=
  by exact ⟨6, 10, 60, 22, ⟨334, by decide⟩, by decide⟩
private theorem exists_1056 (hp1 : Odd 1056) (hp2 : Squarefree 1056) (hp3 : (∀ first second : ℕ, 1056 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1056) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1057 (hp1 : Odd 1057) (hp2 : Squarefree 1057) (hp3 : (∀ first second : ℕ, 1057 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1057) x y z w :=
  by exact ⟨5, 47, 25, 37, ⟨341, by decide⟩, by decide⟩
private theorem exists_1058 (hp1 : Odd 1058) (hp2 : Squarefree 1058) (hp3 : (∀ first second : ℕ, 1058 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1058) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1059 (hp1 : Odd 1059) (hp2 : Squarefree 1059) (hp3 : (∀ first second : ℕ, 1059 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1059) x y z w :=
  by exact ⟨5, 17, 59, 21, ⟨331, by decide⟩, by decide⟩
private theorem exists_1060 (hp1 : Odd 1060) (hp2 : Squarefree 1060) (hp3 : (∀ first second : ℕ, 1060 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1060) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1061 (hp1 : Odd 1061) (hp2 : Squarefree 1061) (hp3 : (∀ first second : ℕ, 1061 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1061) x y z w :=
  by exact ⟨3, 15, 17, 61, ⟨435, by decide⟩, by decide⟩
private theorem exists_1062 (hp1 : Odd 1062) (hp2 : Squarefree 1062) (hp3 : (∀ first second : ℕ, 1062 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1062) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1063 (hp1 : Odd 1063) (hp2 : Squarefree 1063) (hp3 : (∀ first second : ℕ, 1063 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1063) x y z w :=
  by exact ⟨1, 47, 41, 19, ⟨305, by decide⟩, by decide⟩
private theorem exists_1064 (hp1 : Odd 1064) (hp2 : Squarefree 1064) (hp3 : (∀ first second : ℕ, 1064 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1064) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1065 (hp1 : Odd 1065) (hp2 : Squarefree 1065) (hp3 : (∀ first second : ℕ, 1065 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1065) x y z w :=
  by exact ⟨1, 63, 11, 13, ⟨273, by decide⟩, by decide⟩
private theorem exists_1066 (hp1 : Odd 1066) (hp2 : Squarefree 1066) (hp3 : (∀ first second : ℕ, 1066 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1066) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1067 (hp1 : Odd 1067) (hp2 : Squarefree 1067) (hp3 : (∀ first second : ℕ, 1067 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1067) x y z w :=
  by exact ⟨3, 3, 61, 23, ⟨339, by decide⟩, by decide⟩
private theorem exists_1068 (hp1 : Odd 1068) (hp2 : Squarefree 1068) (hp3 : (∀ first second : ℕ, 1068 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1068) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1069 (hp1 : Odd 1069) (hp2 : Squarefree 1069) (hp3 : (∀ first second : ℕ, 1069 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1069) x y z w :=
  by exact ⟨1, 45, 45, 15, ⟨303, by decide⟩, by decide⟩
private theorem exists_1070 (hp1 : Odd 1070) (hp2 : Squarefree 1070) (hp3 : (∀ first second : ℕ, 1070 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1070) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1071 (hp1 : Odd 1071) (hp2 : Squarefree 1071) (hp3 : (∀ first second : ℕ, 1071 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1071) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1072 (hp1 : Odd 1072) (hp2 : Squarefree 1072) (hp3 : (∀ first second : ℕ, 1072 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1072) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1073 (hp1 : Odd 1073) (hp2 : Squarefree 1073) (hp3 : (∀ first second : ℕ, 1073 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1073) x y z w :=
  by exact ⟨3, 19, 39, 49, ⟨397, by decide⟩, by decide⟩
private theorem exists_1074 (hp1 : Odd 1074) (hp2 : Squarefree 1074) (hp3 : (∀ first second : ℕ, 1074 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1074) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1075 (hp1 : Odd 1075) (hp2 : Squarefree 1075) (hp3 : (∀ first second : ℕ, 1075 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1075) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_1076 (hp1 : Odd 1076) (hp2 : Squarefree 1076) (hp3 : (∀ first second : ℕ, 1076 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1076) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1077 (hp1 : Odd 1077) (hp2 : Squarefree 1077) (hp3 : (∀ first second : ℕ, 1077 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1077) x y z w :=
  by exact ⟨1, 15, 41, 49, ⟨399, by decide⟩, by decide⟩
private theorem exists_1078 (hp1 : Odd 1078) (hp2 : Squarefree 1078) (hp3 : (∀ first second : ℕ, 1078 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1078) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1079 (hp1 : Odd 1079) (hp2 : Squarefree 1079) (hp3 : (∀ first second : ℕ, 1079 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1079) x y z w :=
  by exact ⟨3, 41, 51, 5, ⟨301, by decide⟩, by decide⟩
private theorem exists_1080 (hp1 : Odd 1080) (hp2 : Squarefree 1080) (hp3 : (∀ first second : ℕ, 1080 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1080) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1081 (hp1 : Odd 1081) (hp2 : Squarefree 1081) (hp3 : (∀ first second : ℕ, 1081 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1081) x y z w :=
  by exact ⟨7, 55, 5, 35, ⟨329, by decide⟩, by decide⟩
private theorem exists_1082 (hp1 : Odd 1082) (hp2 : Squarefree 1082) (hp3 : (∀ first second : ℕ, 1082 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1082) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1083 (hp1 : Odd 1083) (hp2 : Squarefree 1083) (hp3 : (∀ first second : ℕ, 1083 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1083) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 19 (by decide))
private theorem exists_1084 (hp1 : Odd 1084) (hp2 : Squarefree 1084) (hp3 : (∀ first second : ℕ, 1084 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1084) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1085 (hp1 : Odd 1085) (hp2 : Squarefree 1085) (hp3 : (∀ first second : ℕ, 1085 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1085) x y z w :=
  by exact ⟨3, 39, 43, 31, ⟨339, by decide⟩, by decide⟩
private theorem exists_1086 (hp1 : Odd 1086) (hp2 : Squarefree 1086) (hp3 : (∀ first second : ℕ, 1086 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1086) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1087 (hp1 : Odd 1087) (hp2 : Squarefree 1087) (hp3 : (∀ first second : ℕ, 1087 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1087) x y z w :=
  by exact ⟨1, 37, 13, 53, ⟨401, by decide⟩, by decide⟩
private theorem exists_1088 (hp1 : Odd 1088) (hp2 : Squarefree 1088) (hp3 : (∀ first second : ℕ, 1088 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1088) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1089 (hp1 : Odd 1089) (hp2 : Squarefree 1089) (hp3 : (∀ first second : ℕ, 1089 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1089) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1090 (hp1 : Odd 1090) (hp2 : Squarefree 1090) (hp3 : (∀ first second : ℕ, 1090 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1090) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1091 (hp1 : Odd 1091) (hp2 : Squarefree 1091) (hp3 : (∀ first second : ℕ, 1091 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1091) x y z w :=
  by exact ⟨5, 1, 33, 57, ⟨427, by decide⟩, by decide⟩
private theorem exists_1092 (hp1 : Odd 1092) (hp2 : Squarefree 1092) (hp3 : (∀ first second : ℕ, 1092 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1092) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1093 (hp1 : Odd 1093) (hp2 : Squarefree 1093) (hp3 : (∀ first second : ℕ, 1093 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1093) x y z w :=
  by exact ⟨1, 43, 49, 11, ⟨305, by decide⟩, by decide⟩
private theorem exists_1094 (hp1 : Odd 1094) (hp2 : Squarefree 1094) (hp3 : (∀ first second : ℕ, 1094 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1094) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1095 (hp1 : Odd 1095) (hp2 : Squarefree 1095) (hp3 : (∀ first second : ℕ, 1095 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1095) x y z w :=
  by exact ⟨1, 63, 19, 7, ⟨273, by decide⟩, by decide⟩
private theorem exists_1096 (hp1 : Odd 1096) (hp2 : Squarefree 1096) (hp3 : (∀ first second : ℕ, 1096 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1096) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1097 (hp1 : Odd 1097) (hp2 : Squarefree 1097) (hp3 : (∀ first second : ℕ, 1097 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1097) x y z w :=
  by exact ⟨0, 42, 32, 40, ⟨360, by decide⟩, by decide⟩
private theorem exists_1098 (hp1 : Odd 1098) (hp2 : Squarefree 1098) (hp3 : (∀ first second : ℕ, 1098 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1098) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1099 (hp1 : Odd 1099) (hp2 : Squarefree 1099) (hp3 : (∀ first second : ℕ, 1099 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1099) x y z w :=
  by exact ⟨2, 14, 64, 10, ⟨326, by decide⟩, by decide⟩
private theorem exists_1100 (hp1 : Odd 1100) (hp2 : Squarefree 1100) (hp3 : (∀ first second : ℕ, 1100 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1100) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1101 (hp1 : Odd 1101) (hp2 : Squarefree 1101) (hp3 : (∀ first second : ℕ, 1101 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1101) x y z w :=
  by exact ⟨2, 60, 20, 20, ⟨294, by decide⟩, by decide⟩
private theorem exists_1102 (hp1 : Odd 1102) (hp2 : Squarefree 1102) (hp3 : (∀ first second : ℕ, 1102 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1102) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1103 (hp1 : Odd 1103) (hp2 : Squarefree 1103) (hp3 : (∀ first second : ℕ, 1103 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1103) x y z w :=
  by exact ⟨2, 22, 18, 60, ⟨434, by decide⟩, by decide⟩
private theorem exists_1104 (hp1 : Odd 1104) (hp2 : Squarefree 1104) (hp3 : (∀ first second : ℕ, 1104 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1104) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1105 (hp1 : Odd 1105) (hp2 : Squarefree 1105) (hp3 : (∀ first second : ℕ, 1105 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1105) x y z w :=
  by exact ⟨1, 63, 21, 3, ⟨273, by decide⟩, by decide⟩
private theorem exists_1106 (hp1 : Odd 1106) (hp2 : Squarefree 1106) (hp3 : (∀ first second : ℕ, 1106 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1106) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1107 (hp1 : Odd 1107) (hp2 : Squarefree 1107) (hp3 : (∀ first second : ℕ, 1107 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1107) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1108 (hp1 : Odd 1108) (hp2 : Squarefree 1108) (hp3 : (∀ first second : ℕ, 1108 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1108) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1109 (hp1 : Odd 1109) (hp2 : Squarefree 1109) (hp3 : (∀ first second : ℕ, 1109 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1109) x y z w :=
  by exact ⟨0, 0, 44, 50, ⟨408, by decide⟩, by decide⟩
private theorem exists_1110 (hp1 : Odd 1110) (hp2 : Squarefree 1110) (hp3 : (∀ first second : ℕ, 1110 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1110) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1111 (hp1 : Odd 1111) (hp2 : Squarefree 1111) (hp3 : (∀ first second : ℕ, 1111 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1111) x y z w :=
  by exact ⟨2, 44, 50, 2, ⟨302, by decide⟩, by decide⟩
private theorem exists_1112 (hp1 : Odd 1112) (hp2 : Squarefree 1112) (hp3 : (∀ first second : ℕ, 1112 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1112) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1113 (hp1 : Odd 1113) (hp2 : Squarefree 1113) (hp3 : (∀ first second : ℕ, 1113 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1113) x y z w :=
  by exact ⟨1, 1, 65, 15, ⟨335, by decide⟩, by decide⟩
private theorem exists_1114 (hp1 : Odd 1114) (hp2 : Squarefree 1114) (hp3 : (∀ first second : ℕ, 1114 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1114) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1115 (hp1 : Odd 1115) (hp2 : Squarefree 1115) (hp3 : (∀ first second : ℕ, 1115 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1115) x y z w :=
  by exact ⟨1, 65, 15, 3, ⟨271, by decide⟩, by decide⟩
private theorem exists_1116 (hp1 : Odd 1116) (hp2 : Squarefree 1116) (hp3 : (∀ first second : ℕ, 1116 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1116) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1117 (hp1 : Odd 1117) (hp2 : Squarefree 1117) (hp3 : (∀ first second : ℕ, 1117 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1117) x y z w :=
  by exact ⟨1, 25, 19, 59, ⟨431, by decide⟩, by decide⟩
private theorem exists_1118 (hp1 : Odd 1118) (hp2 : Squarefree 1118) (hp3 : (∀ first second : ℕ, 1118 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1118) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1119 (hp1 : Odd 1119) (hp2 : Squarefree 1119) (hp3 : (∀ first second : ℕ, 1119 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1119) x y z w :=
  by exact ⟨2, 26, 14, 60, ⟨434, by decide⟩, by decide⟩
private theorem exists_1120 (hp1 : Odd 1120) (hp2 : Squarefree 1120) (hp3 : (∀ first second : ℕ, 1120 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1120) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1121 (hp1 : Odd 1121) (hp2 : Squarefree 1121) (hp3 : (∀ first second : ℕ, 1121 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1121) x y z w :=
  by exact ⟨0, 18, 56, 32, ⟨360, by decide⟩, by decide⟩
private theorem exists_1122 (hp1 : Odd 1122) (hp2 : Squarefree 1122) (hp3 : (∀ first second : ℕ, 1122 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1122) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1123 (hp1 : Odd 1123) (hp2 : Squarefree 1123) (hp3 : (∀ first second : ℕ, 1123 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1123) x y z w :=
  by exact ⟨6, 46, 48, 6, ⟨302, by decide⟩, by decide⟩
private theorem exists_1124 (hp1 : Odd 1124) (hp2 : Squarefree 1124) (hp3 : (∀ first second : ℕ, 1124 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1124) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1125 (hp1 : Odd 1125) (hp2 : Squarefree 1125) (hp3 : (∀ first second : ℕ, 1125 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1125) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_1126 (hp1 : Odd 1126) (hp2 : Squarefree 1126) (hp3 : (∀ first second : ℕ, 1126 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1126) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1127 (hp1 : Odd 1127) (hp2 : Squarefree 1127) (hp3 : (∀ first second : ℕ, 1127 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1127) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 7 (by decide))
private theorem exists_1128 (hp1 : Odd 1128) (hp2 : Squarefree 1128) (hp3 : (∀ first second : ℕ, 1128 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1128) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1129 (hp1 : Odd 1129) (hp2 : Squarefree 1129) (hp3 : (∀ first second : ℕ, 1129 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1129) x y z w :=
  by exact ⟨3, 49, 9, 45, ⟨371, by decide⟩, by decide⟩
private theorem exists_1130 (hp1 : Odd 1130) (hp2 : Squarefree 1130) (hp3 : (∀ first second : ℕ, 1130 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1130) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1131 (hp1 : Odd 1131) (hp2 : Squarefree 1131) (hp3 : (∀ first second : ℕ, 1131 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1131) x y z w :=
  by exact ⟨1, 3, 5, 67, ⟨465, by decide⟩, by decide⟩
private theorem exists_1132 (hp1 : Odd 1132) (hp2 : Squarefree 1132) (hp3 : (∀ first second : ℕ, 1132 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1132) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1133 (hp1 : Odd 1133) (hp2 : Squarefree 1133) (hp3 : (∀ first second : ℕ, 1133 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1133) x y z w :=
  by exact ⟨3, 7, 57, 35, ⟨371, by decide⟩, by decide⟩
private theorem exists_1134 (hp1 : Odd 1134) (hp2 : Squarefree 1134) (hp3 : (∀ first second : ℕ, 1134 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1134) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_1135 (hp1 : Odd 1135) (hp2 : Squarefree 1135) (hp3 : (∀ first second : ℕ, 1135 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 1135) x y z w :=
  by exact ⟨2, 10, 44, 50, ⟨410, by decide⟩, by decide⟩

private theorem block_986_1010 (core : ℕ) (hlo : 986 ≤ core) (hhi : core ≤ 1010) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_986 h0 h1 h2
  · exact exists_987 h0 h1 h2
  · exact exists_988 h0 h1 h2
  · exact exists_989 h0 h1 h2
  · exact exists_990 h0 h1 h2
  · exact exists_991 h0 h1 h2
  · exact exists_992 h0 h1 h2
  · exact exists_993 h0 h1 h2
  · exact exists_994 h0 h1 h2
  · exact exists_995 h0 h1 h2
  · exact exists_996 h0 h1 h2
  · exact exists_997 h0 h1 h2
  · exact exists_998 h0 h1 h2
  · exact exists_999 h0 h1 h2
  · exact exists_1000 h0 h1 h2
  · exact exists_1001 h0 h1 h2
  · exact exists_1002 h0 h1 h2
  · exact exists_1003 h0 h1 h2
  · exact exists_1004 h0 h1 h2
  · exact exists_1005 h0 h1 h2
  · exact exists_1006 h0 h1 h2
  · exact exists_1007 h0 h1 h2
  · exact exists_1008 h0 h1 h2
  · exact exists_1009 h0 h1 h2
  · exact exists_1010 h0 h1 h2
private theorem block_1011_1035 (core : ℕ) (hlo : 1011 ≤ core) (hhi : core ≤ 1035) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_1011 h0 h1 h2
  · exact exists_1012 h0 h1 h2
  · exact exists_1013 h0 h1 h2
  · exact exists_1014 h0 h1 h2
  · exact exists_1015 h0 h1 h2
  · exact exists_1016 h0 h1 h2
  · exact exists_1017 h0 h1 h2
  · exact exists_1018 h0 h1 h2
  · exact exists_1019 h0 h1 h2
  · exact exists_1020 h0 h1 h2
  · exact exists_1021 h0 h1 h2
  · exact exists_1022 h0 h1 h2
  · exact exists_1023 h0 h1 h2
  · exact exists_1024 h0 h1 h2
  · exact exists_1025 h0 h1 h2
  · exact exists_1026 h0 h1 h2
  · exact exists_1027 h0 h1 h2
  · exact exists_1028 h0 h1 h2
  · exact exists_1029 h0 h1 h2
  · exact exists_1030 h0 h1 h2
  · exact exists_1031 h0 h1 h2
  · exact exists_1032 h0 h1 h2
  · exact exists_1033 h0 h1 h2
  · exact exists_1034 h0 h1 h2
  · exact exists_1035 h0 h1 h2
private theorem block_1036_1060 (core : ℕ) (hlo : 1036 ≤ core) (hhi : core ≤ 1060) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_1036 h0 h1 h2
  · exact exists_1037 h0 h1 h2
  · exact exists_1038 h0 h1 h2
  · exact exists_1039 h0 h1 h2
  · exact exists_1040 h0 h1 h2
  · exact exists_1041 h0 h1 h2
  · exact exists_1042 h0 h1 h2
  · exact exists_1043 h0 h1 h2
  · exact exists_1044 h0 h1 h2
  · exact exists_1045 h0 h1 h2
  · exact exists_1046 h0 h1 h2
  · exact exists_1047 h0 h1 h2
  · exact exists_1048 h0 h1 h2
  · exact exists_1049 h0 h1 h2
  · exact exists_1050 h0 h1 h2
  · exact exists_1051 h0 h1 h2
  · exact exists_1052 h0 h1 h2
  · exact exists_1053 h0 h1 h2
  · exact exists_1054 h0 h1 h2
  · exact exists_1055 h0 h1 h2
  · exact exists_1056 h0 h1 h2
  · exact exists_1057 h0 h1 h2
  · exact exists_1058 h0 h1 h2
  · exact exists_1059 h0 h1 h2
  · exact exists_1060 h0 h1 h2
private theorem block_1061_1085 (core : ℕ) (hlo : 1061 ≤ core) (hhi : core ≤ 1085) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_1061 h0 h1 h2
  · exact exists_1062 h0 h1 h2
  · exact exists_1063 h0 h1 h2
  · exact exists_1064 h0 h1 h2
  · exact exists_1065 h0 h1 h2
  · exact exists_1066 h0 h1 h2
  · exact exists_1067 h0 h1 h2
  · exact exists_1068 h0 h1 h2
  · exact exists_1069 h0 h1 h2
  · exact exists_1070 h0 h1 h2
  · exact exists_1071 h0 h1 h2
  · exact exists_1072 h0 h1 h2
  · exact exists_1073 h0 h1 h2
  · exact exists_1074 h0 h1 h2
  · exact exists_1075 h0 h1 h2
  · exact exists_1076 h0 h1 h2
  · exact exists_1077 h0 h1 h2
  · exact exists_1078 h0 h1 h2
  · exact exists_1079 h0 h1 h2
  · exact exists_1080 h0 h1 h2
  · exact exists_1081 h0 h1 h2
  · exact exists_1082 h0 h1 h2
  · exact exists_1083 h0 h1 h2
  · exact exists_1084 h0 h1 h2
  · exact exists_1085 h0 h1 h2
private theorem block_1086_1110 (core : ℕ) (hlo : 1086 ≤ core) (hhi : core ≤ 1110) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_1086 h0 h1 h2
  · exact exists_1087 h0 h1 h2
  · exact exists_1088 h0 h1 h2
  · exact exists_1089 h0 h1 h2
  · exact exists_1090 h0 h1 h2
  · exact exists_1091 h0 h1 h2
  · exact exists_1092 h0 h1 h2
  · exact exists_1093 h0 h1 h2
  · exact exists_1094 h0 h1 h2
  · exact exists_1095 h0 h1 h2
  · exact exists_1096 h0 h1 h2
  · exact exists_1097 h0 h1 h2
  · exact exists_1098 h0 h1 h2
  · exact exists_1099 h0 h1 h2
  · exact exists_1100 h0 h1 h2
  · exact exists_1101 h0 h1 h2
  · exact exists_1102 h0 h1 h2
  · exact exists_1103 h0 h1 h2
  · exact exists_1104 h0 h1 h2
  · exact exists_1105 h0 h1 h2
  · exact exists_1106 h0 h1 h2
  · exact exists_1107 h0 h1 h2
  · exact exists_1108 h0 h1 h2
  · exact exists_1109 h0 h1 h2
  · exact exists_1110 h0 h1 h2
private theorem block_1111_1135 (core : ℕ) (hlo : 1111 ≤ core) (hhi : core ≤ 1135) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_1111 h0 h1 h2
  · exact exists_1112 h0 h1 h2
  · exact exists_1113 h0 h1 h2
  · exact exists_1114 h0 h1 h2
  · exact exists_1115 h0 h1 h2
  · exact exists_1116 h0 h1 h2
  · exact exists_1117 h0 h1 h2
  · exact exists_1118 h0 h1 h2
  · exact exists_1119 h0 h1 h2
  · exact exists_1120 h0 h1 h2
  · exact exists_1121 h0 h1 h2
  · exact exists_1122 h0 h1 h2
  · exact exists_1123 h0 h1 h2
  · exact exists_1124 h0 h1 h2
  · exact exists_1125 h0 h1 h2
  · exact exists_1126 h0 h1 h2
  · exact exists_1127 h0 h1 h2
  · exact exists_1128 h0 h1 h2
  · exact exists_1129 h0 h1 h2
  · exact exists_1130 h0 h1 h2
  · exact exists_1131 h0 h1 h2
  · exact exists_1132 h0 h1 h2
  · exact exists_1133 h0 h1 h2
  · exact exists_1134 h0 h1 h2
  · exact exists_1135 h0 h1 h2

private theorem of_range (core : ℕ) (hlo : 986 ≤ core) (hN : core ≤ 1135) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  rcases Nat.lt_or_ge core 1011 with h1011 | h1011
  · exact block_986_1010 core hlo (Nat.lt_succ_iff.mp h1011) h0 h1 h2
  rcases Nat.lt_or_ge core 1036 with h1036 | h1036
  · exact block_1011_1035 core h1011 (Nat.lt_succ_iff.mp h1036) h0 h1 h2
  rcases Nat.lt_or_ge core 1061 with h1061 | h1061
  · exact block_1036_1060 core h1036 (Nat.lt_succ_iff.mp h1061) h0 h1 h2
  rcases Nat.lt_or_ge core 1086 with h1086 | h1086
  · exact block_1061_1085 core h1061 (Nat.lt_succ_iff.mp h1086) h0 h1 h2
  rcases Nat.lt_or_ge core 1111 with h1111 | h1111
  · exact block_1086_1110 core h1086 (Nat.lt_succ_iff.mp h1111) h0 h1 h2
  exact block_1111_1135 core h1111 hN h0 h1 h2

def H1 : Prop := ∀ core : ℕ, 985 < core → core ≤ 1135 → Odd core → Squarefree core → (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4) → ∃ x y z w : ℕ, P (4 * core) x y z w

def H2 : Prop := ∀ core : ℕ, 1135 < core → Odd core → Squarefree core → (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4) → ∃ x y z w : ℕ, P (4 * core) x y z w

theorem H1_holds : H1 := by
  intro core hlo hhi h0 h1 h2
  have hl : 986 ≤ core := by omega
  exact of_range core hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 core hlo a0 a1 a2
  by_cases hle : core ≤ 1135
  · exact h1 core hlo hle a0 a1 a2
  · exact h2 core (by omega) a0 a1 a2

end OMA.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
