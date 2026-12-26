import OMAReductions.R_oeis_a300751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a300751.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1150 (cases in [1001, 1150]). -/

namespace OMA.R_oeis_a300751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1001 (_hpos : 0 < 1001) :
    ∃ x y z w : ℕ, 1001 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 6, 31, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1002 (_hpos : 0 < 1002) :
    ∃ x y z w : ℕ, 1002 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 10, 1, 30, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_1003 (_hpos : 0 < 1003) :
    ∃ x y z w : ℕ, 1003 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 5, 4, 31, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
private theorem exists_1004 (_hpos : 0 < 1004) :
    ∃ x y z w : ℕ, 1004 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 2, 26, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1005 (_hpos : 0 < 1005) :
    ∃ x y z w : ℕ, 1005 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 29, 10, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1006 (_hpos : 0 < 1006) :
    ∃ x y z w : ℕ, 1006 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 4, 31, 5, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1007 (_hpos : 0 < 1007) :
    ∃ x y z w : ℕ, 1007 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 1, 6, 31, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_1008 (_hpos : 0 < 1008) :
    ∃ x y z w : ℕ, 1008 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨8, 12, 4, 28, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨4, by decide⟩⟩
private theorem exists_1009 (_hpos : 0 < 1009) :
    ∃ x y z w : ℕ, 1009 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 9, 28, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1010 (_hpos : 0 < 1010) :
    ∃ x y z w : ℕ, 1010 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 21, 20, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1011 (_hpos : 0 < 1011) :
    ∃ x y z w : ℕ, 1011 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 25, 5, 19, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1012 (_hpos : 0 < 1012) :
    ∃ x y z w : ℕ, 1012 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨5, 5, 1, 31, by decide, by decide, ⟨5, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_1013 (_hpos : 0 < 1013) :
    ∃ x y z w : ℕ, 1013 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 15, 28, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1014 (_hpos : 0 < 1014) :
    ∃ x y z w : ℕ, 1014 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 2, 29, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1015 (_hpos : 0 < 1015) :
    ∃ x y z w : ℕ, 1015 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 19, 17, 19, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1016 (_hpos : 0 < 1016) :
    ∃ x y z w : ℕ, 1016 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨6, 16, 18, 20, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inl ⟨4, by decide⟩)⟩
private theorem exists_1017 (_hpos : 0 < 1017) :
    ∃ x y z w : ℕ, 1017 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 23, 22, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1018 (_hpos : 0 < 1018) :
    ∃ x y z w : ℕ, 1018 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 27, 0, 17, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1019 (_hpos : 0 < 1019) :
    ∃ x y z w : ℕ, 1019 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 3, 31, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1020 (_hpos : 0 < 1020) :
    ∃ x y z w : ℕ, 1020 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 4, 10, 30, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1021 (_hpos : 0 < 1021) :
    ∃ x y z w : ℕ, 1021 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 13, 8, 28, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1022 (_hpos : 0 < 1022) :
    ∃ x y z w : ℕ, 1022 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 15, 11, 26, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1023 (_hpos : 0 < 1023) :
    ∃ x y z w : ℕ, 1023 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 6, 25, 19, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inr ⟨5, by decide⟩)⟩
private theorem exists_1024 (_hpos : 0 < 1024) :
    ∃ x y z w : ℕ, 1024 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨16, 16, 16, 16, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inl ⟨4, by decide⟩)⟩
private theorem exists_1025 (_hpos : 0 < 1025) :
    ∃ x y z w : ℕ, 1025 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 20, 25, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1026 (_hpos : 0 < 1026) :
    ∃ x y z w : ℕ, 1026 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 29, 11, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1027 (_hpos : 0 < 1027) :
    ∃ x y z w : ℕ, 1027 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 27, 17, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1028 (_hpos : 0 < 1028) :
    ∃ x y z w : ℕ, 1028 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 8, 30, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1029 (_hpos : 0 < 1029) :
    ∃ x y z w : ℕ, 1029 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 23, 20, 10, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1030 (_hpos : 0 < 1030) :
    ∃ x y z w : ℕ, 1030 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 11, 30, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1031 (_hpos : 0 < 1031) :
    ∃ x y z w : ℕ, 1031 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 18, 9, 25, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_1032 (_hpos : 0 < 1032) :
    ∃ x y z w : ℕ, 1032 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 2, 32, by decide, by decide, ⟨4, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1033 (_hpos : 0 < 1033) :
    ∃ x y z w : ℕ, 1033 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 0, 32, by decide, by decide, ⟨3, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1034 (_hpos : 0 < 1034) :
    ∃ x y z w : ℕ, 1034 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 8, 31, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1035 (_hpos : 0 < 1035) :
    ∃ x y z w : ℕ, 1035 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 5, 29, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1036 (_hpos : 0 < 1036) :
    ∃ x y z w : ℕ, 1036 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 16, 10, 26, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1037 (_hpos : 0 < 1037) :
    ∃ x y z w : ℕ, 1037 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 32, 2, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1038 (_hpos : 0 < 1038) :
    ∃ x y z w : ℕ, 1038 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 3, 1, 32, by decide, by decide, ⟨4, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1039 (_hpos : 0 < 1039) :
    ∃ x y z w : ℕ, 1039 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨7, 9, 3, 30, by decide, by decide, ⟨7, by decide⟩, Or.inr (Or.inl ⟨3, by decide⟩)⟩
private theorem exists_1040 (_hpos : 0 < 1040) :
    ∃ x y z w : ℕ, 1040 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 24, 20, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1041 (_hpos : 0 < 1041) :
    ∃ x y z w : ℕ, 1041 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 26, 14, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1042 (_hpos : 0 < 1042) :
    ∃ x y z w : ℕ, 1042 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 32, 3, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1043 (_hpos : 0 < 1043) :
    ∃ x y z w : ℕ, 1043 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 17, 27, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1044 (_hpos : 0 < 1044) :
    ∃ x y z w : ℕ, 1044 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 0, 30, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1045 (_hpos : 0 < 1045) :
    ∃ x y z w : ℕ, 1045 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 1, 4, 32, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1046 (_hpos : 0 < 1046) :
    ∃ x y z w : ℕ, 1046 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 22, 11, 21, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1047 (_hpos : 0 < 1047) :
    ∃ x y z w : ℕ, 1047 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 29, 11, 9, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1048 (_hpos : 0 < 1048) :
    ∃ x y z w : ℕ, 1048 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 18, 20, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1049 (_hpos : 0 < 1049) :
    ∃ x y z w : ℕ, 1049 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 5, 32, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1050 (_hpos : 0 < 1050) :
    ∃ x y z w : ℕ, 1050 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 5, 31, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1051 (_hpos : 0 < 1051) :
    ∃ x y z w : ℕ, 1051 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 21, 21, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1052 (_hpos : 0 < 1052) :
    ∃ x y z w : ℕ, 1052 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 11, 9, 29, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_1053 (_hpos : 0 < 1053) :
    ∃ x y z w : ℕ, 1053 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 2, 32, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1054 (_hpos : 0 < 1054) :
    ∃ x y z w : ℕ, 1054 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 17, 6, 27, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1055 (_hpos : 0 < 1055) :
    ∃ x y z w : ℕ, 1055 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 9, 23, 21, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1056 (_hpos : 0 < 1056) :
    ∃ x y z w : ℕ, 1056 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 0, 28, 16, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_1057 (_hpos : 0 < 1057) :
    ∃ x y z w : ℕ, 1057 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 2, 27, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1058 (_hpos : 0 < 1058) :
    ∃ x y z w : ℕ, 1058 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 32, 5, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1059 (_hpos : 0 < 1059) :
    ∃ x y z w : ℕ, 1059 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 16, 19, 21, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inl ⟨4, by decide⟩)⟩
private theorem exists_1060 (_hpos : 0 < 1060) :
    ∃ x y z w : ℕ, 1060 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 0, 12, 30, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_1061 (_hpos : 0 < 1061) :
    ∃ x y z w : ℕ, 1061 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 17, 14, 24, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1062 (_hpos : 0 < 1062) :
    ∃ x y z w : ℕ, 1062 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 23, 23, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1063 (_hpos : 0 < 1063) :
    ∃ x y z w : ℕ, 1063 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 10, 1, 31, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_1064 (_hpos : 0 < 1064) :
    ∃ x y z w : ℕ, 1064 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 6, 32, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1065 (_hpos : 0 < 1065) :
    ∃ x y z w : ℕ, 1065 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 32, 5, 4, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1066 (_hpos : 0 < 1066) :
    ∃ x y z w : ℕ, 1066 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 9, 29, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1067 (_hpos : 0 < 1067) :
    ∃ x y z w : ℕ, 1067 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 21, 0, 25, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨0, by decide⟩)⟩
private theorem exists_1068 (_hpos : 0 < 1068) :
    ∃ x y z w : ℕ, 1068 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 25, 1, 21, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨5, by decide⟩)⟩
private theorem exists_1069 (_hpos : 0 < 1069) :
    ∃ x y z w : ℕ, 1069 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 32, 6, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1070 (_hpos : 0 < 1070) :
    ∃ x y z w : ℕ, 1070 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 15, 29, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1071 (_hpos : 0 < 1071) :
    ∃ x y z w : ℕ, 1071 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨9, 30, 9, 3, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_1072 (_hpos : 0 < 1072) :
    ∃ x y z w : ℕ, 1072 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 28, 12, 12, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1073 (_hpos : 0 < 1073) :
    ∃ x y z w : ℕ, 1073 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 2, 30, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1074 (_hpos : 0 < 1074) :
    ∃ x y z w : ℕ, 1074 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 20, 25, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1075 (_hpos : 0 < 1075) :
    ∃ x y z w : ℕ, 1075 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 15, 11, 27, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1076 (_hpos : 0 < 1076) :
    ∃ x y z w : ℕ, 1076 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 20, 26, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1077 (_hpos : 0 < 1077) :
    ∃ x y z w : ℕ, 1077 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 28, 17, 2, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1078 (_hpos : 0 < 1078) :
    ∃ x y z w : ℕ, 1078 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 23, 15, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1079 (_hpos : 0 < 1079) :
    ∃ x y z w : ℕ, 1079 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 6, 9, 31, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_1080 (_hpos : 0 < 1080) :
    ∃ x y z w : ℕ, 1080 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 10, 14, 28, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1081 (_hpos : 0 < 1081) :
    ∃ x y z w : ℕ, 1081 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 24, 21, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1082 (_hpos : 0 < 1082) :
    ∃ x y z w : ℕ, 1082 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 32, 7, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1083 (_hpos : 0 < 1083) :
    ∃ x y z w : ℕ, 1083 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 5, 9, 31, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_1084 (_hpos : 0 < 1084) :
    ∃ x y z w : ℕ, 1084 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 14, 20, 22, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1085 (_hpos : 0 < 1085) :
    ∃ x y z w : ℕ, 1085 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 32, 5, 6, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1086 (_hpos : 0 < 1086) :
    ∃ x y z w : ℕ, 1086 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 16, 14, 25, by decide, by decide, ⟨11, by decide⟩, Or.inr (Or.inl ⟨4, by decide⟩)⟩
private theorem exists_1087 (_hpos : 0 < 1087) :
    ∃ x y z w : ℕ, 1087 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 29, 11, 11, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1088 (_hpos : 0 < 1088) :
    ∃ x y z w : ℕ, 1088 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨16, 16, 0, 24, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inl ⟨4, by decide⟩)⟩
private theorem exists_1089 (_hpos : 0 < 1089) :
    ∃ x y z w : ℕ, 1089 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 8, 31, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1090 (_hpos : 0 < 1090) :
    ∃ x y z w : ℕ, 1090 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 27, 0, 19, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1091 (_hpos : 0 < 1091) :
    ∃ x y z w : ℕ, 1091 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 11, 31, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1092 (_hpos : 0 < 1092) :
    ∃ x y z w : ℕ, 1092 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 1, 33, by decide, by decide, ⟨3, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_1093 (_hpos : 0 < 1093) :
    ∃ x y z w : ℕ, 1093 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 12, 30, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1094 (_hpos : 0 < 1094) :
    ∃ x y z w : ℕ, 1094 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 5, 30, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1095 (_hpos : 0 < 1095) :
    ∃ x y z w : ℕ, 1095 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 33, 2, by decide, by decide, ⟨13, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_1096 (_hpos : 0 < 1096) :
    ∃ x y z w : ℕ, 1096 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 4, 26, 20, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1097 (_hpos : 0 < 1097) :
    ∃ x y z w : ℕ, 1097 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 2, 33, by decide, by decide, ⟨4, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1098 (_hpos : 0 < 1098) :
    ∃ x y z w : ℕ, 1098 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 0, 33, by decide, by decide, ⟨3, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1099 (_hpos : 0 < 1099) :
    ∃ x y z w : ℕ, 1099 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 27, 19, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1100 (_hpos : 0 < 1100) :
    ∃ x y z w : ℕ, 1100 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 30, 2, 14, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1101 (_hpos : 0 < 1101) :
    ∃ x y z w : ℕ, 1101 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 29, 14, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1102 (_hpos : 0 < 1102) :
    ∃ x y z w : ℕ, 1102 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 16, 19, 22, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inl ⟨4, by decide⟩)⟩
private theorem exists_1103 (_hpos : 0 < 1103) :
    ∃ x y z w : ℕ, 1103 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 6, 25, 21, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inr ⟨5, by decide⟩)⟩
private theorem exists_1104 (_hpos : 0 < 1104) :
    ∃ x y z w : ℕ, 1104 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 32, 0, 8, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inr ⟨0, by decide⟩)⟩
private theorem exists_1105 (_hpos : 0 < 1105) :
    ∃ x y z w : ℕ, 1105 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 0, 31, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1106 (_hpos : 0 < 1106) :
    ∃ x y z w : ℕ, 1106 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 0, 24, 23, by decide, by decide, ⟨11, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_1107 (_hpos : 0 < 1107) :
    ∃ x y z w : ℕ, 1107 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 9, 32, by decide, by decide, ⟨7, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_1108 (_hpos : 0 < 1108) :
    ∃ x y z w : ℕ, 1108 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨5, 13, 25, 17, by decide, by decide, ⟨13, by decide⟩, Or.inr (Or.inr ⟨5, by decide⟩)⟩
private theorem exists_1109 (_hpos : 0 < 1109) :
    ∃ x y z w : ℕ, 1109 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 23, 24, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1110 (_hpos : 0 < 1110) :
    ∃ x y z w : ℕ, 1110 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 17, 14, 25, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1111 (_hpos : 0 < 1111) :
    ∃ x y z w : ℕ, 1111 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 25, 1, 22, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨5, by decide⟩)⟩
private theorem exists_1112 (_hpos : 0 < 1112) :
    ∃ x y z w : ℕ, 1112 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 2, 28, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1113 (_hpos : 0 < 1113) :
    ∃ x y z w : ℕ, 1113 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 5, 32, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1114 (_hpos : 0 < 1114) :
    ∃ x y z w : ℕ, 1114 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 5, 33, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1115 (_hpos : 0 < 1115) :
    ∃ x y z w : ℕ, 1115 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 23, 15, 19, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1116 (_hpos : 0 < 1116) :
    ∃ x y z w : ℕ, 1116 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 33, 5, by decide, by decide, ⟨13, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_1117 (_hpos : 0 < 1117) :
    ∃ x y z w : ℕ, 1117 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 27, 8, 18, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1118 (_hpos : 0 < 1118) :
    ∃ x y z w : ℕ, 1118 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 2, 33, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1119 (_hpos : 0 < 1119) :
    ∃ x y z w : ℕ, 1119 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 21, 7, 25, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1120 (_hpos : 0 < 1120) :
    ∃ x y z w : ℕ, 1120 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨8, 4, 16, 28, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨4, by decide⟩⟩
private theorem exists_1121 (_hpos : 0 < 1121) :
    ∃ x y z w : ℕ, 1121 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 18, 28, 3, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1122 (_hpos : 0 < 1122) :
    ∃ x y z w : ℕ, 1122 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 28, 17, 7, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1123 (_hpos : 0 < 1123) :
    ∃ x y z w : ℕ, 1123 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 32, 9, 3, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_1124 (_hpos : 0 < 1124) :
    ∃ x y z w : ℕ, 1124 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 24, 22, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1125 (_hpos : 0 < 1125) :
    ∃ x y z w : ℕ, 1125 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 20, 26, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1126 (_hpos : 0 < 1126) :
    ∃ x y z w : ℕ, 1126 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 10, 1, 32, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_1127 (_hpos : 0 < 1127) :
    ∃ x y z w : ℕ, 1127 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 33, 6, by decide, by decide, ⟨13, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_1128 (_hpos : 0 < 1128) :
    ∃ x y z w : ℕ, 1128 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 18, 28, 4, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1129 (_hpos : 0 < 1129) :
    ∃ x y z w : ℕ, 1129 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 20, 27, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1130 (_hpos : 0 < 1130) :
    ∃ x y z w : ℕ, 1130 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 29, 15, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1131 (_hpos : 0 < 1131) :
    ∃ x y z w : ℕ, 1131 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 17, 29, 1, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1132 (_hpos : 0 < 1132) :
    ∃ x y z w : ℕ, 1132 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 18, 22, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1133 (_hpos : 0 < 1133) :
    ∃ x y z w : ℕ, 1133 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 32, 10, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1134 (_hpos : 0 < 1134) :
    ∃ x y z w : ℕ, 1134 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 2, 31, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1135 (_hpos : 0 < 1135) :
    ∃ x y z w : ℕ, 1135 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 18, 9, 27, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_1136 (_hpos : 0 < 1136) :
    ∃ x y z w : ℕ, 1136 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨12, 4, 24, 20, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inl ⟨2, by decide⟩)⟩
private theorem exists_1137 (_hpos : 0 < 1137) :
    ∃ x y z w : ℕ, 1137 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 10, 14, 29, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1138 (_hpos : 0 < 1138) :
    ∃ x y z w : ℕ, 1138 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 27, 20, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1139 (_hpos : 0 < 1139) :
    ∃ x y z w : ℕ, 1139 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 21, 23, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1140 (_hpos : 0 < 1140) :
    ∃ x y z w : ℕ, 1140 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 20, 8, 26, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1141 (_hpos : 0 < 1141) :
    ∃ x y z w : ℕ, 1141 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 0, 33, 6, by decide, by decide, ⟨13, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_1142 (_hpos : 0 < 1142) :
    ∃ x y z w : ℕ, 1142 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 23, 17, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1143 (_hpos : 0 < 1143) :
    ∃ x y z w : ℕ, 1143 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 9, 23, 23, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1144 (_hpos : 0 < 1144) :
    ∃ x y z w : ℕ, 1144 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 4, 10, 32, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1145 (_hpos : 0 < 1145) :
    ∃ x y z w : ℕ, 1145 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 33, 4, 6, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1146 (_hpos : 0 < 1146) :
    ∃ x y z w : ℕ, 1146 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 17, 29, 4, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1147 (_hpos : 0 < 1147) :
    ∃ x y z w : ℕ, 1147 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 3, 33, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1148 (_hpos : 0 < 1148) :
    ∃ x y z w : ℕ, 1148 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 25, 9, 21, by decide, by decide, ⟨11, by decide⟩, Or.inr (Or.inl ⟨5, by decide⟩)⟩
private theorem exists_1149 (_hpos : 0 < 1149) :
    ∃ x y z w : ℕ, 1149 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 32, 5, 10, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1150 (_hpos : 0 < 1150) :
    ∃ x y z w : ℕ, 1150 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 1, 19, 28, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨2, by decide⟩⟩

private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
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
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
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
private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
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
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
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
private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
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
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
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

private theorem of_range (n : ℕ) (hlo : 1001 ≤ n) (hN : n ≤ 1150) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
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

def H1 : Prop := ∀ n : ℕ, 1000 < n → n ≤ 1150 → 0 < n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z)

def H2 : Prop := ∀ n : ℕ, 1150 < n → 0 < n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1001 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a300751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1150
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a300751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
