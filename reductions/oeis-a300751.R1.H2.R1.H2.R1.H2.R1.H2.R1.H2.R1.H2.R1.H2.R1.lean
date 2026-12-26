import OMAReductions.R_oeis_a300751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a300751.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1300 (cases in [1151, 1300]). -/

namespace OMA.R_oeis_a300751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1151 (_hpos : 0 < 1151) :
    ∃ x y z w : ℕ, 1151 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨5, 30, 1, 15, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_1152 (_hpos : 0 < 1152) :
    ∃ x y z w : ℕ, 1152 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 8, 32, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1153 (_hpos : 0 < 1153) :
    ∃ x y z w : ℕ, 1153 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 28, 12, 15, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1154 (_hpos : 0 < 1154) :
    ∃ x y z w : ℕ, 1154 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 11, 32, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1155 (_hpos : 0 < 1155) :
    ∃ x y z w : ℕ, 1155 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 17, 29, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1156 (_hpos : 0 < 1156) :
    ∃ x y z w : ℕ, 1156 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 25, 1, 23, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨5, by decide⟩)⟩
private theorem exists_1157 (_hpos : 0 < 1157) :
    ∃ x y z w : ℕ, 1157 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 0, 0, 34, by decide, by decide, ⟨1, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_1158 (_hpos : 0 < 1158) :
    ∃ x y z w : ℕ, 1158 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 23, 25, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1159 (_hpos : 0 < 1159) :
    ∃ x y z w : ℕ, 1159 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 1, 34, by decide, by decide, ⟨3, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_1160 (_hpos : 0 < 1160) :
    ∃ x y z w : ℕ, 1160 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 22, 26, 0, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1161 (_hpos : 0 < 1161) :
    ∃ x y z w : ℕ, 1161 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 29, 16, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1162 (_hpos : 0 < 1162) :
    ∃ x y z w : ℕ, 1162 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 8, 33, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1163 (_hpos : 0 < 1163) :
    ∃ x y z w : ℕ, 1163 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 32, 9, 7, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_1164 (_hpos : 0 < 1164) :
    ∃ x y z w : ℕ, 1164 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 2, 34, by decide, by decide, ⟨4, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1165 (_hpos : 0 < 1165) :
    ∃ x y z w : ℕ, 1165 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 0, 34, by decide, by decide, ⟨3, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1166 (_hpos : 0 < 1166) :
    ∃ x y z w : ℕ, 1166 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 17, 6, 29, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1167 (_hpos : 0 < 1167) :
    ∃ x y z w : ℕ, 1167 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 23, 25, 3, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1168 (_hpos : 0 < 1168) :
    ∃ x y z w : ℕ, 1168 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 0, 32, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1169 (_hpos : 0 < 1169) :
    ∃ x y z w : ℕ, 1169 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 24, 23, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1170 (_hpos : 0 < 1170) :
    ∃ x y z w : ℕ, 1170 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 27, 0, 21, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1171 (_hpos : 0 < 1171) :
    ∃ x y z w : ℕ, 1171 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 33, 9, 1, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1172 (_hpos : 0 < 1172) :
    ∃ x y z w : ℕ, 1172 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 32, 2, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1173 (_hpos : 0 < 1173) :
    ∃ x y z w : ℕ, 1173 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 28, 17, 10, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1174 (_hpos : 0 < 1174) :
    ∃ x y z w : ℕ, 1174 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 33, 9, 2, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1175 (_hpos : 0 < 1175) :
    ∃ x y z w : ℕ, 1175 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨10, 3, 25, 21, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inr ⟨5, by decide⟩)⟩
private theorem exists_1176 (_hpos : 0 < 1176) :
    ∃ x y z w : ℕ, 1176 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 22, 26, 4, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1177 (_hpos : 0 < 1177) :
    ∃ x y z w : ℕ, 1177 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 32, 12, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1178 (_hpos : 0 < 1178) :
    ∃ x y z w : ℕ, 1178 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 20, 27, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1179 (_hpos : 0 < 1179) :
    ∃ x y z w : ℕ, 1179 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 27, 21, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1180 (_hpos : 0 < 1180) :
    ∃ x y z w : ℕ, 1180 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 4, 26, 22, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1181 (_hpos : 0 < 1181) :
    ∃ x y z w : ℕ, 1181 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 5, 34, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1182 (_hpos : 0 < 1182) :
    ∃ x y z w : ℕ, 1182 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 5, 0, 34, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inr ⟨0, by decide⟩)⟩
private theorem exists_1183 (_hpos : 0 < 1183) :
    ∃ x y z w : ℕ, 1183 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 13, 31, 7, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1184 (_hpos : 0 < 1184) :
    ∃ x y z w : ℕ, 1184 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 20, 28, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1185 (_hpos : 0 < 1185) :
    ∃ x y z w : ℕ, 1185 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 2, 34, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1186 (_hpos : 0 < 1186) :
    ∃ x y z w : ℕ, 1186 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 9, 31, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1187 (_hpos : 0 < 1187) :
    ∃ x y z w : ℕ, 1187 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 15, 11, 29, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1188 (_hpos : 0 < 1188) :
    ∃ x y z w : ℕ, 1188 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 4, 0, 34, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inl ⟨2, by decide⟩)⟩
private theorem exists_1189 (_hpos : 0 < 1189) :
    ∃ x y z w : ℕ, 1189 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨8, 26, 7, 20, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨4, by decide⟩⟩
private theorem exists_1190 (_hpos : 0 < 1190) :
    ∃ x y z w : ℕ, 1190 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 15, 31, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1191 (_hpos : 0 < 1191) :
    ∃ x y z w : ℕ, 1191 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 33, 10, by decide, by decide, ⟨13, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_1192 (_hpos : 0 < 1192) :
    ∃ x y z w : ℕ, 1192 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨6, 16, 18, 24, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inl ⟨4, by decide⟩)⟩
private theorem exists_1193 (_hpos : 0 < 1193) :
    ∃ x y z w : ℕ, 1193 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 32, 5, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1194 (_hpos : 0 < 1194) :
    ∃ x y z w : ℕ, 1194 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 29, 17, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1195 (_hpos : 0 < 1195) :
    ∃ x y z w : ℕ, 1195 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 23, 15, 21, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1196 (_hpos : 0 < 1196) :
    ∃ x y z w : ℕ, 1196 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 6, 34, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1197 (_hpos : 0 < 1197) :
    ∃ x y z w : ℕ, 1197 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 2, 32, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1198 (_hpos : 0 < 1198) :
    ∃ x y z w : ℕ, 1198 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 5, 4, 34, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
private theorem exists_1199 (_hpos : 0 < 1199) :
    ∃ x y z w : ℕ, 1199 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨6, 25, 23, 3, by decide, by decide, ⟨14, by decide⟩, Or.inr (Or.inl ⟨5, by decide⟩)⟩
private theorem exists_1200 (_hpos : 0 < 1200) :
    ∃ x y z w : ℕ, 1200 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 0, 28, 20, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_1201 (_hpos : 0 < 1201) :
    ∃ x y z w : ℕ, 1201 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 20, 4, 28, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
private theorem exists_1202 (_hpos : 0 < 1202) :
    ∃ x y z w : ℕ, 1202 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 32, 13, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1203 (_hpos : 0 < 1203) :
    ∃ x y z w : ℕ, 1203 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 25, 1, 24, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨5, by decide⟩)⟩
private theorem exists_1204 (_hpos : 0 < 1204) :
    ∃ x y z w : ℕ, 1204 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 32, 6, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1205 (_hpos : 0 < 1205) :
    ∃ x y z w : ℕ, 1205 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 0, 33, 10, by decide, by decide, ⟨13, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_1206 (_hpos : 0 < 1206) :
    ∃ x y z w : ℕ, 1206 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 26, 19, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1207 (_hpos : 0 < 1207) :
    ∃ x y z w : ℕ, 1207 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 6, 9, 33, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_1208 (_hpos : 0 < 1208) :
    ∃ x y z w : ℕ, 1208 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨10, 0, 18, 28, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_1209 (_hpos : 0 < 1209) :
    ∃ x y z w : ℕ, 1209 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 23, 26, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1210 (_hpos : 0 < 1210) :
    ∃ x y z w : ℕ, 1210 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 19, 22, 19, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1211 (_hpos : 0 < 1211) :
    ∃ x y z w : ℕ, 1211 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 17, 29, 9, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1212 (_hpos : 0 < 1212) :
    ∃ x y z w : ℕ, 1212 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 33, 11, by decide, by decide, ⟨13, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_1213 (_hpos : 0 < 1213) :
    ∃ x y z w : ℕ, 1213 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 27, 0, 22, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1214 (_hpos : 0 < 1214) :
    ∃ x y z w : ℕ, 1214 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 17, 30, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1215 (_hpos : 0 < 1215) :
    ∃ x y z w : ℕ, 1215 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 13, 31, 9, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1216 (_hpos : 0 < 1216) :
    ∃ x y z w : ℕ, 1216 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 24, 24, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1217 (_hpos : 0 < 1217) :
    ∃ x y z w : ℕ, 1217 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 12, 32, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1218 (_hpos : 0 < 1218) :
    ∃ x y z w : ℕ, 1218 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 5, 32, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1219 (_hpos : 0 < 1219) :
    ∃ x y z w : ℕ, 1219 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 11, 33, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1220 (_hpos : 0 < 1220) :
    ∃ x y z w : ℕ, 1220 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨7, 9, 27, 19, by decide, by decide, ⟨13, by decide⟩, Or.inr (Or.inl ⟨3, by decide⟩)⟩
private theorem exists_1221 (_hpos : 0 < 1221) :
    ∃ x y z w : ℕ, 1221 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 8, 0, 34, by decide, by decide, ⟨5, by decide⟩, Or.inr (Or.inr ⟨0, by decide⟩)⟩
private theorem exists_1222 (_hpos : 0 < 1222) :
    ∃ x y z w : ℕ, 1222 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 27, 22, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1223 (_hpos : 0 < 1223) :
    ∃ x y z w : ℕ, 1223 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 9, 7, 33, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1224 (_hpos : 0 < 1224) :
    ∃ x y z w : ℕ, 1224 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 18, 24, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1225 (_hpos : 0 < 1225) :
    ∃ x y z w : ℕ, 1225 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 17, 6, 30, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1226 (_hpos : 0 < 1226) :
    ∃ x y z w : ℕ, 1226 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 25, 5, 24, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1227 (_hpos : 0 < 1227) :
    ∃ x y z w : ℕ, 1227 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 0, 35, by decide, by decide, ⟨2, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_1228 (_hpos : 0 < 1228) :
    ∃ x y z w : ℕ, 1228 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 2, 30, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1229 (_hpos : 0 < 1229) :
    ∃ x y z w : ℕ, 1229 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 8, 34, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1230 (_hpos : 0 < 1230) :
    ∃ x y z w : ℕ, 1230 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 17, 29, 10, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1231 (_hpos : 0 < 1231) :
    ∃ x y z w : ℕ, 1231 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨9, 30, 9, 13, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_1232 (_hpos : 0 < 1232) :
    ∃ x y z w : ℕ, 1232 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 32, 8, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1233 (_hpos : 0 < 1233) :
    ∃ x y z w : ℕ, 1233 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 2, 35, by decide, by decide, ⟨4, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1234 (_hpos : 0 < 1234) :
    ∃ x y z w : ℕ, 1234 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 0, 35, by decide, by decide, ⟨3, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1235 (_hpos : 0 < 1235) :
    ∃ x y z w : ℕ, 1235 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 21, 25, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1236 (_hpos : 0 < 1236) :
    ∃ x y z w : ℕ, 1236 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 25, 9, 23, by decide, by decide, ⟨11, by decide⟩, Or.inr (Or.inl ⟨5, by decide⟩)⟩
private theorem exists_1237 (_hpos : 0 < 1237) :
    ∃ x y z w : ℕ, 1237 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 4, 31, 16, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1238 (_hpos : 0 < 1238) :
    ∃ x y z w : ℕ, 1238 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 23, 15, 22, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1239 (_hpos : 0 < 1239) :
    ∃ x y z w : ℕ, 1239 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 9, 34, by decide, by decide, ⟨7, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_1240 (_hpos : 0 < 1240) :
    ∃ x y z w : ℕ, 1240 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 8, 34, 4, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1241 (_hpos : 0 < 1241) :
    ∃ x y z w : ℕ, 1241 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 20, 29, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1242 (_hpos : 0 < 1242) :
    ∃ x y z w : ℕ, 1242 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 28, 17, 13, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1243 (_hpos : 0 < 1243) :
    ∃ x y z w : ℕ, 1243 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 16, 19, 25, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inl ⟨4, by decide⟩)⟩
private theorem exists_1244 (_hpos : 0 < 1244) :
    ∃ x y z w : ℕ, 1244 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨19, 19, 9, 21, by decide, by decide, ⟨11, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_1245 (_hpos : 0 < 1245) :
    ∃ x y z w : ℕ, 1245 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 5, 34, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1246 (_hpos : 0 < 1246) :
    ∃ x y z w : ℕ, 1246 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 15, 11, 30, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1247 (_hpos : 0 < 1247) :
    ∃ x y z w : ℕ, 1247 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 18, 9, 29, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_1248 (_hpos : 0 < 1248) :
    ∃ x y z w : ℕ, 1248 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 20, 8, 28, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1249 (_hpos : 0 < 1249) :
    ∃ x y z w : ℕ, 1249 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 9, 32, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1250 (_hpos : 0 < 1250) :
    ∃ x y z w : ℕ, 1250 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 5, 35, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1251 (_hpos : 0 < 1251) :
    ∃ x y z w : ℕ, 1251 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 17, 29, 11, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1252 (_hpos : 0 < 1252) :
    ∃ x y z w : ℕ, 1252 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 28, 12, 18, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1253 (_hpos : 0 < 1253) :
    ∃ x y z w : ℕ, 1253 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 15, 32, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1254 (_hpos : 0 < 1254) :
    ∃ x y z w : ℕ, 1254 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 2, 35, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1255 (_hpos : 0 < 1255) :
    ∃ x y z w : ℕ, 1255 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 11, 13, 31, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1256 (_hpos : 0 < 1256) :
    ∃ x y z w : ℕ, 1256 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 18, 28, 12, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1257 (_hpos : 0 < 1257) :
    ∃ x y z w : ℕ, 1257 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 10, 14, 31, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1258 (_hpos : 0 < 1258) :
    ∃ x y z w : ℕ, 1258 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 32, 15, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1259 (_hpos : 0 < 1259) :
    ∃ x y z w : ℕ, 1259 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 27, 23, 1, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1260 (_hpos : 0 < 1260) :
    ∃ x y z w : ℕ, 1260 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 22, 26, 10, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1261 (_hpos : 0 < 1261) :
    ∃ x y z w : ℕ, 1261 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 13, 8, 32, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1262 (_hpos : 0 < 1262) :
    ∃ x y z w : ℕ, 1262 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 23, 27, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1263 (_hpos : 0 < 1263) :
    ∃ x y z w : ℕ, 1263 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 3, 5, 35, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1264 (_hpos : 0 < 1264) :
    ∃ x y z w : ℕ, 1264 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨20, 8, 4, 28, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
private theorem exists_1265 (_hpos : 0 < 1265) :
    ∃ x y z w : ℕ, 1265 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 6, 35, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1266 (_hpos : 0 < 1266) :
    ∃ x y z w : ℕ, 1266 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 29, 19, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1267 (_hpos : 0 < 1267) :
    ∃ x y z w : ℕ, 1267 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 27, 23, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1268 (_hpos : 0 < 1268) :
    ∃ x y z w : ℕ, 1268 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 32, 10, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1269 (_hpos : 0 < 1269) :
    ∃ x y z w : ℕ, 1269 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 17, 14, 28, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1270 (_hpos : 0 < 1270) :
    ∃ x y z w : ℕ, 1270 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 33, 9, 10, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1271 (_hpos : 0 < 1271) :
    ∃ x y z w : ℕ, 1271 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 1, 6, 35, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_1272 (_hpos : 0 < 1272) :
    ∃ x y z w : ℕ, 1272 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 4, 26, 24, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1273 (_hpos : 0 < 1273) :
    ∃ x y z w : ℕ, 1273 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 18, 25, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1274 (_hpos : 0 < 1274) :
    ∃ x y z w : ℕ, 1274 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 35, 0, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1275 (_hpos : 0 < 1275) :
    ∃ x y z w : ℕ, 1275 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 17, 31, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1276 (_hpos : 0 < 1276) :
    ∃ x y z w : ℕ, 1276 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 4, 10, 34, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1277 (_hpos : 0 < 1277) :
    ∃ x y z w : ℕ, 1277 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 22, 3, 28, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1278 (_hpos : 0 < 1278) :
    ∃ x y z w : ℕ, 1278 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 35, 2, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1279 (_hpos : 0 < 1279) :
    ∃ x y z w : ℕ, 1279 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 19, 17, 25, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1280 (_hpos : 0 < 1280) :
    ∃ x y z w : ℕ, 1280 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨16, 0, 0, 32, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_1281 (_hpos : 0 < 1281) :
    ∃ x y z w : ℕ, 1281 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 22, 11, 26, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1282 (_hpos : 0 < 1282) :
    ∃ x y z w : ℕ, 1282 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 12, 33, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1283 (_hpos : 0 < 1283) :
    ∃ x y z w : ℕ, 1283 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 3, 35, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1284 (_hpos : 0 < 1284) :
    ∃ x y z w : ℕ, 1284 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 8, 34, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1285 (_hpos : 0 < 1285) :
    ∃ x y z w : ℕ, 1285 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 33, 14, 0, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1286 (_hpos : 0 < 1286) :
    ∃ x y z w : ℕ, 1286 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 11, 34, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1287 (_hpos : 0 < 1287) :
    ∃ x y z w : ℕ, 1287 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 33, 14, by decide, by decide, ⟨13, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_1288 (_hpos : 0 < 1288) :
    ∃ x y z w : ℕ, 1288 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 8, 34, 8, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_1289 (_hpos : 0 < 1289) :
    ∃ x y z w : ℕ, 1289 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 32, 16, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1290 (_hpos : 0 < 1290) :
    ∃ x y z w : ℕ, 1290 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 20, 29, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1291 (_hpos : 0 < 1291) :
    ∃ x y z w : ℕ, 1291 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 33, 9, 11, by decide, by decide, ⟨12, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1292 (_hpos : 0 < 1292) :
    ∃ x y z w : ℕ, 1292 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨6, 10, 0, 34, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨0, by decide⟩)⟩
private theorem exists_1293 (_hpos : 0 < 1293) :
    ∃ x y z w : ℕ, 1293 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 19, 4, 30, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
private theorem exists_1294 (_hpos : 0 < 1294) :
    ∃ x y z w : ℕ, 1294 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 23, 21, by decide, by decide, ⟨13, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1295 (_hpos : 0 < 1295) :
    ∃ x y z w : ℕ, 1295 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨6, 1, 27, 23, by decide, by decide, ⟨12, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_1296 (_hpos : 0 < 1296) :
    ∃ x y z w : ℕ, 1296 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 32, 0, 16, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inr ⟨0, by decide⟩)⟩
private theorem exists_1297 (_hpos : 0 < 1297) :
    ∃ x y z w : ℕ, 1297 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 0, 0, 36, by decide, by decide, ⟨1, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_1298 (_hpos : 0 < 1298) :
    ∃ x y z w : ℕ, 1298 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 8, 35, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1299 (_hpos : 0 < 1299) :
    ∃ x y z w : ℕ, 1299 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 35, 5, by decide, by decide, ⟨14, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_1300 (_hpos : 0 < 1300) :
    ∃ x y z w : ℕ, 1300 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 20, 30, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩

private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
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
  · exact exists_1171 h0
  · exact exists_1172 h0
  · exact exists_1173 h0
  · exact exists_1174 h0
  · exact exists_1175 h0
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
  · exact exists_1176 h0
  · exact exists_1177 h0
  · exact exists_1178 h0
  · exact exists_1179 h0
  · exact exists_1180 h0
  · exact exists_1181 h0
  · exact exists_1182 h0
  · exact exists_1183 h0
  · exact exists_1184 h0
  · exact exists_1185 h0
  · exact exists_1186 h0
  · exact exists_1187 h0
  · exact exists_1188 h0
  · exact exists_1189 h0
  · exact exists_1190 h0
  · exact exists_1191 h0
  · exact exists_1192 h0
  · exact exists_1193 h0
  · exact exists_1194 h0
  · exact exists_1195 h0
  · exact exists_1196 h0
  · exact exists_1197 h0
  · exact exists_1198 h0
  · exact exists_1199 h0
  · exact exists_1200 h0
private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
  · exact exists_1201 h0
  · exact exists_1202 h0
  · exact exists_1203 h0
  · exact exists_1204 h0
  · exact exists_1205 h0
  · exact exists_1206 h0
  · exact exists_1207 h0
  · exact exists_1208 h0
  · exact exists_1209 h0
  · exact exists_1210 h0
  · exact exists_1211 h0
  · exact exists_1212 h0
  · exact exists_1213 h0
  · exact exists_1214 h0
  · exact exists_1215 h0
  · exact exists_1216 h0
  · exact exists_1217 h0
  · exact exists_1218 h0
  · exact exists_1219 h0
  · exact exists_1220 h0
  · exact exists_1221 h0
  · exact exists_1222 h0
  · exact exists_1223 h0
  · exact exists_1224 h0
  · exact exists_1225 h0
private theorem block_1226_1250 (n : ℕ) (hlo : 1226 ≤ n) (hhi : n ≤ 1250) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
  · exact exists_1226 h0
  · exact exists_1227 h0
  · exact exists_1228 h0
  · exact exists_1229 h0
  · exact exists_1230 h0
  · exact exists_1231 h0
  · exact exists_1232 h0
  · exact exists_1233 h0
  · exact exists_1234 h0
  · exact exists_1235 h0
  · exact exists_1236 h0
  · exact exists_1237 h0
  · exact exists_1238 h0
  · exact exists_1239 h0
  · exact exists_1240 h0
  · exact exists_1241 h0
  · exact exists_1242 h0
  · exact exists_1243 h0
  · exact exists_1244 h0
  · exact exists_1245 h0
  · exact exists_1246 h0
  · exact exists_1247 h0
  · exact exists_1248 h0
  · exact exists_1249 h0
  · exact exists_1250 h0
private theorem block_1251_1275 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1275) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
  · exact exists_1251 h0
  · exact exists_1252 h0
  · exact exists_1253 h0
  · exact exists_1254 h0
  · exact exists_1255 h0
  · exact exists_1256 h0
  · exact exists_1257 h0
  · exact exists_1258 h0
  · exact exists_1259 h0
  · exact exists_1260 h0
  · exact exists_1261 h0
  · exact exists_1262 h0
  · exact exists_1263 h0
  · exact exists_1264 h0
  · exact exists_1265 h0
  · exact exists_1266 h0
  · exact exists_1267 h0
  · exact exists_1268 h0
  · exact exists_1269 h0
  · exact exists_1270 h0
  · exact exists_1271 h0
  · exact exists_1272 h0
  · exact exists_1273 h0
  · exact exists_1274 h0
  · exact exists_1275 h0
private theorem block_1276_1300 (n : ℕ) (hlo : 1276 ≤ n) (hhi : n ≤ 1300) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
  · exact exists_1276 h0
  · exact exists_1277 h0
  · exact exists_1278 h0
  · exact exists_1279 h0
  · exact exists_1280 h0
  · exact exists_1281 h0
  · exact exists_1282 h0
  · exact exists_1283 h0
  · exact exists_1284 h0
  · exact exists_1285 h0
  · exact exists_1286 h0
  · exact exists_1287 h0
  · exact exists_1288 h0
  · exact exists_1289 h0
  · exact exists_1290 h0
  · exact exists_1291 h0
  · exact exists_1292 h0
  · exact exists_1293 h0
  · exact exists_1294 h0
  · exact exists_1295 h0
  · exact exists_1296 h0
  · exact exists_1297 h0
  · exact exists_1298 h0
  · exact exists_1299 h0
  · exact exists_1300 h0

private theorem of_range (n : ℕ) (hlo : 1151 ≤ n) (hN : n ≤ 1300) (h0 : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n hlo (Nat.lt_succ_iff.mp h1176) h0
  rcases Nat.lt_or_ge n 1201 with h1201 | h1201
  · exact block_1176_1200 n h1176 (Nat.lt_succ_iff.mp h1201) h0
  rcases Nat.lt_or_ge n 1226 with h1226 | h1226
  · exact block_1201_1225 n h1201 (Nat.lt_succ_iff.mp h1226) h0
  rcases Nat.lt_or_ge n 1251 with h1251 | h1251
  · exact block_1226_1250 n h1226 (Nat.lt_succ_iff.mp h1251) h0
  rcases Nat.lt_or_ge n 1276 with h1276 | h1276
  · exact block_1251_1275 n h1251 (Nat.lt_succ_iff.mp h1276) h0
  exact block_1276_1300 n h1276 hN h0

def H1 : Prop := ∀ n : ℕ, 1150 < n → n ≤ 1300 → 0 < n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z)

def H2 : Prop := ∀ n : ℕ, 1300 < n → 0 < n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1151 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a300751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1300
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a300751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
