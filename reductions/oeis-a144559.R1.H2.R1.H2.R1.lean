import OMAReductions.R_oeis_a144559_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a144559.R1.H2.R1 at n = 1304 (cases in [1155, 1304]). -/

namespace OMA.R_oeis_a144559_R1_H2_R1_H2_R1

private theorem exists_1155 (_h4 : 4 < 1155) (_hlo : 1004 < 1155) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1155 := by
  refine ⟨1153, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1156 (_h4 : 4 < 1156) (_hlo : 1004 < 1156) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1156 := by
  refine ⟨1153, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1157 (_h4 : 4 < 1157) (_hlo : 1004 < 1157) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1157 := by
  refine ⟨1153, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1158 (_h4 : 4 < 1158) (_hlo : 1004 < 1158) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1158 := by
  refine ⟨1123, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1159 (_h4 : 4 < 1159) (_hlo : 1004 < 1159) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1159 := by
  refine ⟨1153, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1160 (_h4 : 4 < 1160) (_hlo : 1004 < 1160) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1160 := by
  refine ⟨1151, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1161 (_h4 : 4 < 1161) (_hlo : 1004 < 1161) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1161 := by
  refine ⟨173, 1, 16, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 16 = 987 by decide]
  decide
private theorem exists_1162 (_h4 : 4 < 1162) (_hlo : 1004 < 1162) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1162 := by
  refine ⟨1153, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1163 (_h4 : 4 < 1163) (_hlo : 1004 < 1163) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1163 := by
  refine ⟨929, 1, 13, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 13 = 233 by decide]
  decide
private theorem exists_1164 (_h4 : 4 < 1164) (_hlo : 1004 < 1164) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1164 := by
  refine ⟨1129, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1165 (_h4 : 4 < 1165) (_hlo : 1004 < 1165) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1165 := by
  refine ⟨1163, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1166 (_h4 : 4 < 1166) (_hlo : 1004 < 1166) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1166 := by
  refine ⟨1163, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1167 (_h4 : 4 < 1167) (_hlo : 1004 < 1167) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1167 := by
  refine ⟨1163, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1168 (_h4 : 4 < 1168) (_hlo : 1004 < 1168) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1168 := by
  refine ⟨557, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1169 (_h4 : 4 < 1169) (_hlo : 1004 < 1169) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1169 := by
  refine ⟨1163, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1170 (_h4 : 4 < 1170) (_hlo : 1004 < 1170) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1170 := by
  refine ⟨557, 4, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1171 (_h4 : 4 < 1171) (_hlo : 1004 < 1171) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1171 := by
  refine ⟨937, 1, 13, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 13 = 233 by decide]
  decide
private theorem exists_1172 (_h4 : 4 < 1172) (_hlo : 1004 < 1172) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1172 := by
  refine ⟨1163, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1173 (_h4 : 4 < 1173) (_hlo : 1004 < 1173) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1173 := by
  refine ⟨1171, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1174 (_h4 : 4 < 1174) (_hlo : 1004 < 1174) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1174 := by
  refine ⟨1171, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1175 (_h4 : 4 < 1175) (_hlo : 1004 < 1175) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1175 := by
  refine ⟨1171, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1176 (_h4 : 4 < 1176) (_hlo : 1004 < 1176) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1176 := by
  refine ⟨1031, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1177 (_h4 : 4 < 1177) (_hlo : 1004 < 1177) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1177 := by
  refine ⟨1171, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1178 (_h4 : 4 < 1178) (_hlo : 1004 < 1178) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1178 := by
  refine ⟨1033, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1179 (_h4 : 4 < 1179) (_hlo : 1004 < 1179) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1179 := by
  refine ⟨1123, 1, 10, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 10 = 55 by decide]
  decide
private theorem exists_1180 (_h4 : 4 < 1180) (_hlo : 1004 < 1180) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1180 := by
  refine ⟨1171, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1181 (_h4 : 4 < 1181) (_hlo : 1004 < 1181) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1181 := by
  refine ⟨1091, 1, 11, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 11 = 89 by decide]
  decide
private theorem exists_1182 (_h4 : 4 < 1182) (_hlo : 1004 < 1182) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1182 := by
  refine ⟨571, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1183 (_h4 : 4 < 1183) (_hlo : 1004 < 1183) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1183 := by
  refine ⟨1181, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1184 (_h4 : 4 < 1184) (_hlo : 1004 < 1184) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1184 := by
  refine ⟨1181, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1185 (_h4 : 4 < 1185) (_hlo : 1004 < 1185) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1185 := by
  refine ⟨1181, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1186 (_h4 : 4 < 1186) (_hlo : 1004 < 1186) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1186 := by
  refine ⟨1151, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1187 (_h4 : 4 < 1187) (_hlo : 1004 < 1187) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1187 := by
  refine ⟨1181, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1188 (_h4 : 4 < 1188) (_hlo : 1004 < 1188) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1188 := by
  refine ⟨1153, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1189 (_h4 : 4 < 1189) (_hlo : 1004 < 1189) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1189 := by
  refine ⟨1187, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1190 (_h4 : 4 < 1190) (_hlo : 1004 < 1190) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1190 := by
  refine ⟨1187, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1191 (_h4 : 4 < 1191) (_hlo : 1004 < 1191) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1191 := by
  refine ⟨1187, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1192 (_h4 : 4 < 1192) (_hlo : 1004 < 1192) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1192 := by
  refine ⟨1187, 4, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1193 (_h4 : 4 < 1193) (_hlo : 1004 < 1193) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1193 := by
  refine ⟨1187, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1194 (_h4 : 4 < 1194) (_hlo : 1004 < 1194) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1194 := by
  refine ⟨1049, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1195 (_h4 : 4 < 1195) (_hlo : 1004 < 1195) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1195 := by
  refine ⟨1193, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1196 (_h4 : 4 < 1196) (_hlo : 1004 < 1196) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1196 := by
  refine ⟨1193, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1197 (_h4 : 4 < 1197) (_hlo : 1004 < 1197) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1197 := by
  refine ⟨1193, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1198 (_h4 : 4 < 1198) (_hlo : 1004 < 1198) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1198 := by
  refine ⟨1163, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1199 (_h4 : 4 < 1199) (_hlo : 1004 < 1199) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1199 := by
  refine ⟨1193, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1200 (_h4 : 4 < 1200) (_hlo : 1004 < 1200) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1200 := by
  refine ⟨1163, 4, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1201 (_h4 : 4 < 1201) (_hlo : 1004 < 1201) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1201 := by
  refine ⟨1187, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1202 (_h4 : 4 < 1202) (_hlo : 1004 < 1202) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1202 := by
  refine ⟨1193, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1203 (_h4 : 4 < 1203) (_hlo : 1004 < 1203) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1203 := by
  refine ⟨1201, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1204 (_h4 : 4 < 1204) (_hlo : 1004 < 1204) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1204 := by
  refine ⟨1201, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1205 (_h4 : 4 < 1205) (_hlo : 1004 < 1205) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1205 := by
  refine ⟨1201, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1206 (_h4 : 4 < 1206) (_hlo : 1004 < 1206) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1206 := by
  refine ⟨1171, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1207 (_h4 : 4 < 1207) (_hlo : 1004 < 1207) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1207 := by
  refine ⟨1201, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1208 (_h4 : 4 < 1208) (_hlo : 1004 < 1208) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1208 := by
  refine ⟨1063, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1209 (_h4 : 4 < 1209) (_hlo : 1004 < 1209) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1209 := by
  refine ⟨1187, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1210 (_h4 : 4 < 1210) (_hlo : 1004 < 1210) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1210 := by
  refine ⟨1201, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1211 (_h4 : 4 < 1211) (_hlo : 1004 < 1211) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1211 := by
  refine ⟨977, 1, 13, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 13 = 233 by decide]
  decide
private theorem exists_1212 (_h4 : 4 < 1212) (_hlo : 1004 < 1212) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1212 := by
  refine ⟨601, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1213 (_h4 : 4 < 1213) (_hlo : 1004 < 1213) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1213 := by
  refine ⟨1123, 1, 11, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 11 = 89 by decide]
  decide
private theorem exists_1214 (_h4 : 4 < 1214) (_hlo : 1004 < 1214) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1214 := by
  refine ⟨1069, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1215 (_h4 : 4 < 1215) (_hlo : 1004 < 1215) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1215 := by
  refine ⟨1213, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1216 (_h4 : 4 < 1216) (_hlo : 1004 < 1216) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1216 := by
  refine ⟨1213, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1217 (_h4 : 4 < 1217) (_hlo : 1004 < 1217) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1217 := by
  refine ⟨1213, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1218 (_h4 : 4 < 1218) (_hlo : 1004 < 1218) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1218 := by
  refine ⟨607, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1219 (_h4 : 4 < 1219) (_hlo : 1004 < 1219) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1219 := by
  refine ⟨1217, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1220 (_h4 : 4 < 1220) (_hlo : 1004 < 1220) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1220 := by
  refine ⟨1217, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1221 (_h4 : 4 < 1221) (_hlo : 1004 < 1221) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1221 := by
  refine ⟨1217, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1222 (_h4 : 4 < 1222) (_hlo : 1004 < 1222) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1222 := by
  refine ⟨1213, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1223 (_h4 : 4 < 1223) (_hlo : 1004 < 1223) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1223 := by
  refine ⟨1217, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1224 (_h4 : 4 < 1224) (_hlo : 1004 < 1224) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1224 := by
  refine ⟨613, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1225 (_h4 : 4 < 1225) (_hlo : 1004 < 1225) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1225 := by
  refine ⟨1223, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1226 (_h4 : 4 < 1226) (_hlo : 1004 < 1226) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1226 := by
  refine ⟨1223, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1227 (_h4 : 4 < 1227) (_hlo : 1004 < 1227) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1227 := by
  refine ⟨1223, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1228 (_h4 : 4 < 1228) (_hlo : 1004 < 1228) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1228 := by
  refine ⟨1193, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1229 (_h4 : 4 < 1229) (_hlo : 1004 < 1229) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1229 := by
  refine ⟨1223, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1230 (_h4 : 4 < 1230) (_hlo : 1004 < 1230) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1230 := by
  refine ⟨619, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1231 (_h4 : 4 < 1231) (_hlo : 1004 < 1231) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1231 := by
  refine ⟨1229, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1232 (_h4 : 4 < 1232) (_hlo : 1004 < 1232) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1232 := by
  refine ⟨1229, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1233 (_h4 : 4 < 1233) (_hlo : 1004 < 1233) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1233 := by
  refine ⟨1231, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1234 (_h4 : 4 < 1234) (_hlo : 1004 < 1234) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1234 := by
  refine ⟨1231, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1235 (_h4 : 4 < 1235) (_hlo : 1004 < 1235) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1235 := by
  refine ⟨1231, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1236 (_h4 : 4 < 1236) (_hlo : 1004 < 1236) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1236 := by
  refine ⟨1201, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1237 (_h4 : 4 < 1237) (_hlo : 1004 < 1237) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1237 := by
  refine ⟨1231, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1238 (_h4 : 4 < 1238) (_hlo : 1004 < 1238) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1238 := by
  refine ⟨1229, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1239 (_h4 : 4 < 1239) (_hlo : 1004 < 1239) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1239 := by
  refine ⟨1237, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1240 (_h4 : 4 < 1240) (_hlo : 1004 < 1240) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1240 := by
  refine ⟨1237, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1241 (_h4 : 4 < 1241) (_hlo : 1004 < 1241) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1241 := by
  refine ⟨1237, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1242 (_h4 : 4 < 1242) (_hlo : 1004 < 1242) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1242 := by
  refine ⟨1097, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1243 (_h4 : 4 < 1243) (_hlo : 1004 < 1243) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1243 := by
  refine ⟨1237, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1244 (_h4 : 4 < 1244) (_hlo : 1004 < 1244) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1244 := by
  refine ⟨1097, 4, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1245 (_h4 : 4 < 1245) (_hlo : 1004 < 1245) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1245 := by
  refine ⟨1231, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1246 (_h4 : 4 < 1246) (_hlo : 1004 < 1246) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1246 := by
  refine ⟨1237, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1247 (_h4 : 4 < 1247) (_hlo : 1004 < 1247) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1247 := by
  refine ⟨1013, 1, 13, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 13 = 233 by decide]
  decide
private theorem exists_1248 (_h4 : 4 < 1248) (_hlo : 1004 < 1248) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1248 := by
  refine ⟨1213, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1249 (_h4 : 4 < 1249) (_hlo : 1004 < 1249) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1249 := by
  refine ⟨1193, 1, 10, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 10 = 55 by decide]
  decide
private theorem exists_1250 (_h4 : 4 < 1250) (_hlo : 1004 < 1250) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1250 := by
  refine ⟨1213, 4, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1251 (_h4 : 4 < 1251) (_hlo : 1004 < 1251) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1251 := by
  refine ⟨1249, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1252 (_h4 : 4 < 1252) (_hlo : 1004 < 1252) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1252 := by
  refine ⟨1249, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1253 (_h4 : 4 < 1253) (_hlo : 1004 < 1253) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1253 := by
  refine ⟨1249, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1254 (_h4 : 4 < 1254) (_hlo : 1004 < 1254) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1254 := by
  refine ⟨1109, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1255 (_h4 : 4 < 1255) (_hlo : 1004 < 1255) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1255 := by
  refine ⟨1249, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1256 (_h4 : 4 < 1256) (_hlo : 1004 < 1256) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1256 := by
  refine ⟨1109, 4, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1257 (_h4 : 4 < 1257) (_hlo : 1004 < 1257) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1257 := by
  refine ⟨1201, 1, 10, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 10 = 55 by decide]
  decide
private theorem exists_1258 (_h4 : 4 < 1258) (_hlo : 1004 < 1258) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1258 := by
  refine ⟨1249, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1259 (_h4 : 4 < 1259) (_hlo : 1004 < 1259) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1259 := by
  refine ⟨1237, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1260 (_h4 : 4 < 1260) (_hlo : 1004 < 1260) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1260 := by
  refine ⟨1249, 4, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1261 (_h4 : 4 < 1261) (_hlo : 1004 < 1261) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1261 := by
  refine ⟨1259, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1262 (_h4 : 4 < 1262) (_hlo : 1004 < 1262) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1262 := by
  refine ⟨1259, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1263 (_h4 : 4 < 1263) (_hlo : 1004 < 1263) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1263 := by
  refine ⟨1259, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1264 (_h4 : 4 < 1264) (_hlo : 1004 < 1264) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1264 := by
  refine ⟨1229, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1265 (_h4 : 4 < 1265) (_hlo : 1004 < 1265) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1265 := by
  refine ⟨1259, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1266 (_h4 : 4 < 1266) (_hlo : 1004 < 1266) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1266 := by
  refine ⟨1231, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1267 (_h4 : 4 < 1267) (_hlo : 1004 < 1267) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1267 := by
  refine ⟨1033, 1, 13, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 13 = 233 by decide]
  decide
private theorem exists_1268 (_h4 : 4 < 1268) (_hlo : 1004 < 1268) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1268 := by
  refine ⟨1259, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1269 (_h4 : 4 < 1269) (_hlo : 1004 < 1269) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1269 := by
  refine ⟨1213, 1, 10, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 10 = 55 by decide]
  decide
private theorem exists_1270 (_h4 : 4 < 1270) (_hlo : 1004 < 1270) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1270 := by
  refine ⟨659, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1271 (_h4 : 4 < 1271) (_hlo : 1004 < 1271) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1271 := by
  refine ⟨1249, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1272 (_h4 : 4 < 1272) (_hlo : 1004 < 1272) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1272 := by
  refine ⟨1237, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1273 (_h4 : 4 < 1273) (_hlo : 1004 < 1273) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1273 := by
  refine ⟨1259, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1274 (_h4 : 4 < 1274) (_hlo : 1004 < 1274) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1274 := by
  refine ⟨1129, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1275 (_h4 : 4 < 1275) (_hlo : 1004 < 1275) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1275 := by
  refine ⟨1259, 4, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1276 (_h4 : 4 < 1276) (_hlo : 1004 < 1276) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1276 := by
  refine ⟨1129, 4, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1277 (_h4 : 4 < 1277) (_hlo : 1004 < 1277) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1277 := by
  refine ⟨1187, 1, 11, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 11 = 89 by decide]
  decide
private theorem exists_1278 (_h4 : 4 < 1278) (_hlo : 1004 < 1278) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1278 := by
  refine ⟨1129, 5, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 5 = 5 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1279 (_h4 : 4 < 1279) (_hlo : 1004 < 1279) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1279 := by
  refine ⟨1277, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1280 (_h4 : 4 < 1280) (_hlo : 1004 < 1280) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1280 := by
  refine ⟨1277, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1281 (_h4 : 4 < 1281) (_hlo : 1004 < 1281) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1281 := by
  refine ⟨1279, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1282 (_h4 : 4 < 1282) (_hlo : 1004 < 1282) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1282 := by
  refine ⟨1279, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1283 (_h4 : 4 < 1283) (_hlo : 1004 < 1283) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1283 := by
  refine ⟨1279, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1284 (_h4 : 4 < 1284) (_hlo : 1004 < 1284) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1284 := by
  refine ⟨1249, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1285 (_h4 : 4 < 1285) (_hlo : 1004 < 1285) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1285 := by
  refine ⟨1283, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1286 (_h4 : 4 < 1286) (_hlo : 1004 < 1286) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1286 := by
  refine ⟨1283, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1287 (_h4 : 4 < 1287) (_hlo : 1004 < 1287) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1287 := by
  refine ⟨1283, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1288 (_h4 : 4 < 1288) (_hlo : 1004 < 1288) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1288 := by
  refine ⟨1279, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1289 (_h4 : 4 < 1289) (_hlo : 1004 < 1289) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1289 := by
  refine ⟨1283, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1290 (_h4 : 4 < 1290) (_hlo : 1004 < 1290) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1290 := by
  refine ⟨1279, 4, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1291 (_h4 : 4 < 1291) (_hlo : 1004 < 1291) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1291 := by
  refine ⟨1289, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1292 (_h4 : 4 < 1292) (_hlo : 1004 < 1292) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1292 := by
  refine ⟨1289, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1293 (_h4 : 4 < 1293) (_hlo : 1004 < 1293) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1293 := by
  refine ⟨1291, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1294 (_h4 : 4 < 1294) (_hlo : 1004 < 1294) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1294 := by
  refine ⟨1291, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1295 (_h4 : 4 < 1295) (_hlo : 1004 < 1295) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1295 := by
  refine ⟨1291, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1296 (_h4 : 4 < 1296) (_hlo : 1004 < 1296) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1296 := by
  refine ⟨1151, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1297 (_h4 : 4 < 1297) (_hlo : 1004 < 1297) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1297 := by
  refine ⟨1291, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1298 (_h4 : 4 < 1298) (_hlo : 1004 < 1298) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1298 := by
  refine ⟨1289, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1299 (_h4 : 4 < 1299) (_hlo : 1004 < 1299) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1299 := by
  refine ⟨1297, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1300 (_h4 : 4 < 1300) (_hlo : 1004 < 1300) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1300 := by
  refine ⟨1297, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1301 (_h4 : 4 < 1301) (_hlo : 1004 < 1301) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1301 := by
  refine ⟨1297, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1302 (_h4 : 4 < 1302) (_hlo : 1004 < 1302) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1302 := by
  refine ⟨691, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1303 (_h4 : 4 < 1303) (_hlo : 1004 < 1303) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1303 := by
  refine ⟨1301, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1304 (_h4 : 4 < 1304) (_hlo : 1004 < 1304) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1304 := by
  refine ⟨1301, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide

private theorem block_1155_1179 (n : ℕ) (hlo : 1155 ≤ n) (hhi : n ≤ 1179) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1155 h0 h1
  · exact exists_1156 h0 h1
  · exact exists_1157 h0 h1
  · exact exists_1158 h0 h1
  · exact exists_1159 h0 h1
  · exact exists_1160 h0 h1
  · exact exists_1161 h0 h1
  · exact exists_1162 h0 h1
  · exact exists_1163 h0 h1
  · exact exists_1164 h0 h1
  · exact exists_1165 h0 h1
  · exact exists_1166 h0 h1
  · exact exists_1167 h0 h1
  · exact exists_1168 h0 h1
  · exact exists_1169 h0 h1
  · exact exists_1170 h0 h1
  · exact exists_1171 h0 h1
  · exact exists_1172 h0 h1
  · exact exists_1173 h0 h1
  · exact exists_1174 h0 h1
  · exact exists_1175 h0 h1
  · exact exists_1176 h0 h1
  · exact exists_1177 h0 h1
  · exact exists_1178 h0 h1
  · exact exists_1179 h0 h1
private theorem block_1180_1204 (n : ℕ) (hlo : 1180 ≤ n) (hhi : n ≤ 1204) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1180 h0 h1
  · exact exists_1181 h0 h1
  · exact exists_1182 h0 h1
  · exact exists_1183 h0 h1
  · exact exists_1184 h0 h1
  · exact exists_1185 h0 h1
  · exact exists_1186 h0 h1
  · exact exists_1187 h0 h1
  · exact exists_1188 h0 h1
  · exact exists_1189 h0 h1
  · exact exists_1190 h0 h1
  · exact exists_1191 h0 h1
  · exact exists_1192 h0 h1
  · exact exists_1193 h0 h1
  · exact exists_1194 h0 h1
  · exact exists_1195 h0 h1
  · exact exists_1196 h0 h1
  · exact exists_1197 h0 h1
  · exact exists_1198 h0 h1
  · exact exists_1199 h0 h1
  · exact exists_1200 h0 h1
  · exact exists_1201 h0 h1
  · exact exists_1202 h0 h1
  · exact exists_1203 h0 h1
  · exact exists_1204 h0 h1
private theorem block_1205_1229 (n : ℕ) (hlo : 1205 ≤ n) (hhi : n ≤ 1229) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1205 h0 h1
  · exact exists_1206 h0 h1
  · exact exists_1207 h0 h1
  · exact exists_1208 h0 h1
  · exact exists_1209 h0 h1
  · exact exists_1210 h0 h1
  · exact exists_1211 h0 h1
  · exact exists_1212 h0 h1
  · exact exists_1213 h0 h1
  · exact exists_1214 h0 h1
  · exact exists_1215 h0 h1
  · exact exists_1216 h0 h1
  · exact exists_1217 h0 h1
  · exact exists_1218 h0 h1
  · exact exists_1219 h0 h1
  · exact exists_1220 h0 h1
  · exact exists_1221 h0 h1
  · exact exists_1222 h0 h1
  · exact exists_1223 h0 h1
  · exact exists_1224 h0 h1
  · exact exists_1225 h0 h1
  · exact exists_1226 h0 h1
  · exact exists_1227 h0 h1
  · exact exists_1228 h0 h1
  · exact exists_1229 h0 h1
private theorem block_1230_1254 (n : ℕ) (hlo : 1230 ≤ n) (hhi : n ≤ 1254) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1230 h0 h1
  · exact exists_1231 h0 h1
  · exact exists_1232 h0 h1
  · exact exists_1233 h0 h1
  · exact exists_1234 h0 h1
  · exact exists_1235 h0 h1
  · exact exists_1236 h0 h1
  · exact exists_1237 h0 h1
  · exact exists_1238 h0 h1
  · exact exists_1239 h0 h1
  · exact exists_1240 h0 h1
  · exact exists_1241 h0 h1
  · exact exists_1242 h0 h1
  · exact exists_1243 h0 h1
  · exact exists_1244 h0 h1
  · exact exists_1245 h0 h1
  · exact exists_1246 h0 h1
  · exact exists_1247 h0 h1
  · exact exists_1248 h0 h1
  · exact exists_1249 h0 h1
  · exact exists_1250 h0 h1
  · exact exists_1251 h0 h1
  · exact exists_1252 h0 h1
  · exact exists_1253 h0 h1
  · exact exists_1254 h0 h1
private theorem block_1255_1279 (n : ℕ) (hlo : 1255 ≤ n) (hhi : n ≤ 1279) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1255 h0 h1
  · exact exists_1256 h0 h1
  · exact exists_1257 h0 h1
  · exact exists_1258 h0 h1
  · exact exists_1259 h0 h1
  · exact exists_1260 h0 h1
  · exact exists_1261 h0 h1
  · exact exists_1262 h0 h1
  · exact exists_1263 h0 h1
  · exact exists_1264 h0 h1
  · exact exists_1265 h0 h1
  · exact exists_1266 h0 h1
  · exact exists_1267 h0 h1
  · exact exists_1268 h0 h1
  · exact exists_1269 h0 h1
  · exact exists_1270 h0 h1
  · exact exists_1271 h0 h1
  · exact exists_1272 h0 h1
  · exact exists_1273 h0 h1
  · exact exists_1274 h0 h1
  · exact exists_1275 h0 h1
  · exact exists_1276 h0 h1
  · exact exists_1277 h0 h1
  · exact exists_1278 h0 h1
  · exact exists_1279 h0 h1
private theorem block_1280_1304 (n : ℕ) (hlo : 1280 ≤ n) (hhi : n ≤ 1304) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1280 h0 h1
  · exact exists_1281 h0 h1
  · exact exists_1282 h0 h1
  · exact exists_1283 h0 h1
  · exact exists_1284 h0 h1
  · exact exists_1285 h0 h1
  · exact exists_1286 h0 h1
  · exact exists_1287 h0 h1
  · exact exists_1288 h0 h1
  · exact exists_1289 h0 h1
  · exact exists_1290 h0 h1
  · exact exists_1291 h0 h1
  · exact exists_1292 h0 h1
  · exact exists_1293 h0 h1
  · exact exists_1294 h0 h1
  · exact exists_1295 h0 h1
  · exact exists_1296 h0 h1
  · exact exists_1297 h0 h1
  · exact exists_1298 h0 h1
  · exact exists_1299 h0 h1
  · exact exists_1300 h0 h1
  · exact exists_1301 h0 h1
  · exact exists_1302 h0 h1
  · exact exists_1303 h0 h1
  · exact exists_1304 h0 h1

private theorem of_range (n : ℕ) (hlo : 1155 ≤ n) (hN : n ≤ 1304) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  rcases Nat.lt_or_ge n 1180 with h1180 | h1180
  · exact block_1155_1179 n hlo (Nat.lt_succ_iff.mp h1180) h0 h1
  rcases Nat.lt_or_ge n 1205 with h1205 | h1205
  · exact block_1180_1204 n h1180 (Nat.lt_succ_iff.mp h1205) h0 h1
  rcases Nat.lt_or_ge n 1230 with h1230 | h1230
  · exact block_1205_1229 n h1205 (Nat.lt_succ_iff.mp h1230) h0 h1
  rcases Nat.lt_or_ge n 1255 with h1255 | h1255
  · exact block_1230_1254 n h1230 (Nat.lt_succ_iff.mp h1255) h0 h1
  rcases Nat.lt_or_ge n 1280 with h1280 | h1280
  · exact block_1255_1279 n h1255 (Nat.lt_succ_iff.mp h1280) h0 h1
  exact block_1280_1304 n h1280 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 1154 < n → n ≤ 1304 → 4 < n → 1004 < n → ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n

def H2 : Prop := ∀ n : ℕ, 1304 < n → 4 < n → 1004 < n → ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 1155 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a144559_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1304
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a144559_R1_H2_R1_H2_R1
