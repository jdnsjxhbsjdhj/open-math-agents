import OMAReductions.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of OeisA103151.conjecture.R1.H2.R2.H1.R1.H2.R1 at k = 1000300 (cases in [1000151, 1000300]). -/

namespace OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1

private theorem exists_1000151 : ∃ u v : ℕ, u + v + 1 = 1000151 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000152 : ∃ u v : ℕ, u + v + 1 = 1000152 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000153 : ∃ u v : ℕ, u + v + 1 = 1000153 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000154 : ∃ u v : ℕ, u + v + 1 = 1000154 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000155 : ∃ u v : ℕ, u + v + 1 = 1000155 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000156 : ∃ u v : ℕ, u + v + 1 = 1000156 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000157 : ∃ u v : ℕ, u + v + 1 = 1000157 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000158 : ∃ u v : ℕ, u + v + 1 = 1000158 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000159 : ∃ u v : ℕ, u + v + 1 = 1000159 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000160 : ∃ u v : ℕ, u + v + 1 = 1000160 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000161 : ∃ u v : ℕ, u + v + 1 = 1000161 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000162 : ∃ u v : ℕ, u + v + 1 = 1000162 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨18, 1000143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000163 : ∃ u v : ℕ, u + v + 1 = 1000163 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1000151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000164 : ∃ u v : ℕ, u + v + 1 = 1000164 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000165 : ∃ u v : ℕ, u + v + 1 = 1000165 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000166 : ∃ u v : ℕ, u + v + 1 = 1000166 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000165, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000167 : ∃ u v : ℕ, u + v + 1 = 1000167 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000166, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000168 : ∃ u v : ℕ, u + v + 1 = 1000168 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000166, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000169 : ∃ u v : ℕ, u + v + 1 = 1000169 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000166, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000170 : ∃ u v : ℕ, u + v + 1 = 1000170 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000166, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000171 : ∃ u v : ℕ, u + v + 1 = 1000171 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000166, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000172 : ∃ u v : ℕ, u + v + 1 = 1000172 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000173 : ∃ u v : ℕ, u + v + 1 = 1000173 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000174 : ∃ u v : ℕ, u + v + 1 = 1000174 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000175 : ∃ u v : ℕ, u + v + 1 = 1000175 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000176 : ∃ u v : ℕ, u + v + 1 = 1000176 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000177 : ∃ u v : ℕ, u + v + 1 = 1000177 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1000165, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000178 : ∃ u v : ℕ, u + v + 1 = 1000178 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000179 : ∃ u v : ℕ, u + v + 1 = 1000179 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000180 : ∃ u v : ℕ, u + v + 1 = 1000180 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000181 : ∃ u v : ℕ, u + v + 1 = 1000181 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000182 : ∃ u v : ℕ, u + v + 1 = 1000182 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨16, 1000165, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000183 : ∃ u v : ℕ, u + v + 1 = 1000183 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1000171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000184 : ∃ u v : ℕ, u + v + 1 = 1000184 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨17, 1000166, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000185 : ∃ u v : ℕ, u + v + 1 = 1000185 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000186 : ∃ u v : ℕ, u + v + 1 = 1000186 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨14, 1000171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000187 : ∃ u v : ℕ, u + v + 1 = 1000187 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨21, 1000165, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000188 : ∃ u v : ℕ, u + v + 1 = 1000188 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨16, 1000171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000189 : ∃ u v : ℕ, u + v + 1 = 1000189 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨17, 1000171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000190 : ∃ u v : ℕ, u + v + 1 = 1000190 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨18, 1000171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000191 : ∃ u v : ℕ, u + v + 1 = 1000191 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨24, 1000166, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000192 : ∃ u v : ℕ, u + v + 1 = 1000192 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨28, 1000163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000193 : ∃ u v : ℕ, u + v + 1 = 1000193 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨21, 1000171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000194 : ∃ u v : ℕ, u + v + 1 = 1000194 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨22, 1000171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000195 : ∃ u v : ℕ, u + v + 1 = 1000195 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨28, 1000166, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000196 : ∃ u v : ℕ, u + v + 1 = 1000196 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨24, 1000171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000197 : ∃ u v : ℕ, u + v + 1 = 1000197 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨31, 1000165, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000198 : ∃ u v : ℕ, u + v + 1 = 1000198 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨31, 1000166, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000199 : ∃ u v : ℕ, u + v + 1 = 1000199 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨27, 1000171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000200 : ∃ u v : ℕ, u + v + 1 = 1000200 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨28, 1000171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000201 : ∃ u v : ℕ, u + v + 1 = 1000201 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000200, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000202 : ∃ u v : ℕ, u + v + 1 = 1000202 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000200, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000203 : ∃ u v : ℕ, u + v + 1 = 1000203 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000200, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000204 : ∃ u v : ℕ, u + v + 1 = 1000204 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000205 : ∃ u v : ℕ, u + v + 1 = 1000205 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000206 : ∃ u v : ℕ, u + v + 1 = 1000206 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000207 : ∃ u v : ℕ, u + v + 1 = 1000207 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000208 : ∃ u v : ℕ, u + v + 1 = 1000208 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000209 : ∃ u v : ℕ, u + v + 1 = 1000209 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000200, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000210 : ∃ u v : ℕ, u + v + 1 = 1000210 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000211 : ∃ u v : ℕ, u + v + 1 = 1000211 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000212 : ∃ u v : ℕ, u + v + 1 = 1000212 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000213 : ∃ u v : ℕ, u + v + 1 = 1000213 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000214 : ∃ u v : ℕ, u + v + 1 = 1000214 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000200, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000215 : ∃ u v : ℕ, u + v + 1 = 1000215 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1000203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000216 : ∃ u v : ℕ, u + v + 1 = 1000216 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨44, 1000171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000217 : ∃ u v : ℕ, u + v + 1 = 1000217 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000218 : ∃ u v : ℕ, u + v + 1 = 1000218 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨14, 1000203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000219 : ∃ u v : ℕ, u + v + 1 = 1000219 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨18, 1000200, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000220 : ∃ u v : ℕ, u + v + 1 = 1000220 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨16, 1000203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000221 : ∃ u v : ℕ, u + v + 1 = 1000221 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000220, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000222 : ∃ u v : ℕ, u + v + 1 = 1000222 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000220, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000223 : ∃ u v : ℕ, u + v + 1 = 1000223 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000220, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000224 : ∃ u v : ℕ, u + v + 1 = 1000224 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000220, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000225 : ∃ u v : ℕ, u + v + 1 = 1000225 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000220, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000226 : ∃ u v : ℕ, u + v + 1 = 1000226 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨22, 1000203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000227 : ∃ u v : ℕ, u + v + 1 = 1000227 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000220, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000228 : ∃ u v : ℕ, u + v + 1 = 1000228 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000220, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000229 : ∃ u v : ℕ, u + v + 1 = 1000229 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000228, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000230 : ∃ u v : ℕ, u + v + 1 = 1000230 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000228, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000231 : ∃ u v : ℕ, u + v + 1 = 1000231 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000228, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000232 : ∃ u v : ℕ, u + v + 1 = 1000232 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000228, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000233 : ∃ u v : ℕ, u + v + 1 = 1000233 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000228, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000234 : ∃ u v : ℕ, u + v + 1 = 1000234 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000220, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000235 : ∃ u v : ℕ, u + v + 1 = 1000235 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000228, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000236 : ∃ u v : ℕ, u + v + 1 = 1000236 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000228, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000237 : ∃ u v : ℕ, u + v + 1 = 1000237 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000228, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000238 : ∃ u v : ℕ, u + v + 1 = 1000238 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000228, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000239 : ∃ u v : ℕ, u + v + 1 = 1000239 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨18, 1000220, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000240 : ∃ u v : ℕ, u + v + 1 = 1000240 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1000228, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000241 : ∃ u v : ℕ, u + v + 1 = 1000241 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨37, 1000203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000242 : ∃ u v : ℕ, u + v + 1 = 1000242 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000228, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000243 : ∃ u v : ℕ, u + v + 1 = 1000243 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨14, 1000228, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000244 : ∃ u v : ℕ, u + v + 1 = 1000244 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨43, 1000200, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000245 : ∃ u v : ℕ, u + v + 1 = 1000245 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨16, 1000228, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000246 : ∃ u v : ℕ, u + v + 1 = 1000246 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨17, 1000228, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000247 : ∃ u v : ℕ, u + v + 1 = 1000247 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000246, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000248 : ∃ u v : ℕ, u + v + 1 = 1000248 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000246, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000249 : ∃ u v : ℕ, u + v + 1 = 1000249 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000246, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000250 : ∃ u v : ℕ, u + v + 1 = 1000250 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000246, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000251 : ∃ u v : ℕ, u + v + 1 = 1000251 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000250, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000252 : ∃ u v : ℕ, u + v + 1 = 1000252 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000250, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000253 : ∃ u v : ℕ, u + v + 1 = 1000253 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000250, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000254 : ∃ u v : ℕ, u + v + 1 = 1000254 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000250, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000255 : ∃ u v : ℕ, u + v + 1 = 1000255 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000250, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000256 : ∃ u v : ℕ, u + v + 1 = 1000256 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000246, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000257 : ∃ u v : ℕ, u + v + 1 = 1000257 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000250, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000258 : ∃ u v : ℕ, u + v + 1 = 1000258 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000250, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000259 : ∃ u v : ℕ, u + v + 1 = 1000259 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000250, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000260 : ∃ u v : ℕ, u + v + 1 = 1000260 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000250, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000261 : ∃ u v : ℕ, u + v + 1 = 1000261 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000260, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000262 : ∃ u v : ℕ, u + v + 1 = 1000262 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000260, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000263 : ∃ u v : ℕ, u + v + 1 = 1000263 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000260, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000264 : ∃ u v : ℕ, u + v + 1 = 1000264 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000260, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000265 : ∃ u v : ℕ, u + v + 1 = 1000265 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000260, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000266 : ∃ u v : ℕ, u + v + 1 = 1000266 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨37, 1000228, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000267 : ∃ u v : ℕ, u + v + 1 = 1000267 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000260, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000268 : ∃ u v : ℕ, u + v + 1 = 1000268 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000260, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000269 : ∃ u v : ℕ, u + v + 1 = 1000269 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000260, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000270 : ∃ u v : ℕ, u + v + 1 = 1000270 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000260, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000271 : ∃ u v : ℕ, u + v + 1 = 1000271 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000270, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000272 : ∃ u v : ℕ, u + v + 1 = 1000272 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000270, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000273 : ∃ u v : ℕ, u + v + 1 = 1000273 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000270, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000274 : ∃ u v : ℕ, u + v + 1 = 1000274 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000270, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000275 : ∃ u v : ℕ, u + v + 1 = 1000275 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000270, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000276 : ∃ u v : ℕ, u + v + 1 = 1000276 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨29, 1000246, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000277 : ∃ u v : ℕ, u + v + 1 = 1000277 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000270, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000278 : ∃ u v : ℕ, u + v + 1 = 1000278 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000270, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000279 : ∃ u v : ℕ, u + v + 1 = 1000279 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000270, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000280 : ∃ u v : ℕ, u + v + 1 = 1000280 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000270, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000281 : ∃ u v : ℕ, u + v + 1 = 1000281 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨52, 1000228, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000282 : ∃ u v : ℕ, u + v + 1 = 1000282 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000283 : ∃ u v : ℕ, u + v + 1 = 1000283 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000282, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000284 : ∃ u v : ℕ, u + v + 1 = 1000284 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000282, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000285 : ∃ u v : ℕ, u + v + 1 = 1000285 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000282, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000286 : ∃ u v : ℕ, u + v + 1 = 1000286 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000285, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000287 : ∃ u v : ℕ, u + v + 1 = 1000287 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000285, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000288 : ∃ u v : ℕ, u + v + 1 = 1000288 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000289 : ∃ u v : ℕ, u + v + 1 = 1000289 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000290 : ∃ u v : ℕ, u + v + 1 = 1000290 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000291 : ∃ u v : ℕ, u + v + 1 = 1000291 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000292 : ∃ u v : ℕ, u + v + 1 = 1000292 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000293 : ∃ u v : ℕ, u + v + 1 = 1000293 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000285, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000294 : ∃ u v : ℕ, u + v + 1 = 1000294 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000295 : ∃ u v : ℕ, u + v + 1 = 1000295 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000296 : ∃ u v : ℕ, u + v + 1 = 1000296 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000297 : ∃ u v : ℕ, u + v + 1 = 1000297 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000296, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000298 : ∃ u v : ℕ, u + v + 1 = 1000298 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000299 : ∃ u v : ℕ, u + v + 1 = 1000299 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000300 : ∃ u v : ℕ, u + v + 1 = 1000300 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000297, by norm_num, by norm_num, by norm_num⟩

private theorem block_1000151_1000175 (k : ℕ) (hlo : 1000151 ≤ k) (hhi : k ≤ 1000175) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000151
  · exact exists_1000152
  · exact exists_1000153
  · exact exists_1000154
  · exact exists_1000155
  · exact exists_1000156
  · exact exists_1000157
  · exact exists_1000158
  · exact exists_1000159
  · exact exists_1000160
  · exact exists_1000161
  · exact exists_1000162
  · exact exists_1000163
  · exact exists_1000164
  · exact exists_1000165
  · exact exists_1000166
  · exact exists_1000167
  · exact exists_1000168
  · exact exists_1000169
  · exact exists_1000170
  · exact exists_1000171
  · exact exists_1000172
  · exact exists_1000173
  · exact exists_1000174
  · exact exists_1000175
private theorem block_1000176_1000200 (k : ℕ) (hlo : 1000176 ≤ k) (hhi : k ≤ 1000200) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000176
  · exact exists_1000177
  · exact exists_1000178
  · exact exists_1000179
  · exact exists_1000180
  · exact exists_1000181
  · exact exists_1000182
  · exact exists_1000183
  · exact exists_1000184
  · exact exists_1000185
  · exact exists_1000186
  · exact exists_1000187
  · exact exists_1000188
  · exact exists_1000189
  · exact exists_1000190
  · exact exists_1000191
  · exact exists_1000192
  · exact exists_1000193
  · exact exists_1000194
  · exact exists_1000195
  · exact exists_1000196
  · exact exists_1000197
  · exact exists_1000198
  · exact exists_1000199
  · exact exists_1000200
private theorem block_1000201_1000225 (k : ℕ) (hlo : 1000201 ≤ k) (hhi : k ≤ 1000225) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000201
  · exact exists_1000202
  · exact exists_1000203
  · exact exists_1000204
  · exact exists_1000205
  · exact exists_1000206
  · exact exists_1000207
  · exact exists_1000208
  · exact exists_1000209
  · exact exists_1000210
  · exact exists_1000211
  · exact exists_1000212
  · exact exists_1000213
  · exact exists_1000214
  · exact exists_1000215
  · exact exists_1000216
  · exact exists_1000217
  · exact exists_1000218
  · exact exists_1000219
  · exact exists_1000220
  · exact exists_1000221
  · exact exists_1000222
  · exact exists_1000223
  · exact exists_1000224
  · exact exists_1000225
private theorem block_1000226_1000250 (k : ℕ) (hlo : 1000226 ≤ k) (hhi : k ≤ 1000250) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000226
  · exact exists_1000227
  · exact exists_1000228
  · exact exists_1000229
  · exact exists_1000230
  · exact exists_1000231
  · exact exists_1000232
  · exact exists_1000233
  · exact exists_1000234
  · exact exists_1000235
  · exact exists_1000236
  · exact exists_1000237
  · exact exists_1000238
  · exact exists_1000239
  · exact exists_1000240
  · exact exists_1000241
  · exact exists_1000242
  · exact exists_1000243
  · exact exists_1000244
  · exact exists_1000245
  · exact exists_1000246
  · exact exists_1000247
  · exact exists_1000248
  · exact exists_1000249
  · exact exists_1000250
private theorem block_1000251_1000275 (k : ℕ) (hlo : 1000251 ≤ k) (hhi : k ≤ 1000275) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000251
  · exact exists_1000252
  · exact exists_1000253
  · exact exists_1000254
  · exact exists_1000255
  · exact exists_1000256
  · exact exists_1000257
  · exact exists_1000258
  · exact exists_1000259
  · exact exists_1000260
  · exact exists_1000261
  · exact exists_1000262
  · exact exists_1000263
  · exact exists_1000264
  · exact exists_1000265
  · exact exists_1000266
  · exact exists_1000267
  · exact exists_1000268
  · exact exists_1000269
  · exact exists_1000270
  · exact exists_1000271
  · exact exists_1000272
  · exact exists_1000273
  · exact exists_1000274
  · exact exists_1000275
private theorem block_1000276_1000300 (k : ℕ) (hlo : 1000276 ≤ k) (hhi : k ≤ 1000300) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000276
  · exact exists_1000277
  · exact exists_1000278
  · exact exists_1000279
  · exact exists_1000280
  · exact exists_1000281
  · exact exists_1000282
  · exact exists_1000283
  · exact exists_1000284
  · exact exists_1000285
  · exact exists_1000286
  · exact exists_1000287
  · exact exists_1000288
  · exact exists_1000289
  · exact exists_1000290
  · exact exists_1000291
  · exact exists_1000292
  · exact exists_1000293
  · exact exists_1000294
  · exact exists_1000295
  · exact exists_1000296
  · exact exists_1000297
  · exact exists_1000298
  · exact exists_1000299
  · exact exists_1000300

private theorem of_range (k : ℕ) (hlo : 1000151 ≤ k) (hN : k ≤ 1000300) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  rcases Nat.lt_or_ge k 1000176 with h1000176 | h1000176
  · exact block_1000151_1000175 k hlo (Nat.lt_succ_iff.mp h1000176)
  rcases Nat.lt_or_ge k 1000201 with h1000201 | h1000201
  · exact block_1000176_1000200 k h1000176 (Nat.lt_succ_iff.mp h1000201)
  rcases Nat.lt_or_ge k 1000226 with h1000226 | h1000226
  · exact block_1000201_1000225 k h1000201 (Nat.lt_succ_iff.mp h1000226)
  rcases Nat.lt_or_ge k 1000251 with h1000251 | h1000251
  · exact block_1000226_1000250 k h1000226 (Nat.lt_succ_iff.mp h1000251)
  rcases Nat.lt_or_ge k 1000276 with h1000276 | h1000276
  · exact block_1000251_1000275 k h1000251 (Nat.lt_succ_iff.mp h1000276)
  exact block_1000276_1000300 k h1000276 hN

def H1 : Prop := ∀ k : ℕ, 1000150 < k → k ≤ 1000300 → ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime

def H2 : Prop := ∀ k : ℕ, 1000300 < k → ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1000151 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1000300
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1
