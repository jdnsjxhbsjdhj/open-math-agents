import OMAReductions.R_oeis_a394500_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-! Threshold split for H2 of oeis-a394500.R1.H2.R1.H2.R1.H4.R1 at n = 15300 (cases in [15151, 15300]). -/

namespace OMA.R_oeis_a394500_R1_H2_R1_H2_R1_H4_R1_H2_R1

private theorem exists_15151 (h24 : 24 < 15151) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15151 :=
  ⟨12, 15139, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15152 (h24 : 24 < 15152) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15152 :=
  ⟨45, 15107, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15153 (h24 : 24 < 15153) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15153 :=
  ⟨4, 15149, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15154 (h24 : 24 < 15154) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15154 :=
  ⟨63, 15091, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15155 (h24 : 24 < 15155) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15155 :=
  ⟨16, 15139, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15156 (h24 : 24 < 15156) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15156 :=
  ⟨25, 15131, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15157 (h24 : 24 < 15157) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15157 :=
  ⟨8, 15149, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15158 (h24 : 24 < 15158) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15158 :=
  ⟨9, 15149, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15159 (h24 : 24 < 15159) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15159 :=
  ⟨20, 15139, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15160 (h24 : 24 < 15160) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15160 :=
  ⟨99, 15061, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15161 (h24 : 24 < 15161) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15161 :=
  ⟨12, 15149, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15162 (h24 : 24 < 15162) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15162 :=
  ⟨25, 15137, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15163 (h24 : 24 < 15163) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15163 :=
  ⟨24, 15139, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15164 (h24 : 24 < 15164) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15164 :=
  ⟨25, 15139, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15165 (h24 : 24 < 15165) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15165 :=
  ⟨4, 15161, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15166 (h24 : 24 < 15166) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15166 :=
  ⟨27, 15139, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15167 (h24 : 24 < 15167) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15167 :=
  ⟨18, 15149, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15168 (h24 : 24 < 15168) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15168 :=
  ⟨245, 14923, by norm_num, fun h => by have := h 7 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15169 (h24 : 24 < 15169) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15169 :=
  ⟨8, 15161, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15170 (h24 : 24 < 15170) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15170 :=
  ⟨9, 15161, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15171 (h24 : 24 < 15171) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15171 :=
  ⟨32, 15139, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15172 (h24 : 24 < 15172) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15172 :=
  ⟨81, 15091, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15173 (h24 : 24 < 15173) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15173 :=
  ⟨12, 15161, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15174 (h24 : 24 < 15174) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15174 :=
  ⟨25, 15149, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15175 (h24 : 24 < 15175) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15175 :=
  ⟨36, 15139, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15176 (h24 : 24 < 15176) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15176 :=
  ⟨27, 15149, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15177 (h24 : 24 < 15177) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15177 :=
  ⟨4, 15173, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15178 (h24 : 24 < 15178) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15178 :=
  ⟨117, 15061, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15179 (h24 : 24 < 15179) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15179 :=
  ⟨18, 15161, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15180 (h24 : 24 < 15180) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15180 :=
  ⟨49, 15131, by norm_num, fun h => by have := h 7 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15181 (h24 : 24 < 15181) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15181 :=
  ⟨8, 15173, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15182 (h24 : 24 < 15182) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15182 :=
  ⟨9, 15173, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15183 (h24 : 24 < 15183) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15183 :=
  ⟨44, 15139, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15184 (h24 : 24 < 15184) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15184 :=
  ⟨45, 15139, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15185 (h24 : 24 < 15185) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15185 :=
  ⟨12, 15173, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15186 (h24 : 24 < 15186) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15186 :=
  ⟨25, 15161, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15187 (h24 : 24 < 15187) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15187 :=
  ⟨48, 15139, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15188 (h24 : 24 < 15188) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15188 :=
  ⟨27, 15161, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15189 (h24 : 24 < 15189) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15189 :=
  ⟨16, 15173, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15190 (h24 : 24 < 15190) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15190 :=
  ⟨99, 15091, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15191 (h24 : 24 < 15191) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15191 :=
  ⟨4, 15187, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15192 (h24 : 24 < 15192) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15192 :=
  ⟨175, 15017, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15193 (h24 : 24 < 15193) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15193 :=
  ⟨20, 15173, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15194 (h24 : 24 < 15194) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15194 :=
  ⟨45, 15149, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15195 (h24 : 24 < 15195) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15195 :=
  ⟨8, 15187, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15196 (h24 : 24 < 15196) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15196 :=
  ⟨9, 15187, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15197 (h24 : 24 < 15197) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15197 :=
  ⟨4, 15193, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15198 (h24 : 24 < 15198) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15198 :=
  ⟨25, 15173, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15199 (h24 : 24 < 15199) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15199 :=
  ⟨12, 15187, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15200 (h24 : 24 < 15200) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15200 :=
  ⟨27, 15173, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15201 (h24 : 24 < 15201) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15201 :=
  ⟨8, 15193, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15202 (h24 : 24 < 15202) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15202 :=
  ⟨9, 15193, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15203 (h24 : 24 < 15203) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15203 :=
  ⟨4, 15199, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15204 (h24 : 24 < 15204) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15204 :=
  ⟨121, 15083, by norm_num, fun h => by have := h 11 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15205 (h24 : 24 < 15205) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15205 :=
  ⟨12, 15193, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15206 (h24 : 24 < 15206) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15206 :=
  ⟨45, 15161, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15207 (h24 : 24 < 15207) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15207 :=
  ⟨8, 15199, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15208 (h24 : 24 < 15208) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15208 :=
  ⟨9, 15199, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15209 (h24 : 24 < 15209) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15209 :=
  ⟨16, 15193, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15210 (h24 : 24 < 15210) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15210 :=
  ⟨49, 15161, by norm_num, fun h => by have := h 7 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15211 (h24 : 24 < 15211) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15211 :=
  ⟨12, 15199, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15212 (h24 : 24 < 15212) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15212 :=
  ⟨25, 15187, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15213 (h24 : 24 < 15213) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15213 :=
  ⟨20, 15193, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15214 (h24 : 24 < 15214) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15214 :=
  ⟨27, 15187, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15215 (h24 : 24 < 15215) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15215 :=
  ⟨16, 15199, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15216 (h24 : 24 < 15216) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15216 :=
  ⟨125, 15091, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15217 (h24 : 24 < 15217) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15217 :=
  ⟨18, 15199, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15218 (h24 : 24 < 15218) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15218 :=
  ⟨25, 15193, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15219 (h24 : 24 < 15219) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15219 :=
  ⟨20, 15199, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15220 (h24 : 24 < 15220) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15220 :=
  ⟨27, 15193, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15221 (h24 : 24 < 15221) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15221 :=
  ⟨4, 15217, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15222 (h24 : 24 < 15222) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15222 :=
  ⟨49, 15173, by norm_num, fun h => by have := h 7 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15223 (h24 : 24 < 15223) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15223 :=
  ⟨24, 15199, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15224 (h24 : 24 < 15224) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15224 :=
  ⟨25, 15199, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15225 (h24 : 24 < 15225) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15225 :=
  ⟨8, 15217, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15226 (h24 : 24 < 15226) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15226 :=
  ⟨9, 15217, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15227 (h24 : 24 < 15227) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15227 :=
  ⟨28, 15199, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15228 (h24 : 24 < 15228) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15228 :=
  ⟨121, 15107, by norm_num, fun h => by have := h 11 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15229 (h24 : 24 < 15229) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15229 :=
  ⟨12, 15217, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15230 (h24 : 24 < 15230) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15230 :=
  ⟨81, 15149, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15231 (h24 : 24 < 15231) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15231 :=
  ⟨4, 15227, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15232 (h24 : 24 < 15232) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15232 :=
  ⟨45, 15187, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15233 (h24 : 24 < 15233) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15233 :=
  ⟨16, 15217, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15234 (h24 : 24 < 15234) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15234 :=
  ⟨343, 14891, by norm_num, fun h => by have := h 7 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15235 (h24 : 24 < 15235) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15235 :=
  ⟨8, 15227, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15236 (h24 : 24 < 15236) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15236 :=
  ⟨9, 15227, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15237 (h24 : 24 < 15237) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15237 :=
  ⟨4, 15233, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15238 (h24 : 24 < 15238) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15238 :=
  ⟨45, 15193, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15239 (h24 : 24 < 15239) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15239 :=
  ⟨12, 15227, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15240 (h24 : 24 < 15240) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15240 :=
  ⟨289, 14951, by norm_num, fun h => by have := h 17 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15241 (h24 : 24 < 15241) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15241 :=
  ⟨8, 15233, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15242 (h24 : 24 < 15242) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15242 :=
  ⟨9, 15233, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15243 (h24 : 24 < 15243) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15243 :=
  ⟨16, 15227, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15244 (h24 : 24 < 15244) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15244 :=
  ⟨27, 15217, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15245 (h24 : 24 < 15245) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15245 :=
  ⟨4, 15241, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15246 (h24 : 24 < 15246) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15246 :=
  ⟨125, 15121, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15247 (h24 : 24 < 15247) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15247 :=
  ⟨20, 15227, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15248 (h24 : 24 < 15248) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15248 :=
  ⟨49, 15199, by norm_num, fun h => by have := h 7 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15249 (h24 : 24 < 15249) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15249 :=
  ⟨8, 15241, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15250 (h24 : 24 < 15250) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15250 :=
  ⟨9, 15241, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15251 (h24 : 24 < 15251) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15251 :=
  ⟨18, 15233, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15252 (h24 : 24 < 15252) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15252 :=
  ⟨25, 15227, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15253 (h24 : 24 < 15253) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15253 :=
  ⟨12, 15241, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15254 (h24 : 24 < 15254) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15254 :=
  ⟨27, 15227, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15255 (h24 : 24 < 15255) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15255 :=
  ⟨28, 15227, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15256 (h24 : 24 < 15256) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15256 :=
  ⟨63, 15193, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15257 (h24 : 24 < 15257) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15257 :=
  ⟨16, 15241, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15258 (h24 : 24 < 15258) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15258 :=
  ⟨25, 15233, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15259 (h24 : 24 < 15259) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15259 :=
  ⟨18, 15241, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15260 (h24 : 24 < 15260) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15260 :=
  ⟨27, 15233, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15261 (h24 : 24 < 15261) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15261 :=
  ⟨20, 15241, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15262 (h24 : 24 < 15262) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15262 :=
  ⟨45, 15217, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15263 (h24 : 24 < 15263) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15263 :=
  ⟨4, 15259, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15264 (h24 : 24 < 15264) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15264 :=
  ⟨125, 15139, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15265 (h24 : 24 < 15265) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15265 :=
  ⟨24, 15241, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15266 (h24 : 24 < 15266) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15266 :=
  ⟨25, 15241, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15267 (h24 : 24 < 15267) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15267 :=
  ⟨4, 15263, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15268 (h24 : 24 < 15268) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15268 :=
  ⟨9, 15259, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15269 (h24 : 24 < 15269) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15269 :=
  ⟨28, 15241, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15270 (h24 : 24 < 15270) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15270 :=
  ⟨121, 15149, by norm_num, fun h => by have := h 11 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15271 (h24 : 24 < 15271) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15271 :=
  ⟨8, 15263, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15272 (h24 : 24 < 15272) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15272 :=
  ⟨9, 15263, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15273 (h24 : 24 < 15273) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15273 :=
  ⟨4, 15269, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15274 (h24 : 24 < 15274) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15274 :=
  ⟨75, 15199, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15275 (h24 : 24 < 15275) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15275 :=
  ⟨4, 15271, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15276 (h24 : 24 < 15276) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15276 :=
  ⟨49, 15227, by norm_num, fun h => by have := h 7 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15277 (h24 : 24 < 15277) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15277 :=
  ⟨8, 15269, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15278 (h24 : 24 < 15278) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15278 :=
  ⟨9, 15269, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15279 (h24 : 24 < 15279) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15279 :=
  ⟨8, 15271, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15280 (h24 : 24 < 15280) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15280 :=
  ⟨9, 15271, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15281 (h24 : 24 < 15281) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15281 :=
  ⟨4, 15277, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15282 (h24 : 24 < 15282) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15282 :=
  ⟨49, 15233, by norm_num, fun h => by have := h 7 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15283 (h24 : 24 < 15283) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15283 :=
  ⟨12, 15271, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15284 (h24 : 24 < 15284) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15284 :=
  ⟨25, 15259, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15285 (h24 : 24 < 15285) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15285 :=
  ⟨8, 15277, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15286 (h24 : 24 < 15286) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15286 :=
  ⟨9, 15277, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15287 (h24 : 24 < 15287) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15287 :=
  ⟨16, 15271, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15288 (h24 : 24 < 15288) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15288 :=
  ⟨25, 15263, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15289 (h24 : 24 < 15289) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15289 :=
  ⟨12, 15277, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15290 (h24 : 24 < 15290) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15290 :=
  ⟨27, 15263, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15291 (h24 : 24 < 15291) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15291 :=
  ⟨4, 15287, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15292 (h24 : 24 < 15292) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15292 :=
  ⟨75, 15217, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15293 (h24 : 24 < 15293) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15293 :=
  ⟨4, 15289, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15294 (h24 : 24 < 15294) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15294 :=
  ⟨25, 15269, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15295 (h24 : 24 < 15295) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15295 :=
  ⟨8, 15287, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15296 (h24 : 24 < 15296) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15296 :=
  ⟨9, 15287, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15297 (h24 : 24 < 15297) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15297 :=
  ⟨8, 15289, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15298 (h24 : 24 < 15298) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15298 :=
  ⟨9, 15289, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15299 (h24 : 24 < 15299) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15299 :=
  ⟨12, 15287, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15300 (h24 : 24 < 15300) : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15300 :=
  ⟨169, 15131, by norm_num, fun h => by have := h 13 (by norm_num); norm_num at this, by norm_num, by norm_num⟩

private theorem block_15151_15175 (n : ℕ) (hlo : 15151 ≤ n) (hhi : n ≤ 15175) (h0 : 24 < n) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
  interval_cases n
  · exact exists_15151 h0
  · exact exists_15152 h0
  · exact exists_15153 h0
  · exact exists_15154 h0
  · exact exists_15155 h0
  · exact exists_15156 h0
  · exact exists_15157 h0
  · exact exists_15158 h0
  · exact exists_15159 h0
  · exact exists_15160 h0
  · exact exists_15161 h0
  · exact exists_15162 h0
  · exact exists_15163 h0
  · exact exists_15164 h0
  · exact exists_15165 h0
  · exact exists_15166 h0
  · exact exists_15167 h0
  · exact exists_15168 h0
  · exact exists_15169 h0
  · exact exists_15170 h0
  · exact exists_15171 h0
  · exact exists_15172 h0
  · exact exists_15173 h0
  · exact exists_15174 h0
  · exact exists_15175 h0
private theorem block_15176_15200 (n : ℕ) (hlo : 15176 ≤ n) (hhi : n ≤ 15200) (h0 : 24 < n) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
  interval_cases n
  · exact exists_15176 h0
  · exact exists_15177 h0
  · exact exists_15178 h0
  · exact exists_15179 h0
  · exact exists_15180 h0
  · exact exists_15181 h0
  · exact exists_15182 h0
  · exact exists_15183 h0
  · exact exists_15184 h0
  · exact exists_15185 h0
  · exact exists_15186 h0
  · exact exists_15187 h0
  · exact exists_15188 h0
  · exact exists_15189 h0
  · exact exists_15190 h0
  · exact exists_15191 h0
  · exact exists_15192 h0
  · exact exists_15193 h0
  · exact exists_15194 h0
  · exact exists_15195 h0
  · exact exists_15196 h0
  · exact exists_15197 h0
  · exact exists_15198 h0
  · exact exists_15199 h0
  · exact exists_15200 h0
private theorem block_15201_15225 (n : ℕ) (hlo : 15201 ≤ n) (hhi : n ≤ 15225) (h0 : 24 < n) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
  interval_cases n
  · exact exists_15201 h0
  · exact exists_15202 h0
  · exact exists_15203 h0
  · exact exists_15204 h0
  · exact exists_15205 h0
  · exact exists_15206 h0
  · exact exists_15207 h0
  · exact exists_15208 h0
  · exact exists_15209 h0
  · exact exists_15210 h0
  · exact exists_15211 h0
  · exact exists_15212 h0
  · exact exists_15213 h0
  · exact exists_15214 h0
  · exact exists_15215 h0
  · exact exists_15216 h0
  · exact exists_15217 h0
  · exact exists_15218 h0
  · exact exists_15219 h0
  · exact exists_15220 h0
  · exact exists_15221 h0
  · exact exists_15222 h0
  · exact exists_15223 h0
  · exact exists_15224 h0
  · exact exists_15225 h0
private theorem block_15226_15250 (n : ℕ) (hlo : 15226 ≤ n) (hhi : n ≤ 15250) (h0 : 24 < n) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
  interval_cases n
  · exact exists_15226 h0
  · exact exists_15227 h0
  · exact exists_15228 h0
  · exact exists_15229 h0
  · exact exists_15230 h0
  · exact exists_15231 h0
  · exact exists_15232 h0
  · exact exists_15233 h0
  · exact exists_15234 h0
  · exact exists_15235 h0
  · exact exists_15236 h0
  · exact exists_15237 h0
  · exact exists_15238 h0
  · exact exists_15239 h0
  · exact exists_15240 h0
  · exact exists_15241 h0
  · exact exists_15242 h0
  · exact exists_15243 h0
  · exact exists_15244 h0
  · exact exists_15245 h0
  · exact exists_15246 h0
  · exact exists_15247 h0
  · exact exists_15248 h0
  · exact exists_15249 h0
  · exact exists_15250 h0
private theorem block_15251_15275 (n : ℕ) (hlo : 15251 ≤ n) (hhi : n ≤ 15275) (h0 : 24 < n) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
  interval_cases n
  · exact exists_15251 h0
  · exact exists_15252 h0
  · exact exists_15253 h0
  · exact exists_15254 h0
  · exact exists_15255 h0
  · exact exists_15256 h0
  · exact exists_15257 h0
  · exact exists_15258 h0
  · exact exists_15259 h0
  · exact exists_15260 h0
  · exact exists_15261 h0
  · exact exists_15262 h0
  · exact exists_15263 h0
  · exact exists_15264 h0
  · exact exists_15265 h0
  · exact exists_15266 h0
  · exact exists_15267 h0
  · exact exists_15268 h0
  · exact exists_15269 h0
  · exact exists_15270 h0
  · exact exists_15271 h0
  · exact exists_15272 h0
  · exact exists_15273 h0
  · exact exists_15274 h0
  · exact exists_15275 h0
private theorem block_15276_15300 (n : ℕ) (hlo : 15276 ≤ n) (hhi : n ≤ 15300) (h0 : 24 < n) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
  interval_cases n
  · exact exists_15276 h0
  · exact exists_15277 h0
  · exact exists_15278 h0
  · exact exists_15279 h0
  · exact exists_15280 h0
  · exact exists_15281 h0
  · exact exists_15282 h0
  · exact exists_15283 h0
  · exact exists_15284 h0
  · exact exists_15285 h0
  · exact exists_15286 h0
  · exact exists_15287 h0
  · exact exists_15288 h0
  · exact exists_15289 h0
  · exact exists_15290 h0
  · exact exists_15291 h0
  · exact exists_15292 h0
  · exact exists_15293 h0
  · exact exists_15294 h0
  · exact exists_15295 h0
  · exact exists_15296 h0
  · exact exists_15297 h0
  · exact exists_15298 h0
  · exact exists_15299 h0
  · exact exists_15300 h0

private theorem of_range (n : ℕ) (hlo : 15151 ≤ n) (hN : n ≤ 15300) (h0 : 24 < n) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
  rcases Nat.lt_or_ge n 15176 with h15176 | h15176
  · exact block_15151_15175 n hlo (Nat.lt_succ_iff.mp h15176) h0
  rcases Nat.lt_or_ge n 15201 with h15201 | h15201
  · exact block_15176_15200 n h15176 (Nat.lt_succ_iff.mp h15201) h0
  rcases Nat.lt_or_ge n 15226 with h15226 | h15226
  · exact block_15201_15225 n h15201 (Nat.lt_succ_iff.mp h15226) h0
  rcases Nat.lt_or_ge n 15251 with h15251 | h15251
  · exact block_15226_15250 n h15226 (Nat.lt_succ_iff.mp h15251) h0
  rcases Nat.lt_or_ge n 15276 with h15276 | h15276
  · exact block_15251_15275 n h15251 (Nat.lt_succ_iff.mp h15276) h0
  exact block_15276_15300 n h15276 hN h0

def H1 : Prop := ∀ n : ℕ, 15150 < n → n ≤ 15300 → 24 < n → ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n

def H2 : Prop := ∀ n : ℕ, 15300 < n → 24 < n → ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 15151 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a394500_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 15300
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a394500_R1_H2_R1_H2_R1_H4_R1_H2_R1
