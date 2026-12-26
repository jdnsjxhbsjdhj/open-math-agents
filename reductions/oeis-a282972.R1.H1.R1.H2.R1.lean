import OMAReductions.R_oeis_a282972_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282972.R1.H1.R1 at n = 300 (cases in [151, 300]). -/

namespace OMA.R_oeis_a282972_R1_H1_R1_H2_R1

private theorem exists_151 (hc : ¬16 ∣ 151) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=151 :=
  by exact ⟨2, by decide, 1, 7, 7, by norm_num⟩
private theorem exists_152 (hc : ¬16 ∣ 152) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=152 :=
  by exact ⟨2, by decide, 0, 2, 12, by norm_num⟩
private theorem exists_153 (hc : ¬16 ∣ 153) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=153 :=
  by exact ⟨2, by decide, 0, 4, 11, by norm_num⟩
private theorem exists_154 (hc : ¬16 ∣ 154) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=154 :=
  by exact ⟨2, by decide, 1, 5, 10, by norm_num⟩
private theorem exists_155 (hc : ¬16 ∣ 155) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=155 :=
  by exact ⟨10, by decide, 2, 1, 9, by norm_num⟩
private theorem exists_156 (hc : ¬16 ∣ 156) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=156 :=
  by exact ⟨2, by decide, 1, 2, 12, by norm_num⟩
private theorem exists_157 (hc : ¬16 ∣ 157) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=157 :=
  by exact ⟨2, by decide, 1, 4, 11, by norm_num⟩
private theorem exists_158 (hc : ¬16 ∣ 158) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=158 :=
  by exact ⟨5, by decide, 2, 3, 7, by norm_num⟩
private theorem exists_159 (hc : ¬16 ∣ 159) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=159 :=
  by exact ⟨74, by decide, 1, 1, 9, by norm_num⟩
private theorem exists_160 (hc : ¬16 ∣ 160) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=160 :=
  absurd hc (by decide)
private theorem exists_161 (hc : ¬16 ∣ 161) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=161 :=
  by exact ⟨2, by decide, 2, 6, 5, by norm_num⟩
private theorem exists_162 (hc : ¬16 ∣ 162) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=162 :=
  by exact ⟨2, by decide, 0, 3, 12, by norm_num⟩
private theorem exists_163 (hc : ¬16 ∣ 163) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=163 :=
  by exact ⟨2, by decide, 0, 9, 1, by norm_num⟩
private theorem exists_164 (hc : ¬16 ∣ 164) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=164 :=
  by exact ⟨2, by decide, 0, 8, 6, by norm_num⟩
private theorem exists_165 (hc : ¬16 ∣ 165) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=165 :=
  by exact ⟨5, by decide, 1, 4, 9, by norm_num⟩
private theorem exists_166 (hc : ¬16 ∣ 166) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=166 :=
  by exact ⟨2, by decide, 0, 9, 2, by norm_num⟩
private theorem exists_167 (hc : ¬16 ∣ 167) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=167 :=
  by exact ⟨2, by decide, 1, 9, 1, by norm_num⟩
private theorem exists_168 (hc : ¬16 ∣ 168) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=168 :=
  by exact ⟨2, by decide, 1, 8, 6, by norm_num⟩
private theorem exists_169 (hc : ¬16 ∣ 169) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=169 :=
  by exact ⟨2, by decide, 0, 0, 13, by norm_num⟩
private theorem exists_170 (hc : ¬16 ∣ 170) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=170 :=
  by exact ⟨2, by decide, 1, 9, 2, by norm_num⟩
private theorem exists_171 (hc : ¬16 ∣ 171) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=171 :=
  by exact ⟨2, by decide, 0, 1, 13, by norm_num⟩
private theorem exists_172 (hc : ¬16 ∣ 172) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=172 :=
  by exact ⟨2, by decide, 0, 6, 10, by norm_num⟩
private theorem exists_173 (hc : ¬16 ∣ 173) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=173 :=
  by exact ⟨2, by decide, 1, 0, 13, by norm_num⟩
private theorem exists_174 (hc : ¬16 ∣ 174) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=174 :=
  by exact ⟨5, by decide, 0, 1, 13, by norm_num⟩
private theorem exists_175 (hc : ¬16 ∣ 175) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=175 :=
  by exact ⟨2, by decide, 1, 1, 13, by norm_num⟩
private theorem exists_176 (hc : ¬16 ∣ 176) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=176 :=
  absurd hc (by decide)
private theorem exists_177 (hc : ¬16 ∣ 177) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=177 :=
  by exact ⟨2, by decide, 0, 2, 13, by norm_num⟩
private theorem exists_178 (hc : ¬16 ∣ 178) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=178 :=
  by exact ⟨2, by decide, 0, 9, 4, by norm_num⟩
private theorem exists_179 (hc : ¬16 ∣ 179) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=179 :=
  by exact ⟨2, by decide, 0, 7, 9, by norm_num⟩
private theorem exists_180 (hc : ¬16 ∣ 180) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=180 :=
  by exact ⟨2, by decide, 1, 4, 12, by norm_num⟩
private theorem exists_181 (hc : ¬16 ∣ 181) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=181 :=
  by exact ⟨2, by decide, 1, 2, 13, by norm_num⟩
private theorem exists_182 (hc : ¬16 ∣ 182) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=182 :=
  by exact ⟨2, by decide, 1, 9, 4, by norm_num⟩
private theorem exists_183 (hc : ¬16 ∣ 183) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=183 :=
  by exact ⟨2, by decide, 1, 7, 9, by norm_num⟩
private theorem exists_184 (hc : ¬16 ∣ 184) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=184 :=
  by exact ⟨5, by decide, 0, 6, 2, by norm_num⟩
private theorem exists_185 (hc : ¬16 ∣ 185) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=185 :=
  by exact ⟨2, by decide, 2, 0, 11, by norm_num⟩
private theorem exists_186 (hc : ¬16 ∣ 186) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=186 :=
  by exact ⟨13, by decide, 1, 1, 13, by norm_num⟩
private theorem exists_187 (hc : ¬16 ∣ 187) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=187 :=
  by exact ⟨2, by decide, 0, 3, 13, by norm_num⟩
private theorem exists_188 (hc : ¬16 ∣ 188) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=188 :=
  by exact ⟨5, by decide, 1, 6, 2, by norm_num⟩
private theorem exists_189 (hc : ¬16 ∣ 189) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=189 :=
  by exact ⟨5, by decide, 0, 2, 13, by norm_num⟩
private theorem exists_190 (hc : ¬16 ∣ 190) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=190 :=
  by exact ⟨5, by decide, 2, 1, 11, by norm_num⟩
private theorem exists_191 (hc : ¬16 ∣ 191) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=191 :=
  by exact ⟨2, by decide, 1, 3, 13, by norm_num⟩
private theorem exists_192 (hc : ¬16 ∣ 192) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=192 :=
  absurd hc (by decide)
private theorem exists_193 (hc : ¬16 ∣ 193) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=193 :=
  by exact ⟨2, by decide, 0, 6, 11, by norm_num⟩
private theorem exists_194 (hc : ¬16 ∣ 194) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=194 :=
  by exact ⟨2, by decide, 0, 5, 12, by norm_num⟩
private theorem exists_195 (hc : ¬16 ∣ 195) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=195 :=
  by exact ⟨2, by decide, 2, 5, 9, by norm_num⟩
private theorem exists_196 (hc : ¬16 ∣ 196) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=196 :=
  by exact ⟨2, by decide, 0, 0, 14, by norm_num⟩
private theorem exists_197 (hc : ¬16 ∣ 197) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=197 :=
  by exact ⟨2, by decide, 1, 6, 11, by norm_num⟩
private theorem exists_198 (hc : ¬16 ∣ 198) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=198 :=
  by exact ⟨2, by decide, 0, 1, 14, by norm_num⟩
private theorem exists_199 (hc : ¬16 ∣ 199) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=199 :=
  by exact ⟨74, by decide, 1, 1, 11, by norm_num⟩
private theorem exists_200 (hc : ¬16 ∣ 200) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=200 :=
  by exact ⟨2, by decide, 0, 10, 0, by norm_num⟩
private theorem exists_201 (hc : ¬16 ∣ 201) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=201 :=
  by exact ⟨2, by decide, 0, 4, 13, by norm_num⟩
private theorem exists_202 (hc : ¬16 ∣ 202) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=202 :=
  by exact ⟨2, by decide, 1, 1, 14, by norm_num⟩
private theorem exists_203 (hc : ¬16 ∣ 203) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=203 :=
  by exact ⟨2, by decide, 2, 3, 11, by norm_num⟩
private theorem exists_204 (hc : ¬16 ∣ 204) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=204 :=
  by exact ⟨2, by decide, 0, 2, 14, by norm_num⟩
private theorem exists_205 (hc : ¬16 ∣ 205) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=205 :=
  by exact ⟨2, by decide, 1, 4, 13, by norm_num⟩
private theorem exists_206 (hc : ¬16 ∣ 206) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=206 :=
  by exact ⟨5, by decide, 0, 5, 9, by norm_num⟩
private theorem exists_207 (hc : ¬16 ∣ 207) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=207 :=
  by exact ⟨82, by decide, 1, 1, 11, by norm_num⟩
private theorem exists_208 (hc : ¬16 ∣ 208) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=208 :=
  absurd hc (by decide)
private theorem exists_209 (hc : ¬16 ∣ 209) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=209 :=
  by exact ⟨2, by decide, 0, 8, 9, by norm_num⟩
private theorem exists_210 (hc : ¬16 ∣ 210) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=210 :=
  by exact ⟨2, by decide, 2, 1, 12, by norm_num⟩
private theorem exists_211 (hc : ¬16 ∣ 211) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=211 :=
  by exact ⟨2, by decide, 0, 9, 7, by norm_num⟩
private theorem exists_212 (hc : ¬16 ∣ 212) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=212 :=
  by exact ⟨13, by decide, 0, 4, 2, by norm_num⟩
private theorem exists_213 (hc : ¬16 ∣ 213) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=213 :=
  by exact ⟨2, by decide, 1, 8, 9, by norm_num⟩
private theorem exists_214 (hc : ¬16 ∣ 214) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=214 :=
  by exact ⟨2, by decide, 0, 3, 14, by norm_num⟩
private theorem exists_215 (hc : ¬16 ∣ 215) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=215 :=
  by exact ⟨2, by decide, 1, 9, 7, by norm_num⟩
private theorem exists_216 (hc : ¬16 ∣ 216) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=216 :=
  by exact ⟨2, by decide, 0, 6, 12, by norm_num⟩
private theorem exists_217 (hc : ¬16 ∣ 217) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=217 :=
  by exact ⟨2, by decide, 2, 4, 11, by norm_num⟩
private theorem exists_218 (hc : ¬16 ∣ 218) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=218 :=
  by exact ⟨2, by decide, 1, 3, 14, by norm_num⟩
private theorem exists_219 (hc : ¬16 ∣ 219) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=219 :=
  by exact ⟨2, by decide, 0, 5, 13, by norm_num⟩
private theorem exists_220 (hc : ¬16 ∣ 220) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=220 :=
  by exact ⟨2, by decide, 1, 6, 12, by norm_num⟩
private theorem exists_221 (hc : ¬16 ∣ 221) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=221 :=
  by exact ⟨13, by decide, 0, 2, 13, by norm_num⟩
private theorem exists_222 (hc : ¬16 ∣ 222) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=222 :=
  by exact ⟨74, by decide, 1, 1, 12, by norm_num⟩
private theorem exists_223 (hc : ¬16 ∣ 223) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=223 :=
  by exact ⟨2, by decide, 1, 5, 13, by norm_num⟩
private theorem exists_224 (hc : ¬16 ∣ 224) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=224 :=
  absurd hc (by decide)
private theorem exists_225 (hc : ¬16 ∣ 225) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=225 :=
  by exact ⟨2, by decide, 0, 0, 15, by norm_num⟩
private theorem exists_226 (hc : ¬16 ∣ 226) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=226 :=
  by exact ⟨2, by decide, 0, 9, 8, by norm_num⟩
private theorem exists_227 (hc : ¬16 ∣ 227) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=227 :=
  by exact ⟨2, by decide, 0, 1, 15, by norm_num⟩
private theorem exists_228 (hc : ¬16 ∣ 228) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=228 :=
  by exact ⟨2, by decide, 0, 4, 14, by norm_num⟩
private theorem exists_229 (hc : ¬16 ∣ 229) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=229 :=
  by exact ⟨2, by decide, 1, 0, 15, by norm_num⟩
private theorem exists_230 (hc : ¬16 ∣ 230) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=230 :=
  by exact ⟨2, by decide, 1, 9, 8, by norm_num⟩
private theorem exists_231 (hc : ¬16 ∣ 231) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=231 :=
  by exact ⟨2, by decide, 1, 1, 15, by norm_num⟩
private theorem exists_232 (hc : ¬16 ∣ 232) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=232 :=
  by exact ⟨2, by decide, 1, 4, 14, by norm_num⟩
private theorem exists_233 (hc : ¬16 ∣ 233) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=233 :=
  by exact ⟨2, by decide, 0, 2, 15, by norm_num⟩
private theorem exists_234 (hc : ¬16 ∣ 234) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=234 :=
  by exact ⟨5, by decide, 1, 1, 15, by norm_num⟩
private theorem exists_235 (hc : ¬16 ∣ 235) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=235 :=
  by exact ⟨2, by decide, 2, 1, 13, by norm_num⟩
private theorem exists_236 (hc : ¬16 ∣ 236) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=236 :=
  by exact ⟨2, by decide, 0, 10, 6, by norm_num⟩
private theorem exists_237 (hc : ¬16 ∣ 237) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=237 :=
  by exact ⟨2, by decide, 1, 2, 15, by norm_num⟩
private theorem exists_238 (hc : ¬16 ∣ 238) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=238 :=
  by exact ⟨5, by decide, 2, 1, 13, by norm_num⟩
private theorem exists_239 (hc : ¬16 ∣ 239) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=239 :=
  by exact ⟨10, by decide, 1, 1, 15, by norm_num⟩
private theorem exists_240 (hc : ¬16 ∣ 240) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=240 :=
  absurd hc (by decide)
private theorem exists_241 (hc : ¬16 ∣ 241) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=241 :=
  by exact ⟨2, by decide, 0, 6, 13, by norm_num⟩
private theorem exists_242 (hc : ¬16 ∣ 242) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=242 :=
  by exact ⟨2, by decide, 0, 7, 12, by norm_num⟩
private theorem exists_243 (hc : ¬16 ∣ 243) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=243 :=
  by exact ⟨2, by decide, 0, 3, 15, by norm_num⟩
private theorem exists_244 (hc : ¬16 ∣ 244) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=244 :=
  by exact ⟨5, by decide, 0, 6, 8, by norm_num⟩
private theorem exists_245 (hc : ¬16 ∣ 245) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=245 :=
  by exact ⟨2, by decide, 1, 6, 13, by norm_num⟩
private theorem exists_246 (hc : ¬16 ∣ 246) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=246 :=
  by exact ⟨2, by decide, 0, 5, 14, by norm_num⟩
private theorem exists_247 (hc : ¬16 ∣ 247) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=247 :=
  by exact ⟨2, by decide, 1, 3, 15, by norm_num⟩
private theorem exists_248 (hc : ¬16 ∣ 248) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=248 :=
  by exact ⟨5, by decide, 1, 6, 8, by norm_num⟩
private theorem exists_249 (hc : ¬16 ∣ 249) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=249 :=
  by exact ⟨2, by decide, 0, 8, 11, by norm_num⟩
private theorem exists_250 (hc : ¬16 ∣ 250) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=250 :=
  by exact ⟨2, by decide, 1, 5, 14, by norm_num⟩
private theorem exists_251 (hc : ¬16 ∣ 251) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=251 :=
  by exact ⟨2, by decide, 0, 11, 3, by norm_num⟩
private theorem exists_252 (hc : ¬16 ∣ 252) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=252 :=
  by exact ⟨13, by decide, 1, 2, 14, by norm_num⟩
private theorem exists_253 (hc : ¬16 ∣ 253) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=253 :=
  by exact ⟨2, by decide, 1, 8, 11, by norm_num⟩
private theorem exists_254 (hc : ¬16 ∣ 254) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=254 :=
  by exact ⟨5, by decide, 0, 7, 3, by norm_num⟩
private theorem exists_255 (hc : ¬16 ∣ 255) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=255 :=
  by exact ⟨2, by decide, 1, 11, 3, by norm_num⟩
private theorem exists_256 (hc : ¬16 ∣ 256) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=256 :=
  absurd hc (by decide)
private theorem exists_257 (hc : ¬16 ∣ 257) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=257 :=
  by exact ⟨2, by decide, 0, 4, 15, by norm_num⟩
private theorem exists_258 (hc : ¬16 ∣ 258) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=258 :=
  by exact ⟨2, by decide, 0, 1, 16, by norm_num⟩
private theorem exists_259 (hc : ¬16 ∣ 259) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=259 :=
  by exact ⟨10, by decide, 0, 3, 13, by norm_num⟩
private theorem exists_260 (hc : ¬16 ∣ 260) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=260 :=
  by exact ⟨2, by decide, 1, 0, 16, by norm_num⟩
private theorem exists_261 (hc : ¬16 ∣ 261) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=261 :=
  by exact ⟨2, by decide, 1, 4, 15, by norm_num⟩
private theorem exists_262 (hc : ¬16 ∣ 262) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=262 :=
  by exact ⟨2, by decide, 0, 9, 10, by norm_num⟩
private theorem exists_263 (hc : ¬16 ∣ 263) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=263 :=
  by exact ⟨10, by decide, 1, 3, 13, by norm_num⟩
private theorem exists_264 (hc : ¬16 ∣ 264) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=264 :=
  by exact ⟨2, by decide, 0, 2, 16, by norm_num⟩
private theorem exists_265 (hc : ¬16 ∣ 265) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=265 :=
  by exact ⟨2, by decide, 2, 4, 13, by norm_num⟩
private theorem exists_266 (hc : ¬16 ∣ 266) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=266 :=
  by exact ⟨2, by decide, 1, 9, 10, by norm_num⟩
private theorem exists_267 (hc : ¬16 ∣ 267) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=267 :=
  by exact ⟨2, by decide, 0, 7, 13, by norm_num⟩
private theorem exists_268 (hc : ¬16 ∣ 268) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=268 :=
  by exact ⟨2, by decide, 0, 6, 14, by norm_num⟩
private theorem exists_269 (hc : ¬16 ∣ 269) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=269 :=
  by exact ⟨5, by decide, 0, 5, 12, by norm_num⟩
private theorem exists_270 (hc : ¬16 ∣ 270) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=270 :=
  by exact ⟨5, by decide, 0, 3, 15, by norm_num⟩
private theorem exists_271 (hc : ¬16 ∣ 271) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=271 :=
  by exact ⟨2, by decide, 1, 7, 13, by norm_num⟩
private theorem exists_272 (hc : ¬16 ∣ 272) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=272 :=
  absurd hc (by decide)
private theorem exists_273 (hc : ¬16 ∣ 273) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=273 :=
  by exact ⟨2, by decide, 2, 8, 9, by norm_num⟩
private theorem exists_274 (hc : ¬16 ∣ 274) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=274 :=
  by exact ⟨2, by decide, 0, 3, 16, by norm_num⟩
private theorem exists_275 (hc : ¬16 ∣ 275) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=275 :=
  by exact ⟨2, by decide, 0, 5, 15, by norm_num⟩
private theorem exists_276 (hc : ¬16 ∣ 276) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=276 :=
  by exact ⟨2, by decide, 1, 8, 12, by norm_num⟩
private theorem exists_277 (hc : ¬16 ∣ 277) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=277 :=
  by exact ⟨13, by decide, 0, 2, 15, by norm_num⟩
private theorem exists_278 (hc : ¬16 ∣ 278) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=278 :=
  by exact ⟨2, by decide, 0, 11, 6, by norm_num⟩
private theorem exists_279 (hc : ¬16 ∣ 279) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=279 :=
  by exact ⟨2, by decide, 1, 5, 15, by norm_num⟩
private theorem exists_280 (hc : ¬16 ∣ 280) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=280 :=
  by exact ⟨2, by decide, 2, 6, 12, by norm_num⟩
private theorem exists_281 (hc : ¬16 ∣ 281) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=281 :=
  by exact ⟨2, by decide, 0, 10, 9, by norm_num⟩
private theorem exists_282 (hc : ¬16 ∣ 282) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=282 :=
  by exact ⟨2, by decide, 1, 11, 6, by norm_num⟩
private theorem exists_283 (hc : ¬16 ∣ 283) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=283 :=
  by exact ⟨2, by decide, 0, 9, 11, by norm_num⟩
private theorem exists_284 (hc : ¬16 ∣ 284) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=284 :=
  by exact ⟨5, by decide, 1, 6, 10, by norm_num⟩
private theorem exists_285 (hc : ¬16 ∣ 285) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=285 :=
  by exact ⟨2, by decide, 1, 10, 9, by norm_num⟩
private theorem exists_286 (hc : ¬16 ∣ 286) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=286 :=
  by exact ⟨10, by decide, 0, 3, 14, by norm_num⟩
private theorem exists_287 (hc : ¬16 ∣ 287) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=287 :=
  by exact ⟨2, by decide, 1, 9, 11, by norm_num⟩
private theorem exists_288 (hc : ¬16 ∣ 288) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=288 :=
  absurd hc (by decide)
private theorem exists_289 (hc : ¬16 ∣ 289) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=289 :=
  by exact ⟨2, by decide, 0, 0, 17, by norm_num⟩
private theorem exists_290 (hc : ¬16 ∣ 290) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=290 :=
  by exact ⟨2, by decide, 2, 9, 8, by norm_num⟩
private theorem exists_291 (hc : ¬16 ∣ 291) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=291 :=
  by exact ⟨2, by decide, 0, 1, 17, by norm_num⟩
private theorem exists_292 (hc : ¬16 ∣ 292) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=292 :=
  by exact ⟨2, by decide, 0, 12, 2, by norm_num⟩
private theorem exists_293 (hc : ¬16 ∣ 293) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=293 :=
  by exact ⟨2, by decide, 1, 0, 17, by norm_num⟩
private theorem exists_294 (hc : ¬16 ∣ 294) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=294 :=
  by exact ⟨2, by decide, 0, 7, 14, by norm_num⟩
private theorem exists_295 (hc : ¬16 ∣ 295) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=295 :=
  by exact ⟨2, by decide, 1, 1, 17, by norm_num⟩
private theorem exists_296 (hc : ¬16 ∣ 296) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=296 :=
  by exact ⟨2, by decide, 1, 12, 2, by norm_num⟩
private theorem exists_297 (hc : ¬16 ∣ 297) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=297 :=
  by exact ⟨2, by decide, 0, 2, 17, by norm_num⟩
private theorem exists_298 (hc : ¬16 ∣ 298) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=298 :=
  by exact ⟨2, by decide, 1, 7, 14, by norm_num⟩
private theorem exists_299 (hc : ¬16 ∣ 299) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=299 :=
  by exact ⟨10, by decide, 0, 1, 17, by norm_num⟩
private theorem exists_300 (hc : ¬16 ∣ 300) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=300 :=
  by exact ⟨2, by decide, 0, 10, 10, by norm_num⟩

private theorem block_151_175 (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 175) (h0 : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact exists_151 h0
  · exact exists_152 h0
  · exact exists_153 h0
  · exact exists_154 h0
  · exact exists_155 h0
  · exact exists_156 h0
  · exact exists_157 h0
  · exact exists_158 h0
  · exact exists_159 h0
  · exact exists_160 h0
  · exact exists_161 h0
  · exact exists_162 h0
  · exact exists_163 h0
  · exact exists_164 h0
  · exact exists_165 h0
  · exact exists_166 h0
  · exact exists_167 h0
  · exact exists_168 h0
  · exact exists_169 h0
  · exact exists_170 h0
  · exact exists_171 h0
  · exact exists_172 h0
  · exact exists_173 h0
  · exact exists_174 h0
  · exact exists_175 h0
private theorem block_176_200 (n : ℕ) (hlo : 176 ≤ n) (hhi : n ≤ 200) (h0 : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact exists_176 h0
  · exact exists_177 h0
  · exact exists_178 h0
  · exact exists_179 h0
  · exact exists_180 h0
  · exact exists_181 h0
  · exact exists_182 h0
  · exact exists_183 h0
  · exact exists_184 h0
  · exact exists_185 h0
  · exact exists_186 h0
  · exact exists_187 h0
  · exact exists_188 h0
  · exact exists_189 h0
  · exact exists_190 h0
  · exact exists_191 h0
  · exact exists_192 h0
  · exact exists_193 h0
  · exact exists_194 h0
  · exact exists_195 h0
  · exact exists_196 h0
  · exact exists_197 h0
  · exact exists_198 h0
  · exact exists_199 h0
  · exact exists_200 h0
private theorem block_201_225 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 225) (h0 : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact exists_201 h0
  · exact exists_202 h0
  · exact exists_203 h0
  · exact exists_204 h0
  · exact exists_205 h0
  · exact exists_206 h0
  · exact exists_207 h0
  · exact exists_208 h0
  · exact exists_209 h0
  · exact exists_210 h0
  · exact exists_211 h0
  · exact exists_212 h0
  · exact exists_213 h0
  · exact exists_214 h0
  · exact exists_215 h0
  · exact exists_216 h0
  · exact exists_217 h0
  · exact exists_218 h0
  · exact exists_219 h0
  · exact exists_220 h0
  · exact exists_221 h0
  · exact exists_222 h0
  · exact exists_223 h0
  · exact exists_224 h0
  · exact exists_225 h0
private theorem block_226_250 (n : ℕ) (hlo : 226 ≤ n) (hhi : n ≤ 250) (h0 : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact exists_226 h0
  · exact exists_227 h0
  · exact exists_228 h0
  · exact exists_229 h0
  · exact exists_230 h0
  · exact exists_231 h0
  · exact exists_232 h0
  · exact exists_233 h0
  · exact exists_234 h0
  · exact exists_235 h0
  · exact exists_236 h0
  · exact exists_237 h0
  · exact exists_238 h0
  · exact exists_239 h0
  · exact exists_240 h0
  · exact exists_241 h0
  · exact exists_242 h0
  · exact exists_243 h0
  · exact exists_244 h0
  · exact exists_245 h0
  · exact exists_246 h0
  · exact exists_247 h0
  · exact exists_248 h0
  · exact exists_249 h0
  · exact exists_250 h0
private theorem block_251_275 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 275) (h0 : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact exists_251 h0
  · exact exists_252 h0
  · exact exists_253 h0
  · exact exists_254 h0
  · exact exists_255 h0
  · exact exists_256 h0
  · exact exists_257 h0
  · exact exists_258 h0
  · exact exists_259 h0
  · exact exists_260 h0
  · exact exists_261 h0
  · exact exists_262 h0
  · exact exists_263 h0
  · exact exists_264 h0
  · exact exists_265 h0
  · exact exists_266 h0
  · exact exists_267 h0
  · exact exists_268 h0
  · exact exists_269 h0
  · exact exists_270 h0
  · exact exists_271 h0
  · exact exists_272 h0
  · exact exists_273 h0
  · exact exists_274 h0
  · exact exists_275 h0
private theorem block_276_300 (n : ℕ) (hlo : 276 ≤ n) (hhi : n ≤ 300) (h0 : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact exists_276 h0
  · exact exists_277 h0
  · exact exists_278 h0
  · exact exists_279 h0
  · exact exists_280 h0
  · exact exists_281 h0
  · exact exists_282 h0
  · exact exists_283 h0
  · exact exists_284 h0
  · exact exists_285 h0
  · exact exists_286 h0
  · exact exists_287 h0
  · exact exists_288 h0
  · exact exists_289 h0
  · exact exists_290 h0
  · exact exists_291 h0
  · exact exists_292 h0
  · exact exists_293 h0
  · exact exists_294 h0
  · exact exists_295 h0
  · exact exists_296 h0
  · exact exists_297 h0
  · exact exists_298 h0
  · exact exists_299 h0
  · exact exists_300 h0

private theorem of_range (n : ℕ) (hlo : 151 ≤ n) (hN : n ≤ 300) (h0 : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 176 with h176 | h176
  · exact block_151_175 n hlo (Nat.lt_succ_iff.mp h176) h0
  rcases Nat.lt_or_ge n 201 with h201 | h201
  · exact block_176_200 n h176 (Nat.lt_succ_iff.mp h201) h0
  rcases Nat.lt_or_ge n 226 with h226 | h226
  · exact block_201_225 n h201 (Nat.lt_succ_iff.mp h226) h0
  rcases Nat.lt_or_ge n 251 with h251 | h251
  · exact block_226_250 n h226 (Nat.lt_succ_iff.mp h251) h0
  rcases Nat.lt_or_ge n 276 with h276 | h276
  · exact block_251_275 n h251 (Nat.lt_succ_iff.mp h276) h0
  exact block_276_300 n h276 hN h0

def H1 : Prop := ∀ n : ℕ, 150 < n → n ≤ 300 → ¬16 ∣ n → ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n

def H2 : Prop := ∀ n : ℕ, 300 < n → ¬16 ∣ n → ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 151 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a282972_R1_H1_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a282972_R1_H1_R1_H2_R1
