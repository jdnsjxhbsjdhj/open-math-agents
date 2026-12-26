import OMAReductions.R_oeis_a397155_R2_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a397155.R2.H1.R1 at n = 271 (cases in [122, 271]). -/

namespace OMA.R_oeis_a397155_R2_H1_R1_H2_R1

private theorem exists_122 (ho : Odd 122) (h1 : 1 < 122) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 122 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_123 (ho : Odd 123) (h1 : 1 < 123) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 123 ^ 3 = 2 * q + r :=
  ⟨5, 1860857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (ho : Odd 124) (h1 : 1 < 124) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 124 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_125 (ho : Odd 125) (h1 : 1 < 125) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 125 ^ 3 = 2 * q + r :=
  ⟨41, 1953043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (ho : Odd 126) (h1 : 1 < 126) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 126 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_127 (ho : Odd 127) (h1 : 1 < 127) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 127 ^ 3 = 2 * q + r :=
  ⟨7, 2048369, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (ho : Odd 128) (h1 : 1 < 128) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 128 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_129 (ho : Odd 129) (h1 : 1 < 129) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 129 ^ 3 = 2 * q + r :=
  ⟨13, 2146663, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (ho : Odd 130) (h1 : 1 < 130) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 130 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_131 (ho : Odd 131) (h1 : 1 < 131) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 131 ^ 3 = 2 * q + r :=
  ⟨2, 2248087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (ho : Odd 132) (h1 : 1 < 132) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 132 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_133 (ho : Odd 133) (h1 : 1 < 133) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 133 ^ 3 = 2 * q + r :=
  ⟨3, 2352631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (ho : Odd 134) (h1 : 1 < 134) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 134 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_135 (ho : Odd 135) (h1 : 1 < 135) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 135 ^ 3 = 2 * q + r :=
  ⟨37, 2460301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (ho : Odd 136) (h1 : 1 < 136) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 136 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_137 (ho : Odd 137) (h1 : 1 < 137) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 137 ^ 3 = 2 * q + r :=
  ⟨23, 2571307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (ho : Odd 138) (h1 : 1 < 138) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 138 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_139 (ho : Odd 139) (h1 : 1 < 139) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 139 ^ 3 = 2 * q + r :=
  ⟨19, 2685581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (ho : Odd 140) (h1 : 1 < 140) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 140 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_141 (ho : Odd 141) (h1 : 1 < 141) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 141 ^ 3 = 2 * q + r :=
  ⟨17, 2803187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (ho : Odd 142) (h1 : 1 < 142) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 142 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_143 (ho : Odd 143) (h1 : 1 < 143) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 143 ^ 3 = 2 * q + r :=
  ⟨89, 2924029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (ho : Odd 144) (h1 : 1 < 144) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 144 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_145 (ho : Odd 145) (h1 : 1 < 145) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 145 ^ 3 = 2 * q + r :=
  ⟨7, 3048611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (ho : Odd 146) (h1 : 1 < 146) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 146 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_147 (ho : Odd 147) (h1 : 1 < 147) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 147 ^ 3 = 2 * q + r :=
  ⟨2, 3176519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (ho : Odd 148) (h1 : 1 < 148) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 148 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_149 (ho : Odd 149) (h1 : 1 < 149) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 149 ^ 3 = 2 * q + r :=
  ⟨5, 3307939, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (ho : Odd 150) (h1 : 1 < 150) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 150 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_151 (ho : Odd 151) (h1 : 1 < 151) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 151 ^ 3 = 2 * q + r :=
  ⟨19, 3442913, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (ho : Odd 152) (h1 : 1 < 152) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 152 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_153 (ho : Odd 153) (h1 : 1 < 153) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 153 ^ 3 = 2 * q + r :=
  ⟨13, 3581551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 (ho : Odd 154) (h1 : 1 < 154) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 154 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_155 (ho : Odd 155) (h1 : 1 < 155) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 155 ^ 3 = 2 * q + r :=
  ⟨2, 3723871, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 (ho : Odd 156) (h1 : 1 < 156) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 156 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_157 (ho : Odd 157) (h1 : 1 < 157) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 157 ^ 3 = 2 * q + r :=
  ⟨43, 3869807, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (ho : Odd 158) (h1 : 1 < 158) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 158 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_159 (ho : Odd 159) (h1 : 1 < 159) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 159 ^ 3 = 2 * q + r :=
  ⟨11, 4019657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_160 (ho : Odd 160) (h1 : 1 < 160) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 160 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_161 (ho : Odd 161) (h1 : 1 < 161) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 161 ^ 3 = 2 * q + r :=
  ⟨2, 4173277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 (ho : Odd 162) (h1 : 1 < 162) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 162 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_163 (ho : Odd 163) (h1 : 1 < 163) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 163 ^ 3 = 2 * q + r :=
  ⟨37, 4330673, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (ho : Odd 164) (h1 : 1 < 164) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 164 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_165 (ho : Odd 165) (h1 : 1 < 165) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 165 ^ 3 = 2 * q + r :=
  ⟨19, 4492087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_166 (ho : Odd 166) (h1 : 1 < 166) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 166 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_167 (ho : Odd 167) (h1 : 1 < 167) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 167 ^ 3 = 2 * q + r :=
  ⟨5, 4657453, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (ho : Odd 168) (h1 : 1 < 168) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 168 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_169 (ho : Odd 169) (h1 : 1 < 169) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 169 ^ 3 = 2 * q + r :=
  ⟨19, 4826771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_170 (ho : Odd 170) (h1 : 1 < 170) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 170 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_171 (ho : Odd 171) (h1 : 1 < 171) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 171 ^ 3 = 2 * q + r :=
  ⟨5, 5000201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 (ho : Odd 172) (h1 : 1 < 172) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 172 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_173 (ho : Odd 173) (h1 : 1 < 173) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 173 ^ 3 = 2 * q + r :=
  ⟨29, 5177659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (ho : Odd 174) (h1 : 1 < 174) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 174 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_175 (ho : Odd 175) (h1 : 1 < 175) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 175 ^ 3 = 2 * q + r :=
  ⟨79, 5359217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_176 (ho : Odd 176) (h1 : 1 < 176) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 176 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_177 (ho : Odd 177) (h1 : 1 < 177) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 177 ^ 3 = 2 * q + r :=
  ⟨2, 5545229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_178 (ho : Odd 178) (h1 : 1 < 178) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 178 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_179 (ho : Odd 179) (h1 : 1 < 179) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 179 ^ 3 = 2 * q + r :=
  ⟨59, 5735221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (ho : Odd 180) (h1 : 1 < 180) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 180 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_181 (ho : Odd 181) (h1 : 1 < 181) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 181 ^ 3 = 2 * q + r :=
  ⟨37, 5929667, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 (ho : Odd 182) (h1 : 1 < 182) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 182 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_183 (ho : Odd 183) (h1 : 1 < 183) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 183 ^ 3 = 2 * q + r :=
  ⟨5, 6128477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_184 (ho : Odd 184) (h1 : 1 < 184) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 184 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_185 (ho : Odd 185) (h1 : 1 < 185) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 185 ^ 3 = 2 * q + r :=
  ⟨11, 6331603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_186 (ho : Odd 186) (h1 : 1 < 186) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 186 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_187 (ho : Odd 187) (h1 : 1 < 187) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 187 ^ 3 = 2 * q + r :=
  ⟨13, 6539177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_188 (ho : Odd 188) (h1 : 1 < 188) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 188 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_189 (ho : Odd 189) (h1 : 1 < 189) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 189 ^ 3 = 2 * q + r :=
  ⟨13, 6751243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_190 (ho : Odd 190) (h1 : 1 < 190) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 190 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_191 (ho : Odd 191) (h1 : 1 < 191) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 191 ^ 3 = 2 * q + r :=
  ⟨5, 6967861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (ho : Odd 192) (h1 : 1 < 192) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 192 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_193 (ho : Odd 193) (h1 : 1 < 193) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 193 ^ 3 = 2 * q + r :=
  ⟨157, 7188743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (ho : Odd 194) (h1 : 1 < 194) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 194 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_195 (ho : Odd 195) (h1 : 1 < 195) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 195 ^ 3 = 2 * q + r :=
  ⟨11, 7414853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_196 (ho : Odd 196) (h1 : 1 < 196) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 196 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_197 (ho : Odd 197) (h1 : 1 < 197) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 197 ^ 3 = 2 * q + r :=
  ⟨23, 7645327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 (ho : Odd 198) (h1 : 1 < 198) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 198 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_199 (ho : Odd 199) (h1 : 1 < 199) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 199 ^ 3 = 2 * q + r :=
  ⟨79, 7880441, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 (ho : Odd 200) (h1 : 1 < 200) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 200 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_201 (ho : Odd 201) (h1 : 1 < 201) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 201 ^ 3 = 2 * q + r :=
  ⟨2, 8120597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_202 (ho : Odd 202) (h1 : 1 < 202) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 202 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_203 (ho : Odd 203) (h1 : 1 < 203) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 203 ^ 3 = 2 * q + r :=
  ⟨3, 8365421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_204 (ho : Odd 204) (h1 : 1 < 204) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 204 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_205 (ho : Odd 205) (h1 : 1 < 205) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 205 ^ 3 = 2 * q + r :=
  ⟨13, 8615099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_206 (ho : Odd 206) (h1 : 1 < 206) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 206 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_207 (ho : Odd 207) (h1 : 1 < 207) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 207 ^ 3 = 2 * q + r :=
  ⟨13, 8869717, by norm_num, by norm_num, by norm_num⟩
private theorem exists_208 (ho : Odd 208) (h1 : 1 < 208) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 208 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_209 (ho : Odd 209) (h1 : 1 < 209) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 209 ^ 3 = 2 * q + r :=
  ⟨89, 9129151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_210 (ho : Odd 210) (h1 : 1 < 210) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 210 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_211 (ho : Odd 211) (h1 : 1 < 211) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 211 ^ 3 = 2 * q + r :=
  ⟨127, 9393677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 (ho : Odd 212) (h1 : 1 < 212) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 212 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_213 (ho : Odd 213) (h1 : 1 < 213) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 213 ^ 3 = 2 * q + r :=
  ⟨5, 9663587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_214 (ho : Odd 214) (h1 : 1 < 214) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 214 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_215 (ho : Odd 215) (h1 : 1 < 215) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 215 ^ 3 = 2 * q + r :=
  ⟨47, 9938281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_216 (ho : Odd 216) (h1 : 1 < 216) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 216 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_217 (ho : Odd 217) (h1 : 1 < 217) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 217 ^ 3 = 2 * q + r :=
  ⟨37, 10218239, by norm_num, by norm_num, by norm_num⟩
private theorem exists_218 (ho : Odd 218) (h1 : 1 < 218) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 218 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_219 (ho : Odd 219) (h1 : 1 < 219) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 219 ^ 3 = 2 * q + r :=
  ⟨23, 10503413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_220 (ho : Odd 220) (h1 : 1 < 220) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 220 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_221 (ho : Odd 221) (h1 : 1 < 221) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 221 ^ 3 = 2 * q + r :=
  ⟨5, 10793851, by norm_num, by norm_num, by norm_num⟩
private theorem exists_222 (ho : Odd 222) (h1 : 1 < 222) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 222 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_223 (ho : Odd 223) (h1 : 1 < 223) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 223 ^ 3 = 2 * q + r :=
  ⟨7, 11089553, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 (ho : Odd 224) (h1 : 1 < 224) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 224 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_225 (ho : Odd 225) (h1 : 1 < 225) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 225 ^ 3 = 2 * q + r :=
  ⟨37, 11390551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_226 (ho : Odd 226) (h1 : 1 < 226) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 226 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_227 (ho : Odd 227) (h1 : 1 < 227) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 227 ^ 3 = 2 * q + r :=
  ⟨2, 11697079, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 (ho : Odd 228) (h1 : 1 < 228) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 228 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_229 (ho : Odd 229) (h1 : 1 < 229) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 229 ^ 3 = 2 * q + r :=
  ⟨13, 12008963, by norm_num, by norm_num, by norm_num⟩
private theorem exists_230 (ho : Odd 230) (h1 : 1 < 230) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 230 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_231 (ho : Odd 231) (h1 : 1 < 231) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 231 ^ 3 = 2 * q + r :=
  ⟨31, 12326329, by norm_num, by norm_num, by norm_num⟩
private theorem exists_232 (ho : Odd 232) (h1 : 1 < 232) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 232 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_233 (ho : Odd 233) (h1 : 1 < 233) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 233 ^ 3 = 2 * q + r :=
  ⟨23, 12649291, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 (ho : Odd 234) (h1 : 1 < 234) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 234 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_235 (ho : Odd 235) (h1 : 1 < 235) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 235 ^ 3 = 2 * q + r :=
  ⟨3, 12977869, by norm_num, by norm_num, by norm_num⟩
private theorem exists_236 (ho : Odd 236) (h1 : 1 < 236) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 236 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_237 (ho : Odd 237) (h1 : 1 < 237) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 237 ^ 3 = 2 * q + r :=
  ⟨5, 13312043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_238 (ho : Odd 238) (h1 : 1 < 238) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 238 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_239 (ho : Odd 239) (h1 : 1 < 239) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 239 ^ 3 = 2 * q + r :=
  ⟨5, 13651909, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 (ho : Odd 240) (h1 : 1 < 240) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 240 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_241 (ho : Odd 241) (h1 : 1 < 241) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 241 ^ 3 = 2 * q + r :=
  ⟨19, 13997483, by norm_num, by norm_num, by norm_num⟩
private theorem exists_242 (ho : Odd 242) (h1 : 1 < 242) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 242 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_243 (ho : Odd 243) (h1 : 1 < 243) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 243 ^ 3 = 2 * q + r :=
  ⟨47, 14348813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_244 (ho : Odd 244) (h1 : 1 < 244) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 244 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_245 (ho : Odd 245) (h1 : 1 < 245) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 245 ^ 3 = 2 * q + r :=
  ⟨3, 14706119, by norm_num, by norm_num, by norm_num⟩
private theorem exists_246 (ho : Odd 246) (h1 : 1 < 246) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 246 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_247 (ho : Odd 247) (h1 : 1 < 247) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 247 ^ 3 = 2 * q + r :=
  ⟨37, 15069149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_248 (ho : Odd 248) (h1 : 1 < 248) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 248 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_249 (ho : Odd 249) (h1 : 1 < 249) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 249 ^ 3 = 2 * q + r :=
  ⟨31, 15438187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_250 (ho : Odd 250) (h1 : 1 < 250) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 250 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_251 (ho : Odd 251) (h1 : 1 < 251) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 251 ^ 3 = 2 * q + r :=
  ⟨5, 15813241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 (ho : Odd 252) (h1 : 1 < 252) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 252 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_253 (ho : Odd 253) (h1 : 1 < 253) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 253 ^ 3 = 2 * q + r :=
  ⟨7, 16194263, by norm_num, by norm_num, by norm_num⟩
private theorem exists_254 (ho : Odd 254) (h1 : 1 < 254) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 254 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_255 (ho : Odd 255) (h1 : 1 < 255) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 255 ^ 3 = 2 * q + r :=
  ⟨2, 16581371, by norm_num, by norm_num, by norm_num⟩
private theorem exists_256 (ho : Odd 256) (h1 : 1 < 256) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 256 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_257 (ho : Odd 257) (h1 : 1 < 257) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 257 ^ 3 = 2 * q + r :=
  ⟨2, 16974589, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 (ho : Odd 258) (h1 : 1 < 258) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 258 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_259 (ho : Odd 259) (h1 : 1 < 259) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 259 ^ 3 = 2 * q + r :=
  ⟨13, 17373953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_260 (ho : Odd 260) (h1 : 1 < 260) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 260 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_261 (ho : Odd 261) (h1 : 1 < 261) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 261 ^ 3 = 2 * q + r :=
  ⟨2, 17779577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_262 (ho : Odd 262) (h1 : 1 < 262) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 262 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_263 (ho : Odd 263) (h1 : 1 < 263) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 263 ^ 3 = 2 * q + r :=
  ⟨2, 18191443, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 (ho : Odd 264) (h1 : 1 < 264) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 264 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_265 (ho : Odd 265) (h1 : 1 < 265) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 265 ^ 3 = 2 * q + r :=
  ⟨37, 18609551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_266 (ho : Odd 266) (h1 : 1 < 266) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 266 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_267 (ho : Odd 267) (h1 : 1 < 267) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 267 ^ 3 = 2 * q + r :=
  ⟨5, 19034153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_268 (ho : Odd 268) (h1 : 1 < 268) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 268 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_269 (ho : Odd 269) (h1 : 1 < 269) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 269 ^ 3 = 2 * q + r :=
  ⟨71, 19464967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 (ho : Odd 270) (h1 : 1 < 270) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 270 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_271 (ho : Odd 271) (h1 : 1 < 271) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 271 ^ 3 = 2 * q + r :=
  ⟨97, 19902317, by norm_num, by norm_num, by norm_num⟩

private theorem block_122_146 (n : ℕ) (hlo : 122 ≤ n) (hhi : n ≤ 146) (h0 : Odd n) (h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_122 h0 h1
  · exact exists_123 h0 h1
  · exact exists_124 h0 h1
  · exact exists_125 h0 h1
  · exact exists_126 h0 h1
  · exact exists_127 h0 h1
  · exact exists_128 h0 h1
  · exact exists_129 h0 h1
  · exact exists_130 h0 h1
  · exact exists_131 h0 h1
  · exact exists_132 h0 h1
  · exact exists_133 h0 h1
  · exact exists_134 h0 h1
  · exact exists_135 h0 h1
  · exact exists_136 h0 h1
  · exact exists_137 h0 h1
  · exact exists_138 h0 h1
  · exact exists_139 h0 h1
  · exact exists_140 h0 h1
  · exact exists_141 h0 h1
  · exact exists_142 h0 h1
  · exact exists_143 h0 h1
  · exact exists_144 h0 h1
  · exact exists_145 h0 h1
  · exact exists_146 h0 h1
private theorem block_147_171 (n : ℕ) (hlo : 147 ≤ n) (hhi : n ≤ 171) (h0 : Odd n) (h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_147 h0 h1
  · exact exists_148 h0 h1
  · exact exists_149 h0 h1
  · exact exists_150 h0 h1
  · exact exists_151 h0 h1
  · exact exists_152 h0 h1
  · exact exists_153 h0 h1
  · exact exists_154 h0 h1
  · exact exists_155 h0 h1
  · exact exists_156 h0 h1
  · exact exists_157 h0 h1
  · exact exists_158 h0 h1
  · exact exists_159 h0 h1
  · exact exists_160 h0 h1
  · exact exists_161 h0 h1
  · exact exists_162 h0 h1
  · exact exists_163 h0 h1
  · exact exists_164 h0 h1
  · exact exists_165 h0 h1
  · exact exists_166 h0 h1
  · exact exists_167 h0 h1
  · exact exists_168 h0 h1
  · exact exists_169 h0 h1
  · exact exists_170 h0 h1
  · exact exists_171 h0 h1
private theorem block_172_196 (n : ℕ) (hlo : 172 ≤ n) (hhi : n ≤ 196) (h0 : Odd n) (h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_172 h0 h1
  · exact exists_173 h0 h1
  · exact exists_174 h0 h1
  · exact exists_175 h0 h1
  · exact exists_176 h0 h1
  · exact exists_177 h0 h1
  · exact exists_178 h0 h1
  · exact exists_179 h0 h1
  · exact exists_180 h0 h1
  · exact exists_181 h0 h1
  · exact exists_182 h0 h1
  · exact exists_183 h0 h1
  · exact exists_184 h0 h1
  · exact exists_185 h0 h1
  · exact exists_186 h0 h1
  · exact exists_187 h0 h1
  · exact exists_188 h0 h1
  · exact exists_189 h0 h1
  · exact exists_190 h0 h1
  · exact exists_191 h0 h1
  · exact exists_192 h0 h1
  · exact exists_193 h0 h1
  · exact exists_194 h0 h1
  · exact exists_195 h0 h1
  · exact exists_196 h0 h1
private theorem block_197_221 (n : ℕ) (hlo : 197 ≤ n) (hhi : n ≤ 221) (h0 : Odd n) (h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_197 h0 h1
  · exact exists_198 h0 h1
  · exact exists_199 h0 h1
  · exact exists_200 h0 h1
  · exact exists_201 h0 h1
  · exact exists_202 h0 h1
  · exact exists_203 h0 h1
  · exact exists_204 h0 h1
  · exact exists_205 h0 h1
  · exact exists_206 h0 h1
  · exact exists_207 h0 h1
  · exact exists_208 h0 h1
  · exact exists_209 h0 h1
  · exact exists_210 h0 h1
  · exact exists_211 h0 h1
  · exact exists_212 h0 h1
  · exact exists_213 h0 h1
  · exact exists_214 h0 h1
  · exact exists_215 h0 h1
  · exact exists_216 h0 h1
  · exact exists_217 h0 h1
  · exact exists_218 h0 h1
  · exact exists_219 h0 h1
  · exact exists_220 h0 h1
  · exact exists_221 h0 h1
private theorem block_222_246 (n : ℕ) (hlo : 222 ≤ n) (hhi : n ≤ 246) (h0 : Odd n) (h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_222 h0 h1
  · exact exists_223 h0 h1
  · exact exists_224 h0 h1
  · exact exists_225 h0 h1
  · exact exists_226 h0 h1
  · exact exists_227 h0 h1
  · exact exists_228 h0 h1
  · exact exists_229 h0 h1
  · exact exists_230 h0 h1
  · exact exists_231 h0 h1
  · exact exists_232 h0 h1
  · exact exists_233 h0 h1
  · exact exists_234 h0 h1
  · exact exists_235 h0 h1
  · exact exists_236 h0 h1
  · exact exists_237 h0 h1
  · exact exists_238 h0 h1
  · exact exists_239 h0 h1
  · exact exists_240 h0 h1
  · exact exists_241 h0 h1
  · exact exists_242 h0 h1
  · exact exists_243 h0 h1
  · exact exists_244 h0 h1
  · exact exists_245 h0 h1
  · exact exists_246 h0 h1
private theorem block_247_271 (n : ℕ) (hlo : 247 ≤ n) (hhi : n ≤ 271) (h0 : Odd n) (h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_247 h0 h1
  · exact exists_248 h0 h1
  · exact exists_249 h0 h1
  · exact exists_250 h0 h1
  · exact exists_251 h0 h1
  · exact exists_252 h0 h1
  · exact exists_253 h0 h1
  · exact exists_254 h0 h1
  · exact exists_255 h0 h1
  · exact exists_256 h0 h1
  · exact exists_257 h0 h1
  · exact exists_258 h0 h1
  · exact exists_259 h0 h1
  · exact exists_260 h0 h1
  · exact exists_261 h0 h1
  · exact exists_262 h0 h1
  · exact exists_263 h0 h1
  · exact exists_264 h0 h1
  · exact exists_265 h0 h1
  · exact exists_266 h0 h1
  · exact exists_267 h0 h1
  · exact exists_268 h0 h1
  · exact exists_269 h0 h1
  · exact exists_270 h0 h1
  · exact exists_271 h0 h1

private theorem of_range (n : ℕ) (hlo : 122 ≤ n) (hN : n ≤ 271) (h0 : Odd n) (h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  rcases Nat.lt_or_ge n 147 with h147 | h147
  · exact block_122_146 n hlo (Nat.lt_succ_iff.mp h147) h0 h1
  rcases Nat.lt_or_ge n 172 with h172 | h172
  · exact block_147_171 n h147 (Nat.lt_succ_iff.mp h172) h0 h1
  rcases Nat.lt_or_ge n 197 with h197 | h197
  · exact block_172_196 n h172 (Nat.lt_succ_iff.mp h197) h0 h1
  rcases Nat.lt_or_ge n 222 with h222 | h222
  · exact block_197_221 n h197 (Nat.lt_succ_iff.mp h222) h0 h1
  rcases Nat.lt_or_ge n 247 with h247 | h247
  · exact block_222_246 n h222 (Nat.lt_succ_iff.mp h247) h0 h1
  exact block_247_271 n h247 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 121 < n → n ≤ 271 → Odd n → 1 < n → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r

def H2 : Prop := ∀ n : ℕ, 271 < n → Odd n → 1 < n → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 122 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a397155_R2_H1_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 271
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a397155_R2_H1_R1_H2_R1
