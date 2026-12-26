import OMAReductions.R_oeis_a387947_R3_H3_R1
import Mathlib

/-! Threshold split for H2 of oeis-a387947.R3.H3.R1 at n = 310 (cases in [161, 310]). -/

namespace OMA.R_oeis_a387947_R3_H3_R1_H2_R1

private theorem exists_161 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 161 then 8 else 16)*161 ∧ 161 ∣ a*(b+a) :=
  ⟨1, 321, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_162 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 162 then 8 else 16)*162 ∧ 162 ∣ a*(b+a) :=
  ⟨3, 105, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_163 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 163 then 8 else 16)*163 ∧ 163 ∣ a*(b+a) :=
  ⟨3, 323, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_164 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 164 then 8 else 16)*164 ∧ 164 ∣ a*(b+a) :=
  ⟨2, 326, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_165 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 165 then 8 else 16)*165 ∧ 165 ∣ a*(b+a) :=
  ⟨9, 156, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_166 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 166 then 8 else 16)*166 ∧ 166 ∣ a*(b+a) :=
  ⟨2, 911, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_167 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 167 then 8 else 16)*167 ∧ 167 ∣ a*(b+a) :=
  ⟨3, 498, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_168 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 168 then 8 else 16)*168 ∧ 168 ∣ a*(b+a) :=
  ⟨6, 78, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_169 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 169 then 8 else 16)*169 ∧ 169 ∣ a*(b+a) :=
  ⟨3, 504, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_170 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 170 then 8 else 16)*170 ∧ 170 ∣ a*(b+a) :=
  ⟨4, 81, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_171 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 171 then 8 else 16)*171 ∧ 171 ∣ a*(b+a) :=
  ⟨3, 168, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_172 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 172 then 8 else 16)*172 ∧ 172 ∣ a*(b+a) :=
  ⟨2, 686, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_173 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 173 then 8 else 16)*173 ∧ 173 ∣ a*(b+a) :=
  ⟨8, 338, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_174 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 174 then 8 else 16)*174 ∧ 174 ∣ a*(b+a) :=
  ⟨3, 113, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_175 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 175 then 8 else 16)*175 ∧ 175 ∣ a*(b+a) :=
  ⟨1, 174, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_176 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 176 then 8 else 16)*176 ∧ 176 ∣ a*(b+a) :=
  ⟨2, 86, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_177 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 177 then 8 else 16)*177 ∧ 177 ∣ a*(b+a) :=
  ⟨3, 233, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_178 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 178 then 8 else 16)*178 ∧ 178 ∣ a*(b+a) :=
  ⟨1, 711, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_179 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 179 then 8 else 16)*179 ∧ 179 ∣ a*(b+a) :=
  ⟨6, 531, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_180 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 180 then 8 else 16)*180 ∧ 180 ∣ a*(b+a) :=
  ⟨6, 174, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_181 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 181 then 8 else 16)*181 ∧ 181 ∣ a*(b+a) :=
  ⟨2, 179, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_182 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 182 then 8 else 16)*182 ∧ 182 ∣ a*(b+a) :=
  ⟨5, 359, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_183 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 183 then 8 else 16)*183 ∧ 183 ∣ a*(b+a) :=
  ⟨3, 119, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_184 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 184 then 8 else 16)*184 ∧ 184 ∣ a*(b+a) :=
  ⟨4, 1146, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_185 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 185 then 8 else 16)*185 ∧ 185 ∣ a*(b+a) :=
  ⟨1, 369, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_186 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 186 then 8 else 16)*186 ∧ 186 ∣ a*(b+a) :=
  ⟨3, 183, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_187 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 187 then 8 else 16)*187 ∧ 187 ∣ a*(b+a) :=
  ⟨3, 558, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_188 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 188 then 8 else 16)*188 ∧ 188 ∣ a*(b+a) :=
  ⟨3, 749, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_189 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 189 then 8 else 16)*189 ∧ 189 ∣ a*(b+a) :=
  ⟨6, 309, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_190 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 190 then 8 else 16)*190 ∧ 190 ∣ a*(b+a) :=
  ⟨1, 189, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_191 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 191 then 8 else 16)*191 ∧ 191 ∣ a*(b+a) :=
  ⟨2, 380, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_192 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 192 then 8 else 16)*192 ∧ 192 ∣ a*(b+a) :=
  ⟨3, 125, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_193 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 193 then 8 else 16)*193 ∧ 193 ∣ a*(b+a) :=
  ⟨7, 186, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_194 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 194 then 8 else 16)*194 ∧ 194 ∣ a*(b+a) :=
  ⟨2, 95, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_195 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 195 then 8 else 16)*195 ∧ 195 ∣ a*(b+a) :=
  ⟨9, 56, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_196 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 196 then 8 else 16)*196 ∧ 196 ∣ a*(b+a) :=
  ⟨1, 783, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_197 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 197 then 8 else 16)*197 ∧ 197 ∣ a*(b+a) :=
  ⟨3, 194, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_198 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 198 then 8 else 16)*198 ∧ 198 ∣ a*(b+a) :=
  ⟨3, 63, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_199 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 199 then 8 else 16)*199 ∧ 199 ∣ a*(b+a) :=
  ⟨1, 198, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_200 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 200 then 8 else 16)*200 ∧ 200 ∣ a*(b+a) :=
  ⟨1, 999, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_201 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 201 then 8 else 16)*201 ∧ 201 ∣ a*(b+a) :=
  ⟨3, 198, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_202 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 202 then 8 else 16)*202 ∧ 202 ∣ a*(b+a) :=
  ⟨2, 200, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_203 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 203 then 8 else 16)*203 ∧ 203 ∣ a*(b+a) :=
  ⟨7, 51, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_204 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 204 then 8 else 16)*204 ∧ 204 ∣ a*(b+a) :=
  ⟨3, 405, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_205 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 205 then 8 else 16)*205 ∧ 205 ∣ a*(b+a) :=
  ⟨5, 200, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_206 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 206 then 8 else 16)*206 ∧ 206 ∣ a*(b+a) :=
  ⟨1, 411, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_207 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 207 then 8 else 16)*207 ∧ 207 ∣ a*(b+a) :=
  ⟨3, 135, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_208 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 208 then 8 else 16)*208 ∧ 208 ∣ a*(b+a) :=
  ⟨1, 831, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_209 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 209 then 8 else 16)*209 ∧ 209 ∣ a*(b+a) :=
  ⟨8, 410, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_210 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 210 then 8 else 16)*210 ∧ 210 ∣ a*(b+a) :=
  ⟨6, 29, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_211 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 211 then 8 else 16)*211 ∧ 211 ∣ a*(b+a) :=
  ⟨9, 413, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_212 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 212 then 8 else 16)*212 ∧ 212 ∣ a*(b+a) :=
  ⟨2, 740, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_213 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 213 then 8 else 16)*213 ∧ 213 ∣ a*(b+a) :=
  ⟨3, 68, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_214 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 214 then 8 else 16)*214 ∧ 214 ∣ a*(b+a) :=
  ⟨3, 639, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_215 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 215 then 8 else 16)*215 ∧ 215 ∣ a*(b+a) :=
  ⟨1, 429, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_216 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 216 then 8 else 16)*216 ∧ 216 ∣ a*(b+a) :=
  ⟨3, 69, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_217 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 217 then 8 else 16)*217 ∧ 217 ∣ a*(b+a) :=
  ⟨2, 215, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_218 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 218 then 8 else 16)*218 ∧ 218 ∣ a*(b+a) :=
  ⟨2, 761, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_219 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 219 then 8 else 16)*219 ∧ 219 ∣ a*(b+a) :=
  ⟨3, 800, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_220 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 220 then 8 else 16)*220 ∧ 220 ∣ a*(b+a) :=
  ⟨1, 219, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_221 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 221 then 8 else 16)*221 ∧ 221 ∣ a*(b+a) :=
  ⟨1, 441, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_222 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 222 then 8 else 16)*222 ∧ 222 ∣ a*(b+a) :=
  ⟨3, 293, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_223 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 223 then 8 else 16)*223 ∧ 223 ∣ a*(b+a) :=
  ⟨7, 216, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_224 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 224 then 8 else 16)*224 ∧ 224 ∣ a*(b+a) :=
  ⟨1, 1119, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_225 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 225 then 8 else 16)*225 ∧ 225 ∣ a*(b+a) :=
  ⟨6, 69, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_226 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 226 then 8 else 16)*226 ∧ 226 ∣ a*(b+a) :=
  ⟨1, 1581, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_227 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 227 then 8 else 16)*227 ∧ 227 ∣ a*(b+a) :=
  ⟨1, 453, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_228 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 228 then 8 else 16)*228 ∧ 228 ∣ a*(b+a) :=
  ⟨3, 453, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_229 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 229 then 8 else 16)*229 ∧ 229 ∣ a*(b+a) :=
  ⟨1, 228, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_230 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 230 then 8 else 16)*230 ∧ 230 ∣ a*(b+a) :=
  ⟨4, 111, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_231 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 231 then 8 else 16)*231 ∧ 231 ∣ a*(b+a) :=
  ⟨9, 68, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_232 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 232 then 8 else 16)*232 ∧ 232 ∣ a*(b+a) :=
  ⟨1, 231, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_233 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 233 then 8 else 16)*233 ∧ 233 ∣ a*(b+a) :=
  ⟨2, 464, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_234 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 234 then 8 else 16)*234 ∧ 234 ∣ a*(b+a) :=
  ⟨3, 75, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_235 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 235 then 8 else 16)*235 ∧ 235 ∣ a*(b+a) :=
  ⟨4, 231, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_236 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 236 then 8 else 16)*236 ∧ 236 ∣ a*(b+a) :=
  ⟨2, 116, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_237 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 237 then 8 else 16)*237 ∧ 237 ∣ a*(b+a) :=
  ⟨6, 231, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_238 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 238 then 8 else 16)*238 ∧ 238 ∣ a*(b+a) :=
  ⟨5, 233, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_239 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 239 then 8 else 16)*239 ∧ 239 ∣ a*(b+a) :=
  ⟨5, 473, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_240 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 240 then 8 else 16)*240 ∧ 240 ∣ a*(b+a) :=
  ⟨6, 74, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_241 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 241 then 8 else 16)*241 ∧ 241 ∣ a*(b+a) :=
  ⟨2, 239, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_242 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 242 then 8 else 16)*242 ∧ 242 ∣ a*(b+a) :=
  ⟨1, 483, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_243 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 243 then 8 else 16)*243 ∧ 243 ∣ a*(b+a) :=
  ⟨3, 645, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_244 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 244 then 8 else 16)*244 ∧ 244 ∣ a*(b+a) :=
  ⟨1, 243, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_245 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 245 then 8 else 16)*245 ∧ 245 ∣ a*(b+a) :=
  ⟨5, 44, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_246 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 246 then 8 else 16)*246 ∧ 246 ∣ a*(b+a) :=
  ⟨3, 243, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_247 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 247 then 8 else 16)*247 ∧ 247 ∣ a*(b+a) :=
  ⟨2, 245, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_248 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 248 then 8 else 16)*248 ∧ 248 ∣ a*(b+a) :=
  ⟨2, 866, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_249 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 249 then 8 else 16)*249 ∧ 249 ∣ a*(b+a) :=
  ⟨6, 326, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_250 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 250 then 8 else 16)*250 ∧ 250 ∣ a*(b+a) :=
  ⟨1, 249, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_251 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 251 then 8 else 16)*251 ∧ 251 ∣ a*(b+a) :=
  ⟨4, 498, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_252 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 252 then 8 else 16)*252 ∧ 252 ∣ a*(b+a) :=
  ⟨6, 36, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_253 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 253 then 8 else 16)*253 ∧ 253 ∣ a*(b+a) :=
  ⟨8, 245, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_254 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 254 then 8 else 16)*254 ∧ 254 ∣ a*(b+a) :=
  ⟨1, 1269, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_255 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 255 then 8 else 16)*255 ∧ 255 ∣ a*(b+a) :=
  ⟨6, 249, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_256 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 256 then 8 else 16)*256 ∧ 256 ∣ a*(b+a) :=
  ⟨3, 509, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_257 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 257 then 8 else 16)*257 ∧ 257 ∣ a*(b+a) :=
  ⟨3, 254, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_258 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 258 then 8 else 16)*258 ∧ 258 ∣ a*(b+a) :=
  ⟨3, 83, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_259 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 259 then 8 else 16)*259 ∧ 259 ∣ a*(b+a) :=
  ⟨6, 771, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_260 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 260 then 8 else 16)*260 ∧ 260 ∣ a*(b+a) :=
  ⟨4, 321, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_261 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 261 then 8 else 16)*261 ∧ 261 ∣ a*(b+a) :=
  ⟨3, 519, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_262 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 262 then 8 else 16)*262 ∧ 262 ∣ a*(b+a) :=
  ⟨2, 1439, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_263 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 263 then 8 else 16)*263 ∧ 263 ∣ a*(b+a) :=
  ⟨15, 774, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_264 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 264 then 8 else 16)*264 ∧ 264 ∣ a*(b+a) :=
  ⟨3, 173, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_265 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 265 then 8 else 16)*265 ∧ 265 ∣ a*(b+a) :=
  ⟨5, 260, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_266 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 266 then 8 else 16)*266 ∧ 266 ∣ a*(b+a) :=
  ⟨1, 1329, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_267 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 267 then 8 else 16)*267 ∧ 267 ∣ a*(b+a) :=
  ⟨3, 798, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_268 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 268 then 8 else 16)*268 ∧ 268 ∣ a*(b+a) :=
  ⟨4, 1068, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_269 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 269 then 8 else 16)*269 ∧ 269 ∣ a*(b+a) :=
  ⟨3, 804, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_270 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 270 then 8 else 16)*270 ∧ 270 ∣ a*(b+a) :=
  ⟨6, 39, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_271 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 271 then 8 else 16)*271 ∧ 271 ∣ a*(b+a) :=
  ⟨10, 261, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_272 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 272 then 8 else 16)*272 ∧ 272 ∣ a*(b+a) :=
  ⟨1, 543, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_273 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 273 then 8 else 16)*273 ∧ 273 ∣ a*(b+a) :=
  ⟨9, 173, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_274 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 274 then 8 else 16)*274 ∧ 274 ∣ a*(b+a) :=
  ⟨2, 1505, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_275 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 275 then 8 else 16)*275 ∧ 275 ∣ a*(b+a) :=
  ⟨4, 546, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_276 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 276 then 8 else 16)*276 ∧ 276 ∣ a*(b+a) :=
  ⟨3, 89, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_277 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 277 then 8 else 16)*277 ∧ 277 ∣ a*(b+a) :=
  ⟨3, 828, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_278 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 278 then 8 else 16)*278 ∧ 278 ∣ a*(b+a) :=
  ⟨2, 554, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_279 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 279 then 8 else 16)*279 ∧ 279 ∣ a*(b+a) :=
  ⟨3, 90, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_280 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 280 then 8 else 16)*280 ∧ 280 ∣ a*(b+a) :=
  ⟨1, 1119, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_281 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 281 then 8 else 16)*281 ∧ 281 ∣ a*(b+a) :=
  ⟨3, 278, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_282 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 282 then 8 else 16)*282 ∧ 282 ∣ a*(b+a) :=
  ⟨3, 749, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_283 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 283 then 8 else 16)*283 ∧ 283 ∣ a*(b+a) :=
  ⟨2, 281, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_284 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 284 then 8 else 16)*284 ∧ 284 ∣ a*(b+a) :=
  ⟨4, 138, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_285 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 285 then 8 else 16)*285 ∧ 285 ∣ a*(b+a) :=
  ⟨6, 564, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_286 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 286 then 8 else 16)*286 ∧ 286 ∣ a*(b+a) :=
  ⟨1, 2001, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_287 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 287 then 8 else 16)*287 ∧ 287 ∣ a*(b+a) :=
  ⟨6, 281, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_288 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 288 then 8 else 16)*288 ∧ 288 ∣ a*(b+a) :=
  ⟨3, 765, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_289 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 289 then 8 else 16)*289 ∧ 289 ∣ a*(b+a) :=
  ⟨3, 575, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_290 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 290 then 8 else 16)*290 ∧ 290 ∣ a*(b+a) :=
  ⟨5, 53, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_291 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 291 then 8 else 16)*291 ∧ 291 ∣ a*(b+a) :=
  ⟨3, 870, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_292 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 292 then 8 else 16)*292 ∧ 292 ∣ a*(b+a) :=
  ⟨2, 1166, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_293 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 293 then 8 else 16)*293 ∧ 293 ∣ a*(b+a) :=
  ⟨9, 870, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_294 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 294 then 8 else 16)*294 ∧ 294 ∣ a*(b+a) :=
  ⟨6, 141, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_295 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 295 then 8 else 16)*295 ∧ 295 ∣ a*(b+a) :=
  ⟨5, 998, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_296 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 296 then 8 else 16)*296 ∧ 296 ∣ a*(b+a) :=
  ⟨3, 293, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_297 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 297 then 8 else 16)*297 ∧ 297 ∣ a*(b+a) :=
  ⟨3, 888, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_298 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 298 then 8 else 16)*298 ∧ 298 ∣ a*(b+a) :=
  ⟨2, 296, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_299 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 299 then 8 else 16)*299 ∧ 299 ∣ a*(b+a) :=
  ⟨2, 596, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_300 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 300 then 8 else 16)*300 ∧ 300 ∣ a*(b+a) :=
  ⟨6, 44, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_301 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 301 then 8 else 16)*301 ∧ 301 ∣ a*(b+a) :=
  ⟨2, 299, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_302 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 302 then 8 else 16)*302 ∧ 302 ∣ a*(b+a) :=
  ⟨1, 1509, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_303 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 303 then 8 else 16)*303 ∧ 303 ∣ a*(b+a) :=
  ⟨3, 300, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_304 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 304 then 8 else 16)*304 ∧ 304 ∣ a*(b+a) :=
  ⟨2, 2126, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_305 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 305 then 8 else 16)*305 ∧ 305 ∣ a*(b+a) :=
  ⟨4, 606, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_306 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 306 then 8 else 16)*306 ∧ 306 ∣ a*(b+a) :=
  ⟨3, 99, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_307 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 307 then 8 else 16)*307 ∧ 307 ∣ a*(b+a) :=
  ⟨1, 306, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_308 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 308 then 8 else 16)*308 ∧ 308 ∣ a*(b+a) :=
  ⟨1, 1539, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_309 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 309 then 8 else 16)*309 ∧ 309 ∣ a*(b+a) :=
  ⟨6, 303, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_310 :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd 310 then 8 else 16)*310 ∧ 310 ∣ a*(b+a) :=
  ⟨4, 771, by norm_num, by norm_num, by norm_num, by decide, by decide⟩

private theorem block_161_185 (n : ℕ) (hlo : 161 ≤ n) (hhi : n ≤ 185) (h0 : 0 < n) :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd n then 8 else 16)*n ∧ n ∣ a*(b+a) := by
  interval_cases n
  · exact exists_161
  · exact exists_162
  · exact exists_163
  · exact exists_164
  · exact exists_165
  · exact exists_166
  · exact exists_167
  · exact exists_168
  · exact exists_169
  · exact exists_170
  · exact exists_171
  · exact exists_172
  · exact exists_173
  · exact exists_174
  · exact exists_175
  · exact exists_176
  · exact exists_177
  · exact exists_178
  · exact exists_179
  · exact exists_180
  · exact exists_181
  · exact exists_182
  · exact exists_183
  · exact exists_184
  · exact exists_185
private theorem block_186_210 (n : ℕ) (hlo : 186 ≤ n) (hhi : n ≤ 210) (h0 : 0 < n) :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd n then 8 else 16)*n ∧ n ∣ a*(b+a) := by
  interval_cases n
  · exact exists_186
  · exact exists_187
  · exact exists_188
  · exact exists_189
  · exact exists_190
  · exact exists_191
  · exact exists_192
  · exact exists_193
  · exact exists_194
  · exact exists_195
  · exact exists_196
  · exact exists_197
  · exact exists_198
  · exact exists_199
  · exact exists_200
  · exact exists_201
  · exact exists_202
  · exact exists_203
  · exact exists_204
  · exact exists_205
  · exact exists_206
  · exact exists_207
  · exact exists_208
  · exact exists_209
  · exact exists_210
private theorem block_211_235 (n : ℕ) (hlo : 211 ≤ n) (hhi : n ≤ 235) (h0 : 0 < n) :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd n then 8 else 16)*n ∧ n ∣ a*(b+a) := by
  interval_cases n
  · exact exists_211
  · exact exists_212
  · exact exists_213
  · exact exists_214
  · exact exists_215
  · exact exists_216
  · exact exists_217
  · exact exists_218
  · exact exists_219
  · exact exists_220
  · exact exists_221
  · exact exists_222
  · exact exists_223
  · exact exists_224
  · exact exists_225
  · exact exists_226
  · exact exists_227
  · exact exists_228
  · exact exists_229
  · exact exists_230
  · exact exists_231
  · exact exists_232
  · exact exists_233
  · exact exists_234
  · exact exists_235
private theorem block_236_260 (n : ℕ) (hlo : 236 ≤ n) (hhi : n ≤ 260) (h0 : 0 < n) :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd n then 8 else 16)*n ∧ n ∣ a*(b+a) := by
  interval_cases n
  · exact exists_236
  · exact exists_237
  · exact exists_238
  · exact exists_239
  · exact exists_240
  · exact exists_241
  · exact exists_242
  · exact exists_243
  · exact exists_244
  · exact exists_245
  · exact exists_246
  · exact exists_247
  · exact exists_248
  · exact exists_249
  · exact exists_250
  · exact exists_251
  · exact exists_252
  · exact exists_253
  · exact exists_254
  · exact exists_255
  · exact exists_256
  · exact exists_257
  · exact exists_258
  · exact exists_259
  · exact exists_260
private theorem block_261_285 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 285) (h0 : 0 < n) :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd n then 8 else 16)*n ∧ n ∣ a*(b+a) := by
  interval_cases n
  · exact exists_261
  · exact exists_262
  · exact exists_263
  · exact exists_264
  · exact exists_265
  · exact exists_266
  · exact exists_267
  · exact exists_268
  · exact exists_269
  · exact exists_270
  · exact exists_271
  · exact exists_272
  · exact exists_273
  · exact exists_274
  · exact exists_275
  · exact exists_276
  · exact exists_277
  · exact exists_278
  · exact exists_279
  · exact exists_280
  · exact exists_281
  · exact exists_282
  · exact exists_283
  · exact exists_284
  · exact exists_285
private theorem block_286_310 (n : ℕ) (hlo : 286 ≤ n) (hhi : n ≤ 310) (h0 : 0 < n) :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd n then 8 else 16)*n ∧ n ∣ a*(b+a) := by
  interval_cases n
  · exact exists_286
  · exact exists_287
  · exact exists_288
  · exact exists_289
  · exact exists_290
  · exact exists_291
  · exact exists_292
  · exact exists_293
  · exact exists_294
  · exact exists_295
  · exact exists_296
  · exact exists_297
  · exact exists_298
  · exact exists_299
  · exact exists_300
  · exact exists_301
  · exact exists_302
  · exact exists_303
  · exact exists_304
  · exact exists_305
  · exact exists_306
  · exact exists_307
  · exact exists_308
  · exact exists_309
  · exact exists_310

private theorem of_range (n : ℕ) (hlo : 161 ≤ n) (hN : n ≤ 310) (h0 : 0 < n) :
    ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd n then 8 else 16)*n ∧ n ∣ a*(b+a) := by
  rcases Nat.lt_or_ge n 186 with h186 | h186
  · exact block_161_185 n hlo (Nat.lt_succ_iff.mp h186) h0
  rcases Nat.lt_or_ge n 211 with h211 | h211
  · exact block_186_210 n h186 (Nat.lt_succ_iff.mp h211) h0
  rcases Nat.lt_or_ge n 236 with h236 | h236
  · exact block_211_235 n h211 (Nat.lt_succ_iff.mp h236) h0
  rcases Nat.lt_or_ge n 261 with h261 | h261
  · exact block_236_260 n h236 (Nat.lt_succ_iff.mp h261) h0
  rcases Nat.lt_or_ge n 286 with h286 | h286
  · exact block_261_285 n h261 (Nat.lt_succ_iff.mp h286) h0
  exact block_286_310 n h286 hN h0

def H1 : Prop := ∀ n : ℕ, 160 < n → n ≤ 310 → 0 < n → ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd n then 8 else 16)*n ∧ n ∣ a*(b+a)

def H2 : Prop := ∀ n : ℕ, 310 < n → 0 < n → ∃ a b : ℕ, 0 < a ∧ (2*b+1).Prime ∧ (2*(b+2*a)+1).Prime ∧ 2*(b+2*a)+1 ≤ (if Odd n then 8 else 16)*n ∧ n ∣ a*(b+a)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 161 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a387947_R3_H3_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 310
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a387947_R3_H3_R1_H2_R1
