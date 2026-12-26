import OMAReductions.R_oeis_a230030_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230030.R1.H1.R1.H2.R1 at k = 299 (cases in [150, 299]). -/

namespace OMA.R_oeis_a230030_R1_H1_R1_H2_R1_H2_R1

private theorem exists_150 : ∃ d ∈ Nat.digits 5 (25*150^2 + 32*150 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_151 : ∃ d ∈ Nat.digits 5 (25*151^2 + 32*151 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_152 : ∃ d ∈ Nat.digits 5 (25*152^2 + 32*152 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_153 : ∃ d ∈ Nat.digits 5 (25*153^2 + 32*153 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_154 : ∃ d ∈ Nat.digits 5 (25*154^2 + 32*154 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_155 : ∃ d ∈ Nat.digits 5 (25*155^2 + 32*155 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_156 : ∃ d ∈ Nat.digits 5 (25*156^2 + 32*156 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_157 : ∃ d ∈ Nat.digits 5 (25*157^2 + 32*157 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_158 : ∃ d ∈ Nat.digits 5 (25*158^2 + 32*158 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_159 : ∃ d ∈ Nat.digits 5 (25*159^2 + 32*159 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_160 : ∃ d ∈ Nat.digits 5 (25*160^2 + 32*160 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_161 : ∃ d ∈ Nat.digits 5 (25*161^2 + 32*161 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_162 : ∃ d ∈ Nat.digits 5 (25*162^2 + 32*162 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_163 : ∃ d ∈ Nat.digits 5 (25*163^2 + 32*163 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_164 : ∃ d ∈ Nat.digits 5 (25*164^2 + 32*164 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_165 : ∃ d ∈ Nat.digits 5 (25*165^2 + 32*165 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_166 : ∃ d ∈ Nat.digits 5 (25*166^2 + 32*166 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_167 : ∃ d ∈ Nat.digits 5 (25*167^2 + 32*167 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_168 : ∃ d ∈ Nat.digits 5 (25*168^2 + 32*168 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_169 : ∃ d ∈ Nat.digits 5 (25*169^2 + 32*169 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_170 : ∃ d ∈ Nat.digits 5 (25*170^2 + 32*170 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_171 : ∃ d ∈ Nat.digits 5 (25*171^2 + 32*171 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_172 : ∃ d ∈ Nat.digits 5 (25*172^2 + 32*172 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_173 : ∃ d ∈ Nat.digits 5 (25*173^2 + 32*173 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_174 : ∃ d ∈ Nat.digits 5 (25*174^2 + 32*174 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_175 : ∃ d ∈ Nat.digits 5 (25*175^2 + 32*175 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_176 : ∃ d ∈ Nat.digits 5 (25*176^2 + 32*176 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_177 : ∃ d ∈ Nat.digits 5 (25*177^2 + 32*177 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_178 : ∃ d ∈ Nat.digits 5 (25*178^2 + 32*178 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_179 : ∃ d ∈ Nat.digits 5 (25*179^2 + 32*179 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_180 : ∃ d ∈ Nat.digits 5 (25*180^2 + 32*180 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_181 : ∃ d ∈ Nat.digits 5 (25*181^2 + 32*181 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_182 : ∃ d ∈ Nat.digits 5 (25*182^2 + 32*182 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_183 : ∃ d ∈ Nat.digits 5 (25*183^2 + 32*183 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_184 : ∃ d ∈ Nat.digits 5 (25*184^2 + 32*184 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_185 : ∃ d ∈ Nat.digits 5 (25*185^2 + 32*185 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_186 : ∃ d ∈ Nat.digits 5 (25*186^2 + 32*186 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_187 : ∃ d ∈ Nat.digits 5 (25*187^2 + 32*187 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_188 : ∃ d ∈ Nat.digits 5 (25*188^2 + 32*188 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_189 : ∃ d ∈ Nat.digits 5 (25*189^2 + 32*189 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_190 : ∃ d ∈ Nat.digits 5 (25*190^2 + 32*190 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_191 : ∃ d ∈ Nat.digits 5 (25*191^2 + 32*191 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_192 : ∃ d ∈ Nat.digits 5 (25*192^2 + 32*192 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_193 : ∃ d ∈ Nat.digits 5 (25*193^2 + 32*193 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_194 : ∃ d ∈ Nat.digits 5 (25*194^2 + 32*194 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_195 : ∃ d ∈ Nat.digits 5 (25*195^2 + 32*195 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_196 : ∃ d ∈ Nat.digits 5 (25*196^2 + 32*196 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_197 : ∃ d ∈ Nat.digits 5 (25*197^2 + 32*197 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_198 : ∃ d ∈ Nat.digits 5 (25*198^2 + 32*198 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_199 : ∃ d ∈ Nat.digits 5 (25*199^2 + 32*199 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_200 : ∃ d ∈ Nat.digits 5 (25*200^2 + 32*200 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_201 : ∃ d ∈ Nat.digits 5 (25*201^2 + 32*201 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_202 : ∃ d ∈ Nat.digits 5 (25*202^2 + 32*202 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_203 : ∃ d ∈ Nat.digits 5 (25*203^2 + 32*203 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_204 : ∃ d ∈ Nat.digits 5 (25*204^2 + 32*204 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_205 : ∃ d ∈ Nat.digits 5 (25*205^2 + 32*205 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_206 : ∃ d ∈ Nat.digits 5 (25*206^2 + 32*206 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_207 : ∃ d ∈ Nat.digits 5 (25*207^2 + 32*207 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_208 : ∃ d ∈ Nat.digits 5 (25*208^2 + 32*208 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_209 : ∃ d ∈ Nat.digits 5 (25*209^2 + 32*209 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_210 : ∃ d ∈ Nat.digits 5 (25*210^2 + 32*210 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_211 : ∃ d ∈ Nat.digits 5 (25*211^2 + 32*211 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_212 : ∃ d ∈ Nat.digits 5 (25*212^2 + 32*212 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_213 : ∃ d ∈ Nat.digits 5 (25*213^2 + 32*213 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_214 : ∃ d ∈ Nat.digits 5 (25*214^2 + 32*214 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_215 : ∃ d ∈ Nat.digits 5 (25*215^2 + 32*215 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_216 : ∃ d ∈ Nat.digits 5 (25*216^2 + 32*216 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_217 : ∃ d ∈ Nat.digits 5 (25*217^2 + 32*217 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_218 : ∃ d ∈ Nat.digits 5 (25*218^2 + 32*218 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_219 : ∃ d ∈ Nat.digits 5 (25*219^2 + 32*219 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_220 : ∃ d ∈ Nat.digits 5 (25*220^2 + 32*220 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_221 : ∃ d ∈ Nat.digits 5 (25*221^2 + 32*221 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_222 : ∃ d ∈ Nat.digits 5 (25*222^2 + 32*222 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_223 : ∃ d ∈ Nat.digits 5 (25*223^2 + 32*223 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_224 : ∃ d ∈ Nat.digits 5 (25*224^2 + 32*224 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_225 : ∃ d ∈ Nat.digits 5 (25*225^2 + 32*225 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_226 : ∃ d ∈ Nat.digits 5 (25*226^2 + 32*226 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_227 : ∃ d ∈ Nat.digits 5 (25*227^2 + 32*227 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_228 : ∃ d ∈ Nat.digits 5 (25*228^2 + 32*228 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_229 : ∃ d ∈ Nat.digits 5 (25*229^2 + 32*229 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_230 : ∃ d ∈ Nat.digits 5 (25*230^2 + 32*230 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_231 : ∃ d ∈ Nat.digits 5 (25*231^2 + 32*231 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_232 : ∃ d ∈ Nat.digits 5 (25*232^2 + 32*232 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_233 : ∃ d ∈ Nat.digits 5 (25*233^2 + 32*233 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_234 : ∃ d ∈ Nat.digits 5 (25*234^2 + 32*234 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_235 : ∃ d ∈ Nat.digits 5 (25*235^2 + 32*235 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_236 : ∃ d ∈ Nat.digits 5 (25*236^2 + 32*236 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_237 : ∃ d ∈ Nat.digits 5 (25*237^2 + 32*237 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_238 : ∃ d ∈ Nat.digits 5 (25*238^2 + 32*238 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_239 : ∃ d ∈ Nat.digits 5 (25*239^2 + 32*239 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_240 : ∃ d ∈ Nat.digits 5 (25*240^2 + 32*240 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_241 : ∃ d ∈ Nat.digits 5 (25*241^2 + 32*241 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_242 : ∃ d ∈ Nat.digits 5 (25*242^2 + 32*242 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_243 : ∃ d ∈ Nat.digits 5 (25*243^2 + 32*243 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_244 : ∃ d ∈ Nat.digits 5 (25*244^2 + 32*244 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_245 : ∃ d ∈ Nat.digits 5 (25*245^2 + 32*245 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_246 : ∃ d ∈ Nat.digits 5 (25*246^2 + 32*246 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_247 : ∃ d ∈ Nat.digits 5 (25*247^2 + 32*247 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_248 : ∃ d ∈ Nat.digits 5 (25*248^2 + 32*248 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_249 : ∃ d ∈ Nat.digits 5 (25*249^2 + 32*249 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_250 : ∃ d ∈ Nat.digits 5 (25*250^2 + 32*250 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_251 : ∃ d ∈ Nat.digits 5 (25*251^2 + 32*251 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_252 : ∃ d ∈ Nat.digits 5 (25*252^2 + 32*252 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_253 : ∃ d ∈ Nat.digits 5 (25*253^2 + 32*253 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_254 : ∃ d ∈ Nat.digits 5 (25*254^2 + 32*254 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_255 : ∃ d ∈ Nat.digits 5 (25*255^2 + 32*255 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_256 : ∃ d ∈ Nat.digits 5 (25*256^2 + 32*256 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_257 : ∃ d ∈ Nat.digits 5 (25*257^2 + 32*257 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_258 : ∃ d ∈ Nat.digits 5 (25*258^2 + 32*258 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_259 : ∃ d ∈ Nat.digits 5 (25*259^2 + 32*259 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_260 : ∃ d ∈ Nat.digits 5 (25*260^2 + 32*260 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_261 : ∃ d ∈ Nat.digits 5 (25*261^2 + 32*261 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_262 : ∃ d ∈ Nat.digits 5 (25*262^2 + 32*262 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_263 : ∃ d ∈ Nat.digits 5 (25*263^2 + 32*263 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_264 : ∃ d ∈ Nat.digits 5 (25*264^2 + 32*264 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_265 : ∃ d ∈ Nat.digits 5 (25*265^2 + 32*265 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_266 : ∃ d ∈ Nat.digits 5 (25*266^2 + 32*266 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_267 : ∃ d ∈ Nat.digits 5 (25*267^2 + 32*267 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_268 : ∃ d ∈ Nat.digits 5 (25*268^2 + 32*268 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_269 : ∃ d ∈ Nat.digits 5 (25*269^2 + 32*269 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_270 : ∃ d ∈ Nat.digits 5 (25*270^2 + 32*270 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_271 : ∃ d ∈ Nat.digits 5 (25*271^2 + 32*271 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_272 : ∃ d ∈ Nat.digits 5 (25*272^2 + 32*272 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_273 : ∃ d ∈ Nat.digits 5 (25*273^2 + 32*273 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_274 : ∃ d ∈ Nat.digits 5 (25*274^2 + 32*274 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_275 : ∃ d ∈ Nat.digits 5 (25*275^2 + 32*275 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_276 : ∃ d ∈ Nat.digits 5 (25*276^2 + 32*276 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_277 : ∃ d ∈ Nat.digits 5 (25*277^2 + 32*277 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_278 : ∃ d ∈ Nat.digits 5 (25*278^2 + 32*278 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_279 : ∃ d ∈ Nat.digits 5 (25*279^2 + 32*279 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_280 : ∃ d ∈ Nat.digits 5 (25*280^2 + 32*280 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_281 : ∃ d ∈ Nat.digits 5 (25*281^2 + 32*281 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_282 : ∃ d ∈ Nat.digits 5 (25*282^2 + 32*282 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_283 : ∃ d ∈ Nat.digits 5 (25*283^2 + 32*283 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_284 : ∃ d ∈ Nat.digits 5 (25*284^2 + 32*284 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_285 : ∃ d ∈ Nat.digits 5 (25*285^2 + 32*285 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_286 : ∃ d ∈ Nat.digits 5 (25*286^2 + 32*286 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_287 : ∃ d ∈ Nat.digits 5 (25*287^2 + 32*287 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_288 : ∃ d ∈ Nat.digits 5 (25*288^2 + 32*288 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_289 : ∃ d ∈ Nat.digits 5 (25*289^2 + 32*289 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_290 : ∃ d ∈ Nat.digits 5 (25*290^2 + 32*290 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_291 : ∃ d ∈ Nat.digits 5 (25*291^2 + 32*291 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_292 : ∃ d ∈ Nat.digits 5 (25*292^2 + 32*292 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_293 : ∃ d ∈ Nat.digits 5 (25*293^2 + 32*293 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_294 : ∃ d ∈ Nat.digits 5 (25*294^2 + 32*294 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_295 : ∃ d ∈ Nat.digits 5 (25*295^2 + 32*295 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_296 : ∃ d ∈ Nat.digits 5 (25*296^2 + 32*296 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_297 : ∃ d ∈ Nat.digits 5 (25*297^2 + 32*297 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_298 : ∃ d ∈ Nat.digits 5 (25*298^2 + 32*298 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_299 : ∃ d ∈ Nat.digits 5 (25*299^2 + 32*299 + 10), 1 < d := ⟨3, by decide, by norm_num⟩

private theorem exists_block_150_174 (k : ℕ) (hlo : 150 ≤ k) (hhi : k ≤ 174) :
    ∃ d ∈ Nat.digits 5 (25*k^2 + 32*k + 10), 1 < d := by
  interval_cases k
  · exact exists_150
  · exact exists_151
  · exact exists_152
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160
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
private theorem exists_block_175_199 (k : ℕ) (hlo : 175 ≤ k) (hhi : k ≤ 199) :
    ∃ d ∈ Nat.digits 5 (25*k^2 + 32*k + 10), 1 < d := by
  interval_cases k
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
private theorem exists_block_200_224 (k : ℕ) (hlo : 200 ≤ k) (hhi : k ≤ 224) :
    ∃ d ∈ Nat.digits 5 (25*k^2 + 32*k + 10), 1 < d := by
  interval_cases k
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
private theorem exists_block_225_249 (k : ℕ) (hlo : 225 ≤ k) (hhi : k ≤ 249) :
    ∃ d ∈ Nat.digits 5 (25*k^2 + 32*k + 10), 1 < d := by
  interval_cases k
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
private theorem exists_block_250_274 (k : ℕ) (hlo : 250 ≤ k) (hhi : k ≤ 274) :
    ∃ d ∈ Nat.digits 5 (25*k^2 + 32*k + 10), 1 < d := by
  interval_cases k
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
private theorem exists_block_275_299 (k : ℕ) (hlo : 275 ≤ k) (hhi : k ≤ 299) :
    ∃ d ∈ Nat.digits 5 (25*k^2 + 32*k + 10), 1 < d := by
  interval_cases k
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

def H1 : Prop := ∀ k : ℕ, 149 < k → k ≤ 299 → ∃ d ∈ Nat.digits 5 (25*k^2 + 32*k + 10), 1 < d

def H2 : Prop := ∀ k : ℕ, 299 < k → ∃ d ∈ Nat.digits 5 (25*k^2 + 32*k + 10), 1 < d

theorem H1_holds : H1 := by
  intro k hlo hhi
  have h1 : 150 ≤ k := by omega
  rcases Nat.lt_or_ge k 175 with h175 | h175
  · exact exists_block_150_174 k h1 (Nat.lt_succ_iff.mp h175)
  rcases Nat.lt_or_ge k 200 with h200 | h200
  · exact exists_block_175_199 k h175 (Nat.lt_succ_iff.mp h200)
  rcases Nat.lt_or_ge k 225 with h225 | h225
  · exact exists_block_200_224 k h200 (Nat.lt_succ_iff.mp h225)
  rcases Nat.lt_or_ge k 250 with h250 | h250
  · exact exists_block_225_249 k h225 (Nat.lt_succ_iff.mp h250)
  rcases Nat.lt_or_ge k 275 with h275 | h275
  · exact exists_block_250_274 k h250 (Nat.lt_succ_iff.mp h275)
  exact exists_block_275_299 k h275 hhi

theorem main : H1 → H2 → OMA.R_oeis_a230030_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 299
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a230030_R1_H1_R1_H2_R1_H2_R1
