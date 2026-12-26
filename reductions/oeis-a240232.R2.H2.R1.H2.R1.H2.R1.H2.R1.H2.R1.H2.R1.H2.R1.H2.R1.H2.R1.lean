import OMAReductions.R_oeis_a240232_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a240232.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at p = 3350 (cases in [3201, 3350]). -/

namespace OMA.R_oeis_a240232_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_3201 (hp : Nat.Prime 3201) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3201 + a) ∧ Nat.Prime (3201 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3202 (hp : Nat.Prime 3202) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3202 + a) ∧ Nat.Prime (3202 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3203 (hp : Nat.Prime 3203) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3203 + a) ∧ Nat.Prime (3203 + a ^ 2) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3204 (hp : Nat.Prime 3204) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3204 + a) ∧ Nat.Prime (3204 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3205 (hp : Nat.Prime 3205) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3205 + a) ∧ Nat.Prime (3205 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3206 (hp : Nat.Prime 3206) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3206 + a) ∧ Nat.Prime (3206 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3207 (hp : Nat.Prime 3207) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3207 + a) ∧ Nat.Prime (3207 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3208 (hp : Nat.Prime 3208) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3208 + a) ∧ Nat.Prime (3208 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3209 (hp : Nat.Prime 3209) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3209 + a) ∧ Nat.Prime (3209 + a ^ 2) :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3210 (hp : Nat.Prime 3210) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3210 + a) ∧ Nat.Prime (3210 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3211 (hp : Nat.Prime 3211) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3211 + a) ∧ Nat.Prime (3211 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3212 (hp : Nat.Prime 3212) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3212 + a) ∧ Nat.Prime (3212 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3213 (hp : Nat.Prime 3213) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3213 + a) ∧ Nat.Prime (3213 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3214 (hp : Nat.Prime 3214) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3214 + a) ∧ Nat.Prime (3214 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3215 (hp : Nat.Prime 3215) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3215 + a) ∧ Nat.Prime (3215 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3216 (hp : Nat.Prime 3216) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3216 + a) ∧ Nat.Prime (3216 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3217 (hp : Nat.Prime 3217) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3217 + a) ∧ Nat.Prime (3217 + a ^ 2) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3218 (hp : Nat.Prime 3218) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3218 + a) ∧ Nat.Prime (3218 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3219 (hp : Nat.Prime 3219) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3219 + a) ∧ Nat.Prime (3219 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3220 (hp : Nat.Prime 3220) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3220 + a) ∧ Nat.Prime (3220 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3221 (hp : Nat.Prime 3221) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3221 + a) ∧ Nat.Prime (3221 + a ^ 2) :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3222 (hp : Nat.Prime 3222) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3222 + a) ∧ Nat.Prime (3222 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3223 (hp : Nat.Prime 3223) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3223 + a) ∧ Nat.Prime (3223 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3224 (hp : Nat.Prime 3224) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3224 + a) ∧ Nat.Prime (3224 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3225 (hp : Nat.Prime 3225) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3225 + a) ∧ Nat.Prime (3225 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3226 (hp : Nat.Prime 3226) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3226 + a) ∧ Nat.Prime (3226 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3227 (hp : Nat.Prime 3227) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3227 + a) ∧ Nat.Prime (3227 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3228 (hp : Nat.Prime 3228) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3228 + a) ∧ Nat.Prime (3228 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3229 (hp : Nat.Prime 3229) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3229 + a) ∧ Nat.Prime (3229 + a ^ 2) :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3230 (hp : Nat.Prime 3230) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3230 + a) ∧ Nat.Prime (3230 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3231 (hp : Nat.Prime 3231) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3231 + a) ∧ Nat.Prime (3231 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3232 (hp : Nat.Prime 3232) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3232 + a) ∧ Nat.Prime (3232 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3233 (hp : Nat.Prime 3233) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3233 + a) ∧ Nat.Prime (3233 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3234 (hp : Nat.Prime 3234) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3234 + a) ∧ Nat.Prime (3234 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3235 (hp : Nat.Prime 3235) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3235 + a) ∧ Nat.Prime (3235 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3236 (hp : Nat.Prime 3236) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3236 + a) ∧ Nat.Prime (3236 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3237 (hp : Nat.Prime 3237) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3237 + a) ∧ Nat.Prime (3237 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3238 (hp : Nat.Prime 3238) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3238 + a) ∧ Nat.Prime (3238 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3239 (hp : Nat.Prime 3239) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3239 + a) ∧ Nat.Prime (3239 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3240 (hp : Nat.Prime 3240) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3240 + a) ∧ Nat.Prime (3240 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3241 (hp : Nat.Prime 3241) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3241 + a) ∧ Nat.Prime (3241 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3242 (hp : Nat.Prime 3242) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3242 + a) ∧ Nat.Prime (3242 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3243 (hp : Nat.Prime 3243) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3243 + a) ∧ Nat.Prime (3243 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3244 (hp : Nat.Prime 3244) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3244 + a) ∧ Nat.Prime (3244 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3245 (hp : Nat.Prime 3245) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3245 + a) ∧ Nat.Prime (3245 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3246 (hp : Nat.Prime 3246) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3246 + a) ∧ Nat.Prime (3246 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3247 (hp : Nat.Prime 3247) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3247 + a) ∧ Nat.Prime (3247 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3248 (hp : Nat.Prime 3248) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3248 + a) ∧ Nat.Prime (3248 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3249 (hp : Nat.Prime 3249) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3249 + a) ∧ Nat.Prime (3249 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3250 (hp : Nat.Prime 3250) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3250 + a) ∧ Nat.Prime (3250 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3251 (hp : Nat.Prime 3251) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3251 + a) ∧ Nat.Prime (3251 + a ^ 2) :=
  ⟨210, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3252 (hp : Nat.Prime 3252) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3252 + a) ∧ Nat.Prime (3252 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3253 (hp : Nat.Prime 3253) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3253 + a) ∧ Nat.Prime (3253 + a ^ 2) :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3254 (hp : Nat.Prime 3254) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3254 + a) ∧ Nat.Prime (3254 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3255 (hp : Nat.Prime 3255) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3255 + a) ∧ Nat.Prime (3255 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3256 (hp : Nat.Prime 3256) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3256 + a) ∧ Nat.Prime (3256 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3257 (hp : Nat.Prime 3257) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3257 + a) ∧ Nat.Prime (3257 + a ^ 2) :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3258 (hp : Nat.Prime 3258) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3258 + a) ∧ Nat.Prime (3258 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3259 (hp : Nat.Prime 3259) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3259 + a) ∧ Nat.Prime (3259 + a ^ 2) :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3260 (hp : Nat.Prime 3260) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3260 + a) ∧ Nat.Prime (3260 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3261 (hp : Nat.Prime 3261) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3261 + a) ∧ Nat.Prime (3261 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3262 (hp : Nat.Prime 3262) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3262 + a) ∧ Nat.Prime (3262 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3263 (hp : Nat.Prime 3263) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3263 + a) ∧ Nat.Prime (3263 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3264 (hp : Nat.Prime 3264) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3264 + a) ∧ Nat.Prime (3264 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3265 (hp : Nat.Prime 3265) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3265 + a) ∧ Nat.Prime (3265 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3266 (hp : Nat.Prime 3266) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3266 + a) ∧ Nat.Prime (3266 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3267 (hp : Nat.Prime 3267) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3267 + a) ∧ Nat.Prime (3267 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3268 (hp : Nat.Prime 3268) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3268 + a) ∧ Nat.Prime (3268 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3269 (hp : Nat.Prime 3269) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3269 + a) ∧ Nat.Prime (3269 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3270 (hp : Nat.Prime 3270) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3270 + a) ∧ Nat.Prime (3270 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3271 (hp : Nat.Prime 3271) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3271 + a) ∧ Nat.Prime (3271 + a ^ 2) :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3272 (hp : Nat.Prime 3272) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3272 + a) ∧ Nat.Prime (3272 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3273 (hp : Nat.Prime 3273) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3273 + a) ∧ Nat.Prime (3273 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3274 (hp : Nat.Prime 3274) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3274 + a) ∧ Nat.Prime (3274 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3275 (hp : Nat.Prime 3275) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3275 + a) ∧ Nat.Prime (3275 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3276 (hp : Nat.Prime 3276) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3276 + a) ∧ Nat.Prime (3276 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3277 (hp : Nat.Prime 3277) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3277 + a) ∧ Nat.Prime (3277 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3278 (hp : Nat.Prime 3278) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3278 + a) ∧ Nat.Prime (3278 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3279 (hp : Nat.Prime 3279) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3279 + a) ∧ Nat.Prime (3279 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3280 (hp : Nat.Prime 3280) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3280 + a) ∧ Nat.Prime (3280 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3281 (hp : Nat.Prime 3281) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3281 + a) ∧ Nat.Prime (3281 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3282 (hp : Nat.Prime 3282) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3282 + a) ∧ Nat.Prime (3282 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3283 (hp : Nat.Prime 3283) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3283 + a) ∧ Nat.Prime (3283 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3284 (hp : Nat.Prime 3284) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3284 + a) ∧ Nat.Prime (3284 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3285 (hp : Nat.Prime 3285) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3285 + a) ∧ Nat.Prime (3285 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3286 (hp : Nat.Prime 3286) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3286 + a) ∧ Nat.Prime (3286 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3287 (hp : Nat.Prime 3287) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3287 + a) ∧ Nat.Prime (3287 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3288 (hp : Nat.Prime 3288) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3288 + a) ∧ Nat.Prime (3288 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3289 (hp : Nat.Prime 3289) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3289 + a) ∧ Nat.Prime (3289 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3290 (hp : Nat.Prime 3290) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3290 + a) ∧ Nat.Prime (3290 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3291 (hp : Nat.Prime 3291) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3291 + a) ∧ Nat.Prime (3291 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3292 (hp : Nat.Prime 3292) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3292 + a) ∧ Nat.Prime (3292 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3293 (hp : Nat.Prime 3293) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3293 + a) ∧ Nat.Prime (3293 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3294 (hp : Nat.Prime 3294) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3294 + a) ∧ Nat.Prime (3294 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3295 (hp : Nat.Prime 3295) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3295 + a) ∧ Nat.Prime (3295 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3296 (hp : Nat.Prime 3296) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3296 + a) ∧ Nat.Prime (3296 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3297 (hp : Nat.Prime 3297) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3297 + a) ∧ Nat.Prime (3297 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3298 (hp : Nat.Prime 3298) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3298 + a) ∧ Nat.Prime (3298 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3299 (hp : Nat.Prime 3299) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3299 + a) ∧ Nat.Prime (3299 + a ^ 2) :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3300 (hp : Nat.Prime 3300) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3300 + a) ∧ Nat.Prime (3300 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3301 (hp : Nat.Prime 3301) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3301 + a) ∧ Nat.Prime (3301 + a ^ 2) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3302 (hp : Nat.Prime 3302) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3302 + a) ∧ Nat.Prime (3302 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3303 (hp : Nat.Prime 3303) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3303 + a) ∧ Nat.Prime (3303 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3304 (hp : Nat.Prime 3304) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3304 + a) ∧ Nat.Prime (3304 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3305 (hp : Nat.Prime 3305) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3305 + a) ∧ Nat.Prime (3305 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3306 (hp : Nat.Prime 3306) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3306 + a) ∧ Nat.Prime (3306 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3307 (hp : Nat.Prime 3307) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3307 + a) ∧ Nat.Prime (3307 + a ^ 2) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3308 (hp : Nat.Prime 3308) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3308 + a) ∧ Nat.Prime (3308 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3309 (hp : Nat.Prime 3309) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3309 + a) ∧ Nat.Prime (3309 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3310 (hp : Nat.Prime 3310) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3310 + a) ∧ Nat.Prime (3310 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3311 (hp : Nat.Prime 3311) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3311 + a) ∧ Nat.Prime (3311 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3312 (hp : Nat.Prime 3312) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3312 + a) ∧ Nat.Prime (3312 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3313 (hp : Nat.Prime 3313) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3313 + a) ∧ Nat.Prime (3313 + a ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3314 (hp : Nat.Prime 3314) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3314 + a) ∧ Nat.Prime (3314 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3315 (hp : Nat.Prime 3315) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3315 + a) ∧ Nat.Prime (3315 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3316 (hp : Nat.Prime 3316) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3316 + a) ∧ Nat.Prime (3316 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3317 (hp : Nat.Prime 3317) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3317 + a) ∧ Nat.Prime (3317 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3318 (hp : Nat.Prime 3318) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3318 + a) ∧ Nat.Prime (3318 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3319 (hp : Nat.Prime 3319) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3319 + a) ∧ Nat.Prime (3319 + a ^ 2) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3320 (hp : Nat.Prime 3320) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3320 + a) ∧ Nat.Prime (3320 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3321 (hp : Nat.Prime 3321) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3321 + a) ∧ Nat.Prime (3321 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3322 (hp : Nat.Prime 3322) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3322 + a) ∧ Nat.Prime (3322 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3323 (hp : Nat.Prime 3323) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3323 + a) ∧ Nat.Prime (3323 + a ^ 2) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3324 (hp : Nat.Prime 3324) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3324 + a) ∧ Nat.Prime (3324 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3325 (hp : Nat.Prime 3325) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3325 + a) ∧ Nat.Prime (3325 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3326 (hp : Nat.Prime 3326) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3326 + a) ∧ Nat.Prime (3326 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3327 (hp : Nat.Prime 3327) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3327 + a) ∧ Nat.Prime (3327 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3328 (hp : Nat.Prime 3328) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3328 + a) ∧ Nat.Prime (3328 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3329 (hp : Nat.Prime 3329) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3329 + a) ∧ Nat.Prime (3329 + a ^ 2) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3330 (hp : Nat.Prime 3330) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3330 + a) ∧ Nat.Prime (3330 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3331 (hp : Nat.Prime 3331) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3331 + a) ∧ Nat.Prime (3331 + a ^ 2) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3332 (hp : Nat.Prime 3332) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3332 + a) ∧ Nat.Prime (3332 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3333 (hp : Nat.Prime 3333) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3333 + a) ∧ Nat.Prime (3333 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3334 (hp : Nat.Prime 3334) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3334 + a) ∧ Nat.Prime (3334 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3335 (hp : Nat.Prime 3335) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3335 + a) ∧ Nat.Prime (3335 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3336 (hp : Nat.Prime 3336) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3336 + a) ∧ Nat.Prime (3336 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3337 (hp : Nat.Prime 3337) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3337 + a) ∧ Nat.Prime (3337 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3338 (hp : Nat.Prime 3338) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3338 + a) ∧ Nat.Prime (3338 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3339 (hp : Nat.Prime 3339) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3339 + a) ∧ Nat.Prime (3339 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3340 (hp : Nat.Prime 3340) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3340 + a) ∧ Nat.Prime (3340 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3341 (hp : Nat.Prime 3341) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3341 + a) ∧ Nat.Prime (3341 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3342 (hp : Nat.Prime 3342) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3342 + a) ∧ Nat.Prime (3342 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3343 (hp : Nat.Prime 3343) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3343 + a) ∧ Nat.Prime (3343 + a ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3344 (hp : Nat.Prime 3344) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3344 + a) ∧ Nat.Prime (3344 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3345 (hp : Nat.Prime 3345) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3345 + a) ∧ Nat.Prime (3345 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3346 (hp : Nat.Prime 3346) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3346 + a) ∧ Nat.Prime (3346 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3347 (hp : Nat.Prime 3347) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3347 + a) ∧ Nat.Prime (3347 + a ^ 2) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3348 (hp : Nat.Prime 3348) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3348 + a) ∧ Nat.Prime (3348 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3349 (hp : Nat.Prime 3349) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3349 + a) ∧ Nat.Prime (3349 + a ^ 2) :=
  by exact absurd hp (by norm_num)
private theorem exists_3350 (hp : Nat.Prime 3350) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (3350 + a) ∧ Nat.Prime (3350 + a ^ 2) :=
  by exact absurd hp (by norm_num)

private theorem block_3201_3225 (p : ℕ) (hlo : 3201 ≤ p) (hhi : p ≤ 3225) (h0 : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_3201 h0
  · exact exists_3202 h0
  · exact exists_3203 h0
  · exact exists_3204 h0
  · exact exists_3205 h0
  · exact exists_3206 h0
  · exact exists_3207 h0
  · exact exists_3208 h0
  · exact exists_3209 h0
  · exact exists_3210 h0
  · exact exists_3211 h0
  · exact exists_3212 h0
  · exact exists_3213 h0
  · exact exists_3214 h0
  · exact exists_3215 h0
  · exact exists_3216 h0
  · exact exists_3217 h0
  · exact exists_3218 h0
  · exact exists_3219 h0
  · exact exists_3220 h0
  · exact exists_3221 h0
  · exact exists_3222 h0
  · exact exists_3223 h0
  · exact exists_3224 h0
  · exact exists_3225 h0
private theorem block_3226_3250 (p : ℕ) (hlo : 3226 ≤ p) (hhi : p ≤ 3250) (h0 : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_3226 h0
  · exact exists_3227 h0
  · exact exists_3228 h0
  · exact exists_3229 h0
  · exact exists_3230 h0
  · exact exists_3231 h0
  · exact exists_3232 h0
  · exact exists_3233 h0
  · exact exists_3234 h0
  · exact exists_3235 h0
  · exact exists_3236 h0
  · exact exists_3237 h0
  · exact exists_3238 h0
  · exact exists_3239 h0
  · exact exists_3240 h0
  · exact exists_3241 h0
  · exact exists_3242 h0
  · exact exists_3243 h0
  · exact exists_3244 h0
  · exact exists_3245 h0
  · exact exists_3246 h0
  · exact exists_3247 h0
  · exact exists_3248 h0
  · exact exists_3249 h0
  · exact exists_3250 h0
private theorem block_3251_3275 (p : ℕ) (hlo : 3251 ≤ p) (hhi : p ≤ 3275) (h0 : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_3251 h0
  · exact exists_3252 h0
  · exact exists_3253 h0
  · exact exists_3254 h0
  · exact exists_3255 h0
  · exact exists_3256 h0
  · exact exists_3257 h0
  · exact exists_3258 h0
  · exact exists_3259 h0
  · exact exists_3260 h0
  · exact exists_3261 h0
  · exact exists_3262 h0
  · exact exists_3263 h0
  · exact exists_3264 h0
  · exact exists_3265 h0
  · exact exists_3266 h0
  · exact exists_3267 h0
  · exact exists_3268 h0
  · exact exists_3269 h0
  · exact exists_3270 h0
  · exact exists_3271 h0
  · exact exists_3272 h0
  · exact exists_3273 h0
  · exact exists_3274 h0
  · exact exists_3275 h0
private theorem block_3276_3300 (p : ℕ) (hlo : 3276 ≤ p) (hhi : p ≤ 3300) (h0 : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_3276 h0
  · exact exists_3277 h0
  · exact exists_3278 h0
  · exact exists_3279 h0
  · exact exists_3280 h0
  · exact exists_3281 h0
  · exact exists_3282 h0
  · exact exists_3283 h0
  · exact exists_3284 h0
  · exact exists_3285 h0
  · exact exists_3286 h0
  · exact exists_3287 h0
  · exact exists_3288 h0
  · exact exists_3289 h0
  · exact exists_3290 h0
  · exact exists_3291 h0
  · exact exists_3292 h0
  · exact exists_3293 h0
  · exact exists_3294 h0
  · exact exists_3295 h0
  · exact exists_3296 h0
  · exact exists_3297 h0
  · exact exists_3298 h0
  · exact exists_3299 h0
  · exact exists_3300 h0
private theorem block_3301_3325 (p : ℕ) (hlo : 3301 ≤ p) (hhi : p ≤ 3325) (h0 : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_3301 h0
  · exact exists_3302 h0
  · exact exists_3303 h0
  · exact exists_3304 h0
  · exact exists_3305 h0
  · exact exists_3306 h0
  · exact exists_3307 h0
  · exact exists_3308 h0
  · exact exists_3309 h0
  · exact exists_3310 h0
  · exact exists_3311 h0
  · exact exists_3312 h0
  · exact exists_3313 h0
  · exact exists_3314 h0
  · exact exists_3315 h0
  · exact exists_3316 h0
  · exact exists_3317 h0
  · exact exists_3318 h0
  · exact exists_3319 h0
  · exact exists_3320 h0
  · exact exists_3321 h0
  · exact exists_3322 h0
  · exact exists_3323 h0
  · exact exists_3324 h0
  · exact exists_3325 h0
private theorem block_3326_3350 (p : ℕ) (hlo : 3326 ≤ p) (hhi : p ≤ 3350) (h0 : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_3326 h0
  · exact exists_3327 h0
  · exact exists_3328 h0
  · exact exists_3329 h0
  · exact exists_3330 h0
  · exact exists_3331 h0
  · exact exists_3332 h0
  · exact exists_3333 h0
  · exact exists_3334 h0
  · exact exists_3335 h0
  · exact exists_3336 h0
  · exact exists_3337 h0
  · exact exists_3338 h0
  · exact exists_3339 h0
  · exact exists_3340 h0
  · exact exists_3341 h0
  · exact exists_3342 h0
  · exact exists_3343 h0
  · exact exists_3344 h0
  · exact exists_3345 h0
  · exact exists_3346 h0
  · exact exists_3347 h0
  · exact exists_3348 h0
  · exact exists_3349 h0
  · exact exists_3350 h0

private theorem of_range (p : ℕ) (hlo : 3201 ≤ p) (hN : p ≤ 3350) (h0 : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  rcases Nat.lt_or_ge p 3226 with h3226 | h3226
  · exact block_3201_3225 p hlo (Nat.lt_succ_iff.mp h3226) h0
  rcases Nat.lt_or_ge p 3251 with h3251 | h3251
  · exact block_3226_3250 p h3226 (Nat.lt_succ_iff.mp h3251) h0
  rcases Nat.lt_or_ge p 3276 with h3276 | h3276
  · exact block_3251_3275 p h3251 (Nat.lt_succ_iff.mp h3276) h0
  rcases Nat.lt_or_ge p 3301 with h3301 | h3301
  · exact block_3276_3300 p h3276 (Nat.lt_succ_iff.mp h3301) h0
  rcases Nat.lt_or_ge p 3326 with h3326 | h3326
  · exact block_3301_3325 p h3301 (Nat.lt_succ_iff.mp h3326) h0
  exact block_3326_3350 p h3326 hN h0

def H1 : Prop := ∀ p : ℕ, 3200 < p → p ≤ 3350 → Nat.Prime p → ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

def H2 : Prop := ∀ p : ℕ, 3350 < p → Nat.Prime p → ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

theorem H1_holds : H1 := by
  intro p hlo hhi h0
  have hl : 3201 ≤ p := by omega
  exact of_range p hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a240232_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo a0
  by_cases hle : p ≤ 3350
  · exact h1 p hlo hle a0
  · exact h2 p (by omega) a0

end OMA.R_oeis_a240232_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
