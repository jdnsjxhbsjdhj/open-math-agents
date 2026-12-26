import OMAReductions.R_oeis_a282972_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282972.R1.H1.R1.H2.R1 at n = 450 (cases in [301, 450]). -/

namespace OMA.R_oeis_a282972_R1_H1_R1_H2_R1_H2_R1

private theorem exists_301 (hc : ¬16 ∣ 301) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=301 :=
  by exact ⟨2, by decide, 1, 2, 17, by norm_num⟩
private theorem exists_302 (hc : ¬16 ∣ 302) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=302 :=
  by exact ⟨13, by decide, 0, 1, 17, by norm_num⟩
private theorem exists_303 (hc : ¬16 ∣ 303) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=303 :=
  by exact ⟨10, by decide, 1, 1, 17, by norm_num⟩
private theorem exists_304 (hc : ¬16 ∣ 304) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=304 :=
  absurd hc (by decide)
private theorem exists_305 (hc : ¬16 ∣ 305) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=305 :=
  by exact ⟨2, by decide, 2, 6, 13, by norm_num⟩
private theorem exists_306 (hc : ¬16 ∣ 306) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=306 :=
  by exact ⟨2, by decide, 0, 5, 16, by norm_num⟩
private theorem exists_307 (hc : ¬16 ∣ 307) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=307 :=
  by exact ⟨2, by decide, 0, 3, 17, by norm_num⟩
private theorem exists_308 (hc : ¬16 ∣ 308) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=308 :=
  by exact ⟨2, by decide, 1, 12, 4, by norm_num⟩
private theorem exists_309 (hc : ¬16 ∣ 309) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=309 :=
  by exact ⟨5, by decide, 0, 2, 17, by norm_num⟩
private theorem exists_310 (hc : ¬16 ∣ 310) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=310 :=
  by exact ⟨2, by decide, 1, 5, 16, by norm_num⟩
private theorem exists_311 (hc : ¬16 ∣ 311) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=311 :=
  by exact ⟨2, by decide, 1, 3, 17, by norm_num⟩
private theorem exists_312 (hc : ¬16 ∣ 312) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=312 :=
  by exact ⟨13, by decide, 1, 2, 16, by norm_num⟩
private theorem exists_313 (hc : ¬16 ∣ 313) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=313 :=
  by exact ⟨2, by decide, 0, 12, 5, by norm_num⟩
private theorem exists_314 (hc : ¬16 ∣ 314) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=314 :=
  by exact ⟨10, by decide, 0, 5, 8, by norm_num⟩
private theorem exists_315 (hc : ¬16 ∣ 315) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=315 :=
  by exact ⟨2, by decide, 2, 11, 3, by norm_num⟩
private theorem exists_316 (hc : ¬16 ∣ 316) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=316 :=
  by exact ⟨74, by decide, 1, 2, 4, by norm_num⟩
private theorem exists_317 (hc : ¬16 ∣ 317) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=317 :=
  by exact ⟨2, by decide, 1, 12, 5, by norm_num⟩
private theorem exists_318 (hc : ¬16 ∣ 318) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=318 :=
  by exact ⟨5, by decide, 2, 7, 3, by norm_num⟩
private theorem exists_319 (hc : ¬16 ∣ 319) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=319 :=
  by exact ⟨10, by decide, 1, 3, 15, by norm_num⟩
private theorem exists_320 (hc : ¬16 ∣ 320) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=320 :=
  absurd hc (by decide)
private theorem exists_321 (hc : ¬16 ∣ 321) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=321 :=
  by exact ⟨2, by decide, 0, 4, 17, by norm_num⟩
private theorem exists_322 (hc : ¬16 ∣ 322) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=322 :=
  by exact ⟨2, by decide, 2, 1, 16, by norm_num⟩
private theorem exists_323 (hc : ¬16 ∣ 323) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=323 :=
  by exact ⟨2, by decide, 0, 7, 15, by norm_num⟩
private theorem exists_324 (hc : ¬16 ∣ 324) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=324 :=
  by exact ⟨2, by decide, 0, 0, 18, by norm_num⟩
private theorem exists_325 (hc : ¬16 ∣ 325) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=325 :=
  by exact ⟨2, by decide, 1, 4, 17, by norm_num⟩
private theorem exists_326 (hc : ¬16 ∣ 326) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=326 :=
  by exact ⟨2, by decide, 0, 1, 18, by norm_num⟩
private theorem exists_327 (hc : ¬16 ∣ 327) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=327 :=
  by exact ⟨2, by decide, 1, 7, 15, by norm_num⟩
private theorem exists_328 (hc : ¬16 ∣ 328) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=328 :=
  by exact ⟨2, by decide, 0, 6, 16, by norm_num⟩
private theorem exists_329 (hc : ¬16 ∣ 329) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=329 :=
  by exact ⟨5, by decide, 0, 1, 18, by norm_num⟩
private theorem exists_330 (hc : ¬16 ∣ 330) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=330 :=
  by exact ⟨2, by decide, 1, 1, 18, by norm_num⟩
private theorem exists_331 (hc : ¬16 ∣ 331) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=331 :=
  by exact ⟨2, by decide, 0, 9, 13, by norm_num⟩
private theorem exists_332 (hc : ¬16 ∣ 332) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=332 :=
  by exact ⟨2, by decide, 0, 2, 18, by norm_num⟩
private theorem exists_333 (hc : ¬16 ∣ 333) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=333 :=
  by exact ⟨2, by decide, 3, 0, 3, by norm_num⟩
private theorem exists_334 (hc : ¬16 ∣ 334) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=334 :=
  by exact ⟨5, by decide, 0, 3, 17, by norm_num⟩
private theorem exists_335 (hc : ¬16 ∣ 335) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=335 :=
  by exact ⟨2, by decide, 1, 9, 13, by norm_num⟩
private theorem exists_336 (hc : ¬16 ∣ 336) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=336 :=
  absurd hc (by decide)
private theorem exists_337 (hc : ¬16 ∣ 337) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=337 :=
  by exact ⟨2, by decide, 0, 12, 7, by norm_num⟩
private theorem exists_338 (hc : ¬16 ∣ 338) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=338 :=
  by exact ⟨2, by decide, 0, 13, 0, by norm_num⟩
private theorem exists_339 (hc : ¬16 ∣ 339) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=339 :=
  by exact ⟨2, by decide, 0, 5, 17, by norm_num⟩
private theorem exists_340 (hc : ¬16 ∣ 340) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=340 :=
  by exact ⟨2, by decide, 3, 0, 4, by norm_num⟩
private theorem exists_341 (hc : ¬16 ∣ 341) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=341 :=
  by exact ⟨2, by decide, 1, 12, 7, by norm_num⟩
private theorem exists_342 (hc : ¬16 ∣ 342) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=342 :=
  by exact ⟨2, by decide, 0, 3, 18, by norm_num⟩
private theorem exists_343 (hc : ¬16 ∣ 343) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=343 :=
  by exact ⟨2, by decide, 1, 5, 17, by norm_num⟩
private theorem exists_344 (hc : ¬16 ∣ 344) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=344 :=
  by exact ⟨2, by decide, 0, 10, 12, by norm_num⟩
private theorem exists_345 (hc : ¬16 ∣ 345) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=345 :=
  by exact ⟨2, by decide, 2, 10, 9, by norm_num⟩
private theorem exists_346 (hc : ¬16 ∣ 346) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=346 :=
  by exact ⟨2, by decide, 1, 3, 18, by norm_num⟩
private theorem exists_347 (hc : ¬16 ∣ 347) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=347 :=
  by exact ⟨2, by decide, 0, 13, 3, by norm_num⟩
private theorem exists_348 (hc : ¬16 ∣ 348) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=348 :=
  by exact ⟨2, by decide, 1, 10, 12, by norm_num⟩
private theorem exists_349 (hc : ¬16 ∣ 349) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=349 :=
  by exact ⟨2, by decide, 3, 0, 5, by norm_num⟩
private theorem exists_350 (hc : ¬16 ∣ 350) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=350 :=
  by exact ⟨5, by decide, 0, 5, 15, by norm_num⟩
private theorem exists_351 (hc : ¬16 ∣ 351) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=351 :=
  by exact ⟨2, by decide, 1, 13, 3, by norm_num⟩
private theorem exists_352 (hc : ¬16 ∣ 352) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=352 :=
  absurd hc (by decide)
private theorem exists_353 (hc : ¬16 ∣ 353) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=353 :=
  by exact ⟨2, by decide, 0, 8, 15, by norm_num⟩
private theorem exists_354 (hc : ¬16 ∣ 354) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=354 :=
  by exact ⟨2, by decide, 0, 7, 16, by norm_num⟩
private theorem exists_355 (hc : ¬16 ∣ 355) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=355 :=
  by exact ⟨2, by decide, 2, 1, 17, by norm_num⟩
private theorem exists_356 (hc : ¬16 ∣ 356) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=356 :=
  by exact ⟨2, by decide, 0, 4, 18, by norm_num⟩
private theorem exists_357 (hc : ¬16 ∣ 357) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=357 :=
  by exact ⟨2, by decide, 1, 8, 15, by norm_num⟩
private theorem exists_358 (hc : ¬16 ∣ 358) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=358 :=
  by exact ⟨2, by decide, 0, 9, 14, by norm_num⟩
private theorem exists_359 (hc : ¬16 ∣ 359) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=359 :=
  by exact ⟨10, by decide, 3, 1, 5, by norm_num⟩
private theorem exists_360 (hc : ¬16 ∣ 360) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=360 :=
  by exact ⟨2, by decide, 1, 4, 18, by norm_num⟩
private theorem exists_361 (hc : ¬16 ∣ 361) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=361 :=
  by exact ⟨2, by decide, 0, 0, 19, by norm_num⟩
private theorem exists_362 (hc : ¬16 ∣ 362) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=362 :=
  by exact ⟨2, by decide, 1, 9, 14, by norm_num⟩
private theorem exists_363 (hc : ¬16 ∣ 363) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=363 :=
  by exact ⟨2, by decide, 0, 1, 19, by norm_num⟩
private theorem exists_364 (hc : ¬16 ∣ 364) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=364 :=
  by exact ⟨2, by decide, 2, 10, 10, by norm_num⟩
private theorem exists_365 (hc : ¬16 ∣ 365) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=365 :=
  by exact ⟨2, by decide, 1, 0, 19, by norm_num⟩
private theorem exists_366 (hc : ¬16 ∣ 366) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=366 :=
  by exact ⟨5, by decide, 0, 1, 19, by norm_num⟩
private theorem exists_367 (hc : ¬16 ∣ 367) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=367 :=
  by exact ⟨2, by decide, 1, 1, 19, by norm_num⟩
private theorem exists_368 (hc : ¬16 ∣ 368) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=368 :=
  absurd hc (by decide)
private theorem exists_369 (hc : ¬16 ∣ 369) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=369 :=
  by exact ⟨2, by decide, 0, 2, 19, by norm_num⟩
private theorem exists_370 (hc : ¬16 ∣ 370) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=370 :=
  by exact ⟨2, by decide, 2, 5, 16, by norm_num⟩
private theorem exists_371 (hc : ¬16 ∣ 371) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=371 :=
  by exact ⟨2, by decide, 2, 3, 17, by norm_num⟩
private theorem exists_372 (hc : ¬16 ∣ 372) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=372 :=
  by exact ⟨2, by decide, 3, 4, 4, by norm_num⟩
private theorem exists_373 (hc : ¬16 ∣ 373) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=373 :=
  by exact ⟨2, by decide, 1, 2, 19, by norm_num⟩
private theorem exists_374 (hc : ¬16 ∣ 374) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=374 :=
  by exact ⟨2, by decide, 0, 5, 18, by norm_num⟩
private theorem exists_375 (hc : ¬16 ∣ 375) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=375 :=
  by exact ⟨2, by decide, 3, 1, 7, by norm_num⟩
private theorem exists_376 (hc : ¬16 ∣ 376) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=376 :=
  by exact ⟨5, by decide, 0, 6, 14, by norm_num⟩
private theorem exists_377 (hc : ¬16 ∣ 377) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=377 :=
  by exact ⟨2, by decide, 2, 12, 5, by norm_num⟩
private theorem exists_378 (hc : ¬16 ∣ 378) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=378 :=
  by exact ⟨2, by decide, 1, 5, 18, by norm_num⟩
private theorem exists_379 (hc : ¬16 ∣ 379) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=379 :=
  by exact ⟨2, by decide, 0, 3, 19, by norm_num⟩
private theorem exists_380 (hc : ¬16 ∣ 380) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=380 :=
  by exact ⟨5, by decide, 1, 6, 14, by norm_num⟩
private theorem exists_381 (hc : ¬16 ∣ 381) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=381 :=
  by exact ⟨2, by decide, 3, 2, 7, by norm_num⟩
private theorem exists_382 (hc : ¬16 ∣ 382) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=382 :=
  by exact ⟨218, by decide, 2, 1, 10, by norm_num⟩
private theorem exists_383 (hc : ¬16 ∣ 383) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=383 :=
  by exact ⟨2, by decide, 1, 3, 19, by norm_num⟩
private theorem exists_384 (hc : ¬16 ∣ 384) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=384 :=
  absurd hc (by decide)
private theorem exists_385 (hc : ¬16 ∣ 385) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=385 :=
  by exact ⟨2, by decide, 2, 4, 17, by norm_num⟩
private theorem exists_386 (hc : ¬16 ∣ 386) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=386 :=
  by exact ⟨2, by decide, 0, 11, 12, by norm_num⟩
private theorem exists_387 (hc : ¬16 ∣ 387) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=387 :=
  by exact ⟨2, by decide, 0, 7, 17, by norm_num⟩
private theorem exists_388 (hc : ¬16 ∣ 388) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=388 :=
  by exact ⟨2, by decide, 0, 12, 10, by norm_num⟩
private theorem exists_389 (hc : ¬16 ∣ 389) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=389 :=
  by exact ⟨5, by decide, 0, 7, 12, by norm_num⟩
private theorem exists_390 (hc : ¬16 ∣ 390) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=390 :=
  by exact ⟨2, by decide, 1, 11, 12, by norm_num⟩
private theorem exists_391 (hc : ¬16 ∣ 391) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=391 :=
  by exact ⟨2, by decide, 1, 7, 17, by norm_num⟩
private theorem exists_392 (hc : ¬16 ∣ 392) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=392 :=
  by exact ⟨2, by decide, 0, 14, 0, by norm_num⟩
private theorem exists_393 (hc : ¬16 ∣ 393) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=393 :=
  by exact ⟨2, by decide, 0, 4, 19, by norm_num⟩
private theorem exists_394 (hc : ¬16 ∣ 394) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=394 :=
  by exact ⟨5, by decide, 3, 3, 5, by norm_num⟩
private theorem exists_395 (hc : ¬16 ∣ 395) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=395 :=
  by exact ⟨2, by decide, 2, 9, 13, by norm_num⟩
private theorem exists_396 (hc : ¬16 ∣ 396) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=396 :=
  by exact ⟨2, by decide, 0, 6, 18, by norm_num⟩
private theorem exists_397 (hc : ¬16 ∣ 397) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=397 :=
  by exact ⟨2, by decide, 1, 4, 19, by norm_num⟩
private theorem exists_398 (hc : ¬16 ∣ 398) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=398 :=
  by exact ⟨5, by decide, 2, 3, 17, by norm_num⟩
private theorem exists_399 (hc : ¬16 ∣ 399) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=399 :=
  by exact ⟨2, by decide, 3, 5, 5, by norm_num⟩
private theorem exists_400 (hc : ¬16 ∣ 400) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=400 :=
  absurd hc (by decide)
private theorem exists_401 (hc : ¬16 ∣ 401) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=401 :=
  by exact ⟨2, by decide, 0, 14, 3, by norm_num⟩
private theorem exists_402 (hc : ¬16 ∣ 402) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=402 :=
  by exact ⟨2, by decide, 0, 1, 20, by norm_num⟩
private theorem exists_403 (hc : ¬16 ∣ 403) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=403 :=
  by exact ⟨2, by decide, 2, 5, 17, by norm_num⟩
private theorem exists_404 (hc : ¬16 ∣ 404) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=404 :=
  by exact ⟨2, by decide, 1, 0, 20, by norm_num⟩
private theorem exists_405 (hc : ¬16 ∣ 405) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=405 :=
  by exact ⟨2, by decide, 1, 14, 3, by norm_num⟩
private theorem exists_406 (hc : ¬16 ∣ 406) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=406 :=
  by exact ⟨2, by decide, 1, 1, 20, by norm_num⟩
private theorem exists_407 (hc : ¬16 ∣ 407) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=407 :=
  by exact ⟨2, by decide, 3, 1, 9, by norm_num⟩
private theorem exists_408 (hc : ¬16 ∣ 408) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=408 :=
  by exact ⟨2, by decide, 0, 2, 20, by norm_num⟩
private theorem exists_409 (hc : ¬16 ∣ 409) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=409 :=
  by exact ⟨2, by decide, 0, 12, 11, by norm_num⟩
private theorem exists_410 (hc : ¬16 ∣ 410) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=410 :=
  by exact ⟨2, by decide, 3, 5, 6, by norm_num⟩
private theorem exists_411 (hc : ¬16 ∣ 411) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=411 :=
  by exact ⟨2, by decide, 0, 5, 19, by norm_num⟩
private theorem exists_412 (hc : ¬16 ∣ 412) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=412 :=
  by exact ⟨2, by decide, 1, 2, 20, by norm_num⟩
private theorem exists_413 (hc : ¬16 ∣ 413) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=413 :=
  by exact ⟨2, by decide, 1, 12, 11, by norm_num⟩
private theorem exists_414 (hc : ¬16 ∣ 414) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=414 :=
  by exact ⟨5, by decide, 0, 5, 17, by norm_num⟩
private theorem exists_415 (hc : ¬16 ∣ 415) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=415 :=
  by exact ⟨2, by decide, 1, 5, 19, by norm_num⟩
private theorem exists_416 (hc : ¬16 ∣ 416) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=416 :=
  absurd hc (by decide)
private theorem exists_417 (hc : ¬16 ∣ 417) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=417 :=
  by exact ⟨2, by decide, 0, 8, 17, by norm_num⟩
private theorem exists_418 (hc : ¬16 ∣ 418) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=418 :=
  by exact ⟨2, by decide, 0, 3, 20, by norm_num⟩
private theorem exists_419 (hc : ¬16 ∣ 419) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=419 :=
  by exact ⟨2, by decide, 0, 13, 9, by norm_num⟩
private theorem exists_420 (hc : ¬16 ∣ 420) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=420 :=
  by exact ⟨2, by decide, 2, 4, 18, by norm_num⟩
private theorem exists_421 (hc : ¬16 ∣ 421) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=421 :=
  by exact ⟨2, by decide, 1, 8, 17, by norm_num⟩
private theorem exists_422 (hc : ¬16 ∣ 422) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=422 :=
  by exact ⟨2, by decide, 0, 7, 18, by norm_num⟩
private theorem exists_423 (hc : ¬16 ∣ 423) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=423 :=
  by exact ⟨2, by decide, 1, 13, 9, by norm_num⟩
private theorem exists_424 (hc : ¬16 ∣ 424) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=424 :=
  by exact ⟨2, by decide, 3, 0, 10, by norm_num⟩
private theorem exists_425 (hc : ¬16 ∣ 425) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=425 :=
  by exact ⟨2, by decide, 0, 10, 15, by norm_num⟩
private theorem exists_426 (hc : ¬16 ∣ 426) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=426 :=
  by exact ⟨2, by decide, 1, 7, 18, by norm_num⟩
private theorem exists_427 (hc : ¬16 ∣ 427) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=427 :=
  by exact ⟨2, by decide, 2, 1, 19, by norm_num⟩
private theorem exists_428 (hc : ¬16 ∣ 428) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=428 :=
  by exact ⟨2, by decide, 0, 14, 6, by norm_num⟩
private theorem exists_429 (hc : ¬16 ∣ 429) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=429 :=
  by exact ⟨2, by decide, 1, 10, 15, by norm_num⟩
private theorem exists_430 (hc : ¬16 ∣ 430) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=430 :=
  by exact ⟨5, by decide, 0, 9, 5, by norm_num⟩
private theorem exists_431 (hc : ¬16 ∣ 431) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=431 :=
  by exact ⟨2, by decide, 3, 7, 3, by norm_num⟩
private theorem exists_432 (hc : ¬16 ∣ 432) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=432 :=
  absurd hc (by decide)
private theorem exists_433 (hc : ¬16 ∣ 433) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=433 :=
  by exact ⟨2, by decide, 0, 6, 19, by norm_num⟩
private theorem exists_434 (hc : ¬16 ∣ 434) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=434 :=
  by exact ⟨5, by decide, 1, 9, 5, by norm_num⟩
private theorem exists_435 (hc : ¬16 ∣ 435) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=435 :=
  by exact ⟨10, by decide, 2, 1, 19, by norm_num⟩
private theorem exists_436 (hc : ¬16 ∣ 436) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=436 :=
  by exact ⟨2, by decide, 1, 4, 20, by norm_num⟩
private theorem exists_437 (hc : ¬16 ∣ 437) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=437 :=
  by exact ⟨2, by decide, 1, 6, 19, by norm_num⟩
private theorem exists_438 (hc : ¬16 ∣ 438) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=438 :=
  by exact ⟨2, by decide, 0, 11, 14, by norm_num⟩
private theorem exists_439 (hc : ¬16 ∣ 439) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=439 :=
  by exact ⟨10, by decide, 3, 3, 5, by norm_num⟩
private theorem exists_440 (hc : ¬16 ∣ 440) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=440 :=
  by exact ⟨5, by decide, 1, 6, 16, by norm_num⟩
private theorem exists_441 (hc : ¬16 ∣ 441) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=441 :=
  by exact ⟨2, by decide, 0, 0, 21, by norm_num⟩
private theorem exists_442 (hc : ¬16 ∣ 442) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=442 :=
  by exact ⟨2, by decide, 1, 11, 14, by norm_num⟩
private theorem exists_443 (hc : ¬16 ∣ 443) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=443 :=
  by exact ⟨2, by decide, 0, 1, 21, by norm_num⟩
private theorem exists_444 (hc : ¬16 ∣ 444) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=444 :=
  by exact ⟨5, by decide, 3, 2, 10, by norm_num⟩
private theorem exists_445 (hc : ¬16 ∣ 445) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=445 :=
  by exact ⟨2, by decide, 1, 0, 21, by norm_num⟩
private theorem exists_446 (hc : ¬16 ∣ 446) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=446 :=
  by exact ⟨5, by decide, 0, 1, 21, by norm_num⟩
private theorem exists_447 (hc : ¬16 ∣ 447) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=447 :=
  by exact ⟨2, by decide, 1, 1, 21, by norm_num⟩
private theorem exists_448 (hc : ¬16 ∣ 448) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=448 :=
  absurd hc (by decide)
private theorem exists_449 (hc : ¬16 ∣ 449) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=449 :=
  by exact ⟨2, by decide, 0, 2, 21, by norm_num⟩
private theorem exists_450 (hc : ¬16 ∣ 450) : ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=450 :=
  by exact ⟨2, by decide, 0, 5, 20, by norm_num⟩

private theorem block_301_325 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 325) (h0 : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact exists_301 h0
  · exact exists_302 h0
  · exact exists_303 h0
  · exact exists_304 h0
  · exact exists_305 h0
  · exact exists_306 h0
  · exact exists_307 h0
  · exact exists_308 h0
  · exact exists_309 h0
  · exact exists_310 h0
  · exact exists_311 h0
  · exact exists_312 h0
  · exact exists_313 h0
  · exact exists_314 h0
  · exact exists_315 h0
  · exact exists_316 h0
  · exact exists_317 h0
  · exact exists_318 h0
  · exact exists_319 h0
  · exact exists_320 h0
  · exact exists_321 h0
  · exact exists_322 h0
  · exact exists_323 h0
  · exact exists_324 h0
  · exact exists_325 h0
private theorem block_326_350 (n : ℕ) (hlo : 326 ≤ n) (hhi : n ≤ 350) (h0 : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact exists_326 h0
  · exact exists_327 h0
  · exact exists_328 h0
  · exact exists_329 h0
  · exact exists_330 h0
  · exact exists_331 h0
  · exact exists_332 h0
  · exact exists_333 h0
  · exact exists_334 h0
  · exact exists_335 h0
  · exact exists_336 h0
  · exact exists_337 h0
  · exact exists_338 h0
  · exact exists_339 h0
  · exact exists_340 h0
  · exact exists_341 h0
  · exact exists_342 h0
  · exact exists_343 h0
  · exact exists_344 h0
  · exact exists_345 h0
  · exact exists_346 h0
  · exact exists_347 h0
  · exact exists_348 h0
  · exact exists_349 h0
  · exact exists_350 h0
private theorem block_351_375 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 375) (h0 : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact exists_351 h0
  · exact exists_352 h0
  · exact exists_353 h0
  · exact exists_354 h0
  · exact exists_355 h0
  · exact exists_356 h0
  · exact exists_357 h0
  · exact exists_358 h0
  · exact exists_359 h0
  · exact exists_360 h0
  · exact exists_361 h0
  · exact exists_362 h0
  · exact exists_363 h0
  · exact exists_364 h0
  · exact exists_365 h0
  · exact exists_366 h0
  · exact exists_367 h0
  · exact exists_368 h0
  · exact exists_369 h0
  · exact exists_370 h0
  · exact exists_371 h0
  · exact exists_372 h0
  · exact exists_373 h0
  · exact exists_374 h0
  · exact exists_375 h0
private theorem block_376_400 (n : ℕ) (hlo : 376 ≤ n) (hhi : n ≤ 400) (h0 : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact exists_376 h0
  · exact exists_377 h0
  · exact exists_378 h0
  · exact exists_379 h0
  · exact exists_380 h0
  · exact exists_381 h0
  · exact exists_382 h0
  · exact exists_383 h0
  · exact exists_384 h0
  · exact exists_385 h0
  · exact exists_386 h0
  · exact exists_387 h0
  · exact exists_388 h0
  · exact exists_389 h0
  · exact exists_390 h0
  · exact exists_391 h0
  · exact exists_392 h0
  · exact exists_393 h0
  · exact exists_394 h0
  · exact exists_395 h0
  · exact exists_396 h0
  · exact exists_397 h0
  · exact exists_398 h0
  · exact exists_399 h0
  · exact exists_400 h0
private theorem block_401_425 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 425) (h0 : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact exists_401 h0
  · exact exists_402 h0
  · exact exists_403 h0
  · exact exists_404 h0
  · exact exists_405 h0
  · exact exists_406 h0
  · exact exists_407 h0
  · exact exists_408 h0
  · exact exists_409 h0
  · exact exists_410 h0
  · exact exists_411 h0
  · exact exists_412 h0
  · exact exists_413 h0
  · exact exists_414 h0
  · exact exists_415 h0
  · exact exists_416 h0
  · exact exists_417 h0
  · exact exists_418 h0
  · exact exists_419 h0
  · exact exists_420 h0
  · exact exists_421 h0
  · exact exists_422 h0
  · exact exists_423 h0
  · exact exists_424 h0
  · exact exists_425 h0
private theorem block_426_450 (n : ℕ) (hlo : 426 ≤ n) (hhi : n ≤ 450) (h0 : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact exists_426 h0
  · exact exists_427 h0
  · exact exists_428 h0
  · exact exists_429 h0
  · exact exists_430 h0
  · exact exists_431 h0
  · exact exists_432 h0
  · exact exists_433 h0
  · exact exists_434 h0
  · exact exists_435 h0
  · exact exists_436 h0
  · exact exists_437 h0
  · exact exists_438 h0
  · exact exists_439 h0
  · exact exists_440 h0
  · exact exists_441 h0
  · exact exists_442 h0
  · exact exists_443 h0
  · exact exists_444 h0
  · exact exists_445 h0
  · exact exists_446 h0
  · exact exists_447 h0
  · exact exists_448 h0
  · exact exists_449 h0
  · exact exists_450 h0

private theorem of_range (n : ℕ) (hlo : 301 ≤ n) (hN : n ≤ 450) (h0 : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 326 with h326 | h326
  · exact block_301_325 n hlo (Nat.lt_succ_iff.mp h326) h0
  rcases Nat.lt_or_ge n 351 with h351 | h351
  · exact block_326_350 n h326 (Nat.lt_succ_iff.mp h351) h0
  rcases Nat.lt_or_ge n 376 with h376 | h376
  · exact block_351_375 n h351 (Nat.lt_succ_iff.mp h376) h0
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact block_376_400 n h376 (Nat.lt_succ_iff.mp h401) h0
  rcases Nat.lt_or_ge n 426 with h426 | h426
  · exact block_401_425 n h401 (Nat.lt_succ_iff.mp h426) h0
  exact block_426_450 n h426 hN h0

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 450 → ¬16 ∣ n → ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n

def H2 : Prop := ∀ n : ℕ, 450 < n → ¬16 ∣ n → ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 301 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a282972_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 450
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a282972_R1_H1_R1_H2_R1_H2_R1
