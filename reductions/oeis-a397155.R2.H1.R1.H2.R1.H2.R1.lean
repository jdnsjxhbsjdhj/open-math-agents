import OMAReductions.R_oeis_a397155_R2_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a397155.R2.H1.R1.H2.R1 at n = 421 (cases in [272, 421]). -/

namespace OMA.R_oeis_a397155_R2_H1_R1_H2_R1_H2_R1

private theorem exists_272 (ho : Odd 272) (h1 : 1 < 272) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 272 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_273 (ho : Odd 273) (h1 : 1 < 273) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 273 ^ 3 = 2 * q + r :=
  ⟨5, 20346407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_274 (ho : Odd 274) (h1 : 1 < 274) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 274 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_275 (ho : Odd 275) (h1 : 1 < 275) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 275 ^ 3 = 2 * q + r :=
  ⟨2, 20796871, by norm_num, by norm_num, by norm_num⟩
private theorem exists_276 (ho : Odd 276) (h1 : 1 < 276) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 276 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_277 (ho : Odd 277) (h1 : 1 < 277) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 277 ^ 3 = 2 * q + r :=
  ⟨7, 21253919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_278 (ho : Odd 278) (h1 : 1 < 278) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 278 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_279 (ho : Odd 279) (h1 : 1 < 279) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 279 ^ 3 = 2 * q + r :=
  ⟨5, 21717629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_280 (ho : Odd 280) (h1 : 1 < 280) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 280 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_281 (ho : Odd 281) (h1 : 1 < 281) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 281 ^ 3 = 2 * q + r :=
  ⟨17, 22188007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 (ho : Odd 282) (h1 : 1 < 282) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 282 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_283 (ho : Odd 283) (h1 : 1 < 283) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 283 ^ 3 = 2 * q + r :=
  ⟨43, 22665101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 (ho : Odd 284) (h1 : 1 < 284) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 284 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_285 (ho : Odd 285) (h1 : 1 < 285) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 285 ^ 3 = 2 * q + r :=
  ⟨7, 23149111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_286 (ho : Odd 286) (h1 : 1 < 286) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 286 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_287 (ho : Odd 287) (h1 : 1 < 287) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 287 ^ 3 = 2 * q + r :=
  ⟨3, 23639897, by norm_num, by norm_num, by norm_num⟩
private theorem exists_288 (ho : Odd 288) (h1 : 1 < 288) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 288 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_289 (ho : Odd 289) (h1 : 1 < 289) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 289 ^ 3 = 2 * q + r :=
  ⟨3, 24137563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_290 (ho : Odd 290) (h1 : 1 < 290) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 290 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_291 (ho : Odd 291) (h1 : 1 < 291) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 291 ^ 3 = 2 * q + r :=
  ⟨5, 24642161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_292 (ho : Odd 292) (h1 : 1 < 292) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 292 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_293 (ho : Odd 293) (h1 : 1 < 293) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 293 ^ 3 = 2 * q + r :=
  ⟨29, 25153699, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 (ho : Odd 294) (h1 : 1 < 294) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 294 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_295 (ho : Odd 295) (h1 : 1 < 295) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 295 ^ 3 = 2 * q + r :=
  ⟨13, 25672349, by norm_num, by norm_num, by norm_num⟩
private theorem exists_296 (ho : Odd 296) (h1 : 1 < 296) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 296 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_297 (ho : Odd 297) (h1 : 1 < 297) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 297 ^ 3 = 2 * q + r :=
  ⟨5, 26198063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_298 (ho : Odd 298) (h1 : 1 < 298) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 298 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_299 (ho : Odd 299) (h1 : 1 < 299) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 299 ^ 3 = 2 * q + r :=
  ⟨5, 26730889, by norm_num, by norm_num, by norm_num⟩
private theorem exists_300 (ho : Odd 300) (h1 : 1 < 300) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 300 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_301 (ho : Odd 301) (h1 : 1 < 301) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 301 ^ 3 = 2 * q + r :=
  ⟨67, 27270767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 (ho : Odd 302) (h1 : 1 < 302) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 302 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_303 (ho : Odd 303) (h1 : 1 < 303) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 303 ^ 3 = 2 * q + r :=
  ⟨13, 27818101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 (ho : Odd 304) (h1 : 1 < 304) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 304 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_305 (ho : Odd 305) (h1 : 1 < 305) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 305 ^ 3 = 2 * q + r :=
  ⟨2, 28372621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 (ho : Odd 306) (h1 : 1 < 306) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 306 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_307 (ho : Odd 307) (h1 : 1 < 307) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 307 ^ 3 = 2 * q + r :=
  ⟨67, 28934309, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 (ho : Odd 308) (h1 : 1 < 308) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 308 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_309 (ho : Odd 309) (h1 : 1 < 309) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 309 ^ 3 = 2 * q + r :=
  ⟨29, 29503571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 (ho : Odd 310) (h1 : 1 < 310) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 310 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_311 (ho : Odd 311) (h1 : 1 < 311) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 311 ^ 3 = 2 * q + r :=
  ⟨2, 30080227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 (ho : Odd 312) (h1 : 1 < 312) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 312 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_313 (ho : Odd 313) (h1 : 1 < 313) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 313 ^ 3 = 2 * q + r :=
  ⟨19, 30664259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 (ho : Odd 314) (h1 : 1 < 314) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 314 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_315 (ho : Odd 315) (h1 : 1 < 315) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 315 ^ 3 = 2 * q + r :=
  ⟨17, 31255841, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 (ho : Odd 316) (h1 : 1 < 316) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 316 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_317 (ho : Odd 317) (h1 : 1 < 317) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 317 ^ 3 = 2 * q + r :=
  ⟨3, 31855007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 (ho : Odd 318) (h1 : 1 < 318) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 318 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_319 (ho : Odd 319) (h1 : 1 < 319) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 319 ^ 3 = 2 * q + r :=
  ⟨13, 32461733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 (ho : Odd 320) (h1 : 1 < 320) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 320 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_321 (ho : Odd 321) (h1 : 1 < 321) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 321 ^ 3 = 2 * q + r :=
  ⟨5, 33076151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 (ho : Odd 322) (h1 : 1 < 322) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 322 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_323 (ho : Odd 323) (h1 : 1 < 323) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 323 ^ 3 = 2 * q + r :=
  ⟨5, 33698257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 (ho : Odd 324) (h1 : 1 < 324) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 324 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_325 (ho : Odd 325) (h1 : 1 < 325) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 325 ^ 3 = 2 * q + r :=
  ⟨19, 34328087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 (ho : Odd 326) (h1 : 1 < 326) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 326 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_327 (ho : Odd 327) (h1 : 1 < 327) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 327 ^ 3 = 2 * q + r :=
  ⟨2, 34965779, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 (ho : Odd 328) (h1 : 1 < 328) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 328 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_329 (ho : Odd 329) (h1 : 1 < 329) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 329 ^ 3 = 2 * q + r :=
  ⟨29, 35611231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 (ho : Odd 330) (h1 : 1 < 330) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 330 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_331 (ho : Odd 331) (h1 : 1 < 331) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 331 ^ 3 = 2 * q + r :=
  ⟨7, 36264677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 (ho : Odd 332) (h1 : 1 < 332) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 332 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_333 (ho : Odd 333) (h1 : 1 < 333) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 333 ^ 3 = 2 * q + r :=
  ⟨29, 36925979, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 (ho : Odd 334) (h1 : 1 < 334) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 334 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_335 (ho : Odd 335) (h1 : 1 < 335) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 335 ^ 3 = 2 * q + r :=
  ⟨11, 37595353, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 (ho : Odd 336) (h1 : 1 < 336) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 336 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_337 (ho : Odd 337) (h1 : 1 < 337) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 337 ^ 3 = 2 * q + r :=
  ⟨7, 38272739, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 (ho : Odd 338) (h1 : 1 < 338) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 338 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_339 (ho : Odd 339) (h1 : 1 < 339) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 339 ^ 3 = 2 * q + r :=
  ⟨13, 38958193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 (ho : Odd 340) (h1 : 1 < 340) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 340 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_341 (ho : Odd 341) (h1 : 1 < 341) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 341 ^ 3 = 2 * q + r :=
  ⟨2, 39651817, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 (ho : Odd 342) (h1 : 1 < 342) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 342 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_343 (ho : Odd 343) (h1 : 1 < 343) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 343 ^ 3 = 2 * q + r :=
  ⟨3, 40353601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 (ho : Odd 344) (h1 : 1 < 344) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 344 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_345 (ho : Odd 345) (h1 : 1 < 345) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 345 ^ 3 = 2 * q + r :=
  ⟨7, 41063611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 (ho : Odd 346) (h1 : 1 < 346) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 346 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_347 (ho : Odd 347) (h1 : 1 < 347) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 347 ^ 3 = 2 * q + r :=
  ⟨5, 41781913, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 (ho : Odd 348) (h1 : 1 < 348) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 348 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_349 (ho : Odd 349) (h1 : 1 < 349) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 349 ^ 3 = 2 * q + r :=
  ⟨19, 42508511, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 (ho : Odd 350) (h1 : 1 < 350) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 350 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_351 (ho : Odd 351) (h1 : 1 < 351) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 351 ^ 3 = 2 * q + r :=
  ⟨7, 43243537, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 (ho : Odd 352) (h1 : 1 < 352) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 352 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_353 (ho : Odd 353) (h1 : 1 < 353) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 353 ^ 3 = 2 * q + r :=
  ⟨23, 43986931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 (ho : Odd 354) (h1 : 1 < 354) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 354 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_355 (ho : Odd 355) (h1 : 1 < 355) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 355 ^ 3 = 2 * q + r :=
  ⟨7, 44738861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 (ho : Odd 356) (h1 : 1 < 356) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 356 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_357 (ho : Odd 357) (h1 : 1 < 357) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 357 ^ 3 = 2 * q + r :=
  ⟨23, 45499247, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 (ho : Odd 358) (h1 : 1 < 358) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 358 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_359 (ho : Odd 359) (h1 : 1 < 359) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 359 ^ 3 = 2 * q + r :=
  ⟨3, 46268273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 (ho : Odd 360) (h1 : 1 < 360) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 360 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_361 (ho : Odd 361) (h1 : 1 < 361) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 361 ^ 3 = 2 * q + r :=
  ⟨157, 47045567, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 (ho : Odd 362) (h1 : 1 < 362) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 362 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_363 (ho : Odd 363) (h1 : 1 < 363) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 363 ^ 3 = 2 * q + r :=
  ⟨13, 47832121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 (ho : Odd 364) (h1 : 1 < 364) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 364 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_365 (ho : Odd 365) (h1 : 1 < 365) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 365 ^ 3 = 2 * q + r :=
  ⟨17, 48627091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 (ho : Odd 366) (h1 : 1 < 366) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 366 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_367 (ho : Odd 367) (h1 : 1 < 367) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 367 ^ 3 = 2 * q + r :=
  ⟨61, 49430741, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 (ho : Odd 368) (h1 : 1 < 368) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 368 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_369 (ho : Odd 369) (h1 : 1 < 369) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 369 ^ 3 = 2 * q + r :=
  ⟨13, 50243383, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 (ho : Odd 370) (h1 : 1 < 370) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 370 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_371 (ho : Odd 371) (h1 : 1 < 371) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 371 ^ 3 = 2 * q + r :=
  ⟨11, 51064789, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 (ho : Odd 372) (h1 : 1 < 372) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 372 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_373 (ho : Odd 373) (h1 : 1 < 373) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 373 ^ 3 = 2 * q + r :=
  ⟨79, 51894959, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 (ho : Odd 374) (h1 : 1 < 374) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 374 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_375 (ho : Odd 375) (h1 : 1 < 375) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 375 ^ 3 = 2 * q + r :=
  ⟨47, 52734281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 (ho : Odd 376) (h1 : 1 < 376) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 376 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_377 (ho : Odd 377) (h1 : 1 < 377) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 377 ^ 3 = 2 * q + r :=
  ⟨23, 53582587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 (ho : Odd 378) (h1 : 1 < 378) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 378 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_379 (ho : Odd 379) (h1 : 1 < 379) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 379 ^ 3 = 2 * q + r :=
  ⟨73, 54439793, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 (ho : Odd 380) (h1 : 1 < 380) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 380 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_381 (ho : Odd 381) (h1 : 1 < 381) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 381 ^ 3 = 2 * q + r :=
  ⟨5, 55306331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 (ho : Odd 382) (h1 : 1 < 382) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 382 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_383 (ho : Odd 383) (h1 : 1 < 383) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 383 ^ 3 = 2 * q + r :=
  ⟨2, 56181883, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 (ho : Odd 384) (h1 : 1 < 384) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 384 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_385 (ho : Odd 385) (h1 : 1 < 385) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 385 ^ 3 = 2 * q + r :=
  ⟨3, 57066619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 (ho : Odd 386) (h1 : 1 < 386) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 386 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_387 (ho : Odd 387) (h1 : 1 < 387) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 387 ^ 3 = 2 * q + r :=
  ⟨17, 57960569, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 (ho : Odd 388) (h1 : 1 < 388) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 388 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_389 (ho : Odd 389) (h1 : 1 < 389) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 389 ^ 3 = 2 * q + r :=
  ⟨3, 58863863, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 (ho : Odd 390) (h1 : 1 < 390) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 390 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_391 (ho : Odd 391) (h1 : 1 < 391) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 391 ^ 3 = 2 * q + r :=
  ⟨37, 59776397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 (ho : Odd 392) (h1 : 1 < 392) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 392 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_393 (ho : Odd 393) (h1 : 1 < 393) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 393 ^ 3 = 2 * q + r :=
  ⟨5, 60698447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 (ho : Odd 394) (h1 : 1 < 394) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 394 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_395 (ho : Odd 395) (h1 : 1 < 395) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 395 ^ 3 = 2 * q + r :=
  ⟨11, 61629853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 (ho : Odd 396) (h1 : 1 < 396) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 396 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_397 (ho : Odd 397) (h1 : 1 < 397) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 397 ^ 3 = 2 * q + r :=
  ⟨13, 62570747, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 (ho : Odd 398) (h1 : 1 < 398) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 398 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_399 (ho : Odd 399) (h1 : 1 < 399) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 399 ^ 3 = 2 * q + r :=
  ⟨31, 63521137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 (ho : Odd 400) (h1 : 1 < 400) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 400 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_401 (ho : Odd 401) (h1 : 1 < 401) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 401 ^ 3 = 2 * q + r :=
  ⟨5, 64481191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (ho : Odd 402) (h1 : 1 < 402) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 402 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_403 (ho : Odd 403) (h1 : 1 < 403) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 403 ^ 3 = 2 * q + r :=
  ⟨3, 65450821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 (ho : Odd 404) (h1 : 1 < 404) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 404 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_405 (ho : Odd 405) (h1 : 1 < 405) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 405 ^ 3 = 2 * q + r :=
  ⟨2, 66430121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 (ho : Odd 406) (h1 : 1 < 406) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 406 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_407 (ho : Odd 407) (h1 : 1 < 407) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 407 ^ 3 = 2 * q + r :=
  ⟨2, 67419139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 (ho : Odd 408) (h1 : 1 < 408) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 408 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_409 (ho : Odd 409) (h1 : 1 < 409) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 409 ^ 3 = 2 * q + r :=
  ⟨19, 68417891, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 (ho : Odd 410) (h1 : 1 < 410) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 410 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_411 (ho : Odd 411) (h1 : 1 < 411) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 411 ^ 3 = 2 * q + r :=
  ⟨2, 69426527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 (ho : Odd 412) (h1 : 1 < 412) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 412 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_413 (ho : Odd 413) (h1 : 1 < 413) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 413 ^ 3 = 2 * q + r :=
  ⟨47, 70444903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 (ho : Odd 414) (h1 : 1 < 414) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 414 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_415 (ho : Odd 415) (h1 : 1 < 415) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 415 ^ 3 = 2 * q + r :=
  ⟨37, 71473301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 (ho : Odd 416) (h1 : 1 < 416) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 416 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_417 (ho : Odd 417) (h1 : 1 < 417) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 417 ^ 3 = 2 * q + r :=
  ⟨17, 72511679, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 (ho : Odd 418) (h1 : 1 < 418) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 418 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_419 (ho : Odd 419) (h1 : 1 < 419) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 419 ^ 3 = 2 * q + r :=
  ⟨71, 73559917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 (ho : Odd 420) (h1 : 1 < 420) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 420 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_421 (ho : Odd 421) (h1 : 1 < 421) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 421 ^ 3 = 2 * q + r :=
  ⟨139, 74618183, by norm_num, by norm_num, by norm_num⟩

private theorem block_272_296 (n : ℕ) (hlo : 272 ≤ n) (hhi : n ≤ 296) (h0 : Odd n) (h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_272 h0 h1
  · exact exists_273 h0 h1
  · exact exists_274 h0 h1
  · exact exists_275 h0 h1
  · exact exists_276 h0 h1
  · exact exists_277 h0 h1
  · exact exists_278 h0 h1
  · exact exists_279 h0 h1
  · exact exists_280 h0 h1
  · exact exists_281 h0 h1
  · exact exists_282 h0 h1
  · exact exists_283 h0 h1
  · exact exists_284 h0 h1
  · exact exists_285 h0 h1
  · exact exists_286 h0 h1
  · exact exists_287 h0 h1
  · exact exists_288 h0 h1
  · exact exists_289 h0 h1
  · exact exists_290 h0 h1
  · exact exists_291 h0 h1
  · exact exists_292 h0 h1
  · exact exists_293 h0 h1
  · exact exists_294 h0 h1
  · exact exists_295 h0 h1
  · exact exists_296 h0 h1
private theorem block_297_321 (n : ℕ) (hlo : 297 ≤ n) (hhi : n ≤ 321) (h0 : Odd n) (h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_297 h0 h1
  · exact exists_298 h0 h1
  · exact exists_299 h0 h1
  · exact exists_300 h0 h1
  · exact exists_301 h0 h1
  · exact exists_302 h0 h1
  · exact exists_303 h0 h1
  · exact exists_304 h0 h1
  · exact exists_305 h0 h1
  · exact exists_306 h0 h1
  · exact exists_307 h0 h1
  · exact exists_308 h0 h1
  · exact exists_309 h0 h1
  · exact exists_310 h0 h1
  · exact exists_311 h0 h1
  · exact exists_312 h0 h1
  · exact exists_313 h0 h1
  · exact exists_314 h0 h1
  · exact exists_315 h0 h1
  · exact exists_316 h0 h1
  · exact exists_317 h0 h1
  · exact exists_318 h0 h1
  · exact exists_319 h0 h1
  · exact exists_320 h0 h1
  · exact exists_321 h0 h1
private theorem block_322_346 (n : ℕ) (hlo : 322 ≤ n) (hhi : n ≤ 346) (h0 : Odd n) (h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_322 h0 h1
  · exact exists_323 h0 h1
  · exact exists_324 h0 h1
  · exact exists_325 h0 h1
  · exact exists_326 h0 h1
  · exact exists_327 h0 h1
  · exact exists_328 h0 h1
  · exact exists_329 h0 h1
  · exact exists_330 h0 h1
  · exact exists_331 h0 h1
  · exact exists_332 h0 h1
  · exact exists_333 h0 h1
  · exact exists_334 h0 h1
  · exact exists_335 h0 h1
  · exact exists_336 h0 h1
  · exact exists_337 h0 h1
  · exact exists_338 h0 h1
  · exact exists_339 h0 h1
  · exact exists_340 h0 h1
  · exact exists_341 h0 h1
  · exact exists_342 h0 h1
  · exact exists_343 h0 h1
  · exact exists_344 h0 h1
  · exact exists_345 h0 h1
  · exact exists_346 h0 h1
private theorem block_347_371 (n : ℕ) (hlo : 347 ≤ n) (hhi : n ≤ 371) (h0 : Odd n) (h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_347 h0 h1
  · exact exists_348 h0 h1
  · exact exists_349 h0 h1
  · exact exists_350 h0 h1
  · exact exists_351 h0 h1
  · exact exists_352 h0 h1
  · exact exists_353 h0 h1
  · exact exists_354 h0 h1
  · exact exists_355 h0 h1
  · exact exists_356 h0 h1
  · exact exists_357 h0 h1
  · exact exists_358 h0 h1
  · exact exists_359 h0 h1
  · exact exists_360 h0 h1
  · exact exists_361 h0 h1
  · exact exists_362 h0 h1
  · exact exists_363 h0 h1
  · exact exists_364 h0 h1
  · exact exists_365 h0 h1
  · exact exists_366 h0 h1
  · exact exists_367 h0 h1
  · exact exists_368 h0 h1
  · exact exists_369 h0 h1
  · exact exists_370 h0 h1
  · exact exists_371 h0 h1
private theorem block_372_396 (n : ℕ) (hlo : 372 ≤ n) (hhi : n ≤ 396) (h0 : Odd n) (h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_372 h0 h1
  · exact exists_373 h0 h1
  · exact exists_374 h0 h1
  · exact exists_375 h0 h1
  · exact exists_376 h0 h1
  · exact exists_377 h0 h1
  · exact exists_378 h0 h1
  · exact exists_379 h0 h1
  · exact exists_380 h0 h1
  · exact exists_381 h0 h1
  · exact exists_382 h0 h1
  · exact exists_383 h0 h1
  · exact exists_384 h0 h1
  · exact exists_385 h0 h1
  · exact exists_386 h0 h1
  · exact exists_387 h0 h1
  · exact exists_388 h0 h1
  · exact exists_389 h0 h1
  · exact exists_390 h0 h1
  · exact exists_391 h0 h1
  · exact exists_392 h0 h1
  · exact exists_393 h0 h1
  · exact exists_394 h0 h1
  · exact exists_395 h0 h1
  · exact exists_396 h0 h1
private theorem block_397_421 (n : ℕ) (hlo : 397 ≤ n) (hhi : n ≤ 421) (h0 : Odd n) (h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_397 h0 h1
  · exact exists_398 h0 h1
  · exact exists_399 h0 h1
  · exact exists_400 h0 h1
  · exact exists_401 h0 h1
  · exact exists_402 h0 h1
  · exact exists_403 h0 h1
  · exact exists_404 h0 h1
  · exact exists_405 h0 h1
  · exact exists_406 h0 h1
  · exact exists_407 h0 h1
  · exact exists_408 h0 h1
  · exact exists_409 h0 h1
  · exact exists_410 h0 h1
  · exact exists_411 h0 h1
  · exact exists_412 h0 h1
  · exact exists_413 h0 h1
  · exact exists_414 h0 h1
  · exact exists_415 h0 h1
  · exact exists_416 h0 h1
  · exact exists_417 h0 h1
  · exact exists_418 h0 h1
  · exact exists_419 h0 h1
  · exact exists_420 h0 h1
  · exact exists_421 h0 h1

private theorem of_range (n : ℕ) (hlo : 272 ≤ n) (hN : n ≤ 421) (h0 : Odd n) (h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  rcases Nat.lt_or_ge n 297 with h297 | h297
  · exact block_272_296 n hlo (Nat.lt_succ_iff.mp h297) h0 h1
  rcases Nat.lt_or_ge n 322 with h322 | h322
  · exact block_297_321 n h297 (Nat.lt_succ_iff.mp h322) h0 h1
  rcases Nat.lt_or_ge n 347 with h347 | h347
  · exact block_322_346 n h322 (Nat.lt_succ_iff.mp h347) h0 h1
  rcases Nat.lt_or_ge n 372 with h372 | h372
  · exact block_347_371 n h347 (Nat.lt_succ_iff.mp h372) h0 h1
  rcases Nat.lt_or_ge n 397 with h397 | h397
  · exact block_372_396 n h372 (Nat.lt_succ_iff.mp h397) h0 h1
  exact block_397_421 n h397 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 271 < n → n ≤ 421 → Odd n → 1 < n → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r

def H2 : Prop := ∀ n : ℕ, 421 < n → Odd n → 1 < n → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 272 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a397155_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 421
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a397155_R2_H1_R1_H2_R1_H2_R1
