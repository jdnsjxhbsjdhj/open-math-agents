import OMAReductions.R_oeis_a189025_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a189025.R1.H1.R1.H2.R1 at n = 453 (cases in [304, 453]). -/

namespace OMA.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1

private theorem exists_304 (he : Even 304) : ∃ p : ℕ, p.Prime ∧ p ≤ 304 ∧ (304 - p) ^ 2 < 4 * 304 :=
  ⟨293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 (he : Even 305) : ∃ p : ℕ, p.Prime ∧ p ≤ 305 ∧ (305 - p) ^ 2 < 4 * 305 :=
  absurd he (by decide)
private theorem exists_306 (he : Even 306) : ∃ p : ℕ, p.Prime ∧ p ≤ 306 ∧ (306 - p) ^ 2 < 4 * 306 :=
  ⟨293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 (he : Even 307) : ∃ p : ℕ, p.Prime ∧ p ≤ 307 ∧ (307 - p) ^ 2 < 4 * 307 :=
  absurd he (by decide)
private theorem exists_308 (he : Even 308) : ∃ p : ℕ, p.Prime ∧ p ≤ 308 ∧ (308 - p) ^ 2 < 4 * 308 :=
  ⟨307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 (he : Even 309) : ∃ p : ℕ, p.Prime ∧ p ≤ 309 ∧ (309 - p) ^ 2 < 4 * 309 :=
  absurd he (by decide)
private theorem exists_310 (he : Even 310) : ∃ p : ℕ, p.Prime ∧ p ≤ 310 ∧ (310 - p) ^ 2 < 4 * 310 :=
  ⟨307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 (he : Even 311) : ∃ p : ℕ, p.Prime ∧ p ≤ 311 ∧ (311 - p) ^ 2 < 4 * 311 :=
  absurd he (by decide)
private theorem exists_312 (he : Even 312) : ∃ p : ℕ, p.Prime ∧ p ≤ 312 ∧ (312 - p) ^ 2 < 4 * 312 :=
  ⟨311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 (he : Even 313) : ∃ p : ℕ, p.Prime ∧ p ≤ 313 ∧ (313 - p) ^ 2 < 4 * 313 :=
  absurd he (by decide)
private theorem exists_314 (he : Even 314) : ∃ p : ℕ, p.Prime ∧ p ≤ 314 ∧ (314 - p) ^ 2 < 4 * 314 :=
  ⟨313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 (he : Even 315) : ∃ p : ℕ, p.Prime ∧ p ≤ 315 ∧ (315 - p) ^ 2 < 4 * 315 :=
  absurd he (by decide)
private theorem exists_316 (he : Even 316) : ∃ p : ℕ, p.Prime ∧ p ≤ 316 ∧ (316 - p) ^ 2 < 4 * 316 :=
  ⟨313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 (he : Even 317) : ∃ p : ℕ, p.Prime ∧ p ≤ 317 ∧ (317 - p) ^ 2 < 4 * 317 :=
  absurd he (by decide)
private theorem exists_318 (he : Even 318) : ∃ p : ℕ, p.Prime ∧ p ≤ 318 ∧ (318 - p) ^ 2 < 4 * 318 :=
  ⟨317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 (he : Even 319) : ∃ p : ℕ, p.Prime ∧ p ≤ 319 ∧ (319 - p) ^ 2 < 4 * 319 :=
  absurd he (by decide)
private theorem exists_320 (he : Even 320) : ∃ p : ℕ, p.Prime ∧ p ≤ 320 ∧ (320 - p) ^ 2 < 4 * 320 :=
  ⟨317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 (he : Even 321) : ∃ p : ℕ, p.Prime ∧ p ≤ 321 ∧ (321 - p) ^ 2 < 4 * 321 :=
  absurd he (by decide)
private theorem exists_322 (he : Even 322) : ∃ p : ℕ, p.Prime ∧ p ≤ 322 ∧ (322 - p) ^ 2 < 4 * 322 :=
  ⟨317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 (he : Even 323) : ∃ p : ℕ, p.Prime ∧ p ≤ 323 ∧ (323 - p) ^ 2 < 4 * 323 :=
  absurd he (by decide)
private theorem exists_324 (he : Even 324) : ∃ p : ℕ, p.Prime ∧ p ≤ 324 ∧ (324 - p) ^ 2 < 4 * 324 :=
  ⟨317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 (he : Even 325) : ∃ p : ℕ, p.Prime ∧ p ≤ 325 ∧ (325 - p) ^ 2 < 4 * 325 :=
  absurd he (by decide)
private theorem exists_326 (he : Even 326) : ∃ p : ℕ, p.Prime ∧ p ≤ 326 ∧ (326 - p) ^ 2 < 4 * 326 :=
  ⟨317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 (he : Even 327) : ∃ p : ℕ, p.Prime ∧ p ≤ 327 ∧ (327 - p) ^ 2 < 4 * 327 :=
  absurd he (by decide)
private theorem exists_328 (he : Even 328) : ∃ p : ℕ, p.Prime ∧ p ≤ 328 ∧ (328 - p) ^ 2 < 4 * 328 :=
  ⟨317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 (he : Even 329) : ∃ p : ℕ, p.Prime ∧ p ≤ 329 ∧ (329 - p) ^ 2 < 4 * 329 :=
  absurd he (by decide)
private theorem exists_330 (he : Even 330) : ∃ p : ℕ, p.Prime ∧ p ≤ 330 ∧ (330 - p) ^ 2 < 4 * 330 :=
  ⟨317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 (he : Even 331) : ∃ p : ℕ, p.Prime ∧ p ≤ 331 ∧ (331 - p) ^ 2 < 4 * 331 :=
  absurd he (by decide)
private theorem exists_332 (he : Even 332) : ∃ p : ℕ, p.Prime ∧ p ≤ 332 ∧ (332 - p) ^ 2 < 4 * 332 :=
  ⟨331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 (he : Even 333) : ∃ p : ℕ, p.Prime ∧ p ≤ 333 ∧ (333 - p) ^ 2 < 4 * 333 :=
  absurd he (by decide)
private theorem exists_334 (he : Even 334) : ∃ p : ℕ, p.Prime ∧ p ≤ 334 ∧ (334 - p) ^ 2 < 4 * 334 :=
  ⟨331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 (he : Even 335) : ∃ p : ℕ, p.Prime ∧ p ≤ 335 ∧ (335 - p) ^ 2 < 4 * 335 :=
  absurd he (by decide)
private theorem exists_336 (he : Even 336) : ∃ p : ℕ, p.Prime ∧ p ≤ 336 ∧ (336 - p) ^ 2 < 4 * 336 :=
  ⟨331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 (he : Even 337) : ∃ p : ℕ, p.Prime ∧ p ≤ 337 ∧ (337 - p) ^ 2 < 4 * 337 :=
  absurd he (by decide)
private theorem exists_338 (he : Even 338) : ∃ p : ℕ, p.Prime ∧ p ≤ 338 ∧ (338 - p) ^ 2 < 4 * 338 :=
  ⟨337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 (he : Even 339) : ∃ p : ℕ, p.Prime ∧ p ≤ 339 ∧ (339 - p) ^ 2 < 4 * 339 :=
  absurd he (by decide)
private theorem exists_340 (he : Even 340) : ∃ p : ℕ, p.Prime ∧ p ≤ 340 ∧ (340 - p) ^ 2 < 4 * 340 :=
  ⟨337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 (he : Even 341) : ∃ p : ℕ, p.Prime ∧ p ≤ 341 ∧ (341 - p) ^ 2 < 4 * 341 :=
  absurd he (by decide)
private theorem exists_342 (he : Even 342) : ∃ p : ℕ, p.Prime ∧ p ≤ 342 ∧ (342 - p) ^ 2 < 4 * 342 :=
  ⟨337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 (he : Even 343) : ∃ p : ℕ, p.Prime ∧ p ≤ 343 ∧ (343 - p) ^ 2 < 4 * 343 :=
  absurd he (by decide)
private theorem exists_344 (he : Even 344) : ∃ p : ℕ, p.Prime ∧ p ≤ 344 ∧ (344 - p) ^ 2 < 4 * 344 :=
  ⟨337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 (he : Even 345) : ∃ p : ℕ, p.Prime ∧ p ≤ 345 ∧ (345 - p) ^ 2 < 4 * 345 :=
  absurd he (by decide)
private theorem exists_346 (he : Even 346) : ∃ p : ℕ, p.Prime ∧ p ≤ 346 ∧ (346 - p) ^ 2 < 4 * 346 :=
  ⟨337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 (he : Even 347) : ∃ p : ℕ, p.Prime ∧ p ≤ 347 ∧ (347 - p) ^ 2 < 4 * 347 :=
  absurd he (by decide)
private theorem exists_348 (he : Even 348) : ∃ p : ℕ, p.Prime ∧ p ≤ 348 ∧ (348 - p) ^ 2 < 4 * 348 :=
  ⟨347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 (he : Even 349) : ∃ p : ℕ, p.Prime ∧ p ≤ 349 ∧ (349 - p) ^ 2 < 4 * 349 :=
  absurd he (by decide)
private theorem exists_350 (he : Even 350) : ∃ p : ℕ, p.Prime ∧ p ≤ 350 ∧ (350 - p) ^ 2 < 4 * 350 :=
  ⟨349, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 (he : Even 351) : ∃ p : ℕ, p.Prime ∧ p ≤ 351 ∧ (351 - p) ^ 2 < 4 * 351 :=
  absurd he (by decide)
private theorem exists_352 (he : Even 352) : ∃ p : ℕ, p.Prime ∧ p ≤ 352 ∧ (352 - p) ^ 2 < 4 * 352 :=
  ⟨349, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 (he : Even 353) : ∃ p : ℕ, p.Prime ∧ p ≤ 353 ∧ (353 - p) ^ 2 < 4 * 353 :=
  absurd he (by decide)
private theorem exists_354 (he : Even 354) : ∃ p : ℕ, p.Prime ∧ p ≤ 354 ∧ (354 - p) ^ 2 < 4 * 354 :=
  ⟨353, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 (he : Even 355) : ∃ p : ℕ, p.Prime ∧ p ≤ 355 ∧ (355 - p) ^ 2 < 4 * 355 :=
  absurd he (by decide)
private theorem exists_356 (he : Even 356) : ∃ p : ℕ, p.Prime ∧ p ≤ 356 ∧ (356 - p) ^ 2 < 4 * 356 :=
  ⟨353, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 (he : Even 357) : ∃ p : ℕ, p.Prime ∧ p ≤ 357 ∧ (357 - p) ^ 2 < 4 * 357 :=
  absurd he (by decide)
private theorem exists_358 (he : Even 358) : ∃ p : ℕ, p.Prime ∧ p ≤ 358 ∧ (358 - p) ^ 2 < 4 * 358 :=
  ⟨353, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 (he : Even 359) : ∃ p : ℕ, p.Prime ∧ p ≤ 359 ∧ (359 - p) ^ 2 < 4 * 359 :=
  absurd he (by decide)
private theorem exists_360 (he : Even 360) : ∃ p : ℕ, p.Prime ∧ p ≤ 360 ∧ (360 - p) ^ 2 < 4 * 360 :=
  ⟨359, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 (he : Even 361) : ∃ p : ℕ, p.Prime ∧ p ≤ 361 ∧ (361 - p) ^ 2 < 4 * 361 :=
  absurd he (by decide)
private theorem exists_362 (he : Even 362) : ∃ p : ℕ, p.Prime ∧ p ≤ 362 ∧ (362 - p) ^ 2 < 4 * 362 :=
  ⟨359, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 (he : Even 363) : ∃ p : ℕ, p.Prime ∧ p ≤ 363 ∧ (363 - p) ^ 2 < 4 * 363 :=
  absurd he (by decide)
private theorem exists_364 (he : Even 364) : ∃ p : ℕ, p.Prime ∧ p ≤ 364 ∧ (364 - p) ^ 2 < 4 * 364 :=
  ⟨359, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 (he : Even 365) : ∃ p : ℕ, p.Prime ∧ p ≤ 365 ∧ (365 - p) ^ 2 < 4 * 365 :=
  absurd he (by decide)
private theorem exists_366 (he : Even 366) : ∃ p : ℕ, p.Prime ∧ p ≤ 366 ∧ (366 - p) ^ 2 < 4 * 366 :=
  ⟨359, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 (he : Even 367) : ∃ p : ℕ, p.Prime ∧ p ≤ 367 ∧ (367 - p) ^ 2 < 4 * 367 :=
  absurd he (by decide)
private theorem exists_368 (he : Even 368) : ∃ p : ℕ, p.Prime ∧ p ≤ 368 ∧ (368 - p) ^ 2 < 4 * 368 :=
  ⟨367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 (he : Even 369) : ∃ p : ℕ, p.Prime ∧ p ≤ 369 ∧ (369 - p) ^ 2 < 4 * 369 :=
  absurd he (by decide)
private theorem exists_370 (he : Even 370) : ∃ p : ℕ, p.Prime ∧ p ≤ 370 ∧ (370 - p) ^ 2 < 4 * 370 :=
  ⟨367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 (he : Even 371) : ∃ p : ℕ, p.Prime ∧ p ≤ 371 ∧ (371 - p) ^ 2 < 4 * 371 :=
  absurd he (by decide)
private theorem exists_372 (he : Even 372) : ∃ p : ℕ, p.Prime ∧ p ≤ 372 ∧ (372 - p) ^ 2 < 4 * 372 :=
  ⟨367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 (he : Even 373) : ∃ p : ℕ, p.Prime ∧ p ≤ 373 ∧ (373 - p) ^ 2 < 4 * 373 :=
  absurd he (by decide)
private theorem exists_374 (he : Even 374) : ∃ p : ℕ, p.Prime ∧ p ≤ 374 ∧ (374 - p) ^ 2 < 4 * 374 :=
  ⟨373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 (he : Even 375) : ∃ p : ℕ, p.Prime ∧ p ≤ 375 ∧ (375 - p) ^ 2 < 4 * 375 :=
  absurd he (by decide)
private theorem exists_376 (he : Even 376) : ∃ p : ℕ, p.Prime ∧ p ≤ 376 ∧ (376 - p) ^ 2 < 4 * 376 :=
  ⟨373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 (he : Even 377) : ∃ p : ℕ, p.Prime ∧ p ≤ 377 ∧ (377 - p) ^ 2 < 4 * 377 :=
  absurd he (by decide)
private theorem exists_378 (he : Even 378) : ∃ p : ℕ, p.Prime ∧ p ≤ 378 ∧ (378 - p) ^ 2 < 4 * 378 :=
  ⟨373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 (he : Even 379) : ∃ p : ℕ, p.Prime ∧ p ≤ 379 ∧ (379 - p) ^ 2 < 4 * 379 :=
  absurd he (by decide)
private theorem exists_380 (he : Even 380) : ∃ p : ℕ, p.Prime ∧ p ≤ 380 ∧ (380 - p) ^ 2 < 4 * 380 :=
  ⟨379, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 (he : Even 381) : ∃ p : ℕ, p.Prime ∧ p ≤ 381 ∧ (381 - p) ^ 2 < 4 * 381 :=
  absurd he (by decide)
private theorem exists_382 (he : Even 382) : ∃ p : ℕ, p.Prime ∧ p ≤ 382 ∧ (382 - p) ^ 2 < 4 * 382 :=
  ⟨379, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 (he : Even 383) : ∃ p : ℕ, p.Prime ∧ p ≤ 383 ∧ (383 - p) ^ 2 < 4 * 383 :=
  absurd he (by decide)
private theorem exists_384 (he : Even 384) : ∃ p : ℕ, p.Prime ∧ p ≤ 384 ∧ (384 - p) ^ 2 < 4 * 384 :=
  ⟨383, by norm_num, by norm_num, by norm_num⟩
private theorem exists_385 (he : Even 385) : ∃ p : ℕ, p.Prime ∧ p ≤ 385 ∧ (385 - p) ^ 2 < 4 * 385 :=
  absurd he (by decide)
private theorem exists_386 (he : Even 386) : ∃ p : ℕ, p.Prime ∧ p ≤ 386 ∧ (386 - p) ^ 2 < 4 * 386 :=
  ⟨383, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 (he : Even 387) : ∃ p : ℕ, p.Prime ∧ p ≤ 387 ∧ (387 - p) ^ 2 < 4 * 387 :=
  absurd he (by decide)
private theorem exists_388 (he : Even 388) : ∃ p : ℕ, p.Prime ∧ p ≤ 388 ∧ (388 - p) ^ 2 < 4 * 388 :=
  ⟨383, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 (he : Even 389) : ∃ p : ℕ, p.Prime ∧ p ≤ 389 ∧ (389 - p) ^ 2 < 4 * 389 :=
  absurd he (by decide)
private theorem exists_390 (he : Even 390) : ∃ p : ℕ, p.Prime ∧ p ≤ 390 ∧ (390 - p) ^ 2 < 4 * 390 :=
  ⟨389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 (he : Even 391) : ∃ p : ℕ, p.Prime ∧ p ≤ 391 ∧ (391 - p) ^ 2 < 4 * 391 :=
  absurd he (by decide)
private theorem exists_392 (he : Even 392) : ∃ p : ℕ, p.Prime ∧ p ≤ 392 ∧ (392 - p) ^ 2 < 4 * 392 :=
  ⟨389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 (he : Even 393) : ∃ p : ℕ, p.Prime ∧ p ≤ 393 ∧ (393 - p) ^ 2 < 4 * 393 :=
  absurd he (by decide)
private theorem exists_394 (he : Even 394) : ∃ p : ℕ, p.Prime ∧ p ≤ 394 ∧ (394 - p) ^ 2 < 4 * 394 :=
  ⟨389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 (he : Even 395) : ∃ p : ℕ, p.Prime ∧ p ≤ 395 ∧ (395 - p) ^ 2 < 4 * 395 :=
  absurd he (by decide)
private theorem exists_396 (he : Even 396) : ∃ p : ℕ, p.Prime ∧ p ≤ 396 ∧ (396 - p) ^ 2 < 4 * 396 :=
  ⟨389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 (he : Even 397) : ∃ p : ℕ, p.Prime ∧ p ≤ 397 ∧ (397 - p) ^ 2 < 4 * 397 :=
  absurd he (by decide)
private theorem exists_398 (he : Even 398) : ∃ p : ℕ, p.Prime ∧ p ≤ 398 ∧ (398 - p) ^ 2 < 4 * 398 :=
  ⟨397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 (he : Even 399) : ∃ p : ℕ, p.Prime ∧ p ≤ 399 ∧ (399 - p) ^ 2 < 4 * 399 :=
  absurd he (by decide)
private theorem exists_400 (he : Even 400) : ∃ p : ℕ, p.Prime ∧ p ≤ 400 ∧ (400 - p) ^ 2 < 4 * 400 :=
  ⟨397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_401 (he : Even 401) : ∃ p : ℕ, p.Prime ∧ p ≤ 401 ∧ (401 - p) ^ 2 < 4 * 401 :=
  absurd he (by decide)
private theorem exists_402 (he : Even 402) : ∃ p : ℕ, p.Prime ∧ p ≤ 402 ∧ (402 - p) ^ 2 < 4 * 402 :=
  ⟨401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 (he : Even 403) : ∃ p : ℕ, p.Prime ∧ p ≤ 403 ∧ (403 - p) ^ 2 < 4 * 403 :=
  absurd he (by decide)
private theorem exists_404 (he : Even 404) : ∃ p : ℕ, p.Prime ∧ p ≤ 404 ∧ (404 - p) ^ 2 < 4 * 404 :=
  ⟨401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 (he : Even 405) : ∃ p : ℕ, p.Prime ∧ p ≤ 405 ∧ (405 - p) ^ 2 < 4 * 405 :=
  absurd he (by decide)
private theorem exists_406 (he : Even 406) : ∃ p : ℕ, p.Prime ∧ p ≤ 406 ∧ (406 - p) ^ 2 < 4 * 406 :=
  ⟨401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 (he : Even 407) : ∃ p : ℕ, p.Prime ∧ p ≤ 407 ∧ (407 - p) ^ 2 < 4 * 407 :=
  absurd he (by decide)
private theorem exists_408 (he : Even 408) : ∃ p : ℕ, p.Prime ∧ p ≤ 408 ∧ (408 - p) ^ 2 < 4 * 408 :=
  ⟨401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 (he : Even 409) : ∃ p : ℕ, p.Prime ∧ p ≤ 409 ∧ (409 - p) ^ 2 < 4 * 409 :=
  absurd he (by decide)
private theorem exists_410 (he : Even 410) : ∃ p : ℕ, p.Prime ∧ p ≤ 410 ∧ (410 - p) ^ 2 < 4 * 410 :=
  ⟨409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 (he : Even 411) : ∃ p : ℕ, p.Prime ∧ p ≤ 411 ∧ (411 - p) ^ 2 < 4 * 411 :=
  absurd he (by decide)
private theorem exists_412 (he : Even 412) : ∃ p : ℕ, p.Prime ∧ p ≤ 412 ∧ (412 - p) ^ 2 < 4 * 412 :=
  ⟨409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 (he : Even 413) : ∃ p : ℕ, p.Prime ∧ p ≤ 413 ∧ (413 - p) ^ 2 < 4 * 413 :=
  absurd he (by decide)
private theorem exists_414 (he : Even 414) : ∃ p : ℕ, p.Prime ∧ p ≤ 414 ∧ (414 - p) ^ 2 < 4 * 414 :=
  ⟨409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 (he : Even 415) : ∃ p : ℕ, p.Prime ∧ p ≤ 415 ∧ (415 - p) ^ 2 < 4 * 415 :=
  absurd he (by decide)
private theorem exists_416 (he : Even 416) : ∃ p : ℕ, p.Prime ∧ p ≤ 416 ∧ (416 - p) ^ 2 < 4 * 416 :=
  ⟨409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 (he : Even 417) : ∃ p : ℕ, p.Prime ∧ p ≤ 417 ∧ (417 - p) ^ 2 < 4 * 417 :=
  absurd he (by decide)
private theorem exists_418 (he : Even 418) : ∃ p : ℕ, p.Prime ∧ p ≤ 418 ∧ (418 - p) ^ 2 < 4 * 418 :=
  ⟨409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 (he : Even 419) : ∃ p : ℕ, p.Prime ∧ p ≤ 419 ∧ (419 - p) ^ 2 < 4 * 419 :=
  absurd he (by decide)
private theorem exists_420 (he : Even 420) : ∃ p : ℕ, p.Prime ∧ p ≤ 420 ∧ (420 - p) ^ 2 < 4 * 420 :=
  ⟨419, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 (he : Even 421) : ∃ p : ℕ, p.Prime ∧ p ≤ 421 ∧ (421 - p) ^ 2 < 4 * 421 :=
  absurd he (by decide)
private theorem exists_422 (he : Even 422) : ∃ p : ℕ, p.Prime ∧ p ≤ 422 ∧ (422 - p) ^ 2 < 4 * 422 :=
  ⟨421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 (he : Even 423) : ∃ p : ℕ, p.Prime ∧ p ≤ 423 ∧ (423 - p) ^ 2 < 4 * 423 :=
  absurd he (by decide)
private theorem exists_424 (he : Even 424) : ∃ p : ℕ, p.Prime ∧ p ≤ 424 ∧ (424 - p) ^ 2 < 4 * 424 :=
  ⟨421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 (he : Even 425) : ∃ p : ℕ, p.Prime ∧ p ≤ 425 ∧ (425 - p) ^ 2 < 4 * 425 :=
  absurd he (by decide)
private theorem exists_426 (he : Even 426) : ∃ p : ℕ, p.Prime ∧ p ≤ 426 ∧ (426 - p) ^ 2 < 4 * 426 :=
  ⟨421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 (he : Even 427) : ∃ p : ℕ, p.Prime ∧ p ≤ 427 ∧ (427 - p) ^ 2 < 4 * 427 :=
  absurd he (by decide)
private theorem exists_428 (he : Even 428) : ∃ p : ℕ, p.Prime ∧ p ≤ 428 ∧ (428 - p) ^ 2 < 4 * 428 :=
  ⟨421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 (he : Even 429) : ∃ p : ℕ, p.Prime ∧ p ≤ 429 ∧ (429 - p) ^ 2 < 4 * 429 :=
  absurd he (by decide)
private theorem exists_430 (he : Even 430) : ∃ p : ℕ, p.Prime ∧ p ≤ 430 ∧ (430 - p) ^ 2 < 4 * 430 :=
  ⟨421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 (he : Even 431) : ∃ p : ℕ, p.Prime ∧ p ≤ 431 ∧ (431 - p) ^ 2 < 4 * 431 :=
  absurd he (by decide)
private theorem exists_432 (he : Even 432) : ∃ p : ℕ, p.Prime ∧ p ≤ 432 ∧ (432 - p) ^ 2 < 4 * 432 :=
  ⟨431, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 (he : Even 433) : ∃ p : ℕ, p.Prime ∧ p ≤ 433 ∧ (433 - p) ^ 2 < 4 * 433 :=
  absurd he (by decide)
private theorem exists_434 (he : Even 434) : ∃ p : ℕ, p.Prime ∧ p ≤ 434 ∧ (434 - p) ^ 2 < 4 * 434 :=
  ⟨433, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 (he : Even 435) : ∃ p : ℕ, p.Prime ∧ p ≤ 435 ∧ (435 - p) ^ 2 < 4 * 435 :=
  absurd he (by decide)
private theorem exists_436 (he : Even 436) : ∃ p : ℕ, p.Prime ∧ p ≤ 436 ∧ (436 - p) ^ 2 < 4 * 436 :=
  ⟨433, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 (he : Even 437) : ∃ p : ℕ, p.Prime ∧ p ≤ 437 ∧ (437 - p) ^ 2 < 4 * 437 :=
  absurd he (by decide)
private theorem exists_438 (he : Even 438) : ∃ p : ℕ, p.Prime ∧ p ≤ 438 ∧ (438 - p) ^ 2 < 4 * 438 :=
  ⟨433, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 (he : Even 439) : ∃ p : ℕ, p.Prime ∧ p ≤ 439 ∧ (439 - p) ^ 2 < 4 * 439 :=
  absurd he (by decide)
private theorem exists_440 (he : Even 440) : ∃ p : ℕ, p.Prime ∧ p ≤ 440 ∧ (440 - p) ^ 2 < 4 * 440 :=
  ⟨439, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 (he : Even 441) : ∃ p : ℕ, p.Prime ∧ p ≤ 441 ∧ (441 - p) ^ 2 < 4 * 441 :=
  absurd he (by decide)
private theorem exists_442 (he : Even 442) : ∃ p : ℕ, p.Prime ∧ p ≤ 442 ∧ (442 - p) ^ 2 < 4 * 442 :=
  ⟨439, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 (he : Even 443) : ∃ p : ℕ, p.Prime ∧ p ≤ 443 ∧ (443 - p) ^ 2 < 4 * 443 :=
  absurd he (by decide)
private theorem exists_444 (he : Even 444) : ∃ p : ℕ, p.Prime ∧ p ≤ 444 ∧ (444 - p) ^ 2 < 4 * 444 :=
  ⟨443, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 (he : Even 445) : ∃ p : ℕ, p.Prime ∧ p ≤ 445 ∧ (445 - p) ^ 2 < 4 * 445 :=
  absurd he (by decide)
private theorem exists_446 (he : Even 446) : ∃ p : ℕ, p.Prime ∧ p ≤ 446 ∧ (446 - p) ^ 2 < 4 * 446 :=
  ⟨443, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 (he : Even 447) : ∃ p : ℕ, p.Prime ∧ p ≤ 447 ∧ (447 - p) ^ 2 < 4 * 447 :=
  absurd he (by decide)
private theorem exists_448 (he : Even 448) : ∃ p : ℕ, p.Prime ∧ p ≤ 448 ∧ (448 - p) ^ 2 < 4 * 448 :=
  ⟨443, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 (he : Even 449) : ∃ p : ℕ, p.Prime ∧ p ≤ 449 ∧ (449 - p) ^ 2 < 4 * 449 :=
  absurd he (by decide)
private theorem exists_450 (he : Even 450) : ∃ p : ℕ, p.Prime ∧ p ≤ 450 ∧ (450 - p) ^ 2 < 4 * 450 :=
  ⟨449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 (he : Even 451) : ∃ p : ℕ, p.Prime ∧ p ≤ 451 ∧ (451 - p) ^ 2 < 4 * 451 :=
  absurd he (by decide)
private theorem exists_452 (he : Even 452) : ∃ p : ℕ, p.Prime ∧ p ≤ 452 ∧ (452 - p) ^ 2 < 4 * 452 :=
  ⟨449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 (he : Even 453) : ∃ p : ℕ, p.Prime ∧ p ≤ 453 ∧ (453 - p) ^ 2 < 4 * 453 :=
  absurd he (by decide)

private theorem block_304_328 (n : ℕ) (hlo : 304 ≤ n) (hhi : n ≤ 328) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_326 h0
  · exact exists_327 h0
  · exact exists_328 h0
private theorem block_329_353 (n : ℕ) (hlo : 329 ≤ n) (hhi : n ≤ 353) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_351 h0
  · exact exists_352 h0
  · exact exists_353 h0
private theorem block_354_378 (n : ℕ) (hlo : 354 ≤ n) (hhi : n ≤ 378) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_376 h0
  · exact exists_377 h0
  · exact exists_378 h0
private theorem block_379_403 (n : ℕ) (hlo : 379 ≤ n) (hhi : n ≤ 403) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_401 h0
  · exact exists_402 h0
  · exact exists_403 h0
private theorem block_404_428 (n : ℕ) (hlo : 404 ≤ n) (hhi : n ≤ 428) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_426 h0
  · exact exists_427 h0
  · exact exists_428 h0
private theorem block_429_453 (n : ℕ) (hlo : 429 ≤ n) (hhi : n ≤ 453) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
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
  · exact exists_451 h0
  · exact exists_452 h0
  · exact exists_453 h0

private theorem of_range (n : ℕ) (hlo : 304 ≤ n) (hN : n ≤ 453) (h0 : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  rcases Nat.lt_or_ge n 329 with h329 | h329
  · exact block_304_328 n hlo (Nat.lt_succ_iff.mp h329) h0
  rcases Nat.lt_or_ge n 354 with h354 | h354
  · exact block_329_353 n h329 (Nat.lt_succ_iff.mp h354) h0
  rcases Nat.lt_or_ge n 379 with h379 | h379
  · exact block_354_378 n h354 (Nat.lt_succ_iff.mp h379) h0
  rcases Nat.lt_or_ge n 404 with h404 | h404
  · exact block_379_403 n h379 (Nat.lt_succ_iff.mp h404) h0
  rcases Nat.lt_or_ge n 429 with h429 | h429
  · exact block_404_428 n h404 (Nat.lt_succ_iff.mp h429) h0
  exact block_429_453 n h429 hN h0

def H1 : Prop := ∀ n : ℕ, 303 < n → n ≤ 453 → Even n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n

def H2 : Prop := ∀ n : ℕ, 453 < n → Even n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 304 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a189025_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 453
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1
