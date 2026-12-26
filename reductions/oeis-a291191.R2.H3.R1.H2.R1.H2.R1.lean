import OMAReductions.R_oeis_a291191_R2_H3_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a291191.R2.H3.R1.H2.R1 at n = 460 (cases in [311, 460]). -/

namespace OMA.R_oeis_a291191_R2_H3_R1_H2_R1_H2_R1

private theorem exists_311 (ho : Odd 311) :
    ∃ x y z w : ℕ, 311 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨2, 15, 1, 9, by norm_num, by norm_num⟩
private theorem exists_312 (ho : Odd 312) :
    ∃ x y z w : ℕ, 312 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_313 (ho : Odd 313) :
    ∃ x y z w : ℕ, 313 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 13, 0, 12, by norm_num, by norm_num⟩
private theorem exists_314 (ho : Odd 314) :
    ∃ x y z w : ℕ, 314 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_315 (ho : Odd 315) :
    ∃ x y z w : ℕ, 315 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 16, 3, 7, by norm_num, by norm_num⟩
private theorem exists_316 (ho : Odd 316) :
    ∃ x y z w : ℕ, 316 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_317 (ho : Odd 317) :
    ∃ x y z w : ℕ, 317 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨3, 16, 4, 6, by norm_num, by norm_num⟩
private theorem exists_318 (ho : Odd 318) :
    ∃ x y z w : ℕ, 318 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_319 (ho : Odd 319) :
    ∃ x y z w : ℕ, 319 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 17, 2, 5, by norm_num, by norm_num⟩
private theorem exists_320 (ho : Odd 320) :
    ∃ x y z w : ℕ, 320 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_321 (ho : Odd 321) :
    ∃ x y z w : ℕ, 321 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 17, 4, 4, by norm_num, by norm_num⟩
private theorem exists_322 (ho : Odd 322) :
    ∃ x y z w : ℕ, 322 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_323 (ho : Odd 323) :
    ∃ x y z w : ℕ, 323 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 17, 3, 5, by norm_num, by norm_num⟩
private theorem exists_324 (ho : Odd 324) :
    ∃ x y z w : ℕ, 324 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_325 (ho : Odd 325) :
    ∃ x y z w : ℕ, 325 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 16, 2, 8, by norm_num, by norm_num⟩
private theorem exists_326 (ho : Odd 326) :
    ∃ x y z w : ℕ, 326 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_327 (ho : Odd 327) :
    ∃ x y z w : ℕ, 327 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 17, 1, 6, by norm_num, by norm_num⟩
private theorem exists_328 (ho : Odd 328) :
    ∃ x y z w : ℕ, 328 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_329 (ho : Odd 329) :
    ∃ x y z w : ℕ, 329 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 17, 2, 6, by norm_num, by norm_num⟩
private theorem exists_330 (ho : Odd 330) :
    ∃ x y z w : ℕ, 330 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_331 (ho : Odd 331) :
    ∃ x y z w : ℕ, 331 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 16, 5, 7, by norm_num, by norm_num⟩
private theorem exists_332 (ho : Odd 332) :
    ∃ x y z w : ℕ, 332 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_333 (ho : Odd 333) :
    ∃ x y z w : ℕ, 333 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 18, 2, 2, by norm_num, by norm_num⟩
private theorem exists_334 (ho : Odd 334) :
    ∃ x y z w : ℕ, 334 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_335 (ho : Odd 335) :
    ∃ x y z w : ℕ, 335 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 18, 1, 3, by norm_num, by norm_num⟩
private theorem exists_336 (ho : Odd 336) :
    ∃ x y z w : ℕ, 336 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_337 (ho : Odd 337) :
    ∃ x y z w : ℕ, 337 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 18, 2, 3, by norm_num, by norm_num⟩
private theorem exists_338 (ho : Odd 338) :
    ∃ x y z w : ℕ, 338 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_339 (ho : Odd 339) :
    ∃ x y z w : ℕ, 339 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 17, 1, 7, by norm_num, by norm_num⟩
private theorem exists_340 (ho : Odd 340) :
    ∃ x y z w : ℕ, 340 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_341 (ho : Odd 341) :
    ∃ x y z w : ℕ, 341 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 17, 4, 6, by norm_num, by norm_num⟩
private theorem exists_342 (ho : Odd 342) :
    ∃ x y z w : ℕ, 342 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_343 (ho : Odd 343) :
    ∃ x y z w : ℕ, 343 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 18, 3, 3, by norm_num, by norm_num⟩
private theorem exists_344 (ho : Odd 344) :
    ∃ x y z w : ℕ, 344 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_345 (ho : Odd 345) :
    ∃ x y z w : ℕ, 345 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 18, 2, 4, by norm_num, by norm_num⟩
private theorem exists_346 (ho : Odd 346) :
    ∃ x y z w : ℕ, 346 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_347 (ho : Odd 347) :
    ∃ x y z w : ℕ, 347 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 17, 3, 7, by norm_num, by norm_num⟩
private theorem exists_348 (ho : Odd 348) :
    ∃ x y z w : ℕ, 348 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_349 (ho : Odd 349) :
    ∃ x y z w : ℕ, 349 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 18, 0, 5, by norm_num, by norm_num⟩
private theorem exists_350 (ho : Odd 350) :
    ∃ x y z w : ℕ, 350 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_351 (ho : Odd 351) :
    ∃ x y z w : ℕ, 351 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 18, 1, 5, by norm_num, by norm_num⟩
private theorem exists_352 (ho : Odd 352) :
    ∃ x y z w : ℕ, 352 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_353 (ho : Odd 353) :
    ∃ x y z w : ℕ, 353 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 17, 0, 8, by norm_num, by norm_num⟩
private theorem exists_354 (ho : Odd 354) :
    ∃ x y z w : ℕ, 354 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_355 (ho : Odd 355) :
    ∃ x y z w : ℕ, 355 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨4, 17, 1, 7, by norm_num, by norm_num⟩
private theorem exists_356 (ho : Odd 356) :
    ∃ x y z w : ℕ, 356 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_357 (ho : Odd 357) :
    ∃ x y z w : ℕ, 357 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 17, 2, 8, by norm_num, by norm_num⟩
private theorem exists_358 (ho : Odd 358) :
    ∃ x y z w : ℕ, 358 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_359 (ho : Odd 359) :
    ∃ x y z w : ℕ, 359 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨3, 17, 5, 6, by norm_num, by norm_num⟩
private theorem exists_360 (ho : Odd 360) :
    ∃ x y z w : ℕ, 360 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_361 (ho : Odd 361) :
    ∃ x y z w : ℕ, 361 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 18, 1, 6, by norm_num, by norm_num⟩
private theorem exists_362 (ho : Odd 362) :
    ∃ x y z w : ℕ, 362 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_363 (ho : Odd 363) :
    ∃ x y z w : ℕ, 363 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 17, 5, 7, by norm_num, by norm_num⟩
private theorem exists_364 (ho : Odd 364) :
    ∃ x y z w : ℕ, 364 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_365 (ho : Odd 365) :
    ∃ x y z w : ℕ, 365 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨3, 16, 0, 10, by norm_num, by norm_num⟩
private theorem exists_366 (ho : Odd 366) :
    ∃ x y z w : ℕ, 366 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_367 (ho : Odd 367) :
    ∃ x y z w : ℕ, 367 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨3, 18, 3, 5, by norm_num, by norm_num⟩
private theorem exists_368 (ho : Odd 368) :
    ∃ x y z w : ℕ, 368 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_369 (ho : Odd 369) :
    ∃ x y z w : ℕ, 369 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 17, 4, 8, by norm_num, by norm_num⟩
private theorem exists_370 (ho : Odd 370) :
    ∃ x y z w : ℕ, 370 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_371 (ho : Odd 371) :
    ∃ x y z w : ℕ, 371 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 17, 1, 9, by norm_num, by norm_num⟩
private theorem exists_372 (ho : Odd 372) :
    ∃ x y z w : ℕ, 372 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_373 (ho : Odd 373) :
    ∃ x y z w : ℕ, 373 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 18, 0, 7, by norm_num, by norm_num⟩
private theorem exists_374 (ho : Odd 374) :
    ∃ x y z w : ℕ, 374 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_375 (ho : Odd 375) :
    ∃ x y z w : ℕ, 375 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 18, 5, 5, by norm_num, by norm_num⟩
private theorem exists_376 (ho : Odd 376) :
    ∃ x y z w : ℕ, 376 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_377 (ho : Odd 377) :
    ∃ x y z w : ℕ, 377 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 19, 0, 4, by norm_num, by norm_num⟩
private theorem exists_378 (ho : Odd 378) :
    ∃ x y z w : ℕ, 378 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_379 (ho : Odd 379) :
    ∃ x y z w : ℕ, 379 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 17, 3, 9, by norm_num, by norm_num⟩
private theorem exists_380 (ho : Odd 380) :
    ∃ x y z w : ℕ, 380 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_381 (ho : Odd 381) :
    ∃ x y z w : ℕ, 381 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 19, 2, 4, by norm_num, by norm_num⟩
private theorem exists_382 (ho : Odd 382) :
    ∃ x y z w : ℕ, 382 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_383 (ho : Odd 383) :
    ∃ x y z w : ℕ, 383 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 18, 3, 7, by norm_num, by norm_num⟩
private theorem exists_384 (ho : Odd 384) :
    ∃ x y z w : ℕ, 384 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_385 (ho : Odd 385) :
    ∃ x y z w : ℕ, 385 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨4, 12, 0, 15, by norm_num, by norm_num⟩
private theorem exists_386 (ho : Odd 386) :
    ∃ x y z w : ℕ, 386 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_387 (ho : Odd 387) :
    ∃ x y z w : ℕ, 387 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 19, 1, 5, by norm_num, by norm_num⟩
private theorem exists_388 (ho : Odd 388) :
    ∃ x y z w : ℕ, 388 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_389 (ho : Odd 389) :
    ∃ x y z w : ℕ, 389 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 17, 0, 10, by norm_num, by norm_num⟩
private theorem exists_390 (ho : Odd 390) :
    ∃ x y z w : ℕ, 390 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_391 (ho : Odd 391) :
    ∃ x y z w : ℕ, 391 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨9, 15, 2, 9, by norm_num, by norm_num⟩
private theorem exists_392 (ho : Odd 392) :
    ∃ x y z w : ℕ, 392 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_393 (ho : Odd 393) :
    ∃ x y z w : ℕ, 393 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 17, 2, 10, by norm_num, by norm_num⟩
private theorem exists_394 (ho : Odd 394) :
    ∃ x y z w : ℕ, 394 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_395 (ho : Odd 395) :
    ∃ x y z w : ℕ, 395 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 13, 0, 15, by norm_num, by norm_num⟩
private theorem exists_396 (ho : Odd 396) :
    ∃ x y z w : ℕ, 396 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_397 (ho : Odd 397) :
    ∃ x y z w : ℕ, 397 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 19, 0, 6, by norm_num, by norm_num⟩
private theorem exists_398 (ho : Odd 398) :
    ∃ x y z w : ℕ, 398 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_399 (ho : Odd 399) :
    ∃ x y z w : ℕ, 399 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨3, 17, 1, 10, by norm_num, by norm_num⟩
private theorem exists_400 (ho : Odd 400) :
    ∃ x y z w : ℕ, 400 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_401 (ho : Odd 401) :
    ∃ x y z w : ℕ, 401 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 16, 0, 12, by norm_num, by norm_num⟩
private theorem exists_402 (ho : Odd 402) :
    ∃ x y z w : ℕ, 402 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_403 (ho : Odd 403) :
    ∃ x y z w : ℕ, 403 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 19, 4, 5, by norm_num, by norm_num⟩
private theorem exists_404 (ho : Odd 404) :
    ∃ x y z w : ℕ, 404 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_405 (ho : Odd 405) :
    ∃ x y z w : ℕ, 405 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨2, 19, 2, 6, by norm_num, by norm_num⟩
private theorem exists_406 (ho : Odd 406) :
    ∃ x y z w : ℕ, 406 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_407 (ho : Odd 407) :
    ∃ x y z w : ℕ, 407 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 18, 1, 9, by norm_num, by norm_num⟩
private theorem exists_408 (ho : Odd 408) :
    ∃ x y z w : ℕ, 408 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_409 (ho : Odd 409) :
    ∃ x y z w : ℕ, 409 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨2, 18, 0, 9, by norm_num, by norm_num⟩
private theorem exists_410 (ho : Odd 410) :
    ∃ x y z w : ℕ, 410 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_411 (ho : Odd 411) :
    ∃ x y z w : ℕ, 411 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 17, 1, 11, by norm_num, by norm_num⟩
private theorem exists_412 (ho : Odd 412) :
    ∃ x y z w : ℕ, 412 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_413 (ho : Odd 413) :
    ∃ x y z w : ℕ, 413 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 19, 4, 6, by norm_num, by norm_num⟩
private theorem exists_414 (ho : Odd 414) :
    ∃ x y z w : ℕ, 414 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_415 (ho : Odd 415) :
    ∃ x y z w : ℕ, 415 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 19, 2, 7, by norm_num, by norm_num⟩
private theorem exists_416 (ho : Odd 416) :
    ∃ x y z w : ℕ, 416 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_417 (ho : Odd 417) :
    ∃ x y z w : ℕ, 417 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨10, 13, 2, 12, by norm_num, by norm_num⟩
private theorem exists_418 (ho : Odd 418) :
    ∃ x y z w : ℕ, 418 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_419 (ho : Odd 419) :
    ∃ x y z w : ℕ, 419 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 19, 3, 7, by norm_num, by norm_num⟩
private theorem exists_420 (ho : Odd 420) :
    ∃ x y z w : ℕ, 420 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_421 (ho : Odd 421) :
    ∃ x y z w : ℕ, 421 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 14, 0, 15, by norm_num, by norm_num⟩
private theorem exists_422 (ho : Odd 422) :
    ∃ x y z w : ℕ, 422 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_423 (ho : Odd 423) :
    ∃ x y z w : ℕ, 423 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 19, 5, 6, by norm_num, by norm_num⟩
private theorem exists_424 (ho : Odd 424) :
    ∃ x y z w : ℕ, 424 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_425 (ho : Odd 425) :
    ∃ x y z w : ℕ, 425 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 18, 0, 10, by norm_num, by norm_num⟩
private theorem exists_426 (ho : Odd 426) :
    ∃ x y z w : ℕ, 426 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_427 (ho : Odd 427) :
    ∃ x y z w : ℕ, 427 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 19, 1, 8, by norm_num, by norm_num⟩
private theorem exists_428 (ho : Odd 428) :
    ∃ x y z w : ℕ, 428 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_429 (ho : Odd 429) :
    ∃ x y z w : ℕ, 429 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 19, 2, 8, by norm_num, by norm_num⟩
private theorem exists_430 (ho : Odd 430) :
    ∃ x y z w : ℕ, 430 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_431 (ho : Odd 431) :
    ∃ x y z w : ℕ, 431 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨6, 17, 5, 9, by norm_num, by norm_num⟩
private theorem exists_432 (ho : Odd 432) :
    ∃ x y z w : ℕ, 432 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_433 (ho : Odd 433) :
    ∃ x y z w : ℕ, 433 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 17, 0, 12, by norm_num, by norm_num⟩
private theorem exists_434 (ho : Odd 434) :
    ∃ x y z w : ℕ, 434 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_435 (ho : Odd 435) :
    ∃ x y z w : ℕ, 435 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 19, 3, 8, by norm_num, by norm_num⟩
private theorem exists_436 (ho : Odd 436) :
    ∃ x y z w : ℕ, 436 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_437 (ho : Odd 437) :
    ∃ x y z w : ℕ, 437 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨8, 15, 2, 12, by norm_num, by norm_num⟩
private theorem exists_438 (ho : Odd 438) :
    ∃ x y z w : ℕ, 438 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_439 (ho : Odd 439) :
    ∃ x y z w : ℕ, 439 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨10, 13, 1, 13, by norm_num, by norm_num⟩
private theorem exists_440 (ho : Odd 440) :
    ∃ x y z w : ℕ, 440 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_441 (ho : Odd 441) :
    ∃ x y z w : ℕ, 441 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 20, 4, 5, by norm_num, by norm_num⟩
private theorem exists_442 (ho : Odd 442) :
    ∃ x y z w : ℕ, 442 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_443 (ho : Odd 443) :
    ∃ x y z w : ℕ, 443 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 19, 1, 9, by norm_num, by norm_num⟩
private theorem exists_444 (ho : Odd 444) :
    ∃ x y z w : ℕ, 444 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_445 (ho : Odd 445) :
    ∃ x y z w : ℕ, 445 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 20, 3, 6, by norm_num, by norm_num⟩
private theorem exists_446 (ho : Odd 446) :
    ∃ x y z w : ℕ, 446 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_447 (ho : Odd 447) :
    ∃ x y z w : ℕ, 447 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 19, 2, 9, by norm_num, by norm_num⟩
private theorem exists_448 (ho : Odd 448) :
    ∃ x y z w : ℕ, 448 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_449 (ho : Odd 449) :
    ∃ x y z w : ℕ, 449 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨2, 18, 0, 11, by norm_num, by norm_num⟩
private theorem exists_450 (ho : Odd 450) :
    ∃ x y z w : ℕ, 450 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_451 (ho : Odd 451) :
    ∃ x y z w : ℕ, 451 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 20, 1, 7, by norm_num, by norm_num⟩
private theorem exists_452 (ho : Odd 452) :
    ∃ x y z w : ℕ, 452 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_453 (ho : Odd 453) :
    ∃ x y z w : ℕ, 453 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 20, 2, 7, by norm_num, by norm_num⟩
private theorem exists_454 (ho : Odd 454) :
    ∃ x y z w : ℕ, 454 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_455 (ho : Odd 455) :
    ∃ x y z w : ℕ, 455 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨5, 18, 5, 9, by norm_num, by norm_num⟩
private theorem exists_456 (ho : Odd 456) :
    ∃ x y z w : ℕ, 456 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_457 (ho : Odd 457) :
    ∃ x y z w : ℕ, 457 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨6, 18, 4, 9, by norm_num, by norm_num⟩
private theorem exists_458 (ho : Odd 458) :
    ∃ x y z w : ℕ, 458 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_459 (ho : Odd 459) :
    ∃ x y z w : ℕ, 459 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨8, 15, 1, 13, by norm_num, by norm_num⟩
private theorem exists_460 (ho : Odd 460) :
    ∃ x y z w : ℕ, 460 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)

private theorem block_311_335 (n : ℕ) (hlo : 311 ≤ n) (hhi : n ≤ 335) (h0 : 0 < n) (h1 : Odd n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime := by
  interval_cases n
  · exact exists_311 h1
  · exact exists_312 h1
  · exact exists_313 h1
  · exact exists_314 h1
  · exact exists_315 h1
  · exact exists_316 h1
  · exact exists_317 h1
  · exact exists_318 h1
  · exact exists_319 h1
  · exact exists_320 h1
  · exact exists_321 h1
  · exact exists_322 h1
  · exact exists_323 h1
  · exact exists_324 h1
  · exact exists_325 h1
  · exact exists_326 h1
  · exact exists_327 h1
  · exact exists_328 h1
  · exact exists_329 h1
  · exact exists_330 h1
  · exact exists_331 h1
  · exact exists_332 h1
  · exact exists_333 h1
  · exact exists_334 h1
  · exact exists_335 h1
private theorem block_336_360 (n : ℕ) (hlo : 336 ≤ n) (hhi : n ≤ 360) (h0 : 0 < n) (h1 : Odd n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime := by
  interval_cases n
  · exact exists_336 h1
  · exact exists_337 h1
  · exact exists_338 h1
  · exact exists_339 h1
  · exact exists_340 h1
  · exact exists_341 h1
  · exact exists_342 h1
  · exact exists_343 h1
  · exact exists_344 h1
  · exact exists_345 h1
  · exact exists_346 h1
  · exact exists_347 h1
  · exact exists_348 h1
  · exact exists_349 h1
  · exact exists_350 h1
  · exact exists_351 h1
  · exact exists_352 h1
  · exact exists_353 h1
  · exact exists_354 h1
  · exact exists_355 h1
  · exact exists_356 h1
  · exact exists_357 h1
  · exact exists_358 h1
  · exact exists_359 h1
  · exact exists_360 h1
private theorem block_361_385 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 385) (h0 : 0 < n) (h1 : Odd n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime := by
  interval_cases n
  · exact exists_361 h1
  · exact exists_362 h1
  · exact exists_363 h1
  · exact exists_364 h1
  · exact exists_365 h1
  · exact exists_366 h1
  · exact exists_367 h1
  · exact exists_368 h1
  · exact exists_369 h1
  · exact exists_370 h1
  · exact exists_371 h1
  · exact exists_372 h1
  · exact exists_373 h1
  · exact exists_374 h1
  · exact exists_375 h1
  · exact exists_376 h1
  · exact exists_377 h1
  · exact exists_378 h1
  · exact exists_379 h1
  · exact exists_380 h1
  · exact exists_381 h1
  · exact exists_382 h1
  · exact exists_383 h1
  · exact exists_384 h1
  · exact exists_385 h1
private theorem block_386_410 (n : ℕ) (hlo : 386 ≤ n) (hhi : n ≤ 410) (h0 : 0 < n) (h1 : Odd n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime := by
  interval_cases n
  · exact exists_386 h1
  · exact exists_387 h1
  · exact exists_388 h1
  · exact exists_389 h1
  · exact exists_390 h1
  · exact exists_391 h1
  · exact exists_392 h1
  · exact exists_393 h1
  · exact exists_394 h1
  · exact exists_395 h1
  · exact exists_396 h1
  · exact exists_397 h1
  · exact exists_398 h1
  · exact exists_399 h1
  · exact exists_400 h1
  · exact exists_401 h1
  · exact exists_402 h1
  · exact exists_403 h1
  · exact exists_404 h1
  · exact exists_405 h1
  · exact exists_406 h1
  · exact exists_407 h1
  · exact exists_408 h1
  · exact exists_409 h1
  · exact exists_410 h1
private theorem block_411_435 (n : ℕ) (hlo : 411 ≤ n) (hhi : n ≤ 435) (h0 : 0 < n) (h1 : Odd n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime := by
  interval_cases n
  · exact exists_411 h1
  · exact exists_412 h1
  · exact exists_413 h1
  · exact exists_414 h1
  · exact exists_415 h1
  · exact exists_416 h1
  · exact exists_417 h1
  · exact exists_418 h1
  · exact exists_419 h1
  · exact exists_420 h1
  · exact exists_421 h1
  · exact exists_422 h1
  · exact exists_423 h1
  · exact exists_424 h1
  · exact exists_425 h1
  · exact exists_426 h1
  · exact exists_427 h1
  · exact exists_428 h1
  · exact exists_429 h1
  · exact exists_430 h1
  · exact exists_431 h1
  · exact exists_432 h1
  · exact exists_433 h1
  · exact exists_434 h1
  · exact exists_435 h1
private theorem block_436_460 (n : ℕ) (hlo : 436 ≤ n) (hhi : n ≤ 460) (h0 : 0 < n) (h1 : Odd n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime := by
  interval_cases n
  · exact exists_436 h1
  · exact exists_437 h1
  · exact exists_438 h1
  · exact exists_439 h1
  · exact exists_440 h1
  · exact exists_441 h1
  · exact exists_442 h1
  · exact exists_443 h1
  · exact exists_444 h1
  · exact exists_445 h1
  · exact exists_446 h1
  · exact exists_447 h1
  · exact exists_448 h1
  · exact exists_449 h1
  · exact exists_450 h1
  · exact exists_451 h1
  · exact exists_452 h1
  · exact exists_453 h1
  · exact exists_454 h1
  · exact exists_455 h1
  · exact exists_456 h1
  · exact exists_457 h1
  · exact exists_458 h1
  · exact exists_459 h1
  · exact exists_460 h1

private theorem of_range (n : ℕ) (hlo : 311 ≤ n) (hN : n ≤ 460) (h0 : 0 < n) (h1 : Odd n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime := by
  rcases Nat.lt_or_ge n 336 with h336 | h336
  · exact block_311_335 n hlo (Nat.lt_succ_iff.mp h336) h0 h1
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact block_336_360 n h336 (Nat.lt_succ_iff.mp h361) h0 h1
  rcases Nat.lt_or_ge n 386 with h386 | h386
  · exact block_361_385 n h361 (Nat.lt_succ_iff.mp h386) h0 h1
  rcases Nat.lt_or_ge n 411 with h411 | h411
  · exact block_386_410 n h386 (Nat.lt_succ_iff.mp h411) h0 h1
  rcases Nat.lt_or_ge n 436 with h436 | h436
  · exact block_411_435 n h411 (Nat.lt_succ_iff.mp h436) h0 h1
  exact block_436_460 n h436 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 310 < n → n ≤ 460 → 0 < n → Odd n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime

def H2 : Prop := ∀ n : ℕ, 460 < n → 0 < n → Odd n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 311 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a291191_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 460
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a291191_R2_H3_R1_H2_R1_H2_R1
