import OMAReductions.R_oeis_a391563_R2_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a391563.R2.H1.R1.H2.R1 at n = 470 (cases in [321, 470]). -/

namespace OMA.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1

private theorem exists_321 (hc1 : Even 321) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 321 :=
  by exact absurd hc1 (by decide)
private theorem exists_322 (hc1 : Even 322) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 322 :=
  by exact ⟨317, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_323 (hc1 : Even 323) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 323 :=
  by exact absurd hc1 (by decide)
private theorem exists_324 (hc1 : Even 324) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 324 :=
  by exact ⟨317, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_325 (hc1 : Even 325) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 325 :=
  by exact absurd hc1 (by decide)
private theorem exists_326 (hc1 : Even 326) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 326 :=
  by exact ⟨313, 31, by norm_num, by norm_num, by decide⟩
private theorem exists_327 (hc1 : Even 327) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 327 :=
  by exact absurd hc1 (by decide)
private theorem exists_328 (hc1 : Even 328) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 328 :=
  by exact ⟨317, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_329 (hc1 : Even 329) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 329 :=
  by exact absurd hc1 (by decide)
private theorem exists_330 (hc1 : Even 330) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 330 :=
  by exact ⟨239, 19, by norm_num, by norm_num, by decide⟩
private theorem exists_331 (hc1 : Even 331) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 331 :=
  by exact absurd hc1 (by decide)
private theorem exists_332 (hc1 : Even 332) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 332 :=
  by exact ⟨241, 19, by norm_num, by norm_num, by decide⟩
private theorem exists_333 (hc1 : Even 333) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 333 :=
  by exact absurd hc1 (by decide)
private theorem exists_334 (hc1 : Even 334) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 334 :=
  by exact ⟨331, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_335 (hc1 : Even 335) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 335 :=
  by exact absurd hc1 (by decide)
private theorem exists_336 (hc1 : Even 336) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 336 :=
  by exact ⟨331, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_337 (hc1 : Even 337) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 337 :=
  by exact absurd hc1 (by decide)
private theorem exists_338 (hc1 : Even 338) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 338 :=
  by exact ⟨331, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_339 (hc1 : Even 339) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 339 :=
  by exact absurd hc1 (by decide)
private theorem exists_340 (hc1 : Even 340) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 340 :=
  by exact ⟨337, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_341 (hc1 : Even 341) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 341 :=
  by exact absurd hc1 (by decide)
private theorem exists_342 (hc1 : Even 342) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 342 :=
  by exact ⟨337, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_343 (hc1 : Even 343) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 343 :=
  by exact absurd hc1 (by decide)
private theorem exists_344 (hc1 : Even 344) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 344 :=
  by exact ⟨337, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_345 (hc1 : Even 345) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 345 :=
  by exact absurd hc1 (by decide)
private theorem exists_346 (hc1 : Even 346) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 346 :=
  by exact ⟨311, 53, by norm_num, by norm_num, by decide⟩
private theorem exists_347 (hc1 : Even 347) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 347 :=
  by exact absurd hc1 (by decide)
private theorem exists_348 (hc1 : Even 348) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 348 :=
  by exact ⟨337, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_349 (hc1 : Even 349) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 349 :=
  by exact absurd hc1 (by decide)
private theorem exists_350 (hc1 : Even 350) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 350 :=
  by exact ⟨347, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_351 (hc1 : Even 351) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 351 :=
  by exact absurd hc1 (by decide)
private theorem exists_352 (hc1 : Even 352) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 352 :=
  by exact ⟨349, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_353 (hc1 : Even 353) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 353 :=
  by exact absurd hc1 (by decide)
private theorem exists_354 (hc1 : Even 354) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 354 :=
  by exact ⟨349, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_355 (hc1 : Even 355) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 355 :=
  by exact absurd hc1 (by decide)
private theorem exists_356 (hc1 : Even 356) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 356 :=
  by exact ⟨353, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_357 (hc1 : Even 357) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 357 :=
  by exact absurd hc1 (by decide)
private theorem exists_358 (hc1 : Even 358) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 358 :=
  by exact ⟨353, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_359 (hc1 : Even 359) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 359 :=
  by exact absurd hc1 (by decide)
private theorem exists_360 (hc1 : Even 360) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 360 :=
  by exact ⟨353, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_361 (hc1 : Even 361) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 361 :=
  by exact absurd hc1 (by decide)
private theorem exists_362 (hc1 : Even 362) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 362 :=
  by exact ⟨359, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_363 (hc1 : Even 363) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 363 :=
  by exact absurd hc1 (by decide)
private theorem exists_364 (hc1 : Even 364) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 364 :=
  by exact ⟨359, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_365 (hc1 : Even 365) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 365 :=
  by exact absurd hc1 (by decide)
private theorem exists_366 (hc1 : Even 366) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 366 :=
  by exact ⟨359, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_367 (hc1 : Even 367) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 367 :=
  by exact absurd hc1 (by decide)
private theorem exists_368 (hc1 : Even 368) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 368 :=
  by exact ⟨337, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_369 (hc1 : Even 369) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 369 :=
  by exact absurd hc1 (by decide)
private theorem exists_370 (hc1 : Even 370) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 370 :=
  by exact ⟨367, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_371 (hc1 : Even 371) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 371 :=
  by exact absurd hc1 (by decide)
private theorem exists_372 (hc1 : Even 372) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 372 :=
  by exact ⟨367, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_373 (hc1 : Even 373) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 373 :=
  by exact absurd hc1 (by decide)
private theorem exists_374 (hc1 : Even 374) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 374 :=
  by exact ⟨367, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_375 (hc1 : Even 375) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 375 :=
  by exact absurd hc1 (by decide)
private theorem exists_376 (hc1 : Even 376) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 376 :=
  by exact ⟨373, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_377 (hc1 : Even 377) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 377 :=
  by exact absurd hc1 (by decide)
private theorem exists_378 (hc1 : Even 378) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 378 :=
  by exact ⟨373, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_379 (hc1 : Even 379) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 379 :=
  by exact absurd hc1 (by decide)
private theorem exists_380 (hc1 : Even 380) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 380 :=
  by exact ⟨373, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_381 (hc1 : Even 381) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 381 :=
  by exact absurd hc1 (by decide)
private theorem exists_382 (hc1 : Even 382) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 382 :=
  by exact ⟨379, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_383 (hc1 : Even 383) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 383 :=
  by exact absurd hc1 (by decide)
private theorem exists_384 (hc1 : Even 384) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 384 :=
  by exact ⟨379, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_385 (hc1 : Even 385) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 385 :=
  by exact absurd hc1 (by decide)
private theorem exists_386 (hc1 : Even 386) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 386 :=
  by exact ⟨383, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_387 (hc1 : Even 387) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 387 :=
  by exact absurd hc1 (by decide)
private theorem exists_388 (hc1 : Even 388) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 388 :=
  by exact ⟨383, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_389 (hc1 : Even 389) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 389 :=
  by exact absurd hc1 (by decide)
private theorem exists_390 (hc1 : Even 390) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 390 :=
  by exact ⟨383, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_391 (hc1 : Even 391) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 391 :=
  by exact absurd hc1 (by decide)
private theorem exists_392 (hc1 : Even 392) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 392 :=
  by exact ⟨389, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_393 (hc1 : Even 393) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 393 :=
  by exact absurd hc1 (by decide)
private theorem exists_394 (hc1 : Even 394) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 394 :=
  by exact ⟨389, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_395 (hc1 : Even 395) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 395 :=
  by exact absurd hc1 (by decide)
private theorem exists_396 (hc1 : Even 396) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 396 :=
  by exact ⟨389, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_397 (hc1 : Even 397) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 397 :=
  by exact absurd hc1 (by decide)
private theorem exists_398 (hc1 : Even 398) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 398 :=
  by exact ⟨367, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_399 (hc1 : Even 399) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 399 :=
  by exact absurd hc1 (by decide)
private theorem exists_400 (hc1 : Even 400) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 400 :=
  by exact ⟨397, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_401 (hc1 : Even 401) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 401 :=
  by exact absurd hc1 (by decide)
private theorem exists_402 (hc1 : Even 402) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 402 :=
  by exact ⟨397, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_403 (hc1 : Even 403) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 403 :=
  by exact absurd hc1 (by decide)
private theorem exists_404 (hc1 : Even 404) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 404 :=
  by exact ⟨401, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_405 (hc1 : Even 405) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 405 :=
  by exact absurd hc1 (by decide)
private theorem exists_406 (hc1 : Even 406) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 406 :=
  by exact ⟨401, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_407 (hc1 : Even 407) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 407 :=
  by exact absurd hc1 (by decide)
private theorem exists_408 (hc1 : Even 408) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 408 :=
  by exact ⟨401, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_409 (hc1 : Even 409) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 409 :=
  by exact absurd hc1 (by decide)
private theorem exists_410 (hc1 : Even 410) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 410 :=
  by exact ⟨379, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_411 (hc1 : Even 411) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 411 :=
  by exact absurd hc1 (by decide)
private theorem exists_412 (hc1 : Even 412) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 412 :=
  by exact ⟨409, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_413 (hc1 : Even 413) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 413 :=
  by exact absurd hc1 (by decide)
private theorem exists_414 (hc1 : Even 414) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 414 :=
  by exact ⟨409, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_415 (hc1 : Even 415) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 415 :=
  by exact absurd hc1 (by decide)
private theorem exists_416 (hc1 : Even 416) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 416 :=
  by exact ⟨409, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_417 (hc1 : Even 417) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 417 :=
  by exact absurd hc1 (by decide)
private theorem exists_418 (hc1 : Even 418) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 418 :=
  by exact ⟨347, 17, by norm_num, by norm_num, by decide⟩
private theorem exists_419 (hc1 : Even 419) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 419 :=
  by exact absurd hc1 (by decide)
private theorem exists_420 (hc1 : Even 420) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 420 :=
  by exact ⟨409, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_421 (hc1 : Even 421) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 421 :=
  by exact absurd hc1 (by decide)
private theorem exists_422 (hc1 : Even 422) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 422 :=
  by exact ⟨419, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_423 (hc1 : Even 423) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 423 :=
  by exact absurd hc1 (by decide)
private theorem exists_424 (hc1 : Even 424) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 424 :=
  by exact ⟨421, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_425 (hc1 : Even 425) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 425 :=
  by exact absurd hc1 (by decide)
private theorem exists_426 (hc1 : Even 426) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 426 :=
  by exact ⟨421, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_427 (hc1 : Even 427) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 427 :=
  by exact absurd hc1 (by decide)
private theorem exists_428 (hc1 : Even 428) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 428 :=
  by exact ⟨421, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_429 (hc1 : Even 429) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 429 :=
  by exact absurd hc1 (by decide)
private theorem exists_430 (hc1 : Even 430) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 430 :=
  by exact ⟨419, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_431 (hc1 : Even 431) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 431 :=
  by exact absurd hc1 (by decide)
private theorem exists_432 (hc1 : Even 432) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 432 :=
  by exact ⟨421, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_433 (hc1 : Even 433) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 433 :=
  by exact absurd hc1 (by decide)
private theorem exists_434 (hc1 : Even 434) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 434 :=
  by exact ⟨431, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_435 (hc1 : Even 435) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 435 :=
  by exact absurd hc1 (by decide)
private theorem exists_436 (hc1 : Even 436) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 436 :=
  by exact ⟨433, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_437 (hc1 : Even 437) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 437 :=
  by exact absurd hc1 (by decide)
private theorem exists_438 (hc1 : Even 438) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 438 :=
  by exact ⟨433, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_439 (hc1 : Even 439) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 439 :=
  by exact absurd hc1 (by decide)
private theorem exists_440 (hc1 : Even 440) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 440 :=
  by exact ⟨433, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_441 (hc1 : Even 441) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 441 :=
  by exact absurd hc1 (by decide)
private theorem exists_442 (hc1 : Even 442) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 442 :=
  by exact ⟨439, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_443 (hc1 : Even 443) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 443 :=
  by exact absurd hc1 (by decide)
private theorem exists_444 (hc1 : Even 444) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 444 :=
  by exact ⟨439, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_445 (hc1 : Even 445) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 445 :=
  by exact absurd hc1 (by decide)
private theorem exists_446 (hc1 : Even 446) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 446 :=
  by exact ⟨443, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_447 (hc1 : Even 447) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 447 :=
  by exact absurd hc1 (by decide)
private theorem exists_448 (hc1 : Even 448) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 448 :=
  by exact ⟨443, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_449 (hc1 : Even 449) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 449 :=
  by exact absurd hc1 (by decide)
private theorem exists_450 (hc1 : Even 450) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 450 :=
  by exact ⟨443, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_451 (hc1 : Even 451) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 451 :=
  by exact absurd hc1 (by decide)
private theorem exists_452 (hc1 : Even 452) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 452 :=
  by exact ⟨449, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_453 (hc1 : Even 453) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 453 :=
  by exact absurd hc1 (by decide)
private theorem exists_454 (hc1 : Even 454) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 454 :=
  by exact ⟨449, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_455 (hc1 : Even 455) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 455 :=
  by exact absurd hc1 (by decide)
private theorem exists_456 (hc1 : Even 456) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 456 :=
  by exact ⟨449, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_457 (hc1 : Even 457) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 457 :=
  by exact absurd hc1 (by decide)
private theorem exists_458 (hc1 : Even 458) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 458 :=
  by exact ⟨367, 19, by norm_num, by norm_num, by decide⟩
private theorem exists_459 (hc1 : Even 459) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 459 :=
  by exact absurd hc1 (by decide)
private theorem exists_460 (hc1 : Even 460) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 460 :=
  by exact ⟨457, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_461 (hc1 : Even 461) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 461 :=
  by exact absurd hc1 (by decide)
private theorem exists_462 (hc1 : Even 462) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 462 :=
  by exact ⟨457, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_463 (hc1 : Even 463) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 463 :=
  by exact absurd hc1 (by decide)
private theorem exists_464 (hc1 : Even 464) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 464 :=
  by exact ⟨461, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_465 (hc1 : Even 465) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 465 :=
  by exact absurd hc1 (by decide)
private theorem exists_466 (hc1 : Even 466) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 466 :=
  by exact ⟨463, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_467 (hc1 : Even 467) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 467 :=
  by exact absurd hc1 (by decide)
private theorem exists_468 (hc1 : Even 468) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 468 :=
  by exact ⟨463, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_469 (hc1 : Even 469) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 469 :=
  by exact absurd hc1 (by decide)
private theorem exists_470 (hc1 : Even 470) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 470 :=
  by exact ⟨467, 3, by norm_num, by norm_num, by decide⟩

private theorem block_321_345 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 345) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_321 h0
  · exact exists_322 h0
  · exact exists_323 h0
  · exact exists_324 h0
  · exact exists_325 h0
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
private theorem block_346_370 (n : ℕ) (hlo : 346 ≤ n) (hhi : n ≤ 370) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_346 h0
  · exact exists_347 h0
  · exact exists_348 h0
  · exact exists_349 h0
  · exact exists_350 h0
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
private theorem block_371_395 (n : ℕ) (hlo : 371 ≤ n) (hhi : n ≤ 395) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_371 h0
  · exact exists_372 h0
  · exact exists_373 h0
  · exact exists_374 h0
  · exact exists_375 h0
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
private theorem block_396_420 (n : ℕ) (hlo : 396 ≤ n) (hhi : n ≤ 420) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_396 h0
  · exact exists_397 h0
  · exact exists_398 h0
  · exact exists_399 h0
  · exact exists_400 h0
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
private theorem block_421_445 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 445) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_421 h0
  · exact exists_422 h0
  · exact exists_423 h0
  · exact exists_424 h0
  · exact exists_425 h0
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
private theorem block_446_470 (n : ℕ) (hlo : 446 ≤ n) (hhi : n ≤ 470) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_446 h0
  · exact exists_447 h0
  · exact exists_448 h0
  · exact exists_449 h0
  · exact exists_450 h0
  · exact exists_451 h0
  · exact exists_452 h0
  · exact exists_453 h0
  · exact exists_454 h0
  · exact exists_455 h0
  · exact exists_456 h0
  · exact exists_457 h0
  · exact exists_458 h0
  · exact exists_459 h0
  · exact exists_460 h0
  · exact exists_461 h0
  · exact exists_462 h0
  · exact exists_463 h0
  · exact exists_464 h0
  · exact exists_465 h0
  · exact exists_466 h0
  · exact exists_467 h0
  · exact exists_468 h0
  · exact exists_469 h0
  · exact exists_470 h0

private theorem of_range (n : ℕ) (hlo : 321 ≤ n) (hN : n ≤ 470) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  rcases Nat.lt_or_ge n 346 with h346 | h346
  · exact block_321_345 n hlo (Nat.lt_succ_iff.mp h346) h0
  rcases Nat.lt_or_ge n 371 with h371 | h371
  · exact block_346_370 n h346 (Nat.lt_succ_iff.mp h371) h0
  rcases Nat.lt_or_ge n 396 with h396 | h396
  · exact block_371_395 n h371 (Nat.lt_succ_iff.mp h396) h0
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact block_396_420 n h396 (Nat.lt_succ_iff.mp h421) h0
  rcases Nat.lt_or_ge n 446 with h446 | h446
  · exact block_421_445 n h421 (Nat.lt_succ_iff.mp h446) h0
  exact block_446_470 n h446 hN h0

def H1 : Prop := ∀ n : ℕ, 320 < n → n ≤ 470 → Even n → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

def H2 : Prop := ∀ n : ℕ, 470 < n → Even n → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 321 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a391563_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 470
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1
