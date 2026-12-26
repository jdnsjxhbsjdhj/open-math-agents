import OMAReductions.R_oeis_a098700_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a098700.R1.H2.R1.H2.R1 at k = 462 (cases in [313, 462]). -/

namespace OMA.R_oeis_a098700_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a098700
private lemma ad_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : arithDeriv (p*q) = p + q := by
  have hpq : p * q ≠ 0 := Nat.mul_ne_zero hp.ne_zero hq.ne_zero
  unfold arithDeriv
  rw [if_neg hpq, Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  rw [Finset.sum_union (by simpa [Finset.disjoint_singleton] using hne), Finset.sum_singleton, Finset.sum_singleton, Nat.factorization_mul hp.ne_zero hq.ne_zero]
  simp [hp.factorization, hq.factorization, hne, hne.symm, Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel _ hq.pos]
  omega

private lemma ad_sq {p : ℕ} (hp : p.Prime) : arithDeriv (p*p) = 2*p := by
  have hpq : p * p ≠ 0 := Nat.mul_ne_zero hp.ne_zero hp.ne_zero
  unfold arithDeriv
  rw [if_neg hpq, Nat.primeFactors_mul hp.ne_zero hp.ne_zero, hp.primeFactors]
  simp [Nat.factorization_mul hp.ne_zero hp.ne_zero, hp.factorization, Nat.mul_div_cancel _ hp.pos]

private theorem exists_313 (he : Even 313) :
    ∃ x : ℕ, arithDeriv x = 313 :=
  absurd he (by decide)
private theorem exists_314 (he : Even 314) :
    ∃ x : ℕ, arithDeriv x = 314 :=
  ⟨933, by rw [show (933:ℕ) = 3*311 by norm_num, ad_semiprime (p := 3) (q := 311) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_315 (he : Even 315) :
    ∃ x : ℕ, arithDeriv x = 315 :=
  absurd he (by decide)
private theorem exists_316 (he : Even 316) :
    ∃ x : ℕ, arithDeriv x = 316 :=
  ⟨939, by rw [show (939:ℕ) = 3*313 by norm_num, ad_semiprime (p := 3) (q := 313) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_317 (he : Even 317) :
    ∃ x : ℕ, arithDeriv x = 317 :=
  absurd he (by decide)
private theorem exists_318 (he : Even 318) :
    ∃ x : ℕ, arithDeriv x = 318 :=
  ⟨1565, by rw [show (1565:ℕ) = 5*313 by norm_num, ad_semiprime (p := 5) (q := 313) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_319 (he : Even 319) :
    ∃ x : ℕ, arithDeriv x = 319 :=
  absurd he (by decide)
private theorem exists_320 (he : Even 320) :
    ∃ x : ℕ, arithDeriv x = 320 :=
  ⟨951, by rw [show (951:ℕ) = 3*317 by norm_num, ad_semiprime (p := 3) (q := 317) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_321 (he : Even 321) :
    ∃ x : ℕ, arithDeriv x = 321 :=
  absurd he (by decide)
private theorem exists_322 (he : Even 322) :
    ∃ x : ℕ, arithDeriv x = 322 :=
  ⟨1585, by rw [show (1585:ℕ) = 5*317 by norm_num, ad_semiprime (p := 5) (q := 317) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_323 (he : Even 323) :
    ∃ x : ℕ, arithDeriv x = 323 :=
  absurd he (by decide)
private theorem exists_324 (he : Even 324) :
    ∃ x : ℕ, arithDeriv x = 324 :=
  ⟨2219, by rw [show (2219:ℕ) = 7*317 by norm_num, ad_semiprime (p := 7) (q := 317) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_325 (he : Even 325) :
    ∃ x : ℕ, arithDeriv x = 325 :=
  absurd he (by decide)
private theorem exists_326 (he : Even 326) :
    ∃ x : ℕ, arithDeriv x = 326 :=
  ⟨4069, by rw [show (4069:ℕ) = 13*313 by norm_num, ad_semiprime (p := 13) (q := 313) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_327 (he : Even 327) :
    ∃ x : ℕ, arithDeriv x = 327 :=
  absurd he (by decide)
private theorem exists_328 (he : Even 328) :
    ∃ x : ℕ, arithDeriv x = 328 :=
  ⟨3487, by rw [show (3487:ℕ) = 11*317 by norm_num, ad_semiprime (p := 11) (q := 317) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_329 (he : Even 329) :
    ∃ x : ℕ, arithDeriv x = 329 :=
  absurd he (by decide)
private theorem exists_330 (he : Even 330) :
    ∃ x : ℕ, arithDeriv x = 330 :=
  ⟨4121, by rw [show (4121:ℕ) = 13*317 by norm_num, ad_semiprime (p := 13) (q := 317) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_331 (he : Even 331) :
    ∃ x : ℕ, arithDeriv x = 331 :=
  absurd he (by decide)
private theorem exists_332 (he : Even 332) :
    ∃ x : ℕ, arithDeriv x = 332 :=
  ⟨5947, by rw [show (5947:ℕ) = 19*313 by norm_num, ad_semiprime (p := 19) (q := 313) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_333 (he : Even 333) :
    ∃ x : ℕ, arithDeriv x = 333 :=
  absurd he (by decide)
private theorem exists_334 (he : Even 334) :
    ∃ x : ℕ, arithDeriv x = 334 :=
  ⟨993, by rw [show (993:ℕ) = 3*331 by norm_num, ad_semiprime (p := 3) (q := 331) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_335 (he : Even 335) :
    ∃ x : ℕ, arithDeriv x = 335 :=
  absurd he (by decide)
private theorem exists_336 (he : Even 336) :
    ∃ x : ℕ, arithDeriv x = 336 :=
  ⟨1655, by rw [show (1655:ℕ) = 5*331 by norm_num, ad_semiprime (p := 5) (q := 331) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_337 (he : Even 337) :
    ∃ x : ℕ, arithDeriv x = 337 :=
  absurd he (by decide)
private theorem exists_338 (he : Even 338) :
    ∃ x : ℕ, arithDeriv x = 338 :=
  ⟨2317, by rw [show (2317:ℕ) = 7*331 by norm_num, ad_semiprime (p := 7) (q := 331) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_339 (he : Even 339) :
    ∃ x : ℕ, arithDeriv x = 339 :=
  absurd he (by decide)
private theorem exists_340 (he : Even 340) :
    ∃ x : ℕ, arithDeriv x = 340 :=
  ⟨1011, by rw [show (1011:ℕ) = 3*337 by norm_num, ad_semiprime (p := 3) (q := 337) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_341 (he : Even 341) :
    ∃ x : ℕ, arithDeriv x = 341 :=
  absurd he (by decide)
private theorem exists_342 (he : Even 342) :
    ∃ x : ℕ, arithDeriv x = 342 :=
  ⟨1685, by rw [show (1685:ℕ) = 5*337 by norm_num, ad_semiprime (p := 5) (q := 337) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_343 (he : Even 343) :
    ∃ x : ℕ, arithDeriv x = 343 :=
  absurd he (by decide)
private theorem exists_344 (he : Even 344) :
    ∃ x : ℕ, arithDeriv x = 344 :=
  ⟨2359, by rw [show (2359:ℕ) = 7*337 by norm_num, ad_semiprime (p := 7) (q := 337) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_345 (he : Even 345) :
    ∃ x : ℕ, arithDeriv x = 345 :=
  absurd he (by decide)
private theorem exists_346 (he : Even 346) :
    ∃ x : ℕ, arithDeriv x = 346 :=
  ⟨9193, by rw [show (9193:ℕ) = 29*317 by norm_num, ad_semiprime (p := 29) (q := 317) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_347 (he : Even 347) :
    ∃ x : ℕ, arithDeriv x = 347 :=
  absurd he (by decide)
private theorem exists_348 (he : Even 348) :
    ∃ x : ℕ, arithDeriv x = 348 :=
  ⟨3707, by rw [show (3707:ℕ) = 11*337 by norm_num, ad_semiprime (p := 11) (q := 337) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_349 (he : Even 349) :
    ∃ x : ℕ, arithDeriv x = 349 :=
  absurd he (by decide)
private theorem exists_350 (he : Even 350) :
    ∃ x : ℕ, arithDeriv x = 350 :=
  ⟨1041, by rw [show (1041:ℕ) = 3*347 by norm_num, ad_semiprime (p := 3) (q := 347) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_351 (he : Even 351) :
    ∃ x : ℕ, arithDeriv x = 351 :=
  absurd he (by decide)
private theorem exists_352 (he : Even 352) :
    ∃ x : ℕ, arithDeriv x = 352 :=
  ⟨1047, by rw [show (1047:ℕ) = 3*349 by norm_num, ad_semiprime (p := 3) (q := 349) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_353 (he : Even 353) :
    ∃ x : ℕ, arithDeriv x = 353 :=
  absurd he (by decide)
private theorem exists_354 (he : Even 354) :
    ∃ x : ℕ, arithDeriv x = 354 :=
  ⟨1745, by rw [show (1745:ℕ) = 5*349 by norm_num, ad_semiprime (p := 5) (q := 349) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_355 (he : Even 355) :
    ∃ x : ℕ, arithDeriv x = 355 :=
  absurd he (by decide)
private theorem exists_356 (he : Even 356) :
    ∃ x : ℕ, arithDeriv x = 356 :=
  ⟨1059, by rw [show (1059:ℕ) = 3*353 by norm_num, ad_semiprime (p := 3) (q := 353) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_357 (he : Even 357) :
    ∃ x : ℕ, arithDeriv x = 357 :=
  absurd he (by decide)
private theorem exists_358 (he : Even 358) :
    ∃ x : ℕ, arithDeriv x = 358 :=
  ⟨1765, by rw [show (1765:ℕ) = 5*353 by norm_num, ad_semiprime (p := 5) (q := 353) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_359 (he : Even 359) :
    ∃ x : ℕ, arithDeriv x = 359 :=
  absurd he (by decide)
private theorem exists_360 (he : Even 360) :
    ∃ x : ℕ, arithDeriv x = 360 :=
  ⟨2471, by rw [show (2471:ℕ) = 7*353 by norm_num, ad_semiprime (p := 7) (q := 353) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_361 (he : Even 361) :
    ∃ x : ℕ, arithDeriv x = 361 :=
  absurd he (by decide)
private theorem exists_362 (he : Even 362) :
    ∃ x : ℕ, arithDeriv x = 362 :=
  ⟨1077, by rw [show (1077:ℕ) = 3*359 by norm_num, ad_semiprime (p := 3) (q := 359) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_363 (he : Even 363) :
    ∃ x : ℕ, arithDeriv x = 363 :=
  absurd he (by decide)
private theorem exists_364 (he : Even 364) :
    ∃ x : ℕ, arithDeriv x = 364 :=
  ⟨1795, by rw [show (1795:ℕ) = 5*359 by norm_num, ad_semiprime (p := 5) (q := 359) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_365 (he : Even 365) :
    ∃ x : ℕ, arithDeriv x = 365 :=
  absurd he (by decide)
private theorem exists_366 (he : Even 366) :
    ∃ x : ℕ, arithDeriv x = 366 :=
  ⟨2513, by rw [show (2513:ℕ) = 7*359 by norm_num, ad_semiprime (p := 7) (q := 359) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_367 (he : Even 367) :
    ∃ x : ℕ, arithDeriv x = 367 :=
  absurd he (by decide)
private theorem exists_368 (he : Even 368) :
    ∃ x : ℕ, arithDeriv x = 368 :=
  ⟨6631, by rw [show (6631:ℕ) = 19*349 by norm_num, ad_semiprime (p := 19) (q := 349) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_369 (he : Even 369) :
    ∃ x : ℕ, arithDeriv x = 369 :=
  absurd he (by decide)
private theorem exists_370 (he : Even 370) :
    ∃ x : ℕ, arithDeriv x = 370 :=
  ⟨1101, by rw [show (1101:ℕ) = 3*367 by norm_num, ad_semiprime (p := 3) (q := 367) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_371 (he : Even 371) :
    ∃ x : ℕ, arithDeriv x = 371 :=
  absurd he (by decide)
private theorem exists_372 (he : Even 372) :
    ∃ x : ℕ, arithDeriv x = 372 :=
  ⟨1835, by rw [show (1835:ℕ) = 5*367 by norm_num, ad_semiprime (p := 5) (q := 367) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_373 (he : Even 373) :
    ∃ x : ℕ, arithDeriv x = 373 :=
  absurd he (by decide)
private theorem exists_374 (he : Even 374) :
    ∃ x : ℕ, arithDeriv x = 374 :=
  ⟨2569, by rw [show (2569:ℕ) = 7*367 by norm_num, ad_semiprime (p := 7) (q := 367) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_375 (he : Even 375) :
    ∃ x : ℕ, arithDeriv x = 375 :=
  absurd he (by decide)
private theorem exists_376 (he : Even 376) :
    ∃ x : ℕ, arithDeriv x = 376 :=
  ⟨1119, by rw [show (1119:ℕ) = 3*373 by norm_num, ad_semiprime (p := 3) (q := 373) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_377 (he : Even 377) :
    ∃ x : ℕ, arithDeriv x = 377 :=
  absurd he (by decide)
private theorem exists_378 (he : Even 378) :
    ∃ x : ℕ, arithDeriv x = 378 :=
  ⟨1865, by rw [show (1865:ℕ) = 5*373 by norm_num, ad_semiprime (p := 5) (q := 373) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_379 (he : Even 379) :
    ∃ x : ℕ, arithDeriv x = 379 :=
  absurd he (by decide)
private theorem exists_380 (he : Even 380) :
    ∃ x : ℕ, arithDeriv x = 380 :=
  ⟨2611, by rw [show (2611:ℕ) = 7*373 by norm_num, ad_semiprime (p := 7) (q := 373) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_381 (he : Even 381) :
    ∃ x : ℕ, arithDeriv x = 381 :=
  absurd he (by decide)
private theorem exists_382 (he : Even 382) :
    ∃ x : ℕ, arithDeriv x = 382 :=
  ⟨1137, by rw [show (1137:ℕ) = 3*379 by norm_num, ad_semiprime (p := 3) (q := 379) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_383 (he : Even 383) :
    ∃ x : ℕ, arithDeriv x = 383 :=
  absurd he (by decide)
private theorem exists_384 (he : Even 384) :
    ∃ x : ℕ, arithDeriv x = 384 :=
  ⟨1895, by rw [show (1895:ℕ) = 5*379 by norm_num, ad_semiprime (p := 5) (q := 379) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_385 (he : Even 385) :
    ∃ x : ℕ, arithDeriv x = 385 :=
  absurd he (by decide)
private theorem exists_386 (he : Even 386) :
    ∃ x : ℕ, arithDeriv x = 386 :=
  ⟨1149, by rw [show (1149:ℕ) = 3*383 by norm_num, ad_semiprime (p := 3) (q := 383) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_387 (he : Even 387) :
    ∃ x : ℕ, arithDeriv x = 387 :=
  absurd he (by decide)
private theorem exists_388 (he : Even 388) :
    ∃ x : ℕ, arithDeriv x = 388 :=
  ⟨1915, by rw [show (1915:ℕ) = 5*383 by norm_num, ad_semiprime (p := 5) (q := 383) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_389 (he : Even 389) :
    ∃ x : ℕ, arithDeriv x = 389 :=
  absurd he (by decide)
private theorem exists_390 (he : Even 390) :
    ∃ x : ℕ, arithDeriv x = 390 :=
  ⟨2681, by rw [show (2681:ℕ) = 7*383 by norm_num, ad_semiprime (p := 7) (q := 383) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_391 (he : Even 391) :
    ∃ x : ℕ, arithDeriv x = 391 :=
  absurd he (by decide)
private theorem exists_392 (he : Even 392) :
    ∃ x : ℕ, arithDeriv x = 392 :=
  ⟨1167, by rw [show (1167:ℕ) = 3*389 by norm_num, ad_semiprime (p := 3) (q := 389) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_393 (he : Even 393) :
    ∃ x : ℕ, arithDeriv x = 393 :=
  absurd he (by decide)
private theorem exists_394 (he : Even 394) :
    ∃ x : ℕ, arithDeriv x = 394 :=
  ⟨1945, by rw [show (1945:ℕ) = 5*389 by norm_num, ad_semiprime (p := 5) (q := 389) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_395 (he : Even 395) :
    ∃ x : ℕ, arithDeriv x = 395 :=
  absurd he (by decide)
private theorem exists_396 (he : Even 396) :
    ∃ x : ℕ, arithDeriv x = 396 :=
  ⟨2723, by rw [show (2723:ℕ) = 7*389 by norm_num, ad_semiprime (p := 7) (q := 389) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_397 (he : Even 397) :
    ∃ x : ℕ, arithDeriv x = 397 :=
  absurd he (by decide)
private theorem exists_398 (he : Even 398) :
    ∃ x : ℕ, arithDeriv x = 398 :=
  ⟨7201, by rw [show (7201:ℕ) = 19*379 by norm_num, ad_semiprime (p := 19) (q := 379) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_399 (he : Even 399) :
    ∃ x : ℕ, arithDeriv x = 399 :=
  absurd he (by decide)
private theorem exists_400 (he : Even 400) :
    ∃ x : ℕ, arithDeriv x = 400 :=
  ⟨1191, by rw [show (1191:ℕ) = 3*397 by norm_num, ad_semiprime (p := 3) (q := 397) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_401 (he : Even 401) :
    ∃ x : ℕ, arithDeriv x = 401 :=
  absurd he (by decide)
private theorem exists_402 (he : Even 402) :
    ∃ x : ℕ, arithDeriv x = 402 :=
  ⟨1985, by rw [show (1985:ℕ) = 5*397 by norm_num, ad_semiprime (p := 5) (q := 397) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_403 (he : Even 403) :
    ∃ x : ℕ, arithDeriv x = 403 :=
  absurd he (by decide)
private theorem exists_404 (he : Even 404) :
    ∃ x : ℕ, arithDeriv x = 404 :=
  ⟨1203, by rw [show (1203:ℕ) = 3*401 by norm_num, ad_semiprime (p := 3) (q := 401) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_405 (he : Even 405) :
    ∃ x : ℕ, arithDeriv x = 405 :=
  absurd he (by decide)
private theorem exists_406 (he : Even 406) :
    ∃ x : ℕ, arithDeriv x = 406 :=
  ⟨2005, by rw [show (2005:ℕ) = 5*401 by norm_num, ad_semiprime (p := 5) (q := 401) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_407 (he : Even 407) :
    ∃ x : ℕ, arithDeriv x = 407 :=
  absurd he (by decide)
private theorem exists_408 (he : Even 408) :
    ∃ x : ℕ, arithDeriv x = 408 :=
  ⟨2807, by rw [show (2807:ℕ) = 7*401 by norm_num, ad_semiprime (p := 7) (q := 401) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_409 (he : Even 409) :
    ∃ x : ℕ, arithDeriv x = 409 :=
  absurd he (by decide)
private theorem exists_410 (he : Even 410) :
    ∃ x : ℕ, arithDeriv x = 410 :=
  ⟨5161, by rw [show (5161:ℕ) = 13*397 by norm_num, ad_semiprime (p := 13) (q := 397) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_411 (he : Even 411) :
    ∃ x : ℕ, arithDeriv x = 411 :=
  absurd he (by decide)
private theorem exists_412 (he : Even 412) :
    ∃ x : ℕ, arithDeriv x = 412 :=
  ⟨1227, by rw [show (1227:ℕ) = 3*409 by norm_num, ad_semiprime (p := 3) (q := 409) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_413 (he : Even 413) :
    ∃ x : ℕ, arithDeriv x = 413 :=
  absurd he (by decide)
private theorem exists_414 (he : Even 414) :
    ∃ x : ℕ, arithDeriv x = 414 :=
  ⟨2045, by rw [show (2045:ℕ) = 5*409 by norm_num, ad_semiprime (p := 5) (q := 409) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_415 (he : Even 415) :
    ∃ x : ℕ, arithDeriv x = 415 :=
  absurd he (by decide)
private theorem exists_416 (he : Even 416) :
    ∃ x : ℕ, arithDeriv x = 416 :=
  ⟨2863, by rw [show (2863:ℕ) = 7*409 by norm_num, ad_semiprime (p := 7) (q := 409) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_417 (he : Even 417) :
    ∃ x : ℕ, arithDeriv x = 417 :=
  absurd he (by decide)
private theorem exists_418 (he : Even 418) :
    ∃ x : ℕ, arithDeriv x = 418 :=
  ⟨6817, by rw [show (6817:ℕ) = 17*401 by norm_num, ad_semiprime (p := 17) (q := 401) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_419 (he : Even 419) :
    ∃ x : ℕ, arithDeriv x = 419 :=
  absurd he (by decide)
private theorem exists_420 (he : Even 420) :
    ∃ x : ℕ, arithDeriv x = 420 :=
  ⟨4499, by rw [show (4499:ℕ) = 11*409 by norm_num, ad_semiprime (p := 11) (q := 409) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_421 (he : Even 421) :
    ∃ x : ℕ, arithDeriv x = 421 :=
  absurd he (by decide)
private theorem exists_422 (he : Even 422) :
    ∃ x : ℕ, arithDeriv x = 422 :=
  ⟨1257, by rw [show (1257:ℕ) = 3*419 by norm_num, ad_semiprime (p := 3) (q := 419) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_423 (he : Even 423) :
    ∃ x : ℕ, arithDeriv x = 423 :=
  absurd he (by decide)
private theorem exists_424 (he : Even 424) :
    ∃ x : ℕ, arithDeriv x = 424 :=
  ⟨1263, by rw [show (1263:ℕ) = 3*421 by norm_num, ad_semiprime (p := 3) (q := 421) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_425 (he : Even 425) :
    ∃ x : ℕ, arithDeriv x = 425 :=
  absurd he (by decide)
private theorem exists_426 (he : Even 426) :
    ∃ x : ℕ, arithDeriv x = 426 :=
  ⟨2105, by rw [show (2105:ℕ) = 5*421 by norm_num, ad_semiprime (p := 5) (q := 421) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_427 (he : Even 427) :
    ∃ x : ℕ, arithDeriv x = 427 :=
  absurd he (by decide)
private theorem exists_428 (he : Even 428) :
    ∃ x : ℕ, arithDeriv x = 428 :=
  ⟨2947, by rw [show (2947:ℕ) = 7*421 by norm_num, ad_semiprime (p := 7) (q := 421) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_429 (he : Even 429) :
    ∃ x : ℕ, arithDeriv x = 429 :=
  absurd he (by decide)
private theorem exists_430 (he : Even 430) :
    ∃ x : ℕ, arithDeriv x = 430 :=
  ⟨4609, by rw [show (4609:ℕ) = 11*419 by norm_num, ad_semiprime (p := 11) (q := 419) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_431 (he : Even 431) :
    ∃ x : ℕ, arithDeriv x = 431 :=
  absurd he (by decide)
private theorem exists_432 (he : Even 432) :
    ∃ x : ℕ, arithDeriv x = 432 :=
  ⟨4631, by rw [show (4631:ℕ) = 11*421 by norm_num, ad_semiprime (p := 11) (q := 421) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_433 (he : Even 433) :
    ∃ x : ℕ, arithDeriv x = 433 :=
  absurd he (by decide)
private theorem exists_434 (he : Even 434) :
    ∃ x : ℕ, arithDeriv x = 434 :=
  ⟨1293, by rw [show (1293:ℕ) = 3*431 by norm_num, ad_semiprime (p := 3) (q := 431) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_435 (he : Even 435) :
    ∃ x : ℕ, arithDeriv x = 435 :=
  absurd he (by decide)
private theorem exists_436 (he : Even 436) :
    ∃ x : ℕ, arithDeriv x = 436 :=
  ⟨1299, by rw [show (1299:ℕ) = 3*433 by norm_num, ad_semiprime (p := 3) (q := 433) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_437 (he : Even 437) :
    ∃ x : ℕ, arithDeriv x = 437 :=
  absurd he (by decide)
private theorem exists_438 (he : Even 438) :
    ∃ x : ℕ, arithDeriv x = 438 :=
  ⟨2165, by rw [show (2165:ℕ) = 5*433 by norm_num, ad_semiprime (p := 5) (q := 433) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_439 (he : Even 439) :
    ∃ x : ℕ, arithDeriv x = 439 :=
  absurd he (by decide)
private theorem exists_440 (he : Even 440) :
    ∃ x : ℕ, arithDeriv x = 440 :=
  ⟨3031, by rw [show (3031:ℕ) = 7*433 by norm_num, ad_semiprime (p := 7) (q := 433) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_441 (he : Even 441) :
    ∃ x : ℕ, arithDeriv x = 441 :=
  absurd he (by decide)
private theorem exists_442 (he : Even 442) :
    ∃ x : ℕ, arithDeriv x = 442 :=
  ⟨1317, by rw [show (1317:ℕ) = 3*439 by norm_num, ad_semiprime (p := 3) (q := 439) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_443 (he : Even 443) :
    ∃ x : ℕ, arithDeriv x = 443 :=
  absurd he (by decide)
private theorem exists_444 (he : Even 444) :
    ∃ x : ℕ, arithDeriv x = 444 :=
  ⟨2195, by rw [show (2195:ℕ) = 5*439 by norm_num, ad_semiprime (p := 5) (q := 439) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_445 (he : Even 445) :
    ∃ x : ℕ, arithDeriv x = 445 :=
  absurd he (by decide)
private theorem exists_446 (he : Even 446) :
    ∃ x : ℕ, arithDeriv x = 446 :=
  ⟨1329, by rw [show (1329:ℕ) = 3*443 by norm_num, ad_semiprime (p := 3) (q := 443) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_447 (he : Even 447) :
    ∃ x : ℕ, arithDeriv x = 447 :=
  absurd he (by decide)
private theorem exists_448 (he : Even 448) :
    ∃ x : ℕ, arithDeriv x = 448 :=
  ⟨2215, by rw [show (2215:ℕ) = 5*443 by norm_num, ad_semiprime (p := 5) (q := 443) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_449 (he : Even 449) :
    ∃ x : ℕ, arithDeriv x = 449 :=
  absurd he (by decide)
private theorem exists_450 (he : Even 450) :
    ∃ x : ℕ, arithDeriv x = 450 :=
  ⟨3101, by rw [show (3101:ℕ) = 7*443 by norm_num, ad_semiprime (p := 7) (q := 443) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_451 (he : Even 451) :
    ∃ x : ℕ, arithDeriv x = 451 :=
  absurd he (by decide)
private theorem exists_452 (he : Even 452) :
    ∃ x : ℕ, arithDeriv x = 452 :=
  ⟨1347, by rw [show (1347:ℕ) = 3*449 by norm_num, ad_semiprime (p := 3) (q := 449) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_453 (he : Even 453) :
    ∃ x : ℕ, arithDeriv x = 453 :=
  absurd he (by decide)
private theorem exists_454 (he : Even 454) :
    ∃ x : ℕ, arithDeriv x = 454 :=
  ⟨2245, by rw [show (2245:ℕ) = 5*449 by norm_num, ad_semiprime (p := 5) (q := 449) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_455 (he : Even 455) :
    ∃ x : ℕ, arithDeriv x = 455 :=
  absurd he (by decide)
private theorem exists_456 (he : Even 456) :
    ∃ x : ℕ, arithDeriv x = 456 :=
  ⟨3143, by rw [show (3143:ℕ) = 7*449 by norm_num, ad_semiprime (p := 7) (q := 449) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_457 (he : Even 457) :
    ∃ x : ℕ, arithDeriv x = 457 :=
  absurd he (by decide)
private theorem exists_458 (he : Even 458) :
    ∃ x : ℕ, arithDeriv x = 458 :=
  ⟨8341, by rw [show (8341:ℕ) = 19*439 by norm_num, ad_semiprime (p := 19) (q := 439) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_459 (he : Even 459) :
    ∃ x : ℕ, arithDeriv x = 459 :=
  absurd he (by decide)
private theorem exists_460 (he : Even 460) :
    ∃ x : ℕ, arithDeriv x = 460 :=
  ⟨1371, by rw [show (1371:ℕ) = 3*457 by norm_num, ad_semiprime (p := 3) (q := 457) (by norm_num) (by norm_num) (by norm_num)]⟩
private theorem exists_461 (he : Even 461) :
    ∃ x : ℕ, arithDeriv x = 461 :=
  absurd he (by decide)
private theorem exists_462 (he : Even 462) :
    ∃ x : ℕ, arithDeriv x = 462 :=
  ⟨2285, by rw [show (2285:ℕ) = 5*457 by norm_num, ad_semiprime (p := 5) (q := 457) (by norm_num) (by norm_num) (by norm_num)]⟩

private theorem block_313_337 (k : ℕ) (hlo : 313 ≤ k) (hhi : k ≤ 337) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
  · exact exists_329 h0
  · exact exists_330 h0
  · exact exists_331 h0
  · exact exists_332 h0
  · exact exists_333 h0
  · exact exists_334 h0
  · exact exists_335 h0
  · exact exists_336 h0
  · exact exists_337 h0
private theorem block_338_362 (k : ℕ) (hlo : 338 ≤ k) (hhi : k ≤ 362) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
  · exact exists_354 h0
  · exact exists_355 h0
  · exact exists_356 h0
  · exact exists_357 h0
  · exact exists_358 h0
  · exact exists_359 h0
  · exact exists_360 h0
  · exact exists_361 h0
  · exact exists_362 h0
private theorem block_363_387 (k : ℕ) (hlo : 363 ≤ k) (hhi : k ≤ 387) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
  · exact exists_379 h0
  · exact exists_380 h0
  · exact exists_381 h0
  · exact exists_382 h0
  · exact exists_383 h0
  · exact exists_384 h0
  · exact exists_385 h0
  · exact exists_386 h0
  · exact exists_387 h0
private theorem block_388_412 (k : ℕ) (hlo : 388 ≤ k) (hhi : k ≤ 412) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
  · exact exists_404 h0
  · exact exists_405 h0
  · exact exists_406 h0
  · exact exists_407 h0
  · exact exists_408 h0
  · exact exists_409 h0
  · exact exists_410 h0
  · exact exists_411 h0
  · exact exists_412 h0
private theorem block_413_437 (k : ℕ) (hlo : 413 ≤ k) (hhi : k ≤ 437) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
  · exact exists_429 h0
  · exact exists_430 h0
  · exact exists_431 h0
  · exact exists_432 h0
  · exact exists_433 h0
  · exact exists_434 h0
  · exact exists_435 h0
  · exact exists_436 h0
  · exact exists_437 h0
private theorem block_438_462 (k : ℕ) (hlo : 438 ≤ k) (hhi : k ≤ 462) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  interval_cases k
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
  · exact exists_454 h0
  · exact exists_455 h0
  · exact exists_456 h0
  · exact exists_457 h0
  · exact exists_458 h0
  · exact exists_459 h0
  · exact exists_460 h0
  · exact exists_461 h0
  · exact exists_462 h0

private theorem of_range (k : ℕ) (hlo : 313 ≤ k) (hN : k ≤ 462) (h0 : Even k) :
    ∃ x : ℕ, arithDeriv x = k := by
  rcases Nat.lt_or_ge k 338 with h338 | h338
  · exact block_313_337 k hlo (Nat.lt_succ_iff.mp h338) h0
  rcases Nat.lt_or_ge k 363 with h363 | h363
  · exact block_338_362 k h338 (Nat.lt_succ_iff.mp h363) h0
  rcases Nat.lt_or_ge k 388 with h388 | h388
  · exact block_363_387 k h363 (Nat.lt_succ_iff.mp h388) h0
  rcases Nat.lt_or_ge k 413 with h413 | h413
  · exact block_388_412 k h388 (Nat.lt_succ_iff.mp h413) h0
  rcases Nat.lt_or_ge k 438 with h438 | h438
  · exact block_413_437 k h413 (Nat.lt_succ_iff.mp h438) h0
  exact block_438_462 k h438 hN h0

def H1 : Prop := ∀ k : ℕ, 312 < k → k ≤ 462 → Even k → ∃ x : ℕ, arithDeriv x = k

def H2 : Prop := ∀ k : ℕ, 462 < k → Even k → ∃ x : ℕ, arithDeriv x = k

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 313 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a098700_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 462
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a098700_R1_H2_R1_H2_R1_H2_R1
