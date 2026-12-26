import OMAReductions.R_oeis_a387947_R3_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a387947.R3.H1.R1 at m = 500 (cases in [351, 500]). -/

namespace OMA.R_oeis_a387947_R3_H1_R1_H2_R1

private theorem exists_351 (ho : Odd 351) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 351 ∧ 351 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 351 ∧ 351 ∣ a * (2 * b + a) :=
  ⟨6, 114, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 (ho : Odd 352) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 352 ∧ 352 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 352 ∧ 352 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_353 (ho : Odd 353) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 353 ∧ 353 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 353 ∧ 353 ∣ a * (2 * b + a) :=
  absurd ⟨353, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_354 (ho : Odd 354) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 354 ∧ 354 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 354 ∧ 354 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_355 (ho : Odd 355) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 355 ∧ 355 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 355 ∧ 355 ∣ a * (2 * b + a) :=
  ⟨15, 99, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 (ho : Odd 356) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 356 ∧ 356 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 356 ∧ 356 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_357 (ho : Odd 357) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 357 ∧ 357 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 357 ∧ 357 ∣ a * (2 * b + a) :=
  ⟨12, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 (ho : Odd 358) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 358 ∧ 358 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 358 ∧ 358 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_359 (ho : Odd 359) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 359 ∧ 359 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 359 ∧ 359 ∣ a * (2 * b + a) :=
  absurd ⟨359, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_360 (ho : Odd 360) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 360 ∧ 360 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 360 ∧ 360 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_361 (ho : Odd 361) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 361 ∧ 361 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 361 ∧ 361 ∣ a * (2 * b + a) :=
  ⟨19, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 (ho : Odd 362) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 362 ∧ 362 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 362 ∧ 362 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_363 (ho : Odd 363) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 363 ∧ 363 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 363 ∧ 363 ∣ a * (2 * b + a) :=
  ⟨9, 56, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 (ho : Odd 364) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 364 ∧ 364 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 364 ∧ 364 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_365 (ho : Odd 365) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 365 ∧ 365 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 365 ∧ 365 ∣ a * (2 * b + a) :=
  ⟨10, 68, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 (ho : Odd 366) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 366 ∧ 366 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 366 ∧ 366 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_367 (ho : Odd 367) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 367 ∧ 367 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 367 ∧ 367 ∣ a * (2 * b + a) :=
  absurd ⟨367, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_368 (ho : Odd 368) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 368 ∧ 368 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 368 ∧ 368 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_369 (ho : Odd 369) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 369 ∧ 369 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 369 ∧ 369 ∣ a * (2 * b + a) :=
  ⟨15, 54, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 (ho : Odd 370) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 370 ∧ 370 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 370 ∧ 370 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_371 (ho : Odd 371) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 371 ∧ 371 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 371 ∧ 371 ∣ a * (2 * b + a) :=
  ⟨7, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 (ho : Odd 372) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 372 ∧ 372 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 372 ∧ 372 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_373 (ho : Odd 373) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 373 ∧ 373 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 373 ∧ 373 ∣ a * (2 * b + a) :=
  absurd ⟨373, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_374 (ho : Odd 374) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 374 ∧ 374 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 374 ∧ 374 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_375 (ho : Odd 375) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 375 ∧ 375 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 375 ∧ 375 ∣ a * (2 * b + a) :=
  ⟨12, 119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 (ho : Odd 376) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 376 ∧ 376 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 376 ∧ 376 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_377 (ho : Odd 377) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 377 ∧ 377 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 377 ∧ 377 ∣ a * (2 * b + a) :=
  ⟨13, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 (ho : Odd 378) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 378 ∧ 378 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 378 ∧ 378 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_379 (ho : Odd 379) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 379 ∧ 379 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 379 ∧ 379 ∣ a * (2 * b + a) :=
  absurd ⟨379, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_380 (ho : Odd 380) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 380 ∧ 380 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 380 ∧ 380 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_381 (ho : Odd 381) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 381 ∧ 381 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 381 ∧ 381 ∣ a * (2 * b + a) :=
  ⟨21, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 (ho : Odd 382) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 382 ∧ 382 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 382 ∧ 382 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_383 (ho : Odd 383) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 383 ∧ 383 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 383 ∧ 383 ∣ a * (2 * b + a) :=
  absurd ⟨383, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_384 (ho : Odd 384) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 384 ∧ 384 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 384 ∧ 384 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_385 (ho : Odd 385) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 385 ∧ 385 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 385 ∧ 385 ∣ a * (2 * b + a) :=
  ⟨5, 36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 (ho : Odd 386) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 386 ∧ 386 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 386 ∧ 386 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_387 (ho : Odd 387) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 387 ∧ 387 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 387 ∧ 387 ∣ a * (2 * b + a) :=
  ⟨9, 146, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 (ho : Odd 388) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 388 ∧ 388 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 388 ∧ 388 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_389 (ho : Odd 389) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 389 ∧ 389 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 389 ∧ 389 ∣ a * (2 * b + a) :=
  absurd ⟨389, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_390 (ho : Odd 390) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 390 ∧ 390 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 390 ∧ 390 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_391 (ho : Odd 391) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 391 ∧ 391 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 391 ∧ 391 ∣ a * (2 * b + a) :=
  ⟨17, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 (ho : Odd 392) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 392 ∧ 392 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 392 ∧ 392 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_393 (ho : Odd 393) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 393 ∧ 393 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 393 ∧ 393 ∣ a * (2 * b + a) :=
  absurd ⟨131, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_394 (ho : Odd 394) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 394 ∧ 394 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 394 ∧ 394 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_395 (ho : Odd 395) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 395 ∧ 395 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 395 ∧ 395 ∣ a * (2 * b + a) :=
  ⟨20, 69, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 (ho : Odd 396) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 396 ∧ 396 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 396 ∧ 396 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_397 (ho : Odd 397) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 397 ∧ 397 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 397 ∧ 397 ∣ a * (2 * b + a) :=
  absurd ⟨397, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_398 (ho : Odd 398) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 398 ∧ 398 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 398 ∧ 398 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_399 (ho : Odd 399) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 399 ∧ 399 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 399 ∧ 399 ∣ a * (2 * b + a) :=
  ⟨3, 65, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 (ho : Odd 400) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 400 ∧ 400 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 400 ∧ 400 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_401 (ho : Odd 401) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 401 ∧ 401 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 401 ∧ 401 ∣ a * (2 * b + a) :=
  absurd ⟨401, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_402 (ho : Odd 402) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 402 ∧ 402 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 402 ∧ 402 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_403 (ho : Odd 403) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 403 ∧ 403 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 403 ∧ 403 ∣ a * (2 * b + a) :=
  ⟨26, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 (ho : Odd 404) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 404 ∧ 404 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 404 ∧ 404 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_405 (ho : Odd 405) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 405 ∧ 405 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 405 ∧ 405 ∣ a * (2 * b + a) :=
  ⟨15, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 (ho : Odd 406) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 406 ∧ 406 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 406 ∧ 406 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_407 (ho : Odd 407) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 407 ∧ 407 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 407 ∧ 407 ∣ a * (2 * b + a) :=
  ⟨22, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 (ho : Odd 408) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 408 ∧ 408 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 408 ∧ 408 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_409 (ho : Odd 409) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 409 ∧ 409 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 409 ∧ 409 ∣ a * (2 * b + a) :=
  absurd ⟨409, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_410 (ho : Odd 410) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 410 ∧ 410 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 410 ∧ 410 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_411 (ho : Odd 411) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 411 ∧ 411 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 411 ∧ 411 ∣ a * (2 * b + a) :=
  absurd ⟨137, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_412 (ho : Odd 412) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 412 ∧ 412 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 412 ∧ 412 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_413 (ho : Odd 413) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 413 ∧ 413 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 413 ∧ 413 ∣ a * (2 * b + a) :=
  ⟨7, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 (ho : Odd 414) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 414 ∧ 414 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 414 ∧ 414 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_415 (ho : Odd 415) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 415 ∧ 415 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 415 ∧ 415 ∣ a * (2 * b + a) :=
  ⟨5, 39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 (ho : Odd 416) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 416 ∧ 416 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 416 ∧ 416 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_417 (ho : Odd 417) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 417 ∧ 417 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 417 ∧ 417 ∣ a * (2 * b + a) :=
  ⟨9, 65, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 (ho : Odd 418) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 418 ∧ 418 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 418 ∧ 418 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_419 (ho : Odd 419) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 419 ∧ 419 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 419 ∧ 419 ∣ a * (2 * b + a) :=
  absurd ⟨419, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_420 (ho : Odd 420) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 420 ∧ 420 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 420 ∧ 420 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_421 (ho : Odd 421) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 421 ∧ 421 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 421 ∧ 421 ∣ a * (2 * b + a) :=
  absurd ⟨421, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_422 (ho : Odd 422) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 422 ∧ 422 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 422 ∧ 422 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_423 (ho : Odd 423) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 423 ∧ 423 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 423 ∧ 423 ∣ a * (2 * b + a) :=
  absurd ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_424 (ho : Odd 424) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 424 ∧ 424 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 424 ∧ 424 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_425 (ho : Odd 425) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 425 ∧ 425 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 425 ∧ 425 ∣ a * (2 * b + a) :=
  ⟨15, 35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 (ho : Odd 426) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 426 ∧ 426 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 426 ∧ 426 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_427 (ho : Odd 427) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 427 ∧ 427 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 427 ∧ 427 ∣ a * (2 * b + a) :=
  ⟨14, 54, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 (ho : Odd 428) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 428 ∧ 428 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 428 ∧ 428 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_429 (ho : Odd 429) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 429 ∧ 429 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 429 ∧ 429 ∣ a * (2 * b + a) :=
  ⟨6, 140, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 (ho : Odd 430) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 430 ∧ 430 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 430 ∧ 430 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_431 (ho : Odd 431) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 431 ∧ 431 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 431 ∧ 431 ∣ a * (2 * b + a) :=
  absurd ⟨431, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_432 (ho : Odd 432) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 432 ∧ 432 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 432 ∧ 432 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_433 (ho : Odd 433) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 433 ∧ 433 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 433 ∧ 433 ∣ a * (2 * b + a) :=
  absurd ⟨433, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_434 (ho : Odd 434) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 434 ∧ 434 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 434 ∧ 434 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_435 (ho : Odd 435) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 435 ∧ 435 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 435 ∧ 435 ∣ a * (2 * b + a) :=
  ⟨15, 36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 (ho : Odd 436) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 436 ∧ 436 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 436 ∧ 436 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_437 (ho : Odd 437) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 437 ∧ 437 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 437 ∧ 437 ∣ a * (2 * b + a) :=
  ⟨19, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 (ho : Odd 438) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 438 ∧ 438 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 438 ∧ 438 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_439 (ho : Odd 439) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 439 ∧ 439 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 439 ∧ 439 ∣ a * (2 * b + a) :=
  absurd ⟨439, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_440 (ho : Odd 440) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 440 ∧ 440 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 440 ∧ 440 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_441 (ho : Odd 441) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 441 ∧ 441 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 441 ∧ 441 ∣ a * (2 * b + a) :=
  ⟨9, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 (ho : Odd 442) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 442 ∧ 442 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 442 ∧ 442 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_443 (ho : Odd 443) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 443 ∧ 443 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 443 ∧ 443 ∣ a * (2 * b + a) :=
  absurd ⟨443, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_444 (ho : Odd 444) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 444 ∧ 444 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 444 ∧ 444 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_445 (ho : Odd 445) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 445 ∧ 445 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 445 ∧ 445 ∣ a * (2 * b + a) :=
  ⟨10, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 (ho : Odd 446) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 446 ∧ 446 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 446 ∧ 446 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_447 (ho : Odd 447) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 447 ∧ 447 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 447 ∧ 447 ∣ a * (2 * b + a) :=
  absurd ⟨149, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_448 (ho : Odd 448) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 448 ∧ 448 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 448 ∧ 448 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_449 (ho : Odd 449) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 449 ∧ 449 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 449 ∧ 449 ∣ a * (2 * b + a) :=
  absurd ⟨449, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_450 (ho : Odd 450) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 450 ∧ 450 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 450 ∧ 450 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_451 (ho : Odd 451) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 451 ∧ 451 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 451 ∧ 451 ∣ a * (2 * b + a) :=
  ⟨11, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 (ho : Odd 452) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 452 ∧ 452 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 452 ∧ 452 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_453 (ho : Odd 453) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 453 ∧ 453 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 453 ∧ 453 ∣ a * (2 * b + a) :=
  ⟨15, 68, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 (ho : Odd 454) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 454 ∧ 454 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 454 ∧ 454 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_455 (ho : Odd 455) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 455 ∧ 455 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 455 ∧ 455 ∣ a * (2 * b + a) :=
  ⟨7, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 (ho : Odd 456) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 456 ∧ 456 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 456 ∧ 456 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_457 (ho : Odd 457) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 457 ∧ 457 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 457 ∧ 457 ∣ a * (2 * b + a) :=
  absurd ⟨457, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_458 (ho : Odd 458) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 458 ∧ 458 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 458 ∧ 458 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_459 (ho : Odd 459) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 459 ∧ 459 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 459 ∧ 459 ∣ a * (2 * b + a) :=
  ⟨3, 75, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 (ho : Odd 460) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 460 ∧ 460 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 460 ∧ 460 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_461 (ho : Odd 461) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 461 ∧ 461 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 461 ∧ 461 ∣ a * (2 * b + a) :=
  absurd ⟨461, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_462 (ho : Odd 462) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 462 ∧ 462 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 462 ∧ 462 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_463 (ho : Odd 463) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 463 ∧ 463 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 463 ∧ 463 ∣ a * (2 * b + a) :=
  absurd ⟨463, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_464 (ho : Odd 464) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 464 ∧ 464 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 464 ∧ 464 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_465 (ho : Odd 465) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 465 ∧ 465 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 465 ∧ 465 ∣ a * (2 * b + a) :=
  ⟨15, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 (ho : Odd 466) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 466 ∧ 466 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 466 ∧ 466 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_467 (ho : Odd 467) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 467 ∧ 467 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 467 ∧ 467 ∣ a * (2 * b + a) :=
  absurd ⟨467, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_468 (ho : Odd 468) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 468 ∧ 468 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 468 ∧ 468 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_469 (ho : Odd 469) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 469 ∧ 469 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 469 ∧ 469 ∣ a * (2 * b + a) :=
  ⟨21, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 (ho : Odd 470) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 470 ∧ 470 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 470 ∧ 470 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_471 (ho : Odd 471) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 471 ∧ 471 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 471 ∧ 471 ∣ a * (2 * b + a) :=
  ⟨9, 74, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 (ho : Odd 472) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 472 ∧ 472 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 472 ∧ 472 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_473 (ho : Odd 473) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 473 ∧ 473 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 473 ∧ 473 ∣ a * (2 * b + a) :=
  ⟨33, 48, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 (ho : Odd 474) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 474 ∧ 474 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 474 ∧ 474 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_475 (ho : Odd 475) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 475 ∧ 475 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 475 ∧ 475 ∣ a * (2 * b + a) :=
  ⟨35, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 (ho : Odd 476) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 476 ∧ 476 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 476 ∧ 476 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_477 (ho : Odd 477) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 477 ∧ 477 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 477 ∧ 477 ∣ a * (2 * b + a) :=
  ⟨3, 78, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 (ho : Odd 478) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 478 ∧ 478 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 478 ∧ 478 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_479 (ho : Odd 479) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 479 ∧ 479 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 479 ∧ 479 ∣ a * (2 * b + a) :=
  absurd ⟨479, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_480 (ho : Odd 480) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 480 ∧ 480 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 480 ∧ 480 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_481 (ho : Odd 481) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 481 ∧ 481 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 481 ∧ 481 ∣ a * (2 * b + a) :=
  ⟨13, 86, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 (ho : Odd 482) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 482 ∧ 482 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 482 ∧ 482 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_483 (ho : Odd 483) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 483 ∧ 483 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 483 ∧ 483 ∣ a * (2 * b + a) :=
  absurd ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_484 (ho : Odd 484) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 484 ∧ 484 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 484 ∧ 484 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_485 (ho : Odd 485) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 485 ∧ 485 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 485 ∧ 485 ∣ a * (2 * b + a) :=
  absurd ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_486 (ho : Odd 486) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 486 ∧ 486 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 486 ∧ 486 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_487 (ho : Odd 487) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 487 ∧ 487 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 487 ∧ 487 ∣ a * (2 * b + a) :=
  absurd ⟨487, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_488 (ho : Odd 488) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 488 ∧ 488 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 488 ∧ 488 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_489 (ho : Odd 489) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 489 ∧ 489 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 489 ∧ 489 ∣ a * (2 * b + a) :=
  ⟨15, 74, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 (ho : Odd 490) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 490 ∧ 490 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 490 ∧ 490 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_491 (ho : Odd 491) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 491 ∧ 491 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 491 ∧ 491 ∣ a * (2 * b + a) :=
  absurd ⟨491, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_492 (ho : Odd 492) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 492 ∧ 492 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 492 ∧ 492 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_493 (ho : Odd 493) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 493 ∧ 493 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 493 ∧ 493 ∣ a * (2 * b + a) :=
  ⟨17, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 (ho : Odd 494) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 494 ∧ 494 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 494 ∧ 494 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_495 (ho : Odd 495) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 495 ∧ 495 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 495 ∧ 495 ∣ a * (2 * b + a) :=
  ⟨15, 75, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 (ho : Odd 496) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 496 ∧ 496 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 496 ∧ 496 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_497 (ho : Odd 497) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 497 ∧ 497 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 497 ∧ 497 ∣ a * (2 * b + a) :=
  ⟨28, 128, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 (ho : Odd 498) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 498 ∧ 498 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 498 ∧ 498 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_499 (ho : Odd 499) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 499 ∧ 499 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 499 ∧ 499 ∣ a * (2 * b + a) :=
  absurd ⟨499, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnp
private theorem exists_500 (ho : Odd 500) (hnp : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 500 ∧ 500 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 500 ∧ 500 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega

private theorem block_351_375 (m : ℕ) (hlo : 351 ≤ m) (hhi : m ≤ 375) (h0 : Odd m) (h1 : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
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
  · exact exists_372 h0 h1
  · exact exists_373 h0 h1
  · exact exists_374 h0 h1
  · exact exists_375 h0 h1
private theorem block_376_400 (m : ℕ) (hlo : 376 ≤ m) (hhi : m ≤ 400) (h0 : Odd m) (h1 : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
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
  · exact exists_397 h0 h1
  · exact exists_398 h0 h1
  · exact exists_399 h0 h1
  · exact exists_400 h0 h1
private theorem block_401_425 (m : ℕ) (hlo : 401 ≤ m) (hhi : m ≤ 425) (h0 : Odd m) (h1 : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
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
  · exact exists_422 h0 h1
  · exact exists_423 h0 h1
  · exact exists_424 h0 h1
  · exact exists_425 h0 h1
private theorem block_426_450 (m : ℕ) (hlo : 426 ≤ m) (hhi : m ≤ 450) (h0 : Odd m) (h1 : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_426 h0 h1
  · exact exists_427 h0 h1
  · exact exists_428 h0 h1
  · exact exists_429 h0 h1
  · exact exists_430 h0 h1
  · exact exists_431 h0 h1
  · exact exists_432 h0 h1
  · exact exists_433 h0 h1
  · exact exists_434 h0 h1
  · exact exists_435 h0 h1
  · exact exists_436 h0 h1
  · exact exists_437 h0 h1
  · exact exists_438 h0 h1
  · exact exists_439 h0 h1
  · exact exists_440 h0 h1
  · exact exists_441 h0 h1
  · exact exists_442 h0 h1
  · exact exists_443 h0 h1
  · exact exists_444 h0 h1
  · exact exists_445 h0 h1
  · exact exists_446 h0 h1
  · exact exists_447 h0 h1
  · exact exists_448 h0 h1
  · exact exists_449 h0 h1
  · exact exists_450 h0 h1
private theorem block_451_475 (m : ℕ) (hlo : 451 ≤ m) (hhi : m ≤ 475) (h0 : Odd m) (h1 : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_451 h0 h1
  · exact exists_452 h0 h1
  · exact exists_453 h0 h1
  · exact exists_454 h0 h1
  · exact exists_455 h0 h1
  · exact exists_456 h0 h1
  · exact exists_457 h0 h1
  · exact exists_458 h0 h1
  · exact exists_459 h0 h1
  · exact exists_460 h0 h1
  · exact exists_461 h0 h1
  · exact exists_462 h0 h1
  · exact exists_463 h0 h1
  · exact exists_464 h0 h1
  · exact exists_465 h0 h1
  · exact exists_466 h0 h1
  · exact exists_467 h0 h1
  · exact exists_468 h0 h1
  · exact exists_469 h0 h1
  · exact exists_470 h0 h1
  · exact exists_471 h0 h1
  · exact exists_472 h0 h1
  · exact exists_473 h0 h1
  · exact exists_474 h0 h1
  · exact exists_475 h0 h1
private theorem block_476_500 (m : ℕ) (hlo : 476 ≤ m) (hhi : m ≤ 500) (h0 : Odd m) (h1 : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_476 h0 h1
  · exact exists_477 h0 h1
  · exact exists_478 h0 h1
  · exact exists_479 h0 h1
  · exact exists_480 h0 h1
  · exact exists_481 h0 h1
  · exact exists_482 h0 h1
  · exact exists_483 h0 h1
  · exact exists_484 h0 h1
  · exact exists_485 h0 h1
  · exact exists_486 h0 h1
  · exact exists_487 h0 h1
  · exact exists_488 h0 h1
  · exact exists_489 h0 h1
  · exact exists_490 h0 h1
  · exact exists_491 h0 h1
  · exact exists_492 h0 h1
  · exact exists_493 h0 h1
  · exact exists_494 h0 h1
  · exact exists_495 h0 h1
  · exact exists_496 h0 h1
  · exact exists_497 h0 h1
  · exact exists_498 h0 h1
  · exact exists_499 h0 h1
  · exact exists_500 h0 h1

private theorem of_range (m : ℕ) (hlo : 351 ≤ m) (hN : m ≤ 500) (h0 : Odd m) (h1 : (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a) := by
  rcases Nat.lt_or_ge m 376 with h376 | h376
  · exact block_351_375 m hlo (Nat.lt_succ_iff.mp h376) h0 h1
  rcases Nat.lt_or_ge m 401 with h401 | h401
  · exact block_376_400 m h376 (Nat.lt_succ_iff.mp h401) h0 h1
  rcases Nat.lt_or_ge m 426 with h426 | h426
  · exact block_401_425 m h401 (Nat.lt_succ_iff.mp h426) h0 h1
  rcases Nat.lt_or_ge m 451 with h451 | h451
  · exact block_426_450 m h426 (Nat.lt_succ_iff.mp h451) h0 h1
  rcases Nat.lt_or_ge m 476 with h476 | h476
  · exact block_451_475 m h451 (Nat.lt_succ_iff.mp h476) h0 h1
  exact block_476_500 m h476 hN h0 h1

def H1 : Prop := ∀ m : ℕ, 350 < m → m ≤ 500 → Odd m → (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) → ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a)

def H2 : Prop := ∀ m : ℕ, 500 < m → Odd m → (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) → ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ m ∧ m ∣ a * (2 * b + a)

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1
  have hl : 351 ≤ m := by omega
  exact of_range m hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a387947_R3_H1_R1.H2 := by
  intro h1 h2 m hlo a0 a1
  by_cases hle : m ≤ 500
  · exact h1 m hlo hle a0 a1
  · exact h2 m (by omega) a0 a1

end OMA.R_oeis_a387947_R3_H1_R1_H2_R1
