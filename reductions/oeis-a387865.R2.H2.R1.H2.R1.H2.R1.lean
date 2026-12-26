import OMAReductions.R_oeis_a387865_R2_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a387865.R2.H2.R1.H2.R1 at n = 464 (cases in [315, 464]). -/

namespace OMA.R_oeis_a387865_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a387865

private theorem exists_315 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 315 :=
  ⟨97, 101, 4, 27, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_316 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 316 :=
  ⟨11, 13, 5, 19, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_317 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 317 :=
  ⟨43, 47, 5, 17, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_318 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 318 :=
  ⟨29, 31, 6, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_319 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 319 :=
  ⟨13, 17, 5, 19, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_320 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 320 :=
  ⟨61, 67, 9, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_321 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 321 :=
  ⟨79, 83, 5, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_322 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 322 :=
  ⟨17, 19, 5, 19, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_323 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 323 :=
  ⟨97, 101, 6, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_324 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 324 :=
  ⟨3, 5, 7, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_325 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 325 :=
  ⟨19, 23, 5, 19, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_326 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 326 :=
  ⟨5, 7, 7, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_327 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 327 :=
  ⟨37, 41, 6, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_328 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 328 :=
  ⟨53, 59, 5, 17, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_329 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 329 :=
  ⟨7, 11, 7, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_330 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 330 :=
  ⟨23, 29, 5, 19, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_331 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 331 :=
  ⟨97, 101, 4, 29, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_332 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 332 :=
  ⟨11, 13, 7, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_333 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 333 :=
  ⟨43, 47, 6, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_334 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 334 :=
  ⟨29, 31, 5, 19, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_335 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 335 :=
  ⟨13, 17, 7, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_336 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 336 :=
  ⟨61, 67, 5, 17, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_337 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 337 :=
  ⟨79, 83, 9, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_338 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 338 :=
  ⟨17, 19, 7, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_339 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 339 :=
  ⟨97, 101, 5, 15, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_340 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 340 :=
  ⟨3, 5, 5, 21, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_341 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 341 :=
  ⟨19, 23, 7, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_342 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 342 :=
  ⟨5, 7, 5, 21, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_343 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 343 :=
  ⟨37, 41, 5, 19, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_344 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 344 :=
  ⟨53, 59, 6, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_345 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 345 :=
  ⟨7, 11, 5, 21, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_346 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 346 :=
  ⟨23, 29, 7, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_347 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 347 :=
  ⟨97, 101, 4, 31, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_348 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 348 :=
  ⟨11, 13, 5, 21, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_349 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 349 :=
  ⟨43, 47, 5, 19, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_350 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 350 :=
  ⟨29, 31, 7, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_351 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 351 :=
  ⟨13, 17, 5, 21, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_352 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 352 :=
  ⟨61, 67, 6, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_353 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 353 :=
  ⟨79, 83, 5, 17, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_354 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 354 :=
  ⟨17, 19, 5, 21, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_355 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 355 :=
  ⟨97, 101, 9, 1, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_356 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 356 :=
  ⟨3, 5, 6, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_357 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 357 :=
  ⟨19, 23, 5, 21, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_358 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 358 :=
  ⟨5, 7, 6, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_359 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 359 :=
  ⟨37, 41, 7, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_360 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 360 :=
  ⟨53, 59, 5, 19, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_361 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 361 :=
  ⟨7, 11, 6, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_362 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 362 :=
  ⟨23, 29, 5, 21, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_363 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 363 :=
  ⟨193, 197, 4, 21, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_364 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 364 :=
  ⟨11, 13, 6, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_365 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 365 :=
  ⟨43, 47, 7, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_366 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 366 :=
  ⟨29, 31, 5, 21, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_367 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 367 :=
  ⟨13, 17, 6, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_368 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 368 :=
  ⟨61, 67, 5, 19, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_369 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 369 :=
  ⟨79, 83, 6, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_370 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 370 :=
  ⟨17, 19, 6, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_371 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 371 :=
  ⟨97, 101, 5, 17, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_372 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 372 :=
  ⟨3, 5, 5, 23, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_373 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 373 :=
  ⟨19, 23, 6, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_374 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 374 :=
  ⟨5, 7, 5, 23, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_375 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 375 :=
  ⟨37, 41, 5, 21, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_376 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 376 :=
  ⟨53, 59, 7, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_377 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 377 :=
  ⟨7, 11, 5, 23, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_378 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 378 :=
  ⟨23, 29, 6, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_379 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 379 :=
  ⟨193, 197, 4, 23, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_380 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 380 :=
  ⟨11, 13, 5, 23, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_381 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 381 :=
  ⟨43, 47, 5, 21, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_382 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 382 :=
  ⟨29, 31, 6, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_383 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 383 :=
  ⟨13, 17, 5, 23, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_384 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 384 :=
  ⟨61, 67, 7, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_385 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 385 :=
  ⟨79, 83, 5, 19, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_386 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 386 :=
  ⟨17, 19, 5, 23, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_387 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 387 :=
  ⟨97, 101, 6, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_388 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 388 :=
  ⟨3, 5, 8, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_389 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 389 :=
  ⟨19, 23, 5, 23, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_390 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 390 :=
  ⟨5, 7, 8, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_391 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 391 :=
  ⟨37, 41, 6, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_392 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 392 :=
  ⟨53, 59, 5, 21, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_393 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 393 :=
  ⟨7, 11, 8, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_394 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 394 :=
  ⟨23, 29, 5, 23, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_395 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 395 :=
  ⟨193, 197, 4, 25, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_396 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 396 :=
  ⟨11, 13, 8, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_397 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 397 :=
  ⟨43, 47, 6, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_398 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 398 :=
  ⟨29, 31, 5, 23, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_399 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 399 :=
  ⟨13, 17, 8, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_400 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 400 :=
  ⟨61, 67, 5, 21, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_401 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 401 :=
  ⟨79, 83, 7, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_402 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 402 :=
  ⟨17, 19, 8, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_403 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 403 :=
  ⟨97, 101, 5, 19, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_404 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 404 :=
  ⟨3, 5, 5, 25, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_405 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 405 :=
  ⟨19, 23, 8, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_406 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 406 :=
  ⟨5, 7, 5, 25, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_407 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 407 :=
  ⟨37, 41, 5, 23, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_408 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 408 :=
  ⟨53, 59, 6, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_409 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 409 :=
  ⟨7, 11, 5, 25, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_410 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 410 :=
  ⟨23, 29, 8, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_411 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 411 :=
  ⟨193, 197, 4, 27, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_412 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 412 :=
  ⟨11, 13, 5, 25, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_413 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 413 :=
  ⟨43, 47, 5, 23, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_414 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 414 :=
  ⟨29, 31, 8, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_415 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 415 :=
  ⟨13, 17, 5, 25, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_416 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 416 :=
  ⟨61, 67, 6, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_417 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 417 :=
  ⟨79, 83, 5, 21, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_418 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 418 :=
  ⟨17, 19, 5, 25, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_419 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 419 :=
  ⟨97, 101, 7, 5, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_420 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 420 :=
  ⟨3, 5, 6, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_421 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 421 :=
  ⟨19, 23, 5, 25, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_422 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 422 :=
  ⟨5, 7, 6, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_423 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 423 :=
  ⟨37, 41, 8, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_424 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 424 :=
  ⟨53, 59, 5, 23, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_425 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 425 :=
  ⟨7, 11, 6, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_426 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 426 :=
  ⟨23, 29, 5, 25, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_427 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 427 :=
  ⟨193, 197, 4, 29, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_428 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 428 :=
  ⟨11, 13, 6, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_429 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 429 :=
  ⟨43, 47, 8, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_430 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 430 :=
  ⟨29, 31, 5, 25, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_431 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 431 :=
  ⟨13, 17, 6, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_432 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 432 :=
  ⟨61, 67, 5, 23, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_433 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 433 :=
  ⟨79, 83, 6, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_434 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 434 :=
  ⟨17, 19, 6, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_435 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 435 :=
  ⟨97, 101, 5, 21, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_436 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 436 :=
  ⟨3, 5, 5, 27, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_437 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 437 :=
  ⟨19, 23, 6, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_438 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 438 :=
  ⟨5, 7, 5, 27, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_439 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 439 :=
  ⟨37, 41, 5, 25, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_440 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 440 :=
  ⟨53, 59, 8, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_441 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 441 :=
  ⟨7, 11, 5, 27, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_442 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 442 :=
  ⟨23, 29, 6, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_443 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 443 :=
  ⟨193, 197, 4, 31, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_444 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 444 :=
  ⟨11, 13, 5, 27, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_445 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 445 :=
  ⟨43, 47, 5, 25, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_446 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 446 :=
  ⟨29, 31, 6, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_447 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 447 :=
  ⟨13, 17, 5, 27, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_448 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 448 :=
  ⟨61, 67, 8, 3, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_449 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 449 :=
  ⟨79, 83, 5, 23, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_450 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 450 :=
  ⟨17, 19, 5, 27, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_451 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 451 :=
  ⟨97, 101, 6, 11, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_452 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 452 :=
  ⟨3, 5, 7, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_453 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 453 :=
  ⟨19, 23, 5, 27, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_454 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 454 :=
  ⟨5, 7, 7, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_455 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 455 :=
  ⟨37, 41, 6, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_456 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 456 :=
  ⟨53, 59, 5, 25, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_457 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 457 :=
  ⟨7, 11, 7, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_458 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 458 :=
  ⟨23, 29, 5, 27, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_459 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 459 :=
  ⟨313, 317, 5, 9, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_460 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 460 :=
  ⟨11, 13, 7, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_461 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 461 :=
  ⟨43, 47, 6, 13, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_462 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 462 :=
  ⟨29, 31, 5, 27, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_463 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 463 :=
  ⟨13, 17, 7, 7, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩
private theorem exists_464 :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * 464 :=
  ⟨61, 67, 5, 25, ⟨by norm_num, by norm_num, by norm_num, by intro r hr1 hr2; interval_cases r <;> norm_num⟩, by decide, by norm_num, by norm_num⟩

private theorem block_315_339 (n : ℕ) (hlo : 315 ≤ n) (hhi : n ≤ 339) (h0 : 4 < n) :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n := by
  interval_cases n
  · exact exists_315
  · exact exists_316
  · exact exists_317
  · exact exists_318
  · exact exists_319
  · exact exists_320
  · exact exists_321
  · exact exists_322
  · exact exists_323
  · exact exists_324
  · exact exists_325
  · exact exists_326
  · exact exists_327
  · exact exists_328
  · exact exists_329
  · exact exists_330
  · exact exists_331
  · exact exists_332
  · exact exists_333
  · exact exists_334
  · exact exists_335
  · exact exists_336
  · exact exists_337
  · exact exists_338
  · exact exists_339
private theorem block_340_364 (n : ℕ) (hlo : 340 ≤ n) (hhi : n ≤ 364) (h0 : 4 < n) :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n := by
  interval_cases n
  · exact exists_340
  · exact exists_341
  · exact exists_342
  · exact exists_343
  · exact exists_344
  · exact exists_345
  · exact exists_346
  · exact exists_347
  · exact exists_348
  · exact exists_349
  · exact exists_350
  · exact exists_351
  · exact exists_352
  · exact exists_353
  · exact exists_354
  · exact exists_355
  · exact exists_356
  · exact exists_357
  · exact exists_358
  · exact exists_359
  · exact exists_360
  · exact exists_361
  · exact exists_362
  · exact exists_363
  · exact exists_364
private theorem block_365_389 (n : ℕ) (hlo : 365 ≤ n) (hhi : n ≤ 389) (h0 : 4 < n) :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n := by
  interval_cases n
  · exact exists_365
  · exact exists_366
  · exact exists_367
  · exact exists_368
  · exact exists_369
  · exact exists_370
  · exact exists_371
  · exact exists_372
  · exact exists_373
  · exact exists_374
  · exact exists_375
  · exact exists_376
  · exact exists_377
  · exact exists_378
  · exact exists_379
  · exact exists_380
  · exact exists_381
  · exact exists_382
  · exact exists_383
  · exact exists_384
  · exact exists_385
  · exact exists_386
  · exact exists_387
  · exact exists_388
  · exact exists_389
private theorem block_390_414 (n : ℕ) (hlo : 390 ≤ n) (hhi : n ≤ 414) (h0 : 4 < n) :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n := by
  interval_cases n
  · exact exists_390
  · exact exists_391
  · exact exists_392
  · exact exists_393
  · exact exists_394
  · exact exists_395
  · exact exists_396
  · exact exists_397
  · exact exists_398
  · exact exists_399
  · exact exists_400
  · exact exists_401
  · exact exists_402
  · exact exists_403
  · exact exists_404
  · exact exists_405
  · exact exists_406
  · exact exists_407
  · exact exists_408
  · exact exists_409
  · exact exists_410
  · exact exists_411
  · exact exists_412
  · exact exists_413
  · exact exists_414
private theorem block_415_439 (n : ℕ) (hlo : 415 ≤ n) (hhi : n ≤ 439) (h0 : 4 < n) :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n := by
  interval_cases n
  · exact exists_415
  · exact exists_416
  · exact exists_417
  · exact exists_418
  · exact exists_419
  · exact exists_420
  · exact exists_421
  · exact exists_422
  · exact exists_423
  · exact exists_424
  · exact exists_425
  · exact exists_426
  · exact exists_427
  · exact exists_428
  · exact exists_429
  · exact exists_430
  · exact exists_431
  · exact exists_432
  · exact exists_433
  · exact exists_434
  · exact exists_435
  · exact exists_436
  · exact exists_437
  · exact exists_438
  · exact exists_439
private theorem block_440_464 (n : ℕ) (hlo : 440 ≤ n) (hhi : n ≤ 464) (h0 : 4 < n) :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n := by
  interval_cases n
  · exact exists_440
  · exact exists_441
  · exact exists_442
  · exact exists_443
  · exact exists_444
  · exact exists_445
  · exact exists_446
  · exact exists_447
  · exact exists_448
  · exact exists_449
  · exact exists_450
  · exact exists_451
  · exact exists_452
  · exact exists_453
  · exact exists_454
  · exact exists_455
  · exact exists_456
  · exact exists_457
  · exact exists_458
  · exact exists_459
  · exact exists_460
  · exact exists_461
  · exact exists_462
  · exact exists_463
  · exact exists_464

private theorem of_range (n : ℕ) (hlo : 315 ≤ n) (hN : n ≤ 464) (h0 : 4 < n) :
    ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n := by
  rcases Nat.lt_or_ge n 340 with h340 | h340
  · exact block_315_339 n hlo (Nat.lt_succ_iff.mp h340) h0
  rcases Nat.lt_or_ge n 365 with h365 | h365
  · exact block_340_364 n h340 (Nat.lt_succ_iff.mp h365) h0
  rcases Nat.lt_or_ge n 390 with h390 | h390
  · exact block_365_389 n h365 (Nat.lt_succ_iff.mp h390) h0
  rcases Nat.lt_or_ge n 415 with h415 | h415
  · exact block_390_414 n h390 (Nat.lt_succ_iff.mp h415) h0
  rcases Nat.lt_or_ge n 440 with h440 | h440
  · exact block_415_439 n h415 (Nat.lt_succ_iff.mp h440) h0
  exact block_440_464 n h440 hN h0

def H1 : Prop := ∀ n : ℕ, 314 < n → n ≤ 464 → 4 < n → ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n

def H2 : Prop := ∀ n : ℕ, 464 < n → 4 < n → ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 315 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a387865_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 464
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a387865_R2_H2_R1_H2_R1_H2_R1
