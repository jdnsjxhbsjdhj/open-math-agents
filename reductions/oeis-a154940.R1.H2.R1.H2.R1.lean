import OMAReductions.R_oeis_a154940_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a154940.R1.H2.R1 at n = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a154940_R1_H2_R1_H2_R1

open OMA.S_oeis_a154940

private theorem exists_451 (_h5 : 5 ≤ 451) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 451 := by
  refine ⟨449, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_452 (_h5 : 5 ≤ 452) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 452 := by
  refine ⟨449, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_453 (_h5 : 5 ≤ 453) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 453 := by
  refine ⟨449, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_454 (_h5 : 5 ≤ 454) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 454 := by
  refine ⟨449, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_455 (_h5 : 5 ≤ 455) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 455 := by
  refine ⟨443, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_456 (_h5 : 5 ≤ 456) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 456 := by
  refine ⟨379, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_457 (_h5 : 5 ≤ 457) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 457 := by
  refine ⟨449, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_458 (_h5 : 5 ≤ 458) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 458 := by
  refine ⟨439, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_459 (_h5 : 5 ≤ 459) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 459 := by
  refine ⟨457, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_460 (_h5 : 5 ≤ 460) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 460 := by
  refine ⟨457, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_461 (_h5 : 5 ≤ 461) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 461 := by
  refine ⟨457, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_462 (_h5 : 5 ≤ 462) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 462 := by
  refine ⟨457, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_463 (_h5 : 5 ≤ 463) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 463 := by
  refine ⟨461, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_464 (_h5 : 5 ≤ 464) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 464 := by
  refine ⟨461, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_465 (_h5 : 5 ≤ 465) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 465 := by
  refine ⟨463, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_466 (_h5 : 5 ≤ 466) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 466 := by
  refine ⟨463, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_467 (_h5 : 5 ≤ 467) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 467 := by
  refine ⟨463, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_468 (_h5 : 5 ≤ 468) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 468 := by
  refine ⟨463, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_469 (_h5 : 5 ≤ 469) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 469 := by
  refine ⟨467, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_470 (_h5 : 5 ≤ 470) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 470 := by
  refine ⟨467, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_471 (_h5 : 5 ≤ 471) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 471 := by
  refine ⟨467, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_472 (_h5 : 5 ≤ 472) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 472 := by
  refine ⟨467, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_473 (_h5 : 5 ≤ 473) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 473 := by
  refine ⟨461, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_474 (_h5 : 5 ≤ 474) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 474 := by
  refine ⟨397, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_475 (_h5 : 5 ≤ 475) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 475 := by
  refine ⟨467, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_476 (_h5 : 5 ≤ 476) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 476 := by
  refine ⟨457, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_477 (_h5 : 5 ≤ 477) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 477 := by
  refine ⟨353, 10, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 10 = 123 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_478 (_h5 : 5 ≤ 478) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 478 := by
  refine ⟨401, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_479 (_h5 : 5 ≤ 479) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 479 := by
  refine ⟨467, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_480 (_h5 : 5 ≤ 480) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 480 := by
  refine ⟨461, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_481 (_h5 : 5 ≤ 481) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 481 := by
  refine ⟨479, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_482 (_h5 : 5 ≤ 482) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 482 := by
  refine ⟨479, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_483 (_h5 : 5 ≤ 483) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 483 := by
  refine ⟨479, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_484 (_h5 : 5 ≤ 484) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 484 := by
  refine ⟨479, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_485 (_h5 : 5 ≤ 485) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 485 := by
  refine ⟨479, 3, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_486 (_h5 : 5 ≤ 486) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 486 := by
  refine ⟨467, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_487 (_h5 : 5 ≤ 487) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 487 := by
  refine ⟨479, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_488 (_h5 : 5 ≤ 488) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 488 := by
  refine ⟨479, 4, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_489 (_h5 : 5 ≤ 489) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 489 := by
  refine ⟨487, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_490 (_h5 : 5 ≤ 490) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 490 := by
  refine ⟨487, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_491 (_h5 : 5 ≤ 491) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 491 := by
  refine ⟨487, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_492 (_h5 : 5 ≤ 492) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 492 := by
  refine ⟨487, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_493 (_h5 : 5 ≤ 493) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 493 := by
  refine ⟨491, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_494 (_h5 : 5 ≤ 494) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 494 := by
  refine ⟨491, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_495 (_h5 : 5 ≤ 495) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 495 := by
  refine ⟨491, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_496 (_h5 : 5 ≤ 496) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 496 := by
  refine ⟨491, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_497 (_h5 : 5 ≤ 497) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 497 := by
  refine ⟨467, 7, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 7 = 29 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_498 (_h5 : 5 ≤ 498) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 498 := by
  refine ⟨479, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_499 (_h5 : 5 ≤ 499) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 499 := by
  refine ⟨491, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_500 (_h5 : 5 ≤ 500) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 500 := by
  refine ⟨491, 4, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_501 (_h5 : 5 ≤ 501) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 501 := by
  refine ⟨499, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_502 (_h5 : 5 ≤ 502) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 502 := by
  refine ⟨499, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_503 (_h5 : 5 ≤ 503) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 503 := by
  refine ⟨499, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_504 (_h5 : 5 ≤ 504) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 504 := by
  refine ⟨499, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_505 (_h5 : 5 ≤ 505) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 505 := by
  refine ⟨503, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_506 (_h5 : 5 ≤ 506) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 506 := by
  refine ⟨503, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_507 (_h5 : 5 ≤ 507) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 507 := by
  refine ⟨503, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_508 (_h5 : 5 ≤ 508) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 508 := by
  refine ⟨503, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_509 (_h5 : 5 ≤ 509) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 509 := by
  refine ⟨479, 7, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 7 = 29 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_510 (_h5 : 5 ≤ 510) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 510 := by
  refine ⟨491, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_511 (_h5 : 5 ≤ 511) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 511 := by
  refine ⟨509, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_512 (_h5 : 5 ≤ 512) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 512 := by
  refine ⟨509, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_513 (_h5 : 5 ≤ 513) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 513 := by
  refine ⟨509, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_514 (_h5 : 5 ≤ 514) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 514 := by
  refine ⟨509, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_515 (_h5 : 5 ≤ 515) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 515 := by
  refine ⟨503, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_516 (_h5 : 5 ≤ 516) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 516 := by
  refine ⟨439, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_517 (_h5 : 5 ≤ 517) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 517 := by
  refine ⟨509, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_518 (_h5 : 5 ≤ 518) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 518 := by
  refine ⟨499, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_519 (_h5 : 5 ≤ 519) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 519 := by
  refine ⟨499, 6, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_520 (_h5 : 5 ≤ 520) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 520 := by
  refine ⟨443, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_521 (_h5 : 5 ≤ 521) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 521 := by
  refine ⟨509, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_522 (_h5 : 5 ≤ 522) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 522 := by
  refine ⟨503, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_523 (_h5 : 5 ≤ 523) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 523 := by
  refine ⟨521, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_524 (_h5 : 5 ≤ 524) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 524 := by
  refine ⟨521, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_525 (_h5 : 5 ≤ 525) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 525 := by
  refine ⟨523, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_526 (_h5 : 5 ≤ 526) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 526 := by
  refine ⟨523, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_527 (_h5 : 5 ≤ 527) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 527 := by
  refine ⟨523, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_528 (_h5 : 5 ≤ 528) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 528 := by
  refine ⟨523, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_529 (_h5 : 5 ≤ 529) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 529 := by
  refine ⟨521, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_530 (_h5 : 5 ≤ 530) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 530 := by
  refine ⟨521, 4, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_531 (_h5 : 5 ≤ 531) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 531 := by
  refine ⟨523, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_532 (_h5 : 5 ≤ 532) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 532 := by
  refine ⟨523, 4, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_533 (_h5 : 5 ≤ 533) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 533 := by
  refine ⟨521, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_534 (_h5 : 5 ≤ 534) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 534 := by
  refine ⟨457, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_535 (_h5 : 5 ≤ 535) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 535 := by
  refine ⟨523, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_536 (_h5 : 5 ≤ 536) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 536 := by
  refine ⟨523, 5, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_537 (_h5 : 5 ≤ 537) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 537 := by
  refine ⟨337, 11, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 11 = 199 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_538 (_h5 : 5 ≤ 538) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 538 := by
  refine ⟨461, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_539 (_h5 : 5 ≤ 539) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 539 := by
  refine ⟨509, 7, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 7 = 29 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_540 (_h5 : 5 ≤ 540) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 540 := by
  refine ⟨521, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_541 (_h5 : 5 ≤ 541) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 541 := by
  refine ⟨19, 13, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 13 = 521 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_542 (_h5 : 5 ≤ 542) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 542 := by
  refine ⟨523, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_543 (_h5 : 5 ≤ 543) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 543 := by
  refine ⟨541, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_544 (_h5 : 5 ≤ 544) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 544 := by
  refine ⟨541, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_545 (_h5 : 5 ≤ 545) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 545 := by
  refine ⟨541, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_546 (_h5 : 5 ≤ 546) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 546 := by
  refine ⟨541, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_547 (_h5 : 5 ≤ 547) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 547 := by
  refine ⟨499, 8, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 8 = 47 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_548 (_h5 : 5 ≤ 548) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 548 := by
  refine ⟨499, 8, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 8 = 47 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_549 (_h5 : 5 ≤ 549) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 549 := by
  refine ⟨547, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_550 (_h5 : 5 ≤ 550) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 550 := by
  refine ⟨547, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_551 (_h5 : 5 ≤ 551) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 551 := by
  refine ⟨547, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_552 (_h5 : 5 ≤ 552) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 552 := by
  refine ⟨547, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_553 (_h5 : 5 ≤ 553) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 553 := by
  refine ⟨541, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_554 (_h5 : 5 ≤ 554) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 554 := by
  refine ⟨541, 5, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_555 (_h5 : 5 ≤ 555) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 555 := by
  refine ⟨547, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_556 (_h5 : 5 ≤ 556) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 556 := by
  refine ⟨479, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_557 (_h5 : 5 ≤ 557) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 557 := by
  refine ⟨509, 8, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 8 = 47 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_558 (_h5 : 5 ≤ 558) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 558 := by
  refine ⟨509, 8, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 8 = 47 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_559 (_h5 : 5 ≤ 559) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 559 := by
  refine ⟨557, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_560 (_h5 : 5 ≤ 560) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 560 := by
  refine ⟨557, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_561 (_h5 : 5 ≤ 561) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 561 := by
  refine ⟨557, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_562 (_h5 : 5 ≤ 562) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 562 := by
  refine ⟨557, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_563 (_h5 : 5 ≤ 563) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 563 := by
  refine ⟨439, 10, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 10 = 123 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_564 (_h5 : 5 ≤ 564) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 564 := by
  refine ⟨487, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_565 (_h5 : 5 ≤ 565) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 565 := by
  refine ⟨563, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_566 (_h5 : 5 ≤ 566) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 566 := by
  refine ⟨563, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_567 (_h5 : 5 ≤ 567) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 567 := by
  refine ⟨563, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_568 (_h5 : 5 ≤ 568) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 568 := by
  refine ⟨563, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_569 (_h5 : 5 ≤ 569) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 569 := by
  refine ⟨557, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_570 (_h5 : 5 ≤ 570) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 570 := by
  refine ⟨557, 5, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_571 (_h5 : 5 ≤ 571) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 571 := by
  refine ⟨569, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_572 (_h5 : 5 ≤ 572) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 572 := by
  refine ⟨569, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_573 (_h5 : 5 ≤ 573) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 573 := by
  refine ⟨571, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_574 (_h5 : 5 ≤ 574) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 574 := by
  refine ⟨571, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_575 (_h5 : 5 ≤ 575) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 575 := by
  refine ⟨571, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_576 (_h5 : 5 ≤ 576) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 576 := by
  refine ⟨571, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_577 (_h5 : 5 ≤ 577) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 577 := by
  refine ⟨569, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_578 (_h5 : 5 ≤ 578) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 578 := by
  refine ⟨569, 4, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_579 (_h5 : 5 ≤ 579) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 579 := by
  refine ⟨577, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_580 (_h5 : 5 ≤ 580) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 580 := by
  refine ⟨577, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_581 (_h5 : 5 ≤ 581) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 581 := by
  refine ⟨577, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_582 (_h5 : 5 ≤ 582) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 582 := by
  refine ⟨577, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_583 (_h5 : 5 ≤ 583) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 583 := by
  refine ⟨571, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_584 (_h5 : 5 ≤ 584) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 584 := by
  refine ⟨571, 5, 2, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 2 = 2 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_585 (_h5 : 5 ≤ 585) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 585 := by
  refine ⟨577, 4, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 4 = 7 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_586 (_h5 : 5 ≤ 586) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 586 := by
  refine ⟨509, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_587 (_h5 : 5 ≤ 587) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 587 := by
  refine ⟨557, 7, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 7 = 29 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_588 (_h5 : 5 ≤ 588) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 588 := by
  refine ⟨569, 6, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 6 = 18 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_589 (_h5 : 5 ≤ 589) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 589 := by
  refine ⟨587, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_590 (_h5 : 5 ≤ 590) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 590 := by
  refine ⟨587, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_591 (_h5 : 5 ≤ 591) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 591 := by
  refine ⟨587, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_592 (_h5 : 5 ≤ 592) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 592 := by
  refine ⟨587, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_593 (_h5 : 5 ≤ 593) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 593 := by
  refine ⟨563, 7, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 7 = 29 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_594 (_h5 : 5 ≤ 594) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 594 := by
  refine ⟨271, 12, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 12 = 322 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_595 (_h5 : 5 ≤ 595) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 595 := by
  refine ⟨593, 1, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 1 = 1 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_596 (_h5 : 5 ≤ 596) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 596 := by
  refine ⟨593, 0, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 0 = 2 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_597 (_h5 : 5 ≤ 597) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 597 := by
  refine ⟨593, 2, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 2 = 3 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_598 (_h5 : 5 ≤ 598) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 598 := by
  refine ⟨593, 3, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 3 = 4 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_599 (_h5 : 5 ≤ 599) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 599 := by
  refine ⟨587, 5, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 5 = 11 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]
private theorem exists_600 (_h5 : 5 ≤ 600) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = 600 := by
  refine ⟨523, 9, 0, by norm_num, by decide, ?_⟩
  rw [show lucas 9 = 76 by decide, show catalan 0 = 1 by rw [catalan_eq_centralBinom_div]; decide]

private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) (h0 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
  interval_cases n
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
  · exact exists_471 h0
  · exact exists_472 h0
  · exact exists_473 h0
  · exact exists_474 h0
  · exact exists_475 h0
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) (h0 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
  interval_cases n
  · exact exists_476 h0
  · exact exists_477 h0
  · exact exists_478 h0
  · exact exists_479 h0
  · exact exists_480 h0
  · exact exists_481 h0
  · exact exists_482 h0
  · exact exists_483 h0
  · exact exists_484 h0
  · exact exists_485 h0
  · exact exists_486 h0
  · exact exists_487 h0
  · exact exists_488 h0
  · exact exists_489 h0
  · exact exists_490 h0
  · exact exists_491 h0
  · exact exists_492 h0
  · exact exists_493 h0
  · exact exists_494 h0
  · exact exists_495 h0
  · exact exists_496 h0
  · exact exists_497 h0
  · exact exists_498 h0
  · exact exists_499 h0
  · exact exists_500 h0
private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
  interval_cases n
  · exact exists_501 h0
  · exact exists_502 h0
  · exact exists_503 h0
  · exact exists_504 h0
  · exact exists_505 h0
  · exact exists_506 h0
  · exact exists_507 h0
  · exact exists_508 h0
  · exact exists_509 h0
  · exact exists_510 h0
  · exact exists_511 h0
  · exact exists_512 h0
  · exact exists_513 h0
  · exact exists_514 h0
  · exact exists_515 h0
  · exact exists_516 h0
  · exact exists_517 h0
  · exact exists_518 h0
  · exact exists_519 h0
  · exact exists_520 h0
  · exact exists_521 h0
  · exact exists_522 h0
  · exact exists_523 h0
  · exact exists_524 h0
  · exact exists_525 h0
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
  interval_cases n
  · exact exists_526 h0
  · exact exists_527 h0
  · exact exists_528 h0
  · exact exists_529 h0
  · exact exists_530 h0
  · exact exists_531 h0
  · exact exists_532 h0
  · exact exists_533 h0
  · exact exists_534 h0
  · exact exists_535 h0
  · exact exists_536 h0
  · exact exists_537 h0
  · exact exists_538 h0
  · exact exists_539 h0
  · exact exists_540 h0
  · exact exists_541 h0
  · exact exists_542 h0
  · exact exists_543 h0
  · exact exists_544 h0
  · exact exists_545 h0
  · exact exists_546 h0
  · exact exists_547 h0
  · exact exists_548 h0
  · exact exists_549 h0
  · exact exists_550 h0
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
  interval_cases n
  · exact exists_551 h0
  · exact exists_552 h0
  · exact exists_553 h0
  · exact exists_554 h0
  · exact exists_555 h0
  · exact exists_556 h0
  · exact exists_557 h0
  · exact exists_558 h0
  · exact exists_559 h0
  · exact exists_560 h0
  · exact exists_561 h0
  · exact exists_562 h0
  · exact exists_563 h0
  · exact exists_564 h0
  · exact exists_565 h0
  · exact exists_566 h0
  · exact exists_567 h0
  · exact exists_568 h0
  · exact exists_569 h0
  · exact exists_570 h0
  · exact exists_571 h0
  · exact exists_572 h0
  · exact exists_573 h0
  · exact exists_574 h0
  · exact exists_575 h0
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
  interval_cases n
  · exact exists_576 h0
  · exact exists_577 h0
  · exact exists_578 h0
  · exact exists_579 h0
  · exact exists_580 h0
  · exact exists_581 h0
  · exact exists_582 h0
  · exact exists_583 h0
  · exact exists_584 h0
  · exact exists_585 h0
  · exact exists_586 h0
  · exact exists_587 h0
  · exact exists_588 h0
  · exact exists_589 h0
  · exact exists_590 h0
  · exact exists_591 h0
  · exact exists_592 h0
  · exact exists_593 h0
  · exact exists_594 h0
  · exact exists_595 h0
  · exact exists_596 h0
  · exact exists_597 h0
  · exact exists_598 h0
  · exact exists_599 h0
  · exact exists_600 h0

private theorem of_range (n : ℕ) (hlo : 451 ≤ n) (hN : n ≤ 600) (h0 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n := by
  rcases Nat.lt_or_ge n 476 with h476 | h476
  · exact block_451_475 n hlo (Nat.lt_succ_iff.mp h476) h0
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact block_476_500 n h476 (Nat.lt_succ_iff.mp h501) h0
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n h501 (Nat.lt_succ_iff.mp h526) h0
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551) h0
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576) h0
  exact block_576_600 n h576 hN h0

def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 600 → 5 ≤ n → ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n

def H2 : Prop := ∀ n : ℕ, 600 < n → 5 ≤ n → ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ p + lucas s + catalan t = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 451 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a154940_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a154940_R1_H2_R1_H2_R1
