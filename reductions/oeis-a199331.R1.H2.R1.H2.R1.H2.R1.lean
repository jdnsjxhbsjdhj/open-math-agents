import OMAReductions.R_oeis_a199331_R1_H2_R1_H2_R1
import Mathlib
open OMA.S_oeis_a199331

/-! Threshold split for H2 of oeis-a199331.R1.H2.R1.H2.R1 at n = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a199331_R1_H2_R1_H2_R1_H2_R1

private theorem exists_451 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 451 :=
  ⟨4, 447, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 149, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_452 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 452 :=
  ⟨6, 446, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 223, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_453 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 453 :=
  ⟨6, 447, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 149, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_454 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 454 :=
  ⟨9, 445, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 89, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_455 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 455 :=
  ⟨4, 451, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨11, 41, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_456 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 456 :=
  ⟨9, 447, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 149, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_457 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 457 :=
  ⟨4, 453, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 151, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_458 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 458 :=
  ⟨4, 454, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 227, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_459 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 459 :=
  ⟨6, 453, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 151, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_460 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 460 :=
  ⟨6, 454, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 227, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_461 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 461 :=
  ⟨10, 451, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨11, 41, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_462 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 462 :=
  ⟨4, 458, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 229, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_463 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 463 :=
  ⟨9, 454, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 227, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_464 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 464 :=
  ⟨6, 458, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 229, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_465 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 465 :=
  ⟨14, 451, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨11, 41, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_466 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 466 :=
  ⟨15, 451, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨11, 41, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_467 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 467 :=
  ⟨9, 458, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 229, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_468 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 468 :=
  ⟨10, 458, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 229, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_469 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 469 :=
  ⟨15, 454, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 227, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_470 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 470 :=
  ⟨4, 466, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 233, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_471 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 471 :=
  ⟨25, 446, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 223, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_472 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 472 :=
  ⟨6, 466, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 233, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_473 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 473 :=
  ⟨4, 469, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨7, 67, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_474 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 474 :=
  ⟨21, 453, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 151, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_475 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 475 :=
  ⟨4, 471, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 157, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_476 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 476 :=
  ⟨10, 466, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 233, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_477 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 477 :=
  ⟨4, 473, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨11, 43, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_478 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 478 :=
  ⟨9, 469, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 67, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_479 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 479 :=
  ⟨6, 473, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨11, 43, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_480 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 480 :=
  ⟨9, 471, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 157, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_481 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 481 :=
  ⟨10, 471, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 157, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_482 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 482 :=
  ⟨4, 478, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 239, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_483 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 483 :=
  ⟨10, 473, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨11, 43, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_484 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 484 :=
  ⟨6, 478, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 239, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_485 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 485 :=
  ⟨4, 481, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨13, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_486 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 486 :=
  ⟨4, 482, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 241, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_487 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 487 :=
  ⟨6, 481, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨13, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_488 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 488 :=
  ⟨6, 482, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 241, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_489 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 489 :=
  ⟨4, 485, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 97, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_490 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 490 :=
  ⟨9, 481, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨13, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_491 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 491 :=
  ⟨6, 485, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 97, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_492 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 492 :=
  ⟨10, 482, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 241, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_493 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 493 :=
  ⟨4, 489, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 163, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_494 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 494 :=
  ⟨9, 485, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 97, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_495 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 495 :=
  ⟨6, 489, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 163, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_496 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 496 :=
  ⟨14, 482, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 241, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_497 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 497 :=
  ⟨4, 493, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨17, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_498 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 498 :=
  ⟨9, 489, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 163, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_499 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 499 :=
  ⟨6, 493, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨17, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_500 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 500 :=
  ⟨15, 485, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨5, 97, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_501 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 501 :=
  ⟨4, 497, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨7, 71, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_502 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 502 :=
  ⟨9, 493, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨17, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_503 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 503 :=
  ⟨6, 497, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 71, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_504 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 504 :=
  ⟨15, 489, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 163, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_505 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 505 :=
  ⟨4, 501, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 167, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_506 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 506 :=
  ⟨4, 502, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 251, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_507 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 507 :=
  ⟨6, 501, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 167, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_508 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 508 :=
  ⟨6, 502, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 251, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_509 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 509 :=
  ⟨4, 505, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 101, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_510 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 510 :=
  ⟨9, 501, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 167, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_511 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 511 :=
  ⟨6, 505, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 101, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_512 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 512 :=
  ⟨10, 502, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 251, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_513 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 513 :=
  ⟨35, 478, ⟨5, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 239, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_514 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 514 :=
  ⟨9, 505, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 101, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_515 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 515 :=
  ⟨4, 511, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨7, 73, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_516 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 516 :=
  ⟨14, 502, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 251, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_517 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 517 :=
  ⟨6, 511, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 73, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_518 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 518 :=
  ⟨4, 514, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 257, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_519 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 519 :=
  ⟨4, 515, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 103, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_520 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 520 :=
  ⟨6, 514, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 257, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_521 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 521 :=
  ⟨4, 517, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨11, 47, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_522 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 522 :=
  ⟨21, 501, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 167, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_523 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 523 :=
  ⟨4, 519, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 173, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_524 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 524 :=
  ⟨9, 515, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 103, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_525 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 525 :=
  ⟨6, 519, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 173, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_526 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 526 :=
  ⟨9, 517, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨11, 47, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_527 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 527 :=
  ⟨10, 517, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨11, 47, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_528 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 528 :=
  ⟨9, 519, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 173, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_529 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 529 :=
  ⟨10, 519, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 173, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_530 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 530 :=
  ⟨4, 526, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 263, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_531 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 531 :=
  ⟨4, 527, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨17, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_532 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 532 :=
  ⟨6, 526, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 263, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_533 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 533 :=
  ⟨4, 529, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨23, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_534 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 534 :=
  ⟨15, 519, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 173, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_535 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 535 :=
  ⟨6, 529, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨23, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_536 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 536 :=
  ⟨9, 527, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨17, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_537 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 537 :=
  ⟨4, 533, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨13, 41, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_538 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 538 :=
  ⟨9, 529, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨23, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_539 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 539 :=
  ⟨4, 535, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 107, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_540 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 540 :=
  ⟨14, 526, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 263, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_541 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 541 :=
  ⟨4, 537, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 179, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_542 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 542 :=
  ⟨4, 538, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 269, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_543 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 543 :=
  ⟨6, 537, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 179, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_544 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 544 :=
  ⟨6, 538, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 269, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_545 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 545 :=
  ⟨10, 535, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨5, 107, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_546 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 546 :=
  ⟨4, 542, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 271, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_547 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 547 :=
  ⟨4, 543, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 181, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_548 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 548 :=
  ⟨6, 542, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 271, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_549 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 549 :=
  ⟨4, 545, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 109, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_550 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 550 :=
  ⟨15, 535, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨5, 107, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_551 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 551 :=
  ⟨6, 545, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 109, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_552 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 552 :=
  ⟨9, 543, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 181, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_553 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 553 :=
  ⟨10, 543, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 181, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_554 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 554 :=
  ⟨9, 545, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 109, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_555 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 555 :=
  ⟨4, 551, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨19, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_556 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 556 :=
  ⟨14, 542, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 271, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_557 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 557 :=
  ⟨4, 553, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨7, 79, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_558 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 558 :=
  ⟨4, 554, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 277, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_559 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 559 :=
  ⟨6, 553, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 79, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_560 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 560 :=
  ⟨6, 554, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 277, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_561 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 561 :=
  ⟨10, 551, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨19, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_562 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 562 :=
  ⟨9, 553, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 79, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_563 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 563 :=
  ⟨4, 559, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨13, 43, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_564 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 564 :=
  ⟨10, 554, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 277, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_565 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 565 :=
  ⟨6, 559, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨13, 43, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_566 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 566 :=
  ⟨4, 562, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 281, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_567 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 567 :=
  ⟨14, 553, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨7, 79, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_568 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 568 :=
  ⟨6, 562, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 281, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_569 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 569 :=
  ⟨4, 565, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 113, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_570 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 570 :=
  ⟨4, 566, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 283, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_571 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 571 :=
  ⟨6, 565, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 113, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_572 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 572 :=
  ⟨6, 566, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 283, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_573 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 573 :=
  ⟨14, 559, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨13, 43, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_574 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 574 :=
  ⟨9, 565, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 113, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_575 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 575 :=
  ⟨9, 566, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 283, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_576 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 576 :=
  ⟨10, 566, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 283, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_577 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 577 :=
  ⟨4, 573, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 191, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_578 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 578 :=
  ⟨25, 553, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, ⟨7, 79, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_579 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 579 :=
  ⟨6, 573, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 191, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_580 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 580 :=
  ⟨14, 566, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 283, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_581 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 581 :=
  ⟨15, 566, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 283, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_582 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 582 :=
  ⟨9, 573, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 191, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_583 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 583 :=
  ⟨4, 579, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 193, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_584 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 584 :=
  ⟨22, 562, ⟨2, 11, by norm_num, by norm_num, by norm_num⟩, ⟨2, 281, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_585 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 585 :=
  ⟨4, 581, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨7, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_586 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 586 :=
  ⟨21, 565, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨5, 113, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_587 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 587 :=
  ⟨4, 583, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨11, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_588 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 588 :=
  ⟨9, 579, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 193, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_589 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 589 :=
  ⟨6, 583, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨11, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_590 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 590 :=
  ⟨4, 586, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 293, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_591 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 591 :=
  ⟨10, 581, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨7, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_592 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 592 :=
  ⟨6, 586, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 293, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_593 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 593 :=
  ⟨4, 589, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_594 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 594 :=
  ⟨15, 579, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 193, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_595 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 595 :=
  ⟨4, 591, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_596 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 596 :=
  ⟨10, 586, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 293, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_597 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 597 :=
  ⟨6, 591, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_598 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 598 :=
  ⟨9, 589, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_599 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 599 :=
  ⟨10, 589, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_600 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 600 :=
  ⟨9, 591, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩

private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
  interval_cases n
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
  · exact exists_465
  · exact exists_466
  · exact exists_467
  · exact exists_468
  · exact exists_469
  · exact exists_470
  · exact exists_471
  · exact exists_472
  · exact exists_473
  · exact exists_474
  · exact exists_475
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
  interval_cases n
  · exact exists_476
  · exact exists_477
  · exact exists_478
  · exact exists_479
  · exact exists_480
  · exact exists_481
  · exact exists_482
  · exact exists_483
  · exact exists_484
  · exact exists_485
  · exact exists_486
  · exact exists_487
  · exact exists_488
  · exact exists_489
  · exact exists_490
  · exact exists_491
  · exact exists_492
  · exact exists_493
  · exact exists_494
  · exact exists_495
  · exact exists_496
  · exact exists_497
  · exact exists_498
  · exact exists_499
  · exact exists_500
private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
  interval_cases n
  · exact exists_501
  · exact exists_502
  · exact exists_503
  · exact exists_504
  · exact exists_505
  · exact exists_506
  · exact exists_507
  · exact exists_508
  · exact exists_509
  · exact exists_510
  · exact exists_511
  · exact exists_512
  · exact exists_513
  · exact exists_514
  · exact exists_515
  · exact exists_516
  · exact exists_517
  · exact exists_518
  · exact exists_519
  · exact exists_520
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
  · exact exists_525
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
  interval_cases n
  · exact exists_526
  · exact exists_527
  · exact exists_528
  · exact exists_529
  · exact exists_530
  · exact exists_531
  · exact exists_532
  · exact exists_533
  · exact exists_534
  · exact exists_535
  · exact exists_536
  · exact exists_537
  · exact exists_538
  · exact exists_539
  · exact exists_540
  · exact exists_541
  · exact exists_542
  · exact exists_543
  · exact exists_544
  · exact exists_545
  · exact exists_546
  · exact exists_547
  · exact exists_548
  · exact exists_549
  · exact exists_550
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
  interval_cases n
  · exact exists_551
  · exact exists_552
  · exact exists_553
  · exact exists_554
  · exact exists_555
  · exact exists_556
  · exact exists_557
  · exact exists_558
  · exact exists_559
  · exact exists_560
  · exact exists_561
  · exact exists_562
  · exact exists_563
  · exact exists_564
  · exact exists_565
  · exact exists_566
  · exact exists_567
  · exact exists_568
  · exact exists_569
  · exact exists_570
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
  interval_cases n
  · exact exists_576
  · exact exists_577
  · exact exists_578
  · exact exists_579
  · exact exists_580
  · exact exists_581
  · exact exists_582
  · exact exists_583
  · exact exists_584
  · exact exists_585
  · exact exists_586
  · exact exists_587
  · exact exists_588
  · exact exists_589
  · exact exists_590
  · exact exists_591
  · exact exists_592
  · exact exists_593
  · exact exists_594
  · exact exists_595
  · exact exists_596
  · exact exists_597
  · exact exists_598
  · exact exists_599
  · exact exists_600

private theorem of_range (n : ℕ) (hlo : 451 ≤ n) (hN : n ≤ 600) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
  rcases Nat.lt_or_ge n 476 with h476 | h476
  · exact block_451_475 n hlo (Nat.lt_succ_iff.mp h476)
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact block_476_500 n h476 (Nat.lt_succ_iff.mp h501)
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n h501 (Nat.lt_succ_iff.mp h526)
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551)
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576)
  exact block_576_600 n h576 hN

def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 600 → ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n

def H2 : Prop := ∀ n : ℕ, 600 < n → ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 451 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a199331_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a199331_R1_H2_R1_H2_R1_H2_R1
