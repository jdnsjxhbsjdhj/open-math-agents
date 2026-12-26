import OMAReductions.R_oeis_a283196_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a283196.R1.H2.R1.H2.R1.H2.R1 at n = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a283196_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_451 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 451 :=
  ⟨(1 : ℤ), (3 : ℤ), (0 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_452 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 452 :=
  ⟨(0 : ℤ), (16 : ℤ), (0 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_453 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 453 :=
  ⟨(4 : ℤ), (12 : ℤ), (-2 : ℤ), (17 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_454 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 454 :=
  ⟨(0 : ℤ), (9 : ℤ), (18 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_455 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 455 :=
  ⟨(3 : ℤ), (-2 : ℤ), (-1 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_456 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 456 :=
  ⟨(0 : ℤ), (16 : ℤ), (2 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_457 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 457 :=
  ⟨(0 : ℤ), (4 : ℤ), (0 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_458 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 458 :=
  ⟨(1 : ℤ), (0 : ℤ), (4 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_459 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 459 :=
  ⟨(1 : ℤ), (-1 : ℤ), (4 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_460 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 460 :=
  ⟨(3 : ℤ), (-3 : ℤ), (-1 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_461 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 461 :=
  ⟨(0 : ℤ), (4 : ℤ), (2 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_462 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 462 :=
  ⟨(4 : ℤ), (21 : ℤ), (-2 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_463 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 463 :=
  ⟨(2 : ℤ), (-1 : ℤ), (17 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_464 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 464 :=
  ⟨(0 : ℤ), (0 : ℤ), (8 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_465 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 465 :=
  ⟨(0 : ℤ), (1 : ℤ), (8 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_466 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 466 :=
  ⟨(2 : ℤ), (-2 : ℤ), (17 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_467 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 467 :=
  ⟨(1 : ℤ), (3 : ℤ), (4 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_468 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 468 :=
  ⟨(0 : ℤ), (0 : ℤ), (18 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_469 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 469 :=
  ⟨(0 : ℤ), (1 : ℤ), (18 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_470 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 470 :=
  ⟨(1 : ℤ), (-1 : ℤ), (12 : ℤ), (18 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_471 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 471 :=
  ⟨(5 : ℤ), (-1 : ℤ), (-2 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_472 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 472 :=
  ⟨(8 : ℤ), (-4 : ℤ), (14 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_473 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 473 :=
  ⟨(4 : ℤ), (-4 : ℤ), (0 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_474 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 474 :=
  ⟨(2 : ℤ), (14 : ℤ), (7 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_475 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 475 :=
  ⟨(11 : ℤ), (-7 : ℤ), (7 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_476 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 476 :=
  ⟨(3 : ℤ), (13 : ℤ), (3 : ℤ), (17 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_477 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 477 :=
  ⟨(4 : ℤ), (-4 : ℤ), (-2 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_478 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 478 :=
  ⟨(1 : ℤ), (3 : ℤ), (12 : ℤ), (18 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_479 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 479 :=
  ⟨(6 : ℤ), (19 : ℤ), (-1 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_480 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 480 :=
  ⟨(0 : ℤ), (4 : ℤ), (8 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_481 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 481 :=
  ⟨(0 : ℤ), (9 : ℤ), (0 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_482 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 482 :=
  ⟨(1 : ℤ), (15 : ℤ), (0 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_483 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 483 :=
  ⟨(9 : ℤ), (-5 : ℤ), (-4 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_484 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 484 :=
  ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_485 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 485 :=
  ⟨(0 : ℤ), (1 : ℤ), (0 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_486 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 486 :=
  ⟨(0 : ℤ), (9 : ℤ), (18 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_487 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 487 :=
  ⟨(3 : ℤ), (6 : ℤ), (-1 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_488 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 488 :=
  ⟨(0 : ℤ), (0 : ℤ), (2 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_489 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 489 :=
  ⟨(0 : ℤ), (1 : ℤ), (2 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_490 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 490 :=
  ⟨(2 : ℤ), (-1 : ℤ), (-1 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_491 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 491 :=
  ⟨(1 : ℤ), (15 : ℤ), (12 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_492 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 492 :=
  ⟨(3 : ℤ), (1 : ℤ), (11 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_493 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 493 :=
  ⟨(0 : ℤ), (0 : ℤ), (18 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_494 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 494 :=
  ⟨(0 : ℤ), (1 : ℤ), (18 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_495 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 495 :=
  ⟨(2 : ℤ), (-1 : ℤ), (7 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_496 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 496 :=
  ⟨(8 : ℤ), (-4 : ℤ), (-4 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_497 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 497 :=
  ⟨(4 : ℤ), (0 : ℤ), (16 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_498 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 498 :=
  ⟨(1 : ℤ), (8 : ℤ), (12 : ℤ), (17 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_499 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 499 :=
  ⟨(7 : ℤ), (-7 : ℤ), (1 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_500 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 500 :=
  ⟨(0 : ℤ), (4 : ℤ), (0 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_501 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 501 :=
  ⟨(1 : ℤ), (0 : ℤ), (4 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_502 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 502 :=
  ⟨(1 : ℤ), (-1 : ℤ), (4 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_503 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 503 :=
  ⟨(3 : ℤ), (-3 : ℤ), (-1 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_504 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 504 :=
  ⟨(0 : ℤ), (4 : ℤ), (2 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_505 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 505 :=
  ⟨(0 : ℤ), (0 : ℤ), (8 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_506 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 506 :=
  ⟨(0 : ℤ), (1 : ℤ), (8 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_507 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 507 :=
  ⟨(1 : ℤ), (-1 : ℤ), (12 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_508 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 508 :=
  ⟨(7 : ℤ), (-3 : ℤ), (-3 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_509 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 509 :=
  ⟨(0 : ℤ), (4 : ℤ), (18 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_510 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 510 :=
  ⟨(1 : ℤ), (3 : ℤ), (4 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_511 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 511 :=
  ⟨(2 : ℤ), (7 : ℤ), (17 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_512 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 512 :=
  ⟨(0 : ℤ), (16 : ℤ), (0 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_513 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 513 :=
  ⟨(4 : ℤ), (-4 : ℤ), (16 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_514 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 514 :=
  ⟨(1 : ℤ), (15 : ℤ), (12 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_515 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 515 :=
  ⟨(1 : ℤ), (3 : ℤ), (12 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_516 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 516 :=
  ⟨(0 : ℤ), (16 : ℤ), (2 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_517 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 517 :=
  ⟨(8 : ℤ), (-7 : ℤ), (-2 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_518 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 518 :=
  ⟨(3 : ℤ), (22 : ℤ), (3 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_519 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 519 :=
  ⟨(2 : ℤ), (-1 : ℤ), (17 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_520 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 520 :=
  ⟨(0 : ℤ), (0 : ℤ), (18 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_521 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 521 :=
  ⟨(0 : ℤ), (1 : ℤ), (18 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_522 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 522 :=
  ⟨(0 : ℤ), (9 : ℤ), (0 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_523 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 523 :=
  ⟨(9 : ℤ), (-9 : ℤ), (0 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_524 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 524 :=
  ⟨(3 : ℤ), (13 : ℤ), (11 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_525 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 525 :=
  ⟨(2 : ℤ), (14 : ℤ), (-1 : ℤ), (18 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_526 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 526 :=
  ⟨(0 : ℤ), (9 : ℤ), (2 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_527 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 527 :=
  ⟨(3 : ℤ), (6 : ℤ), (11 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_528 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 528 :=
  ⟨(4 : ℤ), (0 : ℤ), (16 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_529 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 529 :=
  ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_530 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 530 :=
  ⟨(0 : ℤ), (1 : ℤ), (0 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_531 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 531 :=
  ⟨(1 : ℤ), (-1 : ℤ), (0 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_532 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 532 :=
  ⟨(8 : ℤ), (-8 : ℤ), (-2 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_533 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 533 :=
  ⟨(0 : ℤ), (0 : ℤ), (2 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_534 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 534 :=
  ⟨(0 : ℤ), (1 : ℤ), (2 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_535 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 535 :=
  ⟨(2 : ℤ), (-1 : ℤ), (-1 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_536 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 536 :=
  ⟨(0 : ℤ), (4 : ℤ), (18 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_537 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 537 :=
  ⟨(4 : ℤ), (-3 : ℤ), (16 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_538 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 538 :=
  ⟨(2 : ℤ), (-2 : ℤ), (-1 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_539 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 539 :=
  ⟨(1 : ℤ), (3 : ℤ), (0 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_540 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 540 :=
  ⟨(3 : ℤ), (1 : ℤ), (-1 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_541 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 541 :=
  ⟨(2 : ℤ), (-2 : ℤ), (7 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_542 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 542 :=
  ⟨(4 : ℤ), (21 : ℤ), (-2 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_543 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 543 :=
  ⟨(2 : ℤ), (7 : ℤ), (7 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_544 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 544 :=
  ⟨(4 : ℤ), (-4 : ℤ), (16 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_545 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 545 :=
  ⟨(0 : ℤ), (4 : ℤ), (0 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_546 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 546 :=
  ⟨(1 : ℤ), (-1 : ℤ), (12 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_547 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 547 :=
  ⟨(1 : ℤ), (-1 : ℤ), (4 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_548 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 548 :=
  ⟨(0 : ℤ), (0 : ℤ), (8 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_549 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 549 :=
  ⟨(0 : ℤ), (0 : ℤ), (18 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_550 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 550 :=
  ⟨(0 : ℤ), (1 : ℤ), (18 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_551 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 551 :=
  ⟨(3 : ℤ), (-3 : ℤ), (23 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_552 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 552 :=
  ⟨(4 : ℤ), (-4 : ℤ), (6 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_553 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 553 :=
  ⟨(2 : ℤ), (-2 : ℤ), (17 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_554 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 554 :=
  ⟨(1 : ℤ), (3 : ℤ), (12 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_555 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 555 :=
  ⟨(1 : ℤ), (3 : ℤ), (4 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_556 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 556 :=
  ⟨(3 : ℤ), (-3 : ℤ), (3 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_557 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 557 :=
  ⟨(4 : ℤ), (12 : ℤ), (6 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_558 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 558 :=
  ⟨(3 : ℤ), (-2 : ℤ), (23 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_559 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 559 :=
  ⟨(2 : ℤ), (23 : ℤ), (-1 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_560 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 560 :=
  ⟨(4 : ℤ), (12 : ℤ), (0 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_561 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 561 :=
  ⟨(4 : ℤ), (-4 : ℤ), (0 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_562 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 562 :=
  ⟨(2 : ℤ), (14 : ℤ), (-1 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_563 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 563 :=
  ⟨(3 : ℤ), (-3 : ℤ), (23 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_564 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 564 :=
  ⟨(0 : ℤ), (4 : ℤ), (8 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_565 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 565 :=
  ⟨(0 : ℤ), (4 : ℤ), (18 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_566 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 566 :=
  ⟨(1 : ℤ), (15 : ℤ), (4 : ℤ), (18 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_567 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 567 :=
  ⟨(2 : ℤ), (7 : ℤ), (17 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_568 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 568 :=
  ⟨(8 : ℤ), (-4 : ℤ), (-2 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_569 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 569 :=
  ⟨(0 : ℤ), (9 : ℤ), (2 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_570 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 570 :=
  ⟨(1 : ℤ), (8 : ℤ), (12 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_571 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 571 :=
  ⟨(9 : ℤ), (-9 : ℤ), (20 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_572 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 572 :=
  ⟨(3 : ℤ), (-3 : ℤ), (23 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_573 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 573 :=
  ⟨(2 : ℤ), (14 : ℤ), (7 : ℤ), (18 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_574 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 574 :=
  ⟨(0 : ℤ), (9 : ℤ), (18 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_575 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 575 :=
  ⟨(3 : ℤ), (-2 : ℤ), (11 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_576 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 576 :=
  ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_577 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 577 :=
  ⟨(0 : ℤ), (1 : ℤ), (0 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_578 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 578 :=
  ⟨(1 : ℤ), (-1 : ℤ), (0 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_579 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 579 :=
  ⟨(1 : ℤ), (-1 : ℤ), (24 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_580 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 580 :=
  ⟨(0 : ℤ), (0 : ℤ), (2 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_581 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 581 :=
  ⟨(0 : ℤ), (1 : ℤ), (2 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_582 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 582 :=
  ⟨(1 : ℤ), (-1 : ℤ), (24 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_583 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 583 :=
  ⟨(2 : ℤ), (-1 : ℤ), (7 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_584 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 584 :=
  ⟨(0 : ℤ), (16 : ℤ), (2 : ℤ), (18 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_585 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 585 :=
  ⟨(2 : ℤ), (-2 : ℤ), (-1 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_586 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 586 :=
  ⟨(0 : ℤ), (9 : ℤ), (8 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_587 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 587 :=
  ⟨(1 : ℤ), (-1 : ℤ), (12 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_588 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 588 :=
  ⟨(3 : ℤ), (1 : ℤ), (23 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_589 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 589 :=
  ⟨(0 : ℤ), (16 : ℤ), (18 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_590 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 590 :=
  ⟨(1 : ℤ), (3 : ℤ), (24 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_591 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 591 :=
  ⟨(2 : ℤ), (23 : ℤ), (7 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_592 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 592 :=
  ⟨(0 : ℤ), (4 : ℤ), (0 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_593 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 593 :=
  ⟨(0 : ℤ), (0 : ℤ), (8 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_594 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 594 :=
  ⟨(0 : ℤ), (1 : ℤ), (8 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_595 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 595 :=
  ⟨(1 : ℤ), (3 : ℤ), (12 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_596 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 596 :=
  ⟨(0 : ℤ), (4 : ℤ), (2 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_597 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 597 :=
  ⟨(1 : ℤ), (24 : ℤ), (4 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_598 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 598 :=
  ⟨(2 : ℤ), (7 : ℤ), (17 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_599 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 599 :=
  ⟨(3 : ℤ), (6 : ℤ), (23 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_600 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 600 :=
  ⟨(8 : ℤ), (-4 : ℤ), (14 : ℤ), (18 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩

private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) :
    ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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
    ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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
    ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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
    ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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
    ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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
    ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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
    ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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

def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 600 → ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 600 < n → ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 451 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a283196_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a283196_R1_H2_R1_H2_R1_H2_R1_H2_R1
