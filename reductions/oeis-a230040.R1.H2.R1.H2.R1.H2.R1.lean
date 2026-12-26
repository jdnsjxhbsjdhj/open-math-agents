import OMAReductions.R_oeis_a230040_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230040.R1.H2.R1.H2.R1 at n = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a230040_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a230040

private theorem exists_451 : ∃ x y z : ℕ, x + y + z = 451 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 449, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_452 : ∃ x y z : ℕ, x + y + z = 452 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 450, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_453 : ∃ x y z : ℕ, x + y + z = 453 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 450, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_454 : ∃ x y z : ℕ, x + y + z = 454 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 449, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_455 : ∃ x y z : ℕ, x + y + z = 455 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 450, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_456 : ∃ x y z : ℕ, x + y + z = 456 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 450, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_457 : ∃ x y z : ℕ, x + y + z = 457 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 449, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_458 : ∃ x y z : ℕ, x + y + z = 458 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 450, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_459 : ∃ x y z : ℕ, x + y + z = 459 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 457, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_460 : ∃ x y z : ℕ, x + y + z = 460 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 457, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_461 : ∃ x y z : ℕ, x + y + z = 461 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 459, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_462 : ∃ x y z : ℕ, x + y + z = 462 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 459, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_463 : ∃ x y z : ℕ, x + y + z = 463 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 457, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_464 : ∃ x y z : ℕ, x + y + z = 464 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 459, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_465 : ∃ x y z : ℕ, x + y + z = 465 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 459, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_466 : ∃ x y z : ℕ, x + y + z = 466 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 450, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_467 : ∃ x y z : ℕ, x + y + z = 467 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 459, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_468 : ∃ x y z : ℕ, x + y + z = 468 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 42, 425, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_469 : ∃ x y z : ℕ, x + y + z = 469 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 459, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_470 : ∃ x y z : ℕ, x + y + z = 470 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 19, 450, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_471 : ∃ x y z : ℕ, x + y + z = 471 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 60, 410, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_472 : ∃ x y z : ℕ, x + y + z = 472 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 470, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_473 : ∃ x y z : ℕ, x + y + z = 473 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 470, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_474 : ∃ x y z : ℕ, x + y + z = 474 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 14, 459, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_475 : ∃ x y z : ℕ, x + y + z = 475 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 470, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_476 : ∃ x y z : ℕ, x + y + z = 476 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 470, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_477 : ∃ x y z : ℕ, x + y + z = 477 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 19, 457, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_478 : ∃ x y z : ℕ, x + y + z = 478 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 470, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_479 : ∃ x y z : ℕ, x + y + z = 479 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 19, 459, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_480 : ∃ x y z : ℕ, x + y + z = 480 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 470, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_481 : ∃ x y z : ℕ, x + y + z = 481 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 450, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_482 : ∃ x y z : ℕ, x + y + z = 482 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 22, 459, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_483 : ∃ x y z : ℕ, x + y + z = 483 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 32, 450, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_484 : ∃ x y z : ℕ, x + y + z = 484 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨2, 235, 247, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_485 : ∃ x y z : ℕ, x + y + z = 485 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 14, 470, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_486 : ∃ x y z : ℕ, x + y + z = 486 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 484, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_487 : ∃ x y z : ℕ, x + y + z = 487 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 484, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_488 : ∃ x y z : ℕ, x + y + z = 488 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 457, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_489 : ∃ x y z : ℕ, x + y + z = 489 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 484, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_490 : ∃ x y z : ℕ, x + y + z = 490 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 484, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_491 : ∃ x y z : ℕ, x + y + z = 491 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 40, 450, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_492 : ∃ x y z : ℕ, x + y + z = 492 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 490, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_493 : ∃ x y z : ℕ, x + y + z = 493 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 490, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_494 : ∃ x y z : ℕ, x + y + z = 494 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 484, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_495 : ∃ x y z : ℕ, x + y + z = 495 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 490, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_496 : ∃ x y z : ℕ, x + y + z = 496 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 494, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_497 : ∃ x y z : ℕ, x + y + z = 497 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 495, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_498 : ∃ x y z : ℕ, x + y + z = 498 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 495, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_499 : ∃ x y z : ℕ, x + y + z = 499 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 494, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_500 : ∃ x y z : ℕ, x + y + z = 500 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 495, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_501 : ∃ x y z : ℕ, x + y + z = 501 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 495, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_502 : ∃ x y z : ℕ, x + y + z = 502 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 494, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_503 : ∃ x y z : ℕ, x + y + z = 503 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 495, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_504 : ∃ x y z : ℕ, x + y + z = 504 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 494, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_505 : ∃ x y z : ℕ, x + y + z = 505 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 495, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_506 : ∃ x y z : ℕ, x + y + z = 506 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 504, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_507 : ∃ x y z : ℕ, x + y + z = 507 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 504, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_508 : ∃ x y z : ℕ, x + y + z = 508 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 82, 425, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_509 : ∃ x y z : ℕ, x + y + z = 509 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 504, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_510 : ∃ x y z : ℕ, x + y + z = 510 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 504, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_511 : ∃ x y z : ℕ, x + y + z = 511 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 495, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_512 : ∃ x y z : ℕ, x + y + z = 512 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 504, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_513 : ∃ x y z : ℕ, x + y + z = 513 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 22, 490, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_514 : ∃ x y z : ℕ, x + y + z = 514 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 504, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_515 : ∃ x y z : ℕ, x + y + z = 515 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 19, 495, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_516 : ∃ x y z : ℕ, x + y + z = 516 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 170, 345, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_517 : ∃ x y z : ℕ, x + y + z = 517 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 22, 494, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_518 : ∃ x y z : ℕ, x + y + z = 518 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 22, 495, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_519 : ∃ x y z : ℕ, x + y + z = 519 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 14, 504, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_520 : ∃ x y z : ℕ, x + y + z = 520 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 504, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_521 : ∃ x y z : ℕ, x + y + z = 521 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 490, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_522 : ∃ x y z : ℕ, x + y + z = 522 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 72, 449, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_523 : ∃ x y z : ℕ, x + y + z = 523 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 32, 490, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_524 : ∃ x y z : ℕ, x + y + z = 524 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 19, 504, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_525 : ∃ x y z : ℕ, x + y + z = 525 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 29, 495, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_526 : ∃ x y z : ℕ, x + y + z = 526 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 495, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_527 : ∃ x y z : ℕ, x + y + z = 527 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 22, 504, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_528 : ∃ x y z : ℕ, x + y + z = 528 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 32, 495, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_529 : ∃ x y z : ℕ, x + y + z = 529 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 184, 344, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_530 : ∃ x y z : ℕ, x + y + z = 530 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 39, 490, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_531 : ∃ x y z : ℕ, x + y + z = 531 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 40, 490, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_532 : ∃ x y z : ℕ, x + y + z = 532 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 47, 484, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_533 : ∃ x y z : ℕ, x + y + z = 533 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 42, 490, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_534 : ∃ x y z : ℕ, x + y + z = 534 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 29, 504, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_535 : ∃ x y z : ℕ, x + y + z = 535 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 504, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_536 : ∃ x y z : ℕ, x + y + z = 536 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 40, 495, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_537 : ∃ x y z : ℕ, x + y + z = 537 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 32, 504, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_538 : ∃ x y z : ℕ, x + y + z = 538 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 42, 495, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_539 : ∃ x y z : ℕ, x + y + z = 539 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 114, 424, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_540 : ∃ x y z : ℕ, x + y + z = 540 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 49, 490, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_541 : ∃ x y z : ℕ, x + y + z = 541 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 70, 470, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_542 : ∃ x y z : ℕ, x + y + z = 542 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 47, 494, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_543 : ∃ x y z : ℕ, x + y + z = 543 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 47, 495, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_544 : ∃ x y z : ℕ, x + y + z = 544 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 39, 504, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_545 : ∃ x y z : ℕ, x + y + z = 545 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 40, 504, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_546 : ∃ x y z : ℕ, x + y + z = 546 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 120, 425, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_547 : ∃ x y z : ℕ, x + y + z = 547 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 42, 504, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_548 : ∃ x y z : ℕ, x + y + z = 548 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨175, 39, 334, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_549 : ∃ x y z : ℕ, x + y + z = 549 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 99, 449, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_550 : ∃ x y z : ℕ, x + y + z = 550 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 99, 450, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_551 : ∃ x y z : ℕ, x + y + z = 551 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 60, 490, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_552 : ∃ x y z : ℕ, x + y + z = 552 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 550, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_553 : ∃ x y z : ℕ, x + y + z = 553 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 550, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_554 : ∃ x y z : ℕ, x + y + z = 554 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 49, 504, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_555 : ∃ x y z : ℕ, x + y + z = 555 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 550, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_556 : ∃ x y z : ℕ, x + y + z = 556 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 550, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_557 : ∃ x y z : ℕ, x + y + z = 557 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 555, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_558 : ∃ x y z : ℕ, x + y + z = 558 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 555, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_559 : ∃ x y z : ℕ, x + y + z = 559 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 74, 484, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_560 : ∃ x y z : ℕ, x + y + z = 560 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 555, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_561 : ∃ x y z : ℕ, x + y + z = 561 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 555, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_562 : ∃ x y z : ℕ, x + y + z = 562 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 560, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_563 : ∃ x y z : ℕ, x + y + z = 563 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 560, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_564 : ∃ x y z : ℕ, x + y + z = 564 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 114, 449, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_565 : ∃ x y z : ℕ, x + y + z = 565 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 560, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_566 : ∃ x y z : ℕ, x + y + z = 566 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 560, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_567 : ∃ x y z : ℕ, x + y + z = 567 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 565, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_568 : ∃ x y z : ℕ, x + y + z = 568 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 565, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_569 : ∃ x y z : ℕ, x + y + z = 569 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 74, 494, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_570 : ∃ x y z : ℕ, x + y + z = 570 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 565, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_571 : ∃ x y z : ℕ, x + y + z = 571 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 569, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_572 : ∃ x y z : ℕ, x + y + z = 572 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 569, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_573 : ∃ x y z : ℕ, x + y + z = 573 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 565, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_574 : ∃ x y z : ℕ, x + y + z = 574 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 569, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_575 : ∃ x y z : ℕ, x + y + z = 575 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 569, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_576 : ∃ x y z : ℕ, x + y + z = 576 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 560, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_577 : ∃ x y z : ℕ, x + y + z = 577 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 575, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_578 : ∃ x y z : ℕ, x + y + z = 578 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 575, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_579 : ∃ x y z : ℕ, x + y + z = 579 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 569, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_580 : ∃ x y z : ℕ, x + y + z = 580 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 575, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_581 : ∃ x y z : ℕ, x + y + z = 581 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 575, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_582 : ∃ x y z : ℕ, x + y + z = 582 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 124, 457, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_583 : ∃ x y z : ℕ, x + y + z = 583 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 575, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_584 : ∃ x y z : ℕ, x + y + z = 584 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 582, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_585 : ∃ x y z : ℕ, x + y + z = 585 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 582, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_586 : ∃ x y z : ℕ, x + y + z = 586 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 30, 555, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_587 : ∃ x y z : ℕ, x + y + z = 587 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 582, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_588 : ∃ x y z : ℕ, x + y + z = 588 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 582, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_589 : ∃ x y z : ℕ, x + y + z = 589 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 19, 569, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_590 : ∃ x y z : ℕ, x + y + z = 590 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 582, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_591 : ∃ x y z : ℕ, x + y + z = 591 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 15, 575, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_592 : ∃ x y z : ℕ, x + y + z = 592 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 1, 590, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_593 : ∃ x y z : ℕ, x + y + z = 593 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 2, 590, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_594 : ∃ x y z : ℕ, x + y + z = 594 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 99, 494, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_595 : ∃ x y z : ℕ, x + y + z = 595 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 4, 590, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_596 : ∃ x y z : ℕ, x + y + z = 596 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 5, 590, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_597 : ∃ x y z : ℕ, x + y + z = 597 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 14, 582, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_598 : ∃ x y z : ℕ, x + y + z = 598 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 7, 590, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_599 : ∃ x y z : ℕ, x + y + z = 599 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 29, 569, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
private theorem exists_600 : ∃ x y z : ℕ, x + y + z = 600 ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) :=
  ⟨1, 9, 590, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) (h0 : 2 < n) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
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
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) (h0 : 2 < n) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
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
private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : 2 < n) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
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
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : 2 < n) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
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
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : 2 < n) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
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
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : 2 < n) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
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

private theorem of_range (n : ℕ) (hlo : 451 ≤ n) (hN : n ≤ 600) (h0 : 2 < n) :
    ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1) := by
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

def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 600 → 2 < n → ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1)

def H2 : Prop := ∀ n : ℕ, 600 < n → 2 < n → ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 451 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a230040_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a230040_R1_H2_R1_H2_R1_H2_R1
