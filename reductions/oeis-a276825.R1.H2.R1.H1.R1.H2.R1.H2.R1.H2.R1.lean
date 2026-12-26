import OMAReductions.R_oeis_a276825_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a276825.R1.H2.R1.H1.R1.H2.R1.H2.R1 at k = 606 (cases in [457, 606]). -/

namespace OMA.R_oeis_a276825_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_457 :
    ∃ x : ℕ, 0 < x ∧ x < 457 ∧ let q := 457 ^ 2 + 457 * x + x ^ 2; (457 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (457 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_458 :
    ∃ x : ℕ, 0 < x ∧ x < 458 ∧ let q := 458 ^ 2 + 458 * x + x ^ 2; (458 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (458 - x) ∧ Nat.Prime q) :=
  ⟨15, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_459 :
    ∃ x : ℕ, 0 < x ∧ x < 459 ∧ let q := 459 ^ 2 + 459 * x + x ^ 2; (459 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (459 - x) ∧ Nat.Prime q) :=
  ⟨26, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_460 :
    ∃ x : ℕ, 0 < x ∧ x < 460 ∧ let q := 460 ^ 2 + 460 * x + x ^ 2; (460 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (460 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_461 :
    ∃ x : ℕ, 0 < x ∧ x < 461 ∧ let q := 461 ^ 2 + 461 * x + x ^ 2; (461 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (461 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_462 :
    ∃ x : ℕ, 0 < x ∧ x < 462 ∧ let q := 462 ^ 2 + 462 * x + x ^ 2; (462 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (462 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_463 :
    ∃ x : ℕ, 0 < x ∧ x < 463 ∧ let q := 463 ^ 2 + 463 * x + x ^ 2; (463 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (463 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_464 :
    ∃ x : ℕ, 0 < x ∧ x < 464 ∧ let q := 464 ^ 2 + 464 * x + x ^ 2; (464 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (464 - x) ∧ Nat.Prime q) :=
  ⟨45, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_465 :
    ∃ x : ℕ, 0 < x ∧ x < 465 ∧ let q := 465 ^ 2 + 465 * x + x ^ 2; (465 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (465 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_466 :
    ∃ x : ℕ, 0 < x ∧ x < 466 ∧ let q := 466 ^ 2 + 466 * x + x ^ 2; (466 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (466 - x) ∧ Nat.Prime q) :=
  ⟨27, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_467 :
    ∃ x : ℕ, 0 < x ∧ x < 467 ∧ let q := 467 ^ 2 + 467 * x + x ^ 2; (467 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (467 - x) ∧ Nat.Prime q) :=
  ⟨18, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_468 :
    ∃ x : ℕ, 0 < x ∧ x < 468 ∧ let q := 468 ^ 2 + 468 * x + x ^ 2; (468 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (468 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_469 :
    ∃ x : ℕ, 0 < x ∧ x < 469 ∧ let q := 469 ^ 2 + 469 * x + x ^ 2; (469 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (469 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_470 :
    ∃ x : ℕ, 0 < x ∧ x < 470 ∧ let q := 470 ^ 2 + 470 * x + x ^ 2; (470 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (470 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_471 :
    ∃ x : ℕ, 0 < x ∧ x < 471 ∧ let q := 471 ^ 2 + 471 * x + x ^ 2; (471 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (471 - x) ∧ Nat.Prime q) :=
  ⟨28, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_472 :
    ∃ x : ℕ, 0 < x ∧ x < 472 ∧ let q := 472 ^ 2 + 472 * x + x ^ 2; (472 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (472 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_473 :
    ∃ x : ℕ, 0 < x ∧ x < 473 ∧ let q := 473 ^ 2 + 473 * x + x ^ 2; (473 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (473 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_474 :
    ∃ x : ℕ, 0 < x ∧ x < 474 ∧ let q := 474 ^ 2 + 474 * x + x ^ 2; (474 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (474 - x) ∧ Nat.Prime q) :=
  ⟨25, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_475 :
    ∃ x : ℕ, 0 < x ∧ x < 475 ∧ let q := 475 ^ 2 + 475 * x + x ^ 2; (475 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (475 - x) ∧ Nat.Prime q) :=
  ⟨18, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_476 :
    ∃ x : ℕ, 0 < x ∧ x < 476 ∧ let q := 476 ^ 2 + 476 * x + x ^ 2; (476 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (476 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_477 :
    ∃ x : ℕ, 0 < x ∧ x < 477 ∧ let q := 477 ^ 2 + 477 * x + x ^ 2; (477 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (477 - x) ∧ Nat.Prime q) :=
  ⟨38, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_478 :
    ∃ x : ℕ, 0 < x ∧ x < 478 ∧ let q := 478 ^ 2 + 478 * x + x ^ 2; (478 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (478 - x) ∧ Nat.Prime q) :=
  ⟨35, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_479 :
    ∃ x : ℕ, 0 < x ∧ x < 479 ∧ let q := 479 ^ 2 + 479 * x + x ^ 2; (479 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (479 - x) ∧ Nat.Prime q) :=
  ⟨16, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_480 :
    ∃ x : ℕ, 0 < x ∧ x < 480 ∧ let q := 480 ^ 2 + 480 * x + x ^ 2; (480 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (480 - x) ∧ Nat.Prime q) :=
  ⟨31, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_481 :
    ∃ x : ℕ, 0 < x ∧ x < 481 ∧ let q := 481 ^ 2 + 481 * x + x ^ 2; (481 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (481 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_482 :
    ∃ x : ℕ, 0 < x ∧ x < 482 ∧ let q := 482 ^ 2 + 482 * x + x ^ 2; (482 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (482 - x) ∧ Nat.Prime q) :=
  ⟨15, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_483 :
    ∃ x : ℕ, 0 < x ∧ x < 483 ∧ let q := 483 ^ 2 + 483 * x + x ^ 2; (483 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (483 - x) ∧ Nat.Prime q) :=
  ⟨22, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_484 :
    ∃ x : ℕ, 0 < x ∧ x < 484 ∧ let q := 484 ^ 2 + 484 * x + x ^ 2; (484 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (484 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_485 :
    ∃ x : ℕ, 0 < x ∧ x < 485 ∧ let q := 485 ^ 2 + 485 * x + x ^ 2; (485 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (485 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_486 :
    ∃ x : ℕ, 0 < x ∧ x < 486 ∧ let q := 486 ^ 2 + 486 * x + x ^ 2; (486 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (486 - x) ∧ Nat.Prime q) :=
  ⟨25, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_487 :
    ∃ x : ℕ, 0 < x ∧ x < 487 ∧ let q := 487 ^ 2 + 487 * x + x ^ 2; (487 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (487 - x) ∧ Nat.Prime q) :=
  ⟨20, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_488 :
    ∃ x : ℕ, 0 < x ∧ x < 488 ∧ let q := 488 ^ 2 + 488 * x + x ^ 2; (488 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (488 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_489 :
    ∃ x : ℕ, 0 < x ∧ x < 489 ∧ let q := 489 ^ 2 + 489 * x + x ^ 2; (489 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (489 - x) ∧ Nat.Prime q) :=
  ⟨56, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_490 :
    ∃ x : ℕ, 0 < x ∧ x < 490 ∧ let q := 490 ^ 2 + 490 * x + x ^ 2; (490 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (490 - x) ∧ Nat.Prime q) :=
  ⟨47, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_491 :
    ∃ x : ℕ, 0 < x ∧ x < 491 ∧ let q := 491 ^ 2 + 491 * x + x ^ 2; (491 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (491 - x) ∧ Nat.Prime q) :=
  ⟨28, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_492 :
    ∃ x : ℕ, 0 < x ∧ x < 492 ∧ let q := 492 ^ 2 + 492 * x + x ^ 2; (492 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (492 - x) ∧ Nat.Prime q) :=
  ⟨31, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_493 :
    ∃ x : ℕ, 0 < x ∧ x < 493 ∧ let q := 493 ^ 2 + 493 * x + x ^ 2; (493 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (493 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_494 :
    ∃ x : ℕ, 0 < x ∧ x < 494 ∧ let q := 494 ^ 2 + 494 * x + x ^ 2; (494 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (494 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_495 :
    ∃ x : ℕ, 0 < x ∧ x < 495 ∧ let q := 495 ^ 2 + 495 * x + x ^ 2; (495 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (495 - x) ∧ Nat.Prime q) :=
  ⟨56, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_496 :
    ∃ x : ℕ, 0 < x ∧ x < 496 ∧ let q := 496 ^ 2 + 496 * x + x ^ 2; (496 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (496 - x) ∧ Nat.Prime q) :=
  ⟨29, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_497 :
    ∃ x : ℕ, 0 < x ∧ x < 497 ∧ let q := 497 ^ 2 + 497 * x + x ^ 2; (497 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (497 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_498 :
    ∃ x : ℕ, 0 < x ∧ x < 498 ∧ let q := 498 ^ 2 + 498 * x + x ^ 2; (498 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (498 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_499 :
    ∃ x : ℕ, 0 < x ∧ x < 499 ∧ let q := 499 ^ 2 + 499 * x + x ^ 2; (499 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (499 - x) ∧ Nat.Prime q) :=
  ⟨12, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_500 :
    ∃ x : ℕ, 0 < x ∧ x < 500 ∧ let q := 500 ^ 2 + 500 * x + x ^ 2; (500 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (500 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_501 :
    ∃ x : ℕ, 0 < x ∧ x < 501 ∧ let q := 501 ^ 2 + 501 * x + x ^ 2; (501 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (501 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_502 :
    ∃ x : ℕ, 0 < x ∧ x < 502 ∧ let q := 502 ^ 2 + 502 * x + x ^ 2; (502 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (502 - x) ∧ Nat.Prime q) :=
  ⟨35, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_503 :
    ∃ x : ℕ, 0 < x ∧ x < 503 ∧ let q := 503 ^ 2 + 503 * x + x ^ 2; (503 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (503 - x) ∧ Nat.Prime q) :=
  ⟨60, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_504 :
    ∃ x : ℕ, 0 < x ∧ x < 504 ∧ let q := 504 ^ 2 + 504 * x + x ^ 2; (504 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (504 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_505 :
    ∃ x : ℕ, 0 < x ∧ x < 505 ∧ let q := 505 ^ 2 + 505 * x + x ^ 2; (505 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (505 - x) ∧ Nat.Prime q) :=
  ⟨42, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_506 :
    ∃ x : ℕ, 0 < x ∧ x < 506 ∧ let q := 506 ^ 2 + 506 * x + x ^ 2; (506 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (506 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_507 :
    ∃ x : ℕ, 0 < x ∧ x < 507 ∧ let q := 507 ^ 2 + 507 * x + x ^ 2; (507 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (507 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_508 :
    ∃ x : ℕ, 0 < x ∧ x < 508 ∧ let q := 508 ^ 2 + 508 * x + x ^ 2; (508 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (508 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_509 :
    ∃ x : ℕ, 0 < x ∧ x < 509 ∧ let q := 509 ^ 2 + 509 * x + x ^ 2; (509 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (509 - x) ∧ Nat.Prime q) :=
  ⟨22, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_510 :
    ∃ x : ℕ, 0 < x ∧ x < 510 ∧ let q := 510 ^ 2 + 510 * x + x ^ 2; (510 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (510 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_511 :
    ∃ x : ℕ, 0 < x ∧ x < 511 ∧ let q := 511 ^ 2 + 511 * x + x ^ 2; (511 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (511 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_512 :
    ∃ x : ℕ, 0 < x ∧ x < 512 ∧ let q := 512 ^ 2 + 512 * x + x ^ 2; (512 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (512 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_513 :
    ∃ x : ℕ, 0 < x ∧ x < 513 ∧ let q := 513 ^ 2 + 513 * x + x ^ 2; (513 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (513 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_514 :
    ∃ x : ℕ, 0 < x ∧ x < 514 ∧ let q := 514 ^ 2 + 514 * x + x ^ 2; (514 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (514 - x) ∧ Nat.Prime q) :=
  ⟨15, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_515 :
    ∃ x : ℕ, 0 < x ∧ x < 515 ∧ let q := 515 ^ 2 + 515 * x + x ^ 2; (515 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (515 - x) ∧ Nat.Prime q) :=
  ⟨12, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_516 :
    ∃ x : ℕ, 0 < x ∧ x < 516 ∧ let q := 516 ^ 2 + 516 * x + x ^ 2; (516 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (516 - x) ∧ Nat.Prime q) :=
  ⟨49, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_517 :
    ∃ x : ℕ, 0 < x ∧ x < 517 ∧ let q := 517 ^ 2 + 517 * x + x ^ 2; (517 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (517 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_518 :
    ∃ x : ℕ, 0 < x ∧ x < 518 ∧ let q := 518 ^ 2 + 518 * x + x ^ 2; (518 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (518 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_519 :
    ∃ x : ℕ, 0 < x ∧ x < 519 ∧ let q := 519 ^ 2 + 519 * x + x ^ 2; (519 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (519 - x) ∧ Nat.Prime q) :=
  ⟨40, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_520 :
    ∃ x : ℕ, 0 < x ∧ x < 520 ∧ let q := 520 ^ 2 + 520 * x + x ^ 2; (520 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (520 - x) ∧ Nat.Prime q) :=
  ⟨21, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_521 :
    ∃ x : ℕ, 0 < x ∧ x < 521 ∧ let q := 521 ^ 2 + 521 * x + x ^ 2; (521 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (521 - x) ∧ Nat.Prime q) :=
  ⟨58, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_522 :
    ∃ x : ℕ, 0 < x ∧ x < 522 ∧ let q := 522 ^ 2 + 522 * x + x ^ 2; (522 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (522 - x) ∧ Nat.Prime q) :=
  ⟨35, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_523 :
    ∃ x : ℕ, 0 < x ∧ x < 523 ∧ let q := 523 ^ 2 + 523 * x + x ^ 2; (523 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (523 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_524 :
    ∃ x : ℕ, 0 < x ∧ x < 524 ∧ let q := 524 ^ 2 + 524 * x + x ^ 2; (524 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (524 - x) ∧ Nat.Prime q) :=
  ⟨15, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_525 :
    ∃ x : ℕ, 0 < x ∧ x < 525 ∧ let q := 525 ^ 2 + 525 * x + x ^ 2; (525 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (525 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_526 :
    ∃ x : ℕ, 0 < x ∧ x < 526 ∧ let q := 526 ^ 2 + 526 * x + x ^ 2; (526 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (526 - x) ∧ Nat.Prime q) :=
  ⟨63, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_527 :
    ∃ x : ℕ, 0 < x ∧ x < 527 ∧ let q := 527 ^ 2 + 527 * x + x ^ 2; (527 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (527 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_528 :
    ∃ x : ℕ, 0 < x ∧ x < 528 ∧ let q := 528 ^ 2 + 528 * x + x ^ 2; (528 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (528 - x) ∧ Nat.Prime q) :=
  ⟨71, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_529 :
    ∃ x : ℕ, 0 < x ∧ x < 529 ∧ let q := 529 ^ 2 + 529 * x + x ^ 2; (529 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (529 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_530 :
    ∃ x : ℕ, 0 < x ∧ x < 530 ∧ let q := 530 ^ 2 + 530 * x + x ^ 2; (530 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (530 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_531 :
    ∃ x : ℕ, 0 < x ∧ x < 531 ∧ let q := 531 ^ 2 + 531 * x + x ^ 2; (531 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (531 - x) ∧ Nat.Prime q) :=
  ⟨22, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_532 :
    ∃ x : ℕ, 0 < x ∧ x < 532 ∧ let q := 532 ^ 2 + 532 * x + x ^ 2; (532 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (532 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_533 :
    ∃ x : ℕ, 0 < x ∧ x < 533 ∧ let q := 533 ^ 2 + 533 * x + x ^ 2; (533 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (533 - x) ∧ Nat.Prime q) :=
  ⟨24, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_534 :
    ∃ x : ℕ, 0 < x ∧ x < 534 ∧ let q := 534 ^ 2 + 534 * x + x ^ 2; (534 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (534 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_535 :
    ∃ x : ℕ, 0 < x ∧ x < 535 ∧ let q := 535 ^ 2 + 535 * x + x ^ 2; (535 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (535 - x) ∧ Nat.Prime q) :=
  ⟨36, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_536 :
    ∃ x : ℕ, 0 < x ∧ x < 536 ∧ let q := 536 ^ 2 + 536 * x + x ^ 2; (536 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (536 - x) ∧ Nat.Prime q) :=
  ⟨49, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_537 :
    ∃ x : ℕ, 0 < x ∧ x < 537 ∧ let q := 537 ^ 2 + 537 * x + x ^ 2; (537 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (537 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_538 :
    ∃ x : ℕ, 0 < x ∧ x < 538 ∧ let q := 538 ^ 2 + 538 * x + x ^ 2; (538 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (538 - x) ∧ Nat.Prime q) :=
  ⟨51, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_539 :
    ∃ x : ℕ, 0 < x ∧ x < 539 ∧ let q := 539 ^ 2 + 539 * x + x ^ 2; (539 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (539 - x) ∧ Nat.Prime q) :=
  ⟨16, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_540 :
    ∃ x : ℕ, 0 < x ∧ x < 540 ∧ let q := 540 ^ 2 + 540 * x + x ^ 2; (540 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (540 - x) ∧ Nat.Prime q) :=
  ⟨19, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_541 :
    ∃ x : ℕ, 0 < x ∧ x < 541 ∧ let q := 541 ^ 2 + 541 * x + x ^ 2; (541 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (541 - x) ∧ Nat.Prime q) :=
  ⟨54, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_542 :
    ∃ x : ℕ, 0 < x ∧ x < 542 ∧ let q := 542 ^ 2 + 542 * x + x ^ 2; (542 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (542 - x) ∧ Nat.Prime q) :=
  ⟨39, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_543 :
    ∃ x : ℕ, 0 < x ∧ x < 543 ∧ let q := 543 ^ 2 + 543 * x + x ^ 2; (543 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (543 - x) ∧ Nat.Prime q) :=
  ⟨34, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_544 :
    ∃ x : ℕ, 0 < x ∧ x < 544 ∧ let q := 544 ^ 2 + 544 * x + x ^ 2; (544 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (544 - x) ∧ Nat.Prime q) :=
  ⟨35, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_545 :
    ∃ x : ℕ, 0 < x ∧ x < 545 ∧ let q := 545 ^ 2 + 545 * x + x ^ 2; (545 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (545 - x) ∧ Nat.Prime q) :=
  ⟨42, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_546 :
    ∃ x : ℕ, 0 < x ∧ x < 546 ∧ let q := 546 ^ 2 + 546 * x + x ^ 2; (546 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (546 - x) ∧ Nat.Prime q) :=
  ⟨23, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_547 :
    ∃ x : ℕ, 0 < x ∧ x < 547 ∧ let q := 547 ^ 2 + 547 * x + x ^ 2; (547 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (547 - x) ∧ Nat.Prime q) :=
  ⟨26, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_548 :
    ∃ x : ℕ, 0 < x ∧ x < 548 ∧ let q := 548 ^ 2 + 548 * x + x ^ 2; (548 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (548 - x) ∧ Nat.Prime q) :=
  ⟨27, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_549 :
    ∃ x : ℕ, 0 < x ∧ x < 549 ∧ let q := 549 ^ 2 + 549 * x + x ^ 2; (549 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (549 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_550 :
    ∃ x : ℕ, 0 < x ∧ x < 550 ∧ let q := 550 ^ 2 + 550 * x + x ^ 2; (550 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (550 - x) ∧ Nat.Prime q) :=
  ⟨59, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_551 :
    ∃ x : ℕ, 0 < x ∧ x < 551 ∧ let q := 551 ^ 2 + 551 * x + x ^ 2; (551 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (551 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_552 :
    ∃ x : ℕ, 0 < x ∧ x < 552 ∧ let q := 552 ^ 2 + 552 * x + x ^ 2; (552 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (552 - x) ∧ Nat.Prime q) :=
  ⟨29, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_553 :
    ∃ x : ℕ, 0 < x ∧ x < 553 ∧ let q := 553 ^ 2 + 553 * x + x ^ 2; (553 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (553 - x) ∧ Nat.Prime q) :=
  ⟨12, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_554 :
    ∃ x : ℕ, 0 < x ∧ x < 554 ∧ let q := 554 ^ 2 + 554 * x + x ^ 2; (554 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (554 - x) ∧ Nat.Prime q) :=
  ⟨31, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_555 :
    ∃ x : ℕ, 0 < x ∧ x < 555 ∧ let q := 555 ^ 2 + 555 * x + x ^ 2; (555 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (555 - x) ∧ Nat.Prime q) :=
  ⟨34, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_556 :
    ∃ x : ℕ, 0 < x ∧ x < 556 ∧ let q := 556 ^ 2 + 556 * x + x ^ 2; (556 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (556 - x) ∧ Nat.Prime q) :=
  ⟨15, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_557 :
    ∃ x : ℕ, 0 < x ∧ x < 557 ∧ let q := 557 ^ 2 + 557 * x + x ^ 2; (557 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (557 - x) ∧ Nat.Prime q) :=
  ⟨48, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_558 :
    ∃ x : ℕ, 0 < x ∧ x < 558 ∧ let q := 558 ^ 2 + 558 * x + x ^ 2; (558 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (558 - x) ∧ Nat.Prime q) :=
  ⟨71, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_559 :
    ∃ x : ℕ, 0 < x ∧ x < 559 ∧ let q := 559 ^ 2 + 559 * x + x ^ 2; (559 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (559 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_560 :
    ∃ x : ℕ, 0 < x ∧ x < 560 ∧ let q := 560 ^ 2 + 560 * x + x ^ 2; (560 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (560 - x) ∧ Nat.Prime q) :=
  ⟨37, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_561 :
    ∃ x : ℕ, 0 < x ∧ x < 561 ∧ let q := 561 ^ 2 + 561 * x + x ^ 2; (561 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (561 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_562 :
    ∃ x : ℕ, 0 < x ∧ x < 562 ∧ let q := 562 ^ 2 + 562 * x + x ^ 2; (562 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (562 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_563 :
    ∃ x : ℕ, 0 < x ∧ x < 563 ∧ let q := 563 ^ 2 + 563 * x + x ^ 2; (563 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (563 - x) ∧ Nat.Prime q) :=
  ⟨42, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_564 :
    ∃ x : ℕ, 0 < x ∧ x < 564 ∧ let q := 564 ^ 2 + 564 * x + x ^ 2; (564 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (564 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_565 :
    ∃ x : ℕ, 0 < x ∧ x < 565 ∧ let q := 565 ^ 2 + 565 * x + x ^ 2; (565 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (565 - x) ∧ Nat.Prime q) :=
  ⟨42, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_566 :
    ∃ x : ℕ, 0 < x ∧ x < 566 ∧ let q := 566 ^ 2 + 566 * x + x ^ 2; (566 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (566 - x) ∧ Nat.Prime q) :=
  ⟨25, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_567 :
    ∃ x : ℕ, 0 < x ∧ x < 567 ∧ let q := 567 ^ 2 + 567 * x + x ^ 2; (567 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (567 - x) ∧ Nat.Prime q) :=
  ⟨58, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_568 :
    ∃ x : ℕ, 0 < x ∧ x < 568 ∧ let q := 568 ^ 2 + 568 * x + x ^ 2; (568 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (568 - x) ∧ Nat.Prime q) :=
  ⟨21, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_569 :
    ∃ x : ℕ, 0 < x ∧ x < 569 ∧ let q := 569 ^ 2 + 569 * x + x ^ 2; (569 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (569 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_570 :
    ∃ x : ℕ, 0 < x ∧ x < 570 ∧ let q := 570 ^ 2 + 570 * x + x ^ 2; (570 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (570 - x) ∧ Nat.Prime q) :=
  ⟨71, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_571 :
    ∃ x : ℕ, 0 < x ∧ x < 571 ∧ let q := 571 ^ 2 + 571 * x + x ^ 2; (571 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (571 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_572 :
    ∃ x : ℕ, 0 < x ∧ x < 572 ∧ let q := 572 ^ 2 + 572 * x + x ^ 2; (572 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (572 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_573 :
    ∃ x : ℕ, 0 < x ∧ x < 573 ∧ let q := 573 ^ 2 + 573 * x + x ^ 2; (573 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (573 - x) ∧ Nat.Prime q) :=
  ⟨50, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_574 :
    ∃ x : ℕ, 0 < x ∧ x < 574 ∧ let q := 574 ^ 2 + 574 * x + x ^ 2; (574 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (574 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_575 :
    ∃ x : ℕ, 0 < x ∧ x < 575 ∧ let q := 575 ^ 2 + 575 * x + x ^ 2; (575 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (575 - x) ∧ Nat.Prime q) :=
  ⟨12, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_576 :
    ∃ x : ℕ, 0 < x ∧ x < 576 ∧ let q := 576 ^ 2 + 576 * x + x ^ 2; (576 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (576 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_577 :
    ∃ x : ℕ, 0 < x ∧ x < 577 ∧ let q := 577 ^ 2 + 577 * x + x ^ 2; (577 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (577 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_578 :
    ∃ x : ℕ, 0 < x ∧ x < 578 ∧ let q := 578 ^ 2 + 578 * x + x ^ 2; (578 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (578 - x) ∧ Nat.Prime q) :=
  ⟨55, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_579 :
    ∃ x : ℕ, 0 < x ∧ x < 579 ∧ let q := 579 ^ 2 + 579 * x + x ^ 2; (579 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (579 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_580 :
    ∃ x : ℕ, 0 < x ∧ x < 580 ∧ let q := 580 ^ 2 + 580 * x + x ^ 2; (580 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (580 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_581 :
    ∃ x : ℕ, 0 < x ∧ x < 581 ∧ let q := 581 ^ 2 + 581 * x + x ^ 2; (581 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (581 - x) ∧ Nat.Prime q) :=
  ⟨24, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_582 :
    ∃ x : ℕ, 0 < x ∧ x < 582 ∧ let q := 582 ^ 2 + 582 * x + x ^ 2; (582 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (582 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_583 :
    ∃ x : ℕ, 0 < x ∧ x < 583 ∧ let q := 583 ^ 2 + 583 * x + x ^ 2; (583 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (583 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_584 :
    ∃ x : ℕ, 0 < x ∧ x < 584 ∧ let q := 584 ^ 2 + 584 * x + x ^ 2; (584 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (584 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_585 :
    ∃ x : ℕ, 0 < x ∧ x < 585 ∧ let q := 585 ^ 2 + 585 * x + x ^ 2; (585 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (585 - x) ∧ Nat.Prime q) :=
  ⟨28, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_586 :
    ∃ x : ℕ, 0 < x ∧ x < 586 ∧ let q := 586 ^ 2 + 586 * x + x ^ 2; (586 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (586 - x) ∧ Nat.Prime q) :=
  ⟨15, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_587 :
    ∃ x : ℕ, 0 < x ∧ x < 587 ∧ let q := 587 ^ 2 + 587 * x + x ^ 2; (587 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (587 - x) ∧ Nat.Prime q) :=
  ⟨64, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_588 :
    ∃ x : ℕ, 0 < x ∧ x < 588 ∧ let q := 588 ^ 2 + 588 * x + x ^ 2; (588 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (588 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_589 :
    ∃ x : ℕ, 0 < x ∧ x < 589 ∧ let q := 589 ^ 2 + 589 * x + x ^ 2; (589 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (589 - x) ∧ Nat.Prime q) :=
  ⟨20, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_590 :
    ∃ x : ℕ, 0 < x ∧ x < 590 ∧ let q := 590 ^ 2 + 590 * x + x ^ 2; (590 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (590 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_591 :
    ∃ x : ℕ, 0 < x ∧ x < 591 ∧ let q := 591 ^ 2 + 591 * x + x ^ 2; (591 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (591 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_592 :
    ∃ x : ℕ, 0 < x ∧ x < 592 ∧ let q := 592 ^ 2 + 592 * x + x ^ 2; (592 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (592 - x) ∧ Nat.Prime q) :=
  ⟨35, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_593 :
    ∃ x : ℕ, 0 < x ∧ x < 593 ∧ let q := 593 ^ 2 + 593 * x + x ^ 2; (593 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (593 - x) ∧ Nat.Prime q) :=
  ⟨22, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_594 :
    ∃ x : ℕ, 0 < x ∧ x < 594 ∧ let q := 594 ^ 2 + 594 * x + x ^ 2; (594 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (594 - x) ∧ Nat.Prime q) :=
  ⟨23, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_595 :
    ∃ x : ℕ, 0 < x ∧ x < 595 ∧ let q := 595 ^ 2 + 595 * x + x ^ 2; (595 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (595 - x) ∧ Nat.Prime q) :=
  ⟨24, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_596 :
    ∃ x : ℕ, 0 < x ∧ x < 596 ∧ let q := 596 ^ 2 + 596 * x + x ^ 2; (596 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (596 - x) ∧ Nat.Prime q) :=
  ⟨19, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_597 :
    ∃ x : ℕ, 0 < x ∧ x < 597 ∧ let q := 597 ^ 2 + 597 * x + x ^ 2; (597 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (597 - x) ∧ Nat.Prime q) :=
  ⟨26, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_598 :
    ∃ x : ℕ, 0 < x ∧ x < 598 ∧ let q := 598 ^ 2 + 598 * x + x ^ 2; (598 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (598 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_599 :
    ∃ x : ℕ, 0 < x ∧ x < 599 ∧ let q := 599 ^ 2 + 599 * x + x ^ 2; (599 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (599 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_600 :
    ∃ x : ℕ, 0 < x ∧ x < 600 ∧ let q := 600 ^ 2 + 600 * x + x ^ 2; (600 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (600 - x) ∧ Nat.Prime q) :=
  ⟨29, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_601 :
    ∃ x : ℕ, 0 < x ∧ x < 601 ∧ let q := 601 ^ 2 + 601 * x + x ^ 2; (601 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (601 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_602 :
    ∃ x : ℕ, 0 < x ∧ x < 602 ∧ let q := 602 ^ 2 + 602 * x + x ^ 2; (602 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (602 - x) ∧ Nat.Prime q) :=
  ⟨39, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_603 :
    ∃ x : ℕ, 0 < x ∧ x < 603 ∧ let q := 603 ^ 2 + 603 * x + x ^ 2; (603 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (603 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_604 :
    ∃ x : ℕ, 0 < x ∧ x < 604 ∧ let q := 604 ^ 2 + 604 * x + x ^ 2; (604 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (604 - x) ∧ Nat.Prime q) :=
  ⟨17, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_605 :
    ∃ x : ℕ, 0 < x ∧ x < 605 ∧ let q := 605 ^ 2 + 605 * x + x ^ 2; (605 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (605 - x) ∧ Nat.Prime q) :=
  ⟨64, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_606 :
    ∃ x : ℕ, 0 < x ∧ x < 606 ∧ let q := 606 ^ 2 + 606 * x + x ^ 2; (606 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (606 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩

private theorem block_457_481 (k : ℕ) (hlo : 457 ≤ k) (hhi : k ≤ 481) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_476
  · exact exists_477
  · exact exists_478
  · exact exists_479
  · exact exists_480
  · exact exists_481
private theorem block_482_506 (k : ℕ) (hlo : 482 ≤ k) (hhi : k ≤ 506) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_501
  · exact exists_502
  · exact exists_503
  · exact exists_504
  · exact exists_505
  · exact exists_506
private theorem block_507_531 (k : ℕ) (hlo : 507 ≤ k) (hhi : k ≤ 531) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_526
  · exact exists_527
  · exact exists_528
  · exact exists_529
  · exact exists_530
  · exact exists_531
private theorem block_532_556 (k : ℕ) (hlo : 532 ≤ k) (hhi : k ≤ 556) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_551
  · exact exists_552
  · exact exists_553
  · exact exists_554
  · exact exists_555
  · exact exists_556
private theorem block_557_581 (k : ℕ) (hlo : 557 ≤ k) (hhi : k ≤ 581) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_576
  · exact exists_577
  · exact exists_578
  · exact exists_579
  · exact exists_580
  · exact exists_581
private theorem block_582_606 (k : ℕ) (hlo : 582 ≤ k) (hhi : k ≤ 606) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_601
  · exact exists_602
  · exact exists_603
  · exact exists_604
  · exact exists_605
  · exact exists_606

private theorem of_range (k : ℕ) (hlo : 457 ≤ k) (hN : k ≤ 606) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  rcases Nat.lt_or_ge k 482 with h482 | h482
  · exact block_457_481 k hlo (Nat.lt_succ_iff.mp h482)
  rcases Nat.lt_or_ge k 507 with h507 | h507
  · exact block_482_506 k h482 (Nat.lt_succ_iff.mp h507)
  rcases Nat.lt_or_ge k 532 with h532 | h532
  · exact block_507_531 k h507 (Nat.lt_succ_iff.mp h532)
  rcases Nat.lt_or_ge k 557 with h557 | h557
  · exact block_532_556 k h532 (Nat.lt_succ_iff.mp h557)
  rcases Nat.lt_or_ge k 582 with h582 | h582
  · exact block_557_581 k h557 (Nat.lt_succ_iff.mp h582)
  exact block_582_606 k h582 hN

def H1 : Prop := ∀ k : ℕ, 456 < k → k ≤ 606 → ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q)

def H2 : Prop := ∀ k : ℕ, 606 < k → ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q)

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 457 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a276825_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 606
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a276825_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
