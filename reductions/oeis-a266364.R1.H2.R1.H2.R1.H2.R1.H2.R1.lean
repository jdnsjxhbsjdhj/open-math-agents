import OMAReductions.R_oeis_a266364_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a266364.R1.H2.R1.H2.R1.H2.R1 at n = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a266364_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_451 (hpos : 0 < 451) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 451)) (h69984 : 451 % 69984 ≠ 0) (h8 : 451 % 8 ≠ 0) (h26 : 451 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(451:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨54, 4, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 (hpos : 0 < 452) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 452)) (h69984 : 452 % 69984 ≠ 0) (h8 : 452 % 8 ≠ 0) (h26 : 452 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(452:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1054, 92, 24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 (hpos : 0 < 453) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 453)) (h69984 : 453 % 69984 ≠ 0) (h8 : 453 % 8 ≠ 0) (h26 : 453 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(453:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨62, 15, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 (hpos : 0 < 454) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 454)) (h69984 : 454 % 69984 ≠ 0) (h8 : 454 % 8 ≠ 0) (h26 : 454 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(454:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨87, 19, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 (hpos : 0 < 455) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 455)) (h69984 : 455 % 69984 ≠ 0) (h8 : 455 % 8 ≠ 0) (h26 : 455 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(455:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 6, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 (hpos : 0 < 456) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 456)) (h69984 : 456 % 69984 ≠ 0) (h8 : 456 % 8 ≠ 0) (h26 : 456 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(456:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_457 (hpos : 0 < 457) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 457)) (h69984 : 457 % 69984 ≠ 0) (h8 : 457 % 8 ≠ 0) (h26 : 457 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(457:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 8, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 (hpos : 0 < 458) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 458)) (h69984 : 458 % 69984 ≠ 0) (h8 : 458 % 8 ≠ 0) (h26 : 458 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(458:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨96, 13, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 (hpos : 0 < 459) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 459)) (h69984 : 459 % 69984 ≠ 0) (h8 : 459 % 8 ≠ 0) (h26 : 459 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(459:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 (hpos : 0 < 460) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 460)) (h69984 : 460 % 69984 ≠ 0) (h8 : 460 % 8 ≠ 0) (h26 : 460 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(460:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 (hpos : 0 < 461) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 461)) (h69984 : 461 % 69984 ≠ 0) (h8 : 461 % 8 ≠ 0) (h26 : 461 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(461:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨70, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 (hpos : 0 < 462) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 462)) (h69984 : 462 % 69984 ≠ 0) (h8 : 462 % 8 ≠ 0) (h26 : 462 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(462:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4520, 273, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 (hpos : 0 < 463) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 463)) (h69984 : 463 % 69984 ≠ 0) (h8 : 463 % 8 ≠ 0) (h26 : 463 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(463:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_464 (hpos : 0 < 464) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 464)) (h69984 : 464 % 69984 ≠ 0) (h8 : 464 % 8 ≠ 0) (h26 : 464 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(464:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_465 (hpos : 0 < 465) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 465)) (h69984 : 465 % 69984 ≠ 0) (h8 : 465 % 8 ≠ 0) (h26 : 465 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(465:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨27, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 (hpos : 0 < 466) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 466)) (h69984 : 466 % 69984 ≠ 0) (h8 : 466 % 8 ≠ 0) (h26 : 466 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(466:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13973, 567, 60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 (hpos : 0 < 467) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 467)) (h69984 : 467 % 69984 ≠ 0) (h8 : 467 % 8 ≠ 0) (h26 : 467 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(467:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (hpos : 0 < 468) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 468)) (h69984 : 468 % 69984 ≠ 0) (h8 : 468 % 8 ≠ 0) (h26 : 468 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(468:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 (hpos : 0 < 469) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 469)) (h69984 : 469 % 69984 ≠ 0) (h8 : 469 % 8 ≠ 0) (h26 : 469 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(469:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨174, 31, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 (hpos : 0 < 470) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 470)) (h69984 : 470 % 69984 ≠ 0) (h8 : 470 % 8 ≠ 0) (h26 : 470 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(470:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 (hpos : 0 < 471) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 471)) (h69984 : 471 % 69984 ≠ 0) (h8 : 471 % 8 ≠ 0) (h26 : 471 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(471:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨197, 33, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 (hpos : 0 < 472) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 472)) (h69984 : 472 % 69984 ≠ 0) (h8 : 472 % 8 ≠ 0) (h26 : 472 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(472:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_473 (hpos : 0 < 473) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 473)) (h69984 : 473 % 69984 ≠ 0) (h8 : 473 % 8 ≠ 0) (h26 : 473 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(473:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨81, 18, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 (hpos : 0 < 474) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 474)) (h69984 : 474 % 69984 ≠ 0) (h8 : 474 % 8 ≠ 0) (h26 : 474 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(474:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨552, 29, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 (hpos : 0 < 475) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 475)) (h69984 : 475 % 69984 ≠ 0) (h8 : 475 % 8 ≠ 0) (h26 : 475 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(475:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 (hpos : 0 < 476) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 476)) (h69984 : 476 % 69984 ≠ 0) (h8 : 476 % 8 ≠ 0) (h26 : 476 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(476:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 (hpos : 0 < 477) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 477)) (h69984 : 477 % 69984 ≠ 0) (h8 : 477 % 8 ≠ 0) (h26 : 477 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(477:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨46, 7, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 (hpos : 0 < 478) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 478)) (h69984 : 478 % 69984 ≠ 0) (h8 : 478 % 8 ≠ 0) (h26 : 478 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(478:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2426, 173, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 (hpos : 0 < 479) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 479)) (h69984 : 479 % 69984 ≠ 0) (h8 : 479 % 8 ≠ 0) (h26 : 479 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(479:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨383, 49, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (hpos : 0 < 480) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 480)) (h69984 : 480 % 69984 ≠ 0) (h8 : 480 % 8 ≠ 0) (h26 : 480 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(480:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_481 (hpos : 0 < 481) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 481)) (h69984 : 481 % 69984 ≠ 0) (h8 : 481 % 8 ≠ 0) (h26 : 481 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(481:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨59, 14, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 (hpos : 0 < 482) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 482)) (h69984 : 482 % 69984 ≠ 0) (h8 : 482 % 8 ≠ 0) (h26 : 482 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(482:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 (hpos : 0 < 483) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 483)) (h69984 : 483 % 69984 ≠ 0) (h8 : 483 % 8 ≠ 0) (h26 : 483 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(483:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨100, 21, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 (hpos : 0 < 484) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 484)) (h69984 : 484 % 69984 ≠ 0) (h8 : 484 % 8 ≠ 0) (h26 : 484 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(484:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨25, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 (hpos : 0 < 485) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 485)) (h69984 : 485 % 69984 ≠ 0) (h8 : 485 % 8 ≠ 0) (h26 : 485 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(485:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨229, 11, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 (hpos : 0 < 486) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 486)) (h69984 : 486 % 69984 ≠ 0) (h8 : 486 % 8 ≠ 0) (h26 : 486 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(486:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨23, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 (hpos : 0 < 487) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 487)) (h69984 : 487 % 69984 ≠ 0) (h8 : 487 % 8 ≠ 0) (h26 : 487 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(487:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (hpos : 0 < 488) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 488)) (h69984 : 488 % 69984 ≠ 0) (h8 : 488 % 8 ≠ 0) (h26 : 488 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(488:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_489 (hpos : 0 < 489) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 489)) (h69984 : 489 % 69984 ≠ 0) (h8 : 489 % 8 ≠ 0) (h26 : 489 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(489:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_490 (hpos : 0 < 490) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 490)) (h69984 : 490 % 69984 ≠ 0) (h8 : 490 % 8 ≠ 0) (h26 : 490 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(490:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨33, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 (hpos : 0 < 491) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 491)) (h69984 : 491 % 69984 ≠ 0) (h8 : 491 % 8 ≠ 0) (h26 : 491 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(491:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨46, 10, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (hpos : 0 < 492) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 492)) (h69984 : 492 % 69984 ≠ 0) (h8 : 492 % 8 ≠ 0) (h26 : 492 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(492:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨86, 7, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 (hpos : 0 < 493) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 493)) (h69984 : 493 % 69984 ≠ 0) (h8 : 493 % 8 ≠ 0) (h26 : 493 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(493:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨65, 11, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 (hpos : 0 < 494) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 494)) (h69984 : 494 % 69984 ≠ 0) (h8 : 494 % 8 ≠ 0) (h26 : 494 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(494:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 (hpos : 0 < 495) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 495)) (h69984 : 495 % 69984 ≠ 0) (h8 : 495 % 8 ≠ 0) (h26 : 495 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(495:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 (hpos : 0 < 496) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 496)) (h69984 : 496 % 69984 ≠ 0) (h8 : 496 % 8 ≠ 0) (h26 : 496 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(496:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_497 (hpos : 0 < 497) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 497)) (h69984 : 497 % 69984 ≠ 0) (h8 : 497 % 8 ≠ 0) (h26 : 497 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(497:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨27, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 (hpos : 0 < 498) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 498)) (h69984 : 498 % 69984 ≠ 0) (h8 : 498 % 8 ≠ 0) (h26 : 498 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(498:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨226, 33, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 (hpos : 0 < 499) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 499)) (h69984 : 499 % 69984 ≠ 0) (h8 : 499 % 8 ≠ 0) (h26 : 499 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(499:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨25, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 (hpos : 0 < 500) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 500)) (h69984 : 500 % 69984 ≠ 0) (h8 : 500 % 8 ≠ 0) (h26 : 500 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(500:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨254, 40, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 (hpos : 0 < 501) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 501)) (h69984 : 501 % 69984 ≠ 0) (h8 : 501 % 8 ≠ 0) (h26 : 501 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(501:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨23, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 (hpos : 0 < 502) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 502)) (h69984 : 502 % 69984 ≠ 0) (h8 : 502 % 8 ≠ 0) (h26 : 502 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(502:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨43, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 (hpos : 0 < 503) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 503)) (h69984 : 503 % 69984 ≠ 0) (h8 : 503 % 8 ≠ 0) (h26 : 503 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(503:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨127, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (hpos : 0 < 504) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 504)) (h69984 : 504 % 69984 ≠ 0) (h8 : 504 % 8 ≠ 0) (h26 : 504 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(504:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_505 (hpos : 0 < 505) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 505)) (h69984 : 505 % 69984 ≠ 0) (h8 : 505 % 8 ≠ 0) (h26 : 505 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(505:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨23, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 (hpos : 0 < 506) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 506)) (h69984 : 506 % 69984 ≠ 0) (h8 : 506 % 8 ≠ 0) (h26 : 506 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(506:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨52, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 (hpos : 0 < 507) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 507)) (h69984 : 507 % 69984 ≠ 0) (h8 : 507 % 8 ≠ 0) (h26 : 507 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(507:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨54, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 (hpos : 0 < 508) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 508)) (h69984 : 508 % 69984 ≠ 0) (h8 : 508 % 8 ≠ 0) (h26 : 508 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(508:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨42, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 (hpos : 0 < 509) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 509)) (h69984 : 509 % 69984 ≠ 0) (h8 : 509 % 8 ≠ 0) (h26 : 509 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(509:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨56, 11, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (hpos : 0 < 510) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 510)) (h69984 : 510 % 69984 ≠ 0) (h8 : 510 % 8 ≠ 0) (h26 : 510 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(510:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨143, 27, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 (hpos : 0 < 511) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 511)) (h69984 : 511 % 69984 ≠ 0) (h8 : 511 % 8 ≠ 0) (h26 : 511 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(511:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 (hpos : 0 < 512) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 512)) (h69984 : 512 % 69984 ≠ 0) (h8 : 512 % 8 ≠ 0) (h26 : 512 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(512:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_513 (hpos : 0 < 513) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 513)) (h69984 : 513 % 69984 ≠ 0) (h8 : 513 % 8 ≠ 0) (h26 : 513 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(513:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨45, 6, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 (hpos : 0 < 514) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 514)) (h69984 : 514 % 69984 ≠ 0) (h8 : 514 % 8 ≠ 0) (h26 : 514 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(514:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨54, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 (hpos : 0 < 515) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 515)) (h69984 : 515 % 69984 ≠ 0) (h8 : 515 % 8 ≠ 0) (h26 : 515 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(515:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_516 (hpos : 0 < 516) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 516)) (h69984 : 516 % 69984 ≠ 0) (h8 : 516 % 8 ≠ 0) (h26 : 516 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(516:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨50, 12, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 (hpos : 0 < 517) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 517)) (h69984 : 517 % 69984 ≠ 0) (h8 : 517 % 8 ≠ 0) (h26 : 517 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(517:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨25, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 (hpos : 0 < 518) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 518)) (h69984 : 518 % 69984 ≠ 0) (h8 : 518 % 8 ≠ 0) (h26 : 518 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(518:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨102, 21, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 (hpos : 0 < 519) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 519)) (h69984 : 519 % 69984 ≠ 0) (h8 : 519 % 8 ≠ 0) (h26 : 519 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(519:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 (hpos : 0 < 520) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 520)) (h69984 : 520 % 69984 ≠ 0) (h8 : 520 % 8 ≠ 0) (h26 : 520 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(520:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_521 (hpos : 0 < 521) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 521)) (h69984 : 521 % 69984 ≠ 0) (h8 : 521 % 8 ≠ 0) (h26 : 521 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(521:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨29, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (hpos : 0 < 522) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 522)) (h69984 : 522 % 69984 ≠ 0) (h8 : 522 % 8 ≠ 0) (h26 : 522 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(522:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨626, 9, 25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 (hpos : 0 < 523) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 523)) (h69984 : 523 % 69984 ≠ 0) (h8 : 523 % 8 ≠ 0) (h26 : 523 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(523:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨27, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (hpos : 0 < 524) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 524)) (h69984 : 524 % 69984 ≠ 0) (h8 : 524 % 8 ≠ 0) (h26 : 524 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(524:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨44, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 (hpos : 0 < 525) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 525)) (h69984 : 525 % 69984 ≠ 0) (h8 : 525 % 8 ≠ 0) (h26 : 525 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(525:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1687, 27, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 (hpos : 0 < 526) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 526)) (h69984 : 526 % 69984 ≠ 0) (h8 : 526 % 8 ≠ 0) (h26 : 526 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(526:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨43, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 (hpos : 0 < 527) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 527)) (h69984 : 527 % 69984 ≠ 0) (h8 : 527 % 8 ≠ 0) (h26 : 527 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(527:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨23, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 (hpos : 0 < 528) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 528)) (h69984 : 528 % 69984 ≠ 0) (h8 : 528 % 8 ≠ 0) (h26 : 528 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(528:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_529 (hpos : 0 < 529) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 529)) (h69984 : 529 % 69984 ≠ 0) (h8 : 529 % 8 ≠ 0) (h26 : 529 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(529:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨46, 11, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 (hpos : 0 < 530) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 530)) (h69984 : 530 % 69984 ≠ 0) (h8 : 530 % 8 ≠ 0) (h26 : 530 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(530:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 (hpos : 0 < 531) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 531)) (h69984 : 531 % 69984 ≠ 0) (h8 : 531 % 8 ≠ 0) (h26 : 531 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(531:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 (hpos : 0 < 532) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 532)) (h69984 : 532 % 69984 ≠ 0) (h8 : 532 % 8 ≠ 0) (h26 : 532 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(532:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨150, 28, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 (hpos : 0 < 533) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 533)) (h69984 : 533 % 69984 ≠ 0) (h8 : 533 % 8 ≠ 0) (h26 : 533 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(533:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 (hpos : 0 < 534) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 534)) (h69984 : 534 % 69984 ≠ 0) (h8 : 534 % 8 ≠ 0) (h26 : 534 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(534:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨598, 69, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 (hpos : 0 < 535) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 535)) (h69984 : 535 % 69984 ≠ 0) (h8 : 535 % 8 ≠ 0) (h26 : 535 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(535:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 (hpos : 0 < 536) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 536)) (h69984 : 536 % 69984 ≠ 0) (h8 : 536 % 8 ≠ 0) (h26 : 536 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(536:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_537 (hpos : 0 < 537) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 537)) (h69984 : 537 % 69984 ≠ 0) (h8 : 537 % 8 ≠ 0) (h26 : 537 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(537:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨31, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 (hpos : 0 < 538) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 538)) (h69984 : 538 % 69984 ≠ 0) (h8 : 538 % 8 ≠ 0) (h26 : 538 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(538:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨157, 15, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 (hpos : 0 < 539) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 539)) (h69984 : 539 % 69984 ≠ 0) (h8 : 539 % 8 ≠ 0) (h26 : 539 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(539:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨58, 14, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 (hpos : 0 < 540) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 540)) (h69984 : 540 % 69984 ≠ 0) (h8 : 540 % 8 ≠ 0) (h26 : 540 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(540:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨69, 5, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 (hpos : 0 < 541) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 541)) (h69984 : 541 % 69984 ≠ 0) (h8 : 541 % 8 ≠ 0) (h26 : 541 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(541:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_542 (hpos : 0 < 542) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 542)) (h69984 : 542 % 69984 ≠ 0) (h8 : 542 % 8 ≠ 0) (h26 : 542 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(542:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨58, 13, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 (hpos : 0 < 543) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 543)) (h69984 : 543 % 69984 ≠ 0) (h8 : 543 % 8 ≠ 0) (h26 : 543 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(543:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨25, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 (hpos : 0 < 544) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 544)) (h69984 : 544 % 69984 ≠ 0) (h8 : 544 % 8 ≠ 0) (h26 : 544 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(544:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_545 (hpos : 0 < 545) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 545)) (h69984 : 545 % 69984 ≠ 0) (h8 : 545 % 8 ≠ 0) (h26 : 545 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(545:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨25, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 (hpos : 0 < 546) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 546)) (h69984 : 546 % 69984 ≠ 0) (h8 : 546 % 8 ≠ 0) (h26 : 546 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(546:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 (hpos : 0 < 547) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 547)) (h69984 : 547 % 69984 ≠ 0) (h8 : 547 % 8 ≠ 0) (h26 : 547 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(547:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨74, 17, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (hpos : 0 < 548) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 548)) (h69984 : 548 % 69984 ≠ 0) (h8 : 548 % 8 ≠ 0) (h26 : 548 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(548:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 (hpos : 0 < 549) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 549)) (h69984 : 549 % 69984 ≠ 0) (h8 : 549 % 8 ≠ 0) (h26 : 549 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(549:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨118, 15, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 (hpos : 0 < 550) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 550)) (h69984 : 550 % 69984 ≠ 0) (h8 : 550 % 8 ≠ 0) (h26 : 550 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(550:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 (hpos : 0 < 551) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 551)) (h69984 : 551 % 69984 ≠ 0) (h8 : 551 % 8 ≠ 0) (h26 : 551 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(551:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 (hpos : 0 < 552) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 552)) (h69984 : 552 % 69984 ≠ 0) (h8 : 552 % 8 ≠ 0) (h26 : 552 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(552:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_553 (hpos : 0 < 553) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 553)) (h69984 : 553 % 69984 ≠ 0) (h8 : 553 % 8 ≠ 0) (h26 : 553 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(553:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨39, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 (hpos : 0 < 554) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 554)) (h69984 : 554 % 69984 ≠ 0) (h8 : 554 % 8 ≠ 0) (h26 : 554 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(554:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4412, 269, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 (hpos : 0 < 555) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 555)) (h69984 : 555 % 69984 ≠ 0) (h8 : 555 % 8 ≠ 0) (h26 : 555 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(555:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨166, 30, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 (hpos : 0 < 556) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 556)) (h69984 : 556 % 69984 ≠ 0) (h8 : 556 % 8 ≠ 0) (h26 : 556 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(556:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 (hpos : 0 < 557) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 557)) (h69984 : 557 % 69984 ≠ 0) (h8 : 557 % 8 ≠ 0) (h26 : 557 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(557:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 (hpos : 0 < 558) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 558)) (h69984 : 558 % 69984 ≠ 0) (h8 : 558 % 8 ≠ 0) (h26 : 558 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(558:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨29, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 (hpos : 0 < 559) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 559)) (h69984 : 559 % 69984 ≠ 0) (h8 : 559 % 8 ≠ 0) (h26 : 559 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(559:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 (hpos : 0 < 560) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 560)) (h69984 : 560 % 69984 ≠ 0) (h8 : 560 % 8 ≠ 0) (h26 : 560 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(560:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_561 (hpos : 0 < 561) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 561)) (h69984 : 561 % 69984 ≠ 0) (h8 : 561 % 8 ≠ 0) (h26 : 561 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(561:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨33, 8, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 (hpos : 0 < 562) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 562)) (h69984 : 562 % 69984 ≠ 0) (h8 : 562 % 8 ≠ 0) (h26 : 562 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(562:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨74, 17, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 (hpos : 0 < 563) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 563)) (h69984 : 563 % 69984 ≠ 0) (h8 : 563 % 8 ≠ 0) (h26 : 563 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(563:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 (hpos : 0 < 564) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 564)) (h69984 : 564 % 69984 ≠ 0) (h8 : 564 % 8 ≠ 0) (h26 : 564 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(564:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1195, 45, 34, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 (hpos : 0 < 565) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 565)) (h69984 : 565 % 69984 ≠ 0) (h8 : 565 % 8 ≠ 0) (h26 : 565 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(565:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨132, 19, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 (hpos : 0 < 566) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 566)) (h69984 : 566 % 69984 ≠ 0) (h8 : 566 % 8 ≠ 0) (h26 : 566 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(566:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 (hpos : 0 < 567) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 567)) (h69984 : 567 % 69984 ≠ 0) (h8 : 567 % 8 ≠ 0) (h26 : 567 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(567:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_568 (hpos : 0 < 568) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 568)) (h69984 : 568 % 69984 ≠ 0) (h8 : 568 % 8 ≠ 0) (h26 : 568 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(568:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_569 (hpos : 0 < 569) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 569)) (h69984 : 569 % 69984 ≠ 0) (h8 : 569 % 8 ≠ 0) (h26 : 569 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(569:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨181, 31, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 (hpos : 0 < 570) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 570)) (h69984 : 570 % 69984 ≠ 0) (h8 : 570 % 8 ≠ 0) (h26 : 570 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(570:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨47, 7, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 (hpos : 0 < 571) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 571)) (h69984 : 571 % 69984 ≠ 0) (h8 : 571 % 8 ≠ 0) (h26 : 571 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(571:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨134, 14, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 (hpos : 0 < 572) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 572)) (h69984 : 572 % 69984 ≠ 0) (h8 : 572 % 8 ≠ 0) (h26 : 572 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(572:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨55, 13, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 (hpos : 0 < 573) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 573)) (h69984 : 573 % 69984 ≠ 0) (h8 : 573 % 8 ≠ 0) (h26 : 573 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(573:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 (hpos : 0 < 574) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 574)) (h69984 : 574 % 69984 ≠ 0) (h8 : 574 % 8 ≠ 0) (h26 : 574 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(574:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 (hpos : 0 < 575) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 575)) (h69984 : 575 % 69984 ≠ 0) (h8 : 575 % 8 ≠ 0) (h26 : 575 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(575:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨48, 12, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 (hpos : 0 < 576) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 576)) (h69984 : 576 % 69984 ≠ 0) (h8 : 576 % 8 ≠ 0) (h26 : 576 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(576:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_577 (hpos : 0 < 577) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 577)) (h69984 : 577 % 69984 ≠ 0) (h8 : 577 % 8 ≠ 0) (h26 : 577 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(577:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨29, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 (hpos : 0 < 578) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 578)) (h69984 : 578 % 69984 ≠ 0) (h8 : 578 % 8 ≠ 0) (h26 : 578 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(578:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨28, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 (hpos : 0 < 579) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 579)) (h69984 : 579 % 69984 ≠ 0) (h8 : 579 % 8 ≠ 0) (h26 : 579 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(579:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨106, 16, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 (hpos : 0 < 580) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 580)) (h69984 : 580 % 69984 ≠ 0) (h8 : 580 % 8 ≠ 0) (h26 : 580 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(580:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 (hpos : 0 < 581) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 581)) (h69984 : 581 % 69984 ≠ 0) (h8 : 581 % 8 ≠ 0) (h26 : 581 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(581:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨283, 43, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 (hpos : 0 < 582) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 582)) (h69984 : 582 % 69984 ≠ 0) (h8 : 582 % 8 ≠ 0) (h26 : 582 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(582:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨25, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 (hpos : 0 < 583) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 583)) (h69984 : 583 % 69984 ≠ 0) (h8 : 583 % 8 ≠ 0) (h26 : 583 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(583:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3028, 26, 55, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 (hpos : 0 < 584) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 584)) (h69984 : 584 % 69984 ≠ 0) (h8 : 584 % 8 ≠ 0) (h26 : 584 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(584:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_585 (hpos : 0 < 585) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 585)) (h69984 : 585 % 69984 ≠ 0) (h8 : 585 % 8 ≠ 0) (h26 : 585 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(585:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨325, 4, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 (hpos : 0 < 586) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 586)) (h69984 : 586 % 69984 ≠ 0) (h8 : 586 % 8 ≠ 0) (h26 : 586 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(586:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨72, 13, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 (hpos : 0 < 587) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 587)) (h69984 : 587 % 69984 ≠ 0) (h8 : 587 % 8 ≠ 0) (h26 : 587 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(587:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 (hpos : 0 < 588) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 588)) (h69984 : 588 % 69984 ≠ 0) (h8 : 588 % 8 ≠ 0) (h26 : 588 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(588:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨27, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 (hpos : 0 < 589) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 589)) (h69984 : 589 % 69984 ≠ 0) (h8 : 589 % 8 ≠ 0) (h26 : 589 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(589:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨44, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 (hpos : 0 < 590) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 590)) (h69984 : 590 % 69984 ≠ 0) (h8 : 590 % 8 ≠ 0) (h26 : 590 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(590:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3883, 67, 62, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 (hpos : 0 < 591) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 591)) (h69984 : 591 % 69984 ≠ 0) (h8 : 591 % 8 ≠ 0) (h26 : 591 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(591:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨61, 9, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 (hpos : 0 < 592) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 592)) (h69984 : 592 % 69984 ≠ 0) (h8 : 592 % 8 ≠ 0) (h26 : 592 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(592:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_593 (hpos : 0 < 593) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 593)) (h69984 : 593 % 69984 ≠ 0) (h8 : 593 % 8 ≠ 0) (h26 : 593 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(593:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_594 (hpos : 0 < 594) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 594)) (h69984 : 594 % 69984 ≠ 0) (h8 : 594 % 8 ≠ 0) (h26 : 594 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(594:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 (hpos : 0 < 595) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 595)) (h69984 : 595 % 69984 ≠ 0) (h8 : 595 % 8 ≠ 0) (h26 : 595 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(595:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨98, 17, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 (hpos : 0 < 596) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 596)) (h69984 : 596 % 69984 ≠ 0) (h8 : 596 % 8 ≠ 0) (h26 : 596 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(596:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 (hpos : 0 < 597) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 597)) (h69984 : 597 % 69984 ≠ 0) (h8 : 597 % 8 ≠ 0) (h26 : 597 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(597:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨25, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 (hpos : 0 < 598) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 598)) (h69984 : 598 % 69984 ≠ 0) (h8 : 598 % 8 ≠ 0) (h26 : 598 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(598:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨362, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 (hpos : 0 < 599) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 599)) (h69984 : 599 % 69984 ≠ 0) (h8 : 599 % 8 ≠ 0) (h26 : 599 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(599:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 (hpos : 0 < 600) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 600)) (h69984 : 600 % 69984 ≠ 0) (h8 : 600 % 8 ≠ 0) (h26 : 600 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(600:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8

private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_451 h0 h1 h2 h3 h4
  · exact exists_452 h0 h1 h2 h3 h4
  · exact exists_453 h0 h1 h2 h3 h4
  · exact exists_454 h0 h1 h2 h3 h4
  · exact exists_455 h0 h1 h2 h3 h4
  · exact exists_456 h0 h1 h2 h3 h4
  · exact exists_457 h0 h1 h2 h3 h4
  · exact exists_458 h0 h1 h2 h3 h4
  · exact exists_459 h0 h1 h2 h3 h4
  · exact exists_460 h0 h1 h2 h3 h4
  · exact exists_461 h0 h1 h2 h3 h4
  · exact exists_462 h0 h1 h2 h3 h4
  · exact exists_463 h0 h1 h2 h3 h4
  · exact exists_464 h0 h1 h2 h3 h4
  · exact exists_465 h0 h1 h2 h3 h4
  · exact exists_466 h0 h1 h2 h3 h4
  · exact exists_467 h0 h1 h2 h3 h4
  · exact exists_468 h0 h1 h2 h3 h4
  · exact exists_469 h0 h1 h2 h3 h4
  · exact exists_470 h0 h1 h2 h3 h4
  · exact exists_471 h0 h1 h2 h3 h4
  · exact exists_472 h0 h1 h2 h3 h4
  · exact exists_473 h0 h1 h2 h3 h4
  · exact exists_474 h0 h1 h2 h3 h4
  · exact exists_475 h0 h1 h2 h3 h4
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_476 h0 h1 h2 h3 h4
  · exact exists_477 h0 h1 h2 h3 h4
  · exact exists_478 h0 h1 h2 h3 h4
  · exact exists_479 h0 h1 h2 h3 h4
  · exact exists_480 h0 h1 h2 h3 h4
  · exact exists_481 h0 h1 h2 h3 h4
  · exact exists_482 h0 h1 h2 h3 h4
  · exact exists_483 h0 h1 h2 h3 h4
  · exact exists_484 h0 h1 h2 h3 h4
  · exact exists_485 h0 h1 h2 h3 h4
  · exact exists_486 h0 h1 h2 h3 h4
  · exact exists_487 h0 h1 h2 h3 h4
  · exact exists_488 h0 h1 h2 h3 h4
  · exact exists_489 h0 h1 h2 h3 h4
  · exact exists_490 h0 h1 h2 h3 h4
  · exact exists_491 h0 h1 h2 h3 h4
  · exact exists_492 h0 h1 h2 h3 h4
  · exact exists_493 h0 h1 h2 h3 h4
  · exact exists_494 h0 h1 h2 h3 h4
  · exact exists_495 h0 h1 h2 h3 h4
  · exact exists_496 h0 h1 h2 h3 h4
  · exact exists_497 h0 h1 h2 h3 h4
  · exact exists_498 h0 h1 h2 h3 h4
  · exact exists_499 h0 h1 h2 h3 h4
  · exact exists_500 h0 h1 h2 h3 h4
private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_501 h0 h1 h2 h3 h4
  · exact exists_502 h0 h1 h2 h3 h4
  · exact exists_503 h0 h1 h2 h3 h4
  · exact exists_504 h0 h1 h2 h3 h4
  · exact exists_505 h0 h1 h2 h3 h4
  · exact exists_506 h0 h1 h2 h3 h4
  · exact exists_507 h0 h1 h2 h3 h4
  · exact exists_508 h0 h1 h2 h3 h4
  · exact exists_509 h0 h1 h2 h3 h4
  · exact exists_510 h0 h1 h2 h3 h4
  · exact exists_511 h0 h1 h2 h3 h4
  · exact exists_512 h0 h1 h2 h3 h4
  · exact exists_513 h0 h1 h2 h3 h4
  · exact exists_514 h0 h1 h2 h3 h4
  · exact exists_515 h0 h1 h2 h3 h4
  · exact exists_516 h0 h1 h2 h3 h4
  · exact exists_517 h0 h1 h2 h3 h4
  · exact exists_518 h0 h1 h2 h3 h4
  · exact exists_519 h0 h1 h2 h3 h4
  · exact exists_520 h0 h1 h2 h3 h4
  · exact exists_521 h0 h1 h2 h3 h4
  · exact exists_522 h0 h1 h2 h3 h4
  · exact exists_523 h0 h1 h2 h3 h4
  · exact exists_524 h0 h1 h2 h3 h4
  · exact exists_525 h0 h1 h2 h3 h4
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_526 h0 h1 h2 h3 h4
  · exact exists_527 h0 h1 h2 h3 h4
  · exact exists_528 h0 h1 h2 h3 h4
  · exact exists_529 h0 h1 h2 h3 h4
  · exact exists_530 h0 h1 h2 h3 h4
  · exact exists_531 h0 h1 h2 h3 h4
  · exact exists_532 h0 h1 h2 h3 h4
  · exact exists_533 h0 h1 h2 h3 h4
  · exact exists_534 h0 h1 h2 h3 h4
  · exact exists_535 h0 h1 h2 h3 h4
  · exact exists_536 h0 h1 h2 h3 h4
  · exact exists_537 h0 h1 h2 h3 h4
  · exact exists_538 h0 h1 h2 h3 h4
  · exact exists_539 h0 h1 h2 h3 h4
  · exact exists_540 h0 h1 h2 h3 h4
  · exact exists_541 h0 h1 h2 h3 h4
  · exact exists_542 h0 h1 h2 h3 h4
  · exact exists_543 h0 h1 h2 h3 h4
  · exact exists_544 h0 h1 h2 h3 h4
  · exact exists_545 h0 h1 h2 h3 h4
  · exact exists_546 h0 h1 h2 h3 h4
  · exact exists_547 h0 h1 h2 h3 h4
  · exact exists_548 h0 h1 h2 h3 h4
  · exact exists_549 h0 h1 h2 h3 h4
  · exact exists_550 h0 h1 h2 h3 h4
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_551 h0 h1 h2 h3 h4
  · exact exists_552 h0 h1 h2 h3 h4
  · exact exists_553 h0 h1 h2 h3 h4
  · exact exists_554 h0 h1 h2 h3 h4
  · exact exists_555 h0 h1 h2 h3 h4
  · exact exists_556 h0 h1 h2 h3 h4
  · exact exists_557 h0 h1 h2 h3 h4
  · exact exists_558 h0 h1 h2 h3 h4
  · exact exists_559 h0 h1 h2 h3 h4
  · exact exists_560 h0 h1 h2 h3 h4
  · exact exists_561 h0 h1 h2 h3 h4
  · exact exists_562 h0 h1 h2 h3 h4
  · exact exists_563 h0 h1 h2 h3 h4
  · exact exists_564 h0 h1 h2 h3 h4
  · exact exists_565 h0 h1 h2 h3 h4
  · exact exists_566 h0 h1 h2 h3 h4
  · exact exists_567 h0 h1 h2 h3 h4
  · exact exists_568 h0 h1 h2 h3 h4
  · exact exists_569 h0 h1 h2 h3 h4
  · exact exists_570 h0 h1 h2 h3 h4
  · exact exists_571 h0 h1 h2 h3 h4
  · exact exists_572 h0 h1 h2 h3 h4
  · exact exists_573 h0 h1 h2 h3 h4
  · exact exists_574 h0 h1 h2 h3 h4
  · exact exists_575 h0 h1 h2 h3 h4
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_576 h0 h1 h2 h3 h4
  · exact exists_577 h0 h1 h2 h3 h4
  · exact exists_578 h0 h1 h2 h3 h4
  · exact exists_579 h0 h1 h2 h3 h4
  · exact exists_580 h0 h1 h2 h3 h4
  · exact exists_581 h0 h1 h2 h3 h4
  · exact exists_582 h0 h1 h2 h3 h4
  · exact exists_583 h0 h1 h2 h3 h4
  · exact exists_584 h0 h1 h2 h3 h4
  · exact exists_585 h0 h1 h2 h3 h4
  · exact exists_586 h0 h1 h2 h3 h4
  · exact exists_587 h0 h1 h2 h3 h4
  · exact exists_588 h0 h1 h2 h3 h4
  · exact exists_589 h0 h1 h2 h3 h4
  · exact exists_590 h0 h1 h2 h3 h4
  · exact exists_591 h0 h1 h2 h3 h4
  · exact exists_592 h0 h1 h2 h3 h4
  · exact exists_593 h0 h1 h2 h3 h4
  · exact exists_594 h0 h1 h2 h3 h4
  · exact exists_595 h0 h1 h2 h3 h4
  · exact exists_596 h0 h1 h2 h3 h4
  · exact exists_597 h0 h1 h2 h3 h4
  · exact exists_598 h0 h1 h2 h3 h4
  · exact exists_599 h0 h1 h2 h3 h4
  · exact exists_600 h0 h1 h2 h3 h4

private theorem of_range (n : ℕ) (hlo : 451 ≤ n) (hN : n ≤ 600) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  rcases Nat.lt_or_ge n 476 with h476 | h476
  · exact block_451_475 n hlo (Nat.lt_succ_iff.mp h476) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact block_476_500 n h476 (Nat.lt_succ_iff.mp h501) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n h501 (Nat.lt_succ_iff.mp h526) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576) h0 h1 h2 h3 h4
  exact block_576_600 n h576 hN h0 h1 h2 h3 h4

def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 600 → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 8 ≠ 0 → n % 26 ≠ 21 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

def H2 : Prop := ∀ n : ℕ, 600 < n → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 8 ≠ 0 → n % 26 ≠ 21 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2 h3 h4
  have hl : 451 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2 h3 h4

theorem main : H1 → H2 → OMA.R_oeis_a266364_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2 a3 a4
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle a0 a1 a2 a3 a4
  · exact h2 n (by omega) a0 a1 a2 a3 a4

end OMA.R_oeis_a266364_R1_H2_R1_H2_R1_H2_R1_H2_R1
