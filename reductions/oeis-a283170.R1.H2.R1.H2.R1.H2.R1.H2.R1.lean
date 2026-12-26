import OMAReductions.R_oeis_a283170_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a283170.R1.H2.R1.H2.R1.H2.R1 at n = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a283170_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_451 (hc : ¬ (16 ∣ 451)) : ∃ a t b s : ℤ, 10 * (451 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 (hc : ¬ (16 ∣ 452)) : ∃ a t b s : ℤ, 10 * (452 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (0 : ℤ), (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 (hc : ¬ (16 ∣ 453)) : ∃ a t b s : ℤ, 10 * (453 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-8 : ℤ), (-3 : ℤ), (17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 (hc : ¬ (16 ∣ 454)) : ∃ a t b s : ℤ, 10 * (454 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-17 : ℤ), (-5 : ℤ), (35 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 (hc : ¬ (16 ∣ 455)) : ∃ a t b s : ℤ, 10 * (455 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (-3 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 (hc : ¬ (16 ∣ 456)) : ∃ a t b s : ℤ, 10 * (456 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-12 : ℤ), (-4 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 (hc : ¬ (16 ∣ 457)) : ∃ a t b s : ℤ, 10 * (457 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-27 : ℤ), (-6 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 (hc : ¬ (16 ∣ 458)) : ∃ a t b s : ℤ, 10 * (458 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (-2 : ℤ), (12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 (hc : ¬ (16 ∣ 459)) : ∃ a t b s : ℤ, 10 * (459 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-1 : ℤ), (3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 (hc : ¬ (16 ∣ 460)) : ∃ a t b s : ℤ, 10 * (460 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-2 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 (hc : ¬ (16 ∣ 461)) : ∃ a t b s : ℤ, 10 * (461 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-12 : ℤ), (-3 : ℤ), (17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 (hc : ¬ (16 ∣ 462)) : ∃ a t b s : ℤ, 10 * (462 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-37 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 (hc : ¬ (16 ∣ 463)) : ∃ a t b s : ℤ, 10 * (463 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-1 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 (hc : ¬ (16 ∣ 464)) : ∃ a t b s : ℤ, 10 * (464 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_465 (hc : ¬ (16 ∣ 465)) : ∃ a t b s : ℤ, 10 * (465 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-13 : ℤ), (-6 : ℤ), (28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 (hc : ¬ (16 ∣ 466)) : ∃ a t b s : ℤ, 10 * (466 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-2 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 (hc : ¬ (16 ∣ 467)) : ∃ a t b s : ℤ, 10 * (467 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (hc : ¬ (16 ∣ 468)) : ∃ a t b s : ℤ, 10 * (468 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 (hc : ¬ (16 ∣ 469)) : ∃ a t b s : ℤ, 10 * (469 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-47 : ℤ), (-2 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 (hc : ¬ (16 ∣ 470)) : ∃ a t b s : ℤ, 10 * (470 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-47 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 (hc : ¬ (16 ∣ 471)) : ∃ a t b s : ℤ, 10 * (471 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-3 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 (hc : ¬ (16 ∣ 472)) : ∃ a t b s : ℤ, 10 * (472 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-2 : ℤ), (-68 : ℤ), (-2 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 (hc : ¬ (16 ∣ 473)) : ∃ a t b s : ℤ, 10 * (473 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-3 : ℤ), (-6 : ℤ), (-32 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 (hc : ¬ (16 ∣ 474)) : ∃ a t b s : ℤ, 10 * (474 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (-4 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 (hc : ¬ (16 ∣ 475)) : ∃ a t b s : ℤ, 10 * (475 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-2 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 (hc : ¬ (16 ∣ 476)) : ∃ a t b s : ℤ, 10 * (476 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (-2 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 (hc : ¬ (16 ∣ 477)) : ∃ a t b s : ℤ, 10 * (477 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-8 : ℤ), (-3 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 (hc : ¬ (16 ∣ 478)) : ∃ a t b s : ℤ, 10 * (478 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-23 : ℤ), (-5 : ℤ), (35 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 (hc : ¬ (16 ∣ 479)) : ∃ a t b s : ℤ, 10 * (479 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (-3 : ℤ), (17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (hc : ¬ (16 ∣ 480)) : ∃ a t b s : ℤ, 10 * (480 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_481 (hc : ¬ (16 ∣ 481)) : ∃ a t b s : ℤ, 10 * (481 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-8 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 (hc : ¬ (16 ∣ 482)) : ∃ a t b s : ℤ, 10 * (482 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 (hc : ¬ (16 ∣ 483)) : ∃ a t b s : ℤ, 10 * (483 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-3 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 (hc : ¬ (16 ∣ 484)) : ∃ a t b s : ℤ, 10 * (484 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 (hc : ¬ (16 ∣ 485)) : ∃ a t b s : ℤ, 10 * (485 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-12 : ℤ), (-3 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 (hc : ¬ (16 ∣ 486)) : ∃ a t b s : ℤ, 10 * (486 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-7 : ℤ), (-7 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 (hc : ¬ (16 ∣ 487)) : ∃ a t b s : ℤ, 10 * (487 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-1 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (hc : ¬ (16 ∣ 488)) : ∃ a t b s : ℤ, 10 * (488 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-28 : ℤ), (0 : ℤ), (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 (hc : ¬ (16 ∣ 489)) : ∃ a t b s : ℤ, 10 * (489 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-12 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 (hc : ¬ (16 ∣ 490)) : ∃ a t b s : ℤ, 10 * (490 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-4 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 (hc : ¬ (16 ∣ 491)) : ∃ a t b s : ℤ, 10 * (491 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-2 : ℤ), (-3 : ℤ), (27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (hc : ¬ (16 ∣ 492)) : ∃ a t b s : ℤ, 10 * (492 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-2 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 (hc : ¬ (16 ∣ 493)) : ∃ a t b s : ℤ, 10 * (493 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-28 : ℤ), (-1 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 (hc : ¬ (16 ∣ 494)) : ∃ a t b s : ℤ, 10 * (494 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-37 : ℤ), (-3 : ℤ), (-33 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 (hc : ¬ (16 ∣ 495)) : ∃ a t b s : ℤ, 10 * (495 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-2 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 (hc : ¬ (16 ∣ 496)) : ∃ a t b s : ℤ, 10 * (496 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_497 (hc : ¬ (16 ∣ 497)) : ∃ a t b s : ℤ, 10 * (497 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-28 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 (hc : ¬ (16 ∣ 498)) : ∃ a t b s : ℤ, 10 * (498 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-4 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 (hc : ¬ (16 ∣ 499)) : ∃ a t b s : ℤ, 10 * (499 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-43 : ℤ), (-4 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 (hc : ¬ (16 ∣ 500)) : ∃ a t b s : ℤ, 10 * (500 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (-4 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 (hc : ¬ (16 ∣ 501)) : ∃ a t b s : ℤ, 10 * (501 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-8 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 (hc : ¬ (16 ∣ 502)) : ∃ a t b s : ℤ, 10 * (502 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-13 : ℤ), (-7 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 (hc : ¬ (16 ∣ 503)) : ∃ a t b s : ℤ, 10 * (503 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (-3 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (hc : ¬ (16 ∣ 504)) : ∃ a t b s : ℤ, 10 * (504 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-28 : ℤ), (-2 : ℤ), (12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 (hc : ¬ (16 ∣ 505)) : ∃ a t b s : ℤ, 10 * (505 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-12 : ℤ), (-3 : ℤ), (27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 (hc : ¬ (16 ∣ 506)) : ∃ a t b s : ℤ, 10 * (506 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-8 : ℤ), (0 : ℤ), (-30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 (hc : ¬ (16 ∣ 507)) : ∃ a t b s : ℤ, 10 * (507 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 (hc : ¬ (16 ∣ 508)) : ∃ a t b s : ℤ, 10 * (508 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-42 : ℤ), (-4 : ℤ), (-42 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 (hc : ¬ (16 ∣ 509)) : ∃ a t b s : ℤ, 10 * (509 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-12 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (hc : ¬ (16 ∣ 510)) : ∃ a t b s : ℤ, 10 * (510 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-17 : ℤ), (-7 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 (hc : ¬ (16 ∣ 511)) : ∃ a t b s : ℤ, 10 * (511 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-33 : ℤ), (-6 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 (hc : ¬ (16 ∣ 512)) : ∃ a t b s : ℤ, 10 * (512 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_513 (hc : ¬ (16 ∣ 513)) : ∃ a t b s : ℤ, 10 * (513 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-28 : ℤ), (-3 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 (hc : ¬ (16 ∣ 514)) : ∃ a t b s : ℤ, 10 * (514 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-28 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 (hc : ¬ (16 ∣ 515)) : ∃ a t b s : ℤ, 10 * (515 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (-1 : ℤ), (-27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 (hc : ¬ (16 ∣ 516)) : ∃ a t b s : ℤ, 10 * (516 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-4 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 (hc : ¬ (16 ∣ 517)) : ∃ a t b s : ℤ, 10 * (517 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-32 : ℤ), (-1 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 (hc : ¬ (16 ∣ 518)) : ∃ a t b s : ℤ, 10 * (518 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-3 : ℤ), (-57 : ℤ), (-5 : ℤ), (35 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 (hc : ¬ (16 ∣ 519)) : ∃ a t b s : ℤ, 10 * (519 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-3 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 (hc : ¬ (16 ∣ 520)) : ∃ a t b s : ℤ, 10 * (520 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-28 : ℤ), (-4 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 (hc : ¬ (16 ∣ 521)) : ∃ a t b s : ℤ, 10 * (521 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-32 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (hc : ¬ (16 ∣ 522)) : ∃ a t b s : ℤ, 10 * (522 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-28 : ℤ), (-2 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 (hc : ¬ (16 ∣ 523)) : ∃ a t b s : ℤ, 10 * (523 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (hc : ¬ (16 ∣ 524)) : ∃ a t b s : ℤ, 10 * (524 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-58 : ℤ), (-4 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 (hc : ¬ (16 ∣ 525)) : ∃ a t b s : ℤ, 10 * (525 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-32 : ℤ), (-3 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 (hc : ¬ (16 ∣ 526)) : ∃ a t b s : ℤ, 10 * (526 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-17 : ℤ), (-7 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 (hc : ¬ (16 ∣ 527)) : ∃ a t b s : ℤ, 10 * (527 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 (hc : ¬ (16 ∣ 528)) : ∃ a t b s : ℤ, 10 * (528 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_529 (hc : ¬ (16 ∣ 529)) : ∃ a t b s : ℤ, 10 * (529 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-43 : ℤ), (-4 : ℤ), (28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 (hc : ¬ (16 ∣ 530)) : ∃ a t b s : ℤ, 10 * (530 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-53 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 (hc : ¬ (16 ∣ 531)) : ∃ a t b s : ℤ, 10 * (531 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-1 : ℤ), (-27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 (hc : ¬ (16 ∣ 532)) : ∃ a t b s : ℤ, 10 * (532 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-4 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 (hc : ¬ (16 ∣ 533)) : ∃ a t b s : ℤ, 10 * (533 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-8 : ℤ), (-3 : ℤ), (-33 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 (hc : ¬ (16 ∣ 534)) : ∃ a t b s : ℤ, 10 * (534 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-23 : ℤ), (-7 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 (hc : ¬ (16 ∣ 535)) : ∃ a t b s : ℤ, 10 * (535 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-2 : ℤ), (-5 : ℤ), (25 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 (hc : ¬ (16 ∣ 536)) : ∃ a t b s : ℤ, 10 * (536 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-52 : ℤ), (-6 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 (hc : ¬ (16 ∣ 537)) : ∃ a t b s : ℤ, 10 * (537 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-32 : ℤ), (-3 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 (hc : ¬ (16 ∣ 538)) : ∃ a t b s : ℤ, 10 * (538 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-32 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 (hc : ¬ (16 ∣ 539)) : ∃ a t b s : ℤ, 10 * (539 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-3 : ℤ), (27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 (hc : ¬ (16 ∣ 540)) : ∃ a t b s : ℤ, 10 * (540 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-2 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 (hc : ¬ (16 ∣ 541)) : ∃ a t b s : ℤ, 10 * (541 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-8 : ℤ), (-5 : ℤ), (25 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (hc : ¬ (16 ∣ 542)) : ∃ a t b s : ℤ, 10 * (542 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-47 : ℤ), (-3 : ℤ), (27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 (hc : ¬ (16 ∣ 543)) : ∃ a t b s : ℤ, 10 * (543 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 (hc : ¬ (16 ∣ 544)) : ∃ a t b s : ℤ, 10 * (544 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_545 (hc : ¬ (16 ∣ 545)) : ∃ a t b s : ℤ, 10 * (545 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-27 : ℤ), (-6 : ℤ), (-32 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 (hc : ¬ (16 ∣ 546)) : ∃ a t b s : ℤ, 10 * (546 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-8 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 (hc : ¬ (16 ∣ 547)) : ∃ a t b s : ℤ, 10 * (547 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-2 : ℤ), (-1 : ℤ), (-37 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (hc : ¬ (16 ∣ 548)) : ∃ a t b s : ℤ, 10 * (548 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (0 : ℤ), (-30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 (hc : ¬ (16 ∣ 549)) : ∃ a t b s : ℤ, 10 * (549 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-12 : ℤ), (-5 : ℤ), (25 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 (hc : ¬ (16 ∣ 550)) : ∃ a t b s : ℤ, 10 * (550 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-23 : ℤ), (-7 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 (hc : ¬ (16 ∣ 551)) : ∃ a t b s : ℤ, 10 * (551 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-7 : ℤ), (-6 : ℤ), (-42 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 (hc : ¬ (16 ∣ 552)) : ∃ a t b s : ℤ, 10 * (552 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-8 : ℤ), (-6 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 (hc : ¬ (16 ∣ 553)) : ∃ a t b s : ℤ, 10 * (553 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-28 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 (hc : ¬ (16 ∣ 554)) : ∃ a t b s : ℤ, 10 * (554 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-12 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 (hc : ¬ (16 ∣ 555)) : ∃ a t b s : ℤ, 10 * (555 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-38 : ℤ), (-1 : ℤ), (3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 (hc : ¬ (16 ∣ 556)) : ∃ a t b s : ℤ, 10 * (556 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-38 : ℤ), (-2 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 (hc : ¬ (16 ∣ 557)) : ∃ a t b s : ℤ, 10 * (557 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-33 : ℤ), (-6 : ℤ), (28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 (hc : ¬ (16 ∣ 558)) : ∃ a t b s : ℤ, 10 * (558 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-27 : ℤ), (-7 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 (hc : ¬ (16 ∣ 559)) : ∃ a t b s : ℤ, 10 * (559 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (-3 : ℤ), (-33 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 (hc : ¬ (16 ∣ 560)) : ∃ a t b s : ℤ, 10 * (560 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_561 (hc : ¬ (16 ∣ 561)) : ∃ a t b s : ℤ, 10 * (561 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-28 : ℤ), (-1 : ℤ), (-27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 (hc : ¬ (16 ∣ 562)) : ∃ a t b s : ℤ, 10 * (562 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-28 : ℤ), (-4 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 (hc : ¬ (16 ∣ 563)) : ∃ a t b s : ℤ, 10 * (563 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-38 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 (hc : ¬ (16 ∣ 564)) : ∃ a t b s : ℤ, 10 * (564 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-38 : ℤ), (0 : ℤ), (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 (hc : ¬ (16 ∣ 565)) : ∃ a t b s : ℤ, 10 * (565 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-47 : ℤ), (-4 : ℤ), (28 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 (hc : ¬ (16 ∣ 566)) : ∃ a t b s : ℤ, 10 * (566 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-57 : ℤ), (-1 : ℤ), (3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 (hc : ¬ (16 ∣ 567)) : ∃ a t b s : ℤ, 10 * (567 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (-5 : ℤ), (25 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 (hc : ¬ (16 ∣ 568)) : ∃ a t b s : ℤ, 10 * (568 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-12 : ℤ), (-6 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 (hc : ¬ (16 ∣ 569)) : ∃ a t b s : ℤ, 10 * (569 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-28 : ℤ), (-3 : ℤ), (27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 (hc : ¬ (16 ∣ 570)) : ∃ a t b s : ℤ, 10 * (570 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-32 : ℤ), (-4 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 (hc : ¬ (16 ∣ 571)) : ∃ a t b s : ℤ, 10 * (571 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-43 : ℤ), (-2 : ℤ), (-38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 (hc : ¬ (16 ∣ 572)) : ∃ a t b s : ℤ, 10 * (572 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 (hc : ¬ (16 ∣ 573)) : ∃ a t b s : ℤ, 10 * (573 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-28 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 (hc : ¬ (16 ∣ 574)) : ∃ a t b s : ℤ, 10 * (574 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-57 : ℤ), (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 (hc : ¬ (16 ∣ 575)) : ∃ a t b s : ℤ, 10 * (575 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-3 : ℤ), (-33 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 (hc : ¬ (16 ∣ 576)) : ∃ a t b s : ℤ, 10 * (576 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_577 (hc : ¬ (16 ∣ 577)) : ∃ a t b s : ℤ, 10 * (577 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-32 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 (hc : ¬ (16 ∣ 578)) : ∃ a t b s : ℤ, 10 * (578 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (-6 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 (hc : ¬ (16 ∣ 579)) : ∃ a t b s : ℤ, 10 * (579 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-38 : ℤ), (-3 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 (hc : ¬ (16 ∣ 580)) : ∃ a t b s : ℤ, 10 * (580 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-38 : ℤ), (-4 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 (hc : ¬ (16 ∣ 581)) : ∃ a t b s : ℤ, 10 * (581 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-33 : ℤ), (-6 : ℤ), (-32 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 (hc : ¬ (16 ∣ 582)) : ∃ a t b s : ℤ, 10 * (582 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-27 : ℤ), (-7 : ℤ), (17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 (hc : ¬ (16 ∣ 583)) : ∃ a t b s : ℤ, 10 * (583 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-5 : ℤ), (25 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 (hc : ¬ (16 ∣ 584)) : ∃ a t b s : ℤ, 10 * (584 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-12 : ℤ), (0 : ℤ), (-40 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 (hc : ¬ (16 ∣ 585)) : ∃ a t b s : ℤ, 10 * (585 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-32 : ℤ), (-1 : ℤ), (-27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 (hc : ¬ (16 ∣ 586)) : ∃ a t b s : ℤ, 10 * (586 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-18 : ℤ), (-6 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 (hc : ¬ (16 ∣ 587)) : ∃ a t b s : ℤ, 10 * (587 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-42 : ℤ), (-1 : ℤ), (3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 (hc : ¬ (16 ∣ 588)) : ∃ a t b s : ℤ, 10 * (588 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-6 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 (hc : ¬ (16 ∣ 589)) : ∃ a t b s : ℤ, 10 * (589 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-47 : ℤ), (-4 : ℤ), (-32 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 (hc : ¬ (16 ∣ 590)) : ∃ a t b s : ℤ, 10 * (590 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-33 : ℤ), (-7 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 (hc : ¬ (16 ∣ 591)) : ∃ a t b s : ℤ, 10 * (591 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-38 : ℤ), (-3 : ℤ), (17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 (hc : ¬ (16 ∣ 592)) : ∃ a t b s : ℤ, 10 * (592 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  absurd hc (by decide)
private theorem exists_593 (hc : ¬ (16 ∣ 593)) : ∃ a t b s : ℤ, 10 * (593 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-32 : ℤ), (-3 : ℤ), (27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 (hc : ¬ (16 ∣ 594)) : ∃ a t b s : ℤ, 10 * (594 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-22 : ℤ), (-6 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 (hc : ¬ (16 ∣ 595)) : ∃ a t b s : ℤ, 10 * (595 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-2 : ℤ), (-5 : ℤ), (35 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 (hc : ¬ (16 ∣ 596)) : ∃ a t b s : ℤ, 10 * (596 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-42 : ℤ), (0 : ℤ), (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 (hc : ¬ (16 ∣ 597)) : ∃ a t b s : ℤ, 10 * (597 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-32 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 (hc : ¬ (16 ∣ 598)) : ∃ a t b s : ℤ, 10 * (598 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-7 : ℤ), (-47 : ℤ), (-1 : ℤ), (-37 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 (hc : ¬ (16 ∣ 599)) : ∃ a t b s : ℤ, 10 * (599 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-8 : ℤ), (-42 : ℤ), (-3 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 (hc : ¬ (16 ∣ 600)) : ∃ a t b s : ℤ, 10 * (600 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 :=
  ⟨(-6 : ℤ), (-68 : ℤ), (-2 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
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
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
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
private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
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
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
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
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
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
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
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

private theorem of_range (n : ℕ) (hlo : 451 ≤ n) (hN : n ≤ 600) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2 := by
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

def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 600 → ¬ (16 ∣ n) → ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2

def H2 : Prop := ∀ n : ℕ, 600 < n → ¬ (16 ∣ n) → ∃ a t b s : ℤ, 10 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 10 ∣ a^4+t^2 ∧ 10 ∣ 3*b^2-s ∧ s ≤ 3*b^2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 451 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a283170_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a283170_R1_H2_R1_H2_R1_H2_R1_H2_R1
