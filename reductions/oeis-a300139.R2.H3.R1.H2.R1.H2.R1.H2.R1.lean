import OMAReductions.R_oeis_a300139_R2_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a300139.R2.H3.R1.H2.R1.H2.R1 at n = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a300139_R2_H3_R1_H2_R1_H2_R1_H2_R1

private theorem exists_451 (hc : ¬ (16 ∣ 451)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=451 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 7, 20, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_452 (hc : ¬ (16 ∣ 452)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=452 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 14, 16, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_453 (hc : ¬ (16 ∣ 453)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=453 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 12, 17, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_454 (hc : ¬ (16 ∣ 454)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=454 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 14, 16, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_455 (hc : ¬ (16 ∣ 455)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=455 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 2, 21, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_456 (hc : ¬ (16 ∣ 456)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=456 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 6, 20, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_457 (hc : ¬ (16 ∣ 457)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=457 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 4, 21, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_458 (hc : ¬ (16 ∣ 458)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=458 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 13, 17, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_459 (hc : ¬ (16 ∣ 459)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=459 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 4, 21, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_460 (hc : ¬ (16 ∣ 460)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=460 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 13, 17, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_461 (hc : ¬ (16 ∣ 461)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=461 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 10, 19, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_462 (hc : ¬ (16 ∣ 462)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=462 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 1, 21, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_463 (hc : ¬ (16 ∣ 463)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=463 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 10, 19, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_464 (hc : ¬ (16 ∣ 464)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=464 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_465 (hc : ¬ (16 ∣ 465)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=465 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 2, 21, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_466 (hc : ¬ (16 ∣ 466)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=466 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 5, 21, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_467 (hc : ¬ (16 ∣ 467)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=467 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 4, 21, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_468 (hc : ¬ (16 ∣ 468)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=468 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 12, 18, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_469 (hc : ¬ (16 ∣ 469)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=469 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 7, 20, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_470 (hc : ¬ (16 ∣ 470)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=470 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 12, 18, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_471 (hc : ¬ (16 ∣ 471)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=471 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 10, 19, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_472 (hc : ¬ (16 ∣ 472)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=472 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 14, 16, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_473 (hc : ¬ (16 ∣ 473)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=473 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨4, 4, 0, 21, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_474 (hc : ¬ (16 ∣ 474)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=474 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 8, 20, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_475 (hc : ¬ (16 ∣ 475)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=475 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨5, 7, 1, 20, by norm_num, ⟨2, by norm_num⟩, Or.inl ⟨5, by norm_num⟩⟩
private theorem exists_476 (hc : ¬ (16 ∣ 476)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=476 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 5, 21, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_477 (hc : ¬ (16 ∣ 477)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=477 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 6, 21, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_478 (hc : ¬ (16 ∣ 478)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=478 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 13, 17, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_479 (hc : ¬ (16 ∣ 479)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=479 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 6, 21, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_480 (hc : ¬ (16 ∣ 480)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=480 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_481 (hc : ¬ (16 ∣ 481)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=481 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 9, 20, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_482 (hc : ¬ (16 ∣ 482)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=482 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 11, 19, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_483 (hc : ¬ (16 ∣ 483)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=483 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 9, 20, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_484 (hc : ¬ (16 ∣ 484)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=484 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 0, 22, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_485 (hc : ¬ (16 ∣ 485)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=485 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 1, 22, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_486 (hc : ¬ (16 ∣ 486)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=486 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 0, 22, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_487 (hc : ¬ (16 ∣ 487)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=487 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 1, 22, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_488 (hc : ¬ (16 ∣ 488)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=488 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 2, 22, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_489 (hc : ¬ (16 ∣ 489)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=489 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨4, 4, 4, 21, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_490 (hc : ¬ (16 ∣ 490)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=490 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 7, 21, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_491 (hc : ¬ (16 ∣ 491)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=491 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 9, 20, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_492 (hc : ¬ (16 ∣ 492)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=492 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 7, 21, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_493 (hc : ¬ (16 ∣ 493)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=493 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 3, 22, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_494 (hc : ¬ (16 ∣ 494)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=494 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 0, 22, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_495 (hc : ¬ (16 ∣ 495)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=495 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 3, 22, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_496 (hc : ¬ (16 ∣ 496)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=496 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_497 (hc : ¬ (16 ∣ 497)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=497 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 6, 21, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_498 (hc : ¬ (16 ∣ 498)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=498 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 2, 22, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_499 (hc : ¬ (16 ∣ 499)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=499 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 9, 3, 20, by norm_num, ⟨0, by norm_num⟩, Or.inr ⟨3, by norm_num⟩⟩
private theorem exists_500 (hc : ¬ (16 ∣ 500)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=500 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 4, 22, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_501 (hc : ¬ (16 ∣ 501)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=501 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 9, 20, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_502 (hc : ¬ (16 ∣ 502)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=502 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 4, 22, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_503 (hc : ¬ (16 ∣ 503)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=503 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 3, 22, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_504 (hc : ¬ (16 ∣ 504)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=504 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 0, 22, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_505 (hc : ¬ (16 ∣ 505)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=505 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 8, 21, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_506 (hc : ¬ (16 ∣ 506)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=506 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 9, 4, 20, by norm_num, ⟨0, by norm_num⟩, Or.inr ⟨3, by norm_num⟩⟩
private theorem exists_507 (hc : ¬ (16 ∣ 507)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=507 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 8, 21, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_508 (hc : ¬ (16 ∣ 508)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=508 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 2, 22, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_509 (hc : ¬ (16 ∣ 509)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=509 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 5, 22, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_510 (hc : ¬ (16 ∣ 510)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=510 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 7, 21, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_511 (hc : ¬ (16 ∣ 511)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=511 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 5, 22, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_512 (hc : ¬ (16 ∣ 512)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=512 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_513 (hc : ¬ (16 ∣ 513)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=513 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 3, 22, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_514 (hc : ¬ (16 ∣ 514)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=514 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 15, 17, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_515 (hc : ¬ (16 ∣ 515)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=515 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 8, 21, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_516 (hc : ¬ (16 ∣ 516)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=516 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 15, 17, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_517 (hc : ¬ (16 ∣ 517)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=517 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨4, 4, 1, 22, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_518 (hc : ¬ (16 ∣ 518)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=518 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨5, 13, 0, 18, by norm_num, ⟨1, by norm_num⟩, Or.inl ⟨5, by norm_num⟩⟩
private theorem exists_519 (hc : ¬ (16 ∣ 519)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=519 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 5, 22, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_520 (hc : ¬ (16 ∣ 520)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=520 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 6, 22, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_521 (hc : ¬ (16 ∣ 521)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=521 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 11, 20, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_522 (hc : ¬ (16 ∣ 522)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=522 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 9, 21, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_523 (hc : ¬ (16 ∣ 523)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=523 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 11, 20, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_524 (hc : ¬ (16 ∣ 524)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=524 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 9, 21, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_525 (hc : ¬ (16 ∣ 525)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=525 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 8, 21, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_526 (hc : ¬ (16 ∣ 526)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=526 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 9, 6, 20, by norm_num, ⟨0, by norm_num⟩, Or.inr ⟨3, by norm_num⟩⟩
private theorem exists_527 (hc : ¬ (16 ∣ 527)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=527 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨5, 13, 3, 18, by norm_num, ⟨1, by norm_num⟩, Or.inl ⟨5, by norm_num⟩⟩
private theorem exists_528 (hc : ¬ (16 ∣ 528)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=528 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_529 (hc : ¬ (16 ∣ 529)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=529 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 0, 23, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_530 (hc : ¬ (16 ∣ 530)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=530 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 1, 23, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_531 (hc : ¬ (16 ∣ 531)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=531 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 0, 23, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_532 (hc : ¬ (16 ∣ 532)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=532 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 1, 23, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_533 (hc : ¬ (16 ∣ 533)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=533 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 2, 23, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_534 (hc : ¬ (16 ∣ 534)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=534 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 15, 17, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_535 (hc : ¬ (16 ∣ 535)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=535 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 2, 23, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_536 (hc : ¬ (16 ∣ 536)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=536 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨6, 0, 4, 22, by norm_num, ⟨3, by norm_num⟩, Or.inr ⟨0, by norm_num⟩⟩
private theorem exists_537 (hc : ¬ (16 ∣ 537)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=537 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨4, 4, 8, 21, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_538 (hc : ¬ (16 ∣ 538)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=538 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 3, 23, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_539 (hc : ¬ (16 ∣ 539)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=539 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 0, 23, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_540 (hc : ¬ (16 ∣ 540)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=540 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 3, 23, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_541 (hc : ¬ (16 ∣ 541)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=541 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 10, 21, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_542 (hc : ¬ (16 ∣ 542)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=542 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 9, 21, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_543 (hc : ¬ (16 ∣ 543)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=543 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 10, 21, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_544 (hc : ¬ (16 ∣ 544)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=544 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_545 (hc : ¬ (16 ∣ 545)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=545 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 4, 23, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_546 (hc : ¬ (16 ∣ 546)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=546 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 12, 20, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_547 (hc : ¬ (16 ∣ 547)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=547 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 4, 23, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_548 (hc : ¬ (16 ∣ 548)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=548 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 8, 22, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_549 (hc : ¬ (16 ∣ 549)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=549 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 15, 18, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_550 (hc : ¬ (16 ∣ 550)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=550 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 8, 22, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_551 (hc : ¬ (16 ∣ 551)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=551 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 15, 18, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_552 (hc : ¬ (16 ∣ 552)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=552 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨4, 4, 6, 22, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_553 (hc : ¬ (16 ∣ 553)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=553 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 2, 23, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_554 (hc : ¬ (16 ∣ 554)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=554 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 5, 23, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_555 (hc : ¬ (16 ∣ 555)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=555 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 4, 23, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_556 (hc : ¬ (16 ∣ 556)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=556 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 5, 23, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_557 (hc : ¬ (16 ∣ 557)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=557 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 14, 19, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_558 (hc : ¬ (16 ∣ 558)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=558 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 3, 23, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_559 (hc : ¬ (16 ∣ 559)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=559 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 14, 19, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_560 (hc : ¬ (16 ∣ 560)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=560 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_561 (hc : ¬ (16 ∣ 561)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=561 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 10, 21, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_562 (hc : ¬ (16 ∣ 562)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=562 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 11, 21, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_563 (hc : ¬ (16 ∣ 563)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=563 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨5, 13, 12, 15, by norm_num, ⟨1, by norm_num⟩, Or.inl ⟨5, by norm_num⟩⟩
private theorem exists_564 (hc : ¬ (16 ∣ 564)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=564 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 11, 21, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_565 (hc : ¬ (16 ∣ 565)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=565 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 6, 23, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_566 (hc : ¬ (16 ∣ 566)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=566 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨6, 0, 1, 23, by norm_num, ⟨3, by norm_num⟩, Or.inr ⟨0, by norm_num⟩⟩
private theorem exists_567 (hc : ¬ (16 ∣ 567)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=567 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 6, 23, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_568 (hc : ¬ (16 ∣ 568)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=568 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 8, 22, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_569 (hc : ¬ (16 ∣ 569)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=569 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 13, 20, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_570 (hc : ¬ (16 ∣ 570)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=570 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨4, 4, 3, 23, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_571 (hc : ¬ (16 ∣ 571)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=571 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 13, 20, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_572 (hc : ¬ (16 ∣ 572)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=572 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 11, 21, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_573 (hc : ¬ (16 ∣ 573)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=573 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨4, 4, 10, 21, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_574 (hc : ¬ (16 ∣ 574)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=574 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 5, 23, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_575 (hc : ¬ (16 ∣ 575)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=575 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 6, 23, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_576 (hc : ¬ (16 ∣ 576)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=576 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_577 (hc : ¬ (16 ∣ 577)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=577 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 1, 24, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_578 (hc : ¬ (16 ∣ 578)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=578 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 7, 23, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_579 (hc : ¬ (16 ∣ 579)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=579 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 1, 24, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_580 (hc : ¬ (16 ∣ 580)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=580 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 2, 24, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_581 (hc : ¬ (16 ∣ 581)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=581 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨4, 4, 15, 18, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_582 (hc : ¬ (16 ∣ 582)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=582 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 2, 24, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_583 (hc : ¬ (16 ∣ 583)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=583 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 9, 3, 22, by norm_num, ⟨0, by norm_num⟩, Or.inr ⟨3, by norm_num⟩⟩
private theorem exists_584 (hc : ¬ (16 ∣ 584)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=584 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 10, 22, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_585 (hc : ¬ (16 ∣ 585)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=585 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 3, 24, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_586 (hc : ¬ (16 ∣ 586)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=586 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 15, 19, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_587 (hc : ¬ (16 ∣ 587)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=587 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 3, 24, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_588 (hc : ¬ (16 ∣ 588)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=588 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 15, 19, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_589 (hc : ¬ (16 ∣ 589)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=589 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 13, 20, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_590 (hc : ¬ (16 ∣ 590)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=590 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 2, 24, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_591 (hc : ¬ (16 ∣ 591)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=591 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨5, 13, 6, 19, by norm_num, ⟨1, by norm_num⟩, Or.inl ⟨5, by norm_num⟩⟩
private theorem exists_592 (hc : ¬ (16 ∣ 592)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=592 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_593 (hc : ¬ (16 ∣ 593)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=593 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 8, 23, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_594 (hc : ¬ (16 ∣ 594)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=594 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 4, 24, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_595 (hc : ¬ (16 ∣ 595)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=595 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 8, 23, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_596 (hc : ¬ (16 ∣ 596)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=596 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 14, 20, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_597 (hc : ¬ (16 ∣ 597)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=597 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 1, 24, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_598 (hc : ¬ (16 ∣ 598)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=598 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 14, 20, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_599 (hc : ¬ (16 ∣ 599)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=599 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 9, 5, 22, by norm_num, ⟨0, by norm_num⟩, Or.inr ⟨3, by norm_num⟩⟩
private theorem exists_600 (hc : ¬ (16 ∣ 600)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=600 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 2, 24, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩

private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) (h0 : ¬ (16 ∣ n)) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) := by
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
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) := by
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
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) := by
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
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) := by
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
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) := by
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
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) := by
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
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) := by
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

def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 600 → ¬ (16 ∣ n) → ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y)

def H2 : Prop := ∀ n : ℕ, 600 < n → ¬ (16 ∣ n) → ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 451 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a300139_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a300139_R2_H3_R1_H2_R1_H2_R1_H2_R1
