import OMAReductions.R_oeis_a283617_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a283617.R1.H4.R1.H2.R1.H2.R1 at n = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a283617_R1_H4_R1_H2_R1_H2_R1_H2_R1

private theorem exists_451 (hc : 451%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=451) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=451) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=451 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_452 (hc : 452%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=452) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=452) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=452 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_453 (hc : 453%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=453) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=453) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=453 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_454 (hc : 454%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=454) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=454) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=454 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_455 (hc : 455%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=455) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=455) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=455 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_456 (hc : 456%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=456) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=456) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=456 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_457 (hc : 457%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=457) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=457) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=457 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_458 (hc : 458%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=458) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=458) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=458 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_459 (hc : 459%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=459) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=459) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=459 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_460 (hc : 460%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=460) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=460) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=460 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_461 (hc : 461%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=461) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=461) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=461 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_462 (hc : 462%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=462) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=462) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=462 ∧ x^3+19*y^3+19*z^3=s^3 :=
  ⟨(-17 : ℤ), (-13 : ℤ), 0, 2, (-36 : ℤ), by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 (hc : 463%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=463) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=463) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=463 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_464 (hc : 464%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=464) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=464) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=464 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_465 (hc : 465%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=465) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=465) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=465 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_466 (hc : 466%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=466) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=466) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=466 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_467 (hc : 467%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=467) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=467) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=467 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_468 (hc : 468%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=468) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=468) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=468 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_469 (hc : 469%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=469) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=469) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=469 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_470 (hc : 470%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=470) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=470) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=470 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_471 (hc : 471%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=471) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=471) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=471 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_472 (hc : 472%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=472) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=472) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=472 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_473 (hc : 473%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=473) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=473) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=473 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_474 (hc : 474%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=474) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=474) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=474 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_475 (hc : 475%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=475) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=475) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=475 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_476 (hc : 476%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=476) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=476) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=476 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_477 (hc : 477%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=477) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=477) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=477 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_478 (hc : 478%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=478) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=478) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=478 ∧ x^3+19*y^3+19*z^3=s^3 :=
  ⟨(-17 : ℤ), (-8 : ℤ), 11, 2, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 (hc : 479%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=479) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=479) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=479 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_480 (hc : 480%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=480) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=480) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=480 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_481 (hc : 481%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=481) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=481) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=481 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_482 (hc : 482%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=482) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=482) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=482 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_483 (hc : 483%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=483) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=483) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=483 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_484 (hc : 484%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=484) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=484) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=484 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_485 (hc : 485%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=485) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=485) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=485 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_486 (hc : 486%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=486) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=486) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=486 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_487 (hc : 487%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=487) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=487) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=487 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_488 (hc : 488%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=488) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=488) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=488 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_489 (hc : 489%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=489) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=489) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=489 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_490 (hc : 490%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=490) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=490) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=490 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_491 (hc : 491%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=491) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=491) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=491 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_492 (hc : 492%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=492) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=492) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=492 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_493 (hc : 493%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=493) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=493) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=493 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_494 (hc : 494%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=494) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=494) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=494 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨1, 22, by norm_num, by norm_num⟩ h10
private theorem exists_495 (hc : 495%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=495) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=495) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=495 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_496 (hc : 496%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=496) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=496) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=496 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_497 (hc : 497%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=497) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=497) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=497 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_498 (hc : 498%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=498) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=498) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=498 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_499 (hc : 499%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=499) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=499) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=499 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_500 (hc : 500%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=500) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=500) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=500 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_501 (hc : 501%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=501) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=501) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=501 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_502 (hc : 502%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=502) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=502) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=502 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_503 (hc : 503%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=503) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=503) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=503 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_504 (hc : 504%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=504) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=504) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=504 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_505 (hc : 505%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=505) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=505) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=505 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_506 (hc : 506%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=506) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=506) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=506 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_507 (hc : 507%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=507) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=507) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=507 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_508 (hc : 508%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=508) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=508) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=508 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_509 (hc : 509%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=509) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=509) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=509 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_510 (hc : 510%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=510) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=510) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=510 ∧ x^3+19*y^3+19*z^3=s^3 :=
  ⟨(-5 : ℤ), (-16 : ℤ), 15, 2, (-24 : ℤ), by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 (hc : 511%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=511) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=511) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=511 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_512 (hc : 512%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=512) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=512) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=512 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_513 (hc : 513%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=513) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=513) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=513 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_514 (hc : 514%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=514) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=514) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=514 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_515 (hc : 515%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=515) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=515) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=515 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_516 (hc : 516%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=516) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=516) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=516 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_517 (hc : 517%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=517) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=517) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=517 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_518 (hc : 518%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=518) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=518) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=518 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_519 (hc : 519%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=519) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=519) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=519 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_520 (hc : 520%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=520) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=520) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=520 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_521 (hc : 521%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=521) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=521) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=521 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_522 (hc : 522%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=522) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=522) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=522 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_523 (hc : 523%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=523) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=523) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=523 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_524 (hc : 524%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=524) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=524) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=524 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_525 (hc : 525%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=525) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=525) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=525 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_526 (hc : 526%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=526) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=526) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=526 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨9, 11, by norm_num, by norm_num⟩ h5
private theorem exists_527 (hc : 527%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=527) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=527) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=527 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_528 (hc : 528%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=528) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=528) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=528 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_529 (hc : 529%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=529) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=529) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=529 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_530 (hc : 530%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=530) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=530) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=530 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_531 (hc : 531%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=531) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=531) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=531 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_532 (hc : 532%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=532) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=532) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=532 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_533 (hc : 533%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=533) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=533) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=533 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_534 (hc : 534%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=534) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=534) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=534 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_535 (hc : 535%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=535) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=535) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=535 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_536 (hc : 536%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=536) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=536) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=536 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_537 (hc : 537%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=537) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=537) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=537 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_538 (hc : 538%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=538) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=538) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=538 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_539 (hc : 539%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=539) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=539) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=539 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_540 (hc : 540%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=540) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=540) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=540 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_541 (hc : 541%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=541) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=541) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=541 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_542 (hc : 542%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=542) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=542) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=542 ∧ x^3+19*y^3+19*z^3=s^3 :=
  ⟨(-5 : ℤ), (-16 : ℤ), 15, 6, (-24 : ℤ), by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 (hc : 543%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=543) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=543) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=543 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_544 (hc : 544%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=544) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=544) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=544 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_545 (hc : 545%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=545) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=545) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=545 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_546 (hc : 546%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=546) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=546) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=546 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_547 (hc : 547%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=547) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=547) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=547 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_548 (hc : 548%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=548) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=548) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=548 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_549 (hc : 549%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=549) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=549) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=549 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_550 (hc : 550%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=550) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=550) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=550 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_551 (hc : 551%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=551) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=551) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=551 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_552 (hc : 552%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=552) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=552) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=552 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_553 (hc : 553%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=553) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=553) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=553 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_554 (hc : 554%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=554) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=554) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=554 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_555 (hc : 555%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=555) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=555) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=555 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_556 (hc : 556%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=556) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=556) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=556 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_557 (hc : 557%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=557) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=557) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=557 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_558 (hc : 558%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=558) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=558) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=558 ∧ x^3+19*y^3+19*z^3=s^3 :=
  ⟨(-9 : ℤ), (-10 : ℤ), 19, 4, 48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 (hc : 559%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=559) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=559) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=559 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_560 (hc : 560%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=560) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=560) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=560 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_561 (hc : 561%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=561) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=561) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=561 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_562 (hc : 562%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=562) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=562) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=562 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_563 (hc : 563%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=563) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=563) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=563 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_564 (hc : 564%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=564) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=564) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=564 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_565 (hc : 565%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=565) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=565) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=565 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_566 (hc : 566%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=566) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=566) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=566 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_567 (hc : 567%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=567) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=567) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=567 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_568 (hc : 568%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=568) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=568) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=568 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_569 (hc : 569%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=569) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=569) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=569 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_570 (hc : 570%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=570) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=570) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=570 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_571 (hc : 571%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=571) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=571) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=571 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_572 (hc : 572%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=572) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=572) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=572 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_573 (hc : 573%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=573) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=573) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=573 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_574 (hc : 574%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=574) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=574) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=574 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨3, 23, by norm_num, by norm_num⟩ h5
private theorem exists_575 (hc : 575%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=575) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=575) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=575 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_576 (hc : 576%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=576) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=576) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=576 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_577 (hc : 577%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=577) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=577) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=577 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_578 (hc : 578%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=578) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=578) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=578 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_579 (hc : 579%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=579) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=579) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=579 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_580 (hc : 580%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=580) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=580) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=580 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_581 (hc : 581%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=581) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=581) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=581 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_582 (hc : 582%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=582) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=582) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=582 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_583 (hc : 583%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=583) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=583) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=583 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_584 (hc : 584%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=584) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=584) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=584 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_585 (hc : 585%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=585) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=585) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=585 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_586 (hc : 586%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=586) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=586) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=586 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_587 (hc : 587%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=587) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=587) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=587 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_588 (hc : 588%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=588) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=588) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=588 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_589 (hc : 589%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=589) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=589) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=589 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_590 (hc : 590%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=590) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=590) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=590 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨7, 10, by norm_num, by norm_num⟩ h10
private theorem exists_591 (hc : 591%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=591) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=591) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=591 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_592 (hc : 592%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=592) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=592) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=592 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_593 (hc : 593%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=593) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=593) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=593 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_594 (hc : 594%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=594) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=594) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=594 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_595 (hc : 595%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=595) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=595) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=595 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_596 (hc : 596%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=596) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=596) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=596 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_597 (hc : 597%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=597) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=597) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=597 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_598 (hc : 598%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=598) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=598) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=598 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_599 (hc : 599%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=599) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=599) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=599 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_600 (hc : 600%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=600) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=600) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=600 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)

private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) (h0 : n%16=14) (h1 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h2 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
  interval_cases n
  · exact exists_451 h0 h1 h2
  · exact exists_452 h0 h1 h2
  · exact exists_453 h0 h1 h2
  · exact exists_454 h0 h1 h2
  · exact exists_455 h0 h1 h2
  · exact exists_456 h0 h1 h2
  · exact exists_457 h0 h1 h2
  · exact exists_458 h0 h1 h2
  · exact exists_459 h0 h1 h2
  · exact exists_460 h0 h1 h2
  · exact exists_461 h0 h1 h2
  · exact exists_462 h0 h1 h2
  · exact exists_463 h0 h1 h2
  · exact exists_464 h0 h1 h2
  · exact exists_465 h0 h1 h2
  · exact exists_466 h0 h1 h2
  · exact exists_467 h0 h1 h2
  · exact exists_468 h0 h1 h2
  · exact exists_469 h0 h1 h2
  · exact exists_470 h0 h1 h2
  · exact exists_471 h0 h1 h2
  · exact exists_472 h0 h1 h2
  · exact exists_473 h0 h1 h2
  · exact exists_474 h0 h1 h2
  · exact exists_475 h0 h1 h2
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) (h0 : n%16=14) (h1 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h2 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
  interval_cases n
  · exact exists_476 h0 h1 h2
  · exact exists_477 h0 h1 h2
  · exact exists_478 h0 h1 h2
  · exact exists_479 h0 h1 h2
  · exact exists_480 h0 h1 h2
  · exact exists_481 h0 h1 h2
  · exact exists_482 h0 h1 h2
  · exact exists_483 h0 h1 h2
  · exact exists_484 h0 h1 h2
  · exact exists_485 h0 h1 h2
  · exact exists_486 h0 h1 h2
  · exact exists_487 h0 h1 h2
  · exact exists_488 h0 h1 h2
  · exact exists_489 h0 h1 h2
  · exact exists_490 h0 h1 h2
  · exact exists_491 h0 h1 h2
  · exact exists_492 h0 h1 h2
  · exact exists_493 h0 h1 h2
  · exact exists_494 h0 h1 h2
  · exact exists_495 h0 h1 h2
  · exact exists_496 h0 h1 h2
  · exact exists_497 h0 h1 h2
  · exact exists_498 h0 h1 h2
  · exact exists_499 h0 h1 h2
  · exact exists_500 h0 h1 h2
private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : n%16=14) (h1 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h2 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
  interval_cases n
  · exact exists_501 h0 h1 h2
  · exact exists_502 h0 h1 h2
  · exact exists_503 h0 h1 h2
  · exact exists_504 h0 h1 h2
  · exact exists_505 h0 h1 h2
  · exact exists_506 h0 h1 h2
  · exact exists_507 h0 h1 h2
  · exact exists_508 h0 h1 h2
  · exact exists_509 h0 h1 h2
  · exact exists_510 h0 h1 h2
  · exact exists_511 h0 h1 h2
  · exact exists_512 h0 h1 h2
  · exact exists_513 h0 h1 h2
  · exact exists_514 h0 h1 h2
  · exact exists_515 h0 h1 h2
  · exact exists_516 h0 h1 h2
  · exact exists_517 h0 h1 h2
  · exact exists_518 h0 h1 h2
  · exact exists_519 h0 h1 h2
  · exact exists_520 h0 h1 h2
  · exact exists_521 h0 h1 h2
  · exact exists_522 h0 h1 h2
  · exact exists_523 h0 h1 h2
  · exact exists_524 h0 h1 h2
  · exact exists_525 h0 h1 h2
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : n%16=14) (h1 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h2 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
  interval_cases n
  · exact exists_526 h0 h1 h2
  · exact exists_527 h0 h1 h2
  · exact exists_528 h0 h1 h2
  · exact exists_529 h0 h1 h2
  · exact exists_530 h0 h1 h2
  · exact exists_531 h0 h1 h2
  · exact exists_532 h0 h1 h2
  · exact exists_533 h0 h1 h2
  · exact exists_534 h0 h1 h2
  · exact exists_535 h0 h1 h2
  · exact exists_536 h0 h1 h2
  · exact exists_537 h0 h1 h2
  · exact exists_538 h0 h1 h2
  · exact exists_539 h0 h1 h2
  · exact exists_540 h0 h1 h2
  · exact exists_541 h0 h1 h2
  · exact exists_542 h0 h1 h2
  · exact exists_543 h0 h1 h2
  · exact exists_544 h0 h1 h2
  · exact exists_545 h0 h1 h2
  · exact exists_546 h0 h1 h2
  · exact exists_547 h0 h1 h2
  · exact exists_548 h0 h1 h2
  · exact exists_549 h0 h1 h2
  · exact exists_550 h0 h1 h2
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : n%16=14) (h1 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h2 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
  interval_cases n
  · exact exists_551 h0 h1 h2
  · exact exists_552 h0 h1 h2
  · exact exists_553 h0 h1 h2
  · exact exists_554 h0 h1 h2
  · exact exists_555 h0 h1 h2
  · exact exists_556 h0 h1 h2
  · exact exists_557 h0 h1 h2
  · exact exists_558 h0 h1 h2
  · exact exists_559 h0 h1 h2
  · exact exists_560 h0 h1 h2
  · exact exists_561 h0 h1 h2
  · exact exists_562 h0 h1 h2
  · exact exists_563 h0 h1 h2
  · exact exists_564 h0 h1 h2
  · exact exists_565 h0 h1 h2
  · exact exists_566 h0 h1 h2
  · exact exists_567 h0 h1 h2
  · exact exists_568 h0 h1 h2
  · exact exists_569 h0 h1 h2
  · exact exists_570 h0 h1 h2
  · exact exists_571 h0 h1 h2
  · exact exists_572 h0 h1 h2
  · exact exists_573 h0 h1 h2
  · exact exists_574 h0 h1 h2
  · exact exists_575 h0 h1 h2
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : n%16=14) (h1 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h2 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
  interval_cases n
  · exact exists_576 h0 h1 h2
  · exact exists_577 h0 h1 h2
  · exact exists_578 h0 h1 h2
  · exact exists_579 h0 h1 h2
  · exact exists_580 h0 h1 h2
  · exact exists_581 h0 h1 h2
  · exact exists_582 h0 h1 h2
  · exact exists_583 h0 h1 h2
  · exact exists_584 h0 h1 h2
  · exact exists_585 h0 h1 h2
  · exact exists_586 h0 h1 h2
  · exact exists_587 h0 h1 h2
  · exact exists_588 h0 h1 h2
  · exact exists_589 h0 h1 h2
  · exact exists_590 h0 h1 h2
  · exact exists_591 h0 h1 h2
  · exact exists_592 h0 h1 h2
  · exact exists_593 h0 h1 h2
  · exact exists_594 h0 h1 h2
  · exact exists_595 h0 h1 h2
  · exact exists_596 h0 h1 h2
  · exact exists_597 h0 h1 h2
  · exact exists_598 h0 h1 h2
  · exact exists_599 h0 h1 h2
  · exact exists_600 h0 h1 h2

private theorem of_range (n : ℕ) (hlo : 451 ≤ n) (hN : n ≤ 600) (h0 : n%16=14) (h1 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h2 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
  rcases Nat.lt_or_ge n 476 with h476 | h476
  · exact block_451_475 n hlo (Nat.lt_succ_iff.mp h476) h0 h1 h2
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact block_476_500 n h476 (Nat.lt_succ_iff.mp h501) h0 h1 h2
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n h501 (Nat.lt_succ_iff.mp h526) h0 h1 h2
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551) h0 h1 h2
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576) h0 h1 h2
  exact block_576_600 n h576 hN h0 h1 h2

def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 600 → n%16=14 → (¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) → (¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) → ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3

def H2 : Prop := ∀ n : ℕ, 600 < n → n%16=14 → (¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) → (¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) → ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  have hl : 451 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a283617_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle a0 a1 a2
  · exact h2 n (by omega) a0 a1 a2

end OMA.R_oeis_a283617_R1_H4_R1_H2_R1_H2_R1_H2_R1
