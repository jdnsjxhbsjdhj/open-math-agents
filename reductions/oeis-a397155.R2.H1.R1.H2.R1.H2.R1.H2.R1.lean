import OMAReductions.R_oeis_a397155_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a397155.R2.H1.R1.H2.R1.H2.R1 at n = 571 (cases in [422, 571]). -/

namespace OMA.R_oeis_a397155_R2_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_422 (ho : Odd 422) (h1 : 1 < 422) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 422 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_423 (ho : Odd 423) (h1 : 1 < 423) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 423 ^ 3 = 2 * q + r :=
  ⟨5, 75686957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 (ho : Odd 424) (h1 : 1 < 424) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 424 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_425 (ho : Odd 425) (h1 : 1 < 425) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 425 ^ 3 = 2 * q + r :=
  ⟨41, 76765543, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 (ho : Odd 426) (h1 : 1 < 426) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 426 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_427 (ho : Odd 427) (h1 : 1 < 427) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 427 ^ 3 = 2 * q + r :=
  ⟨3, 77854477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 (ho : Odd 428) (h1 : 1 < 428) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 428 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_429 (ho : Odd 429) (h1 : 1 < 429) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 429 ^ 3 = 2 * q + r :=
  ⟨5, 78953579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 (ho : Odd 430) (h1 : 1 < 430) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 430 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_431 (ho : Odd 431) (h1 : 1 < 431) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 431 ^ 3 = 2 * q + r :=
  ⟨5, 80062981, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (ho : Odd 432) (h1 : 1 < 432) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 432 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_433 (ho : Odd 433) (h1 : 1 < 433) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 433 ^ 3 = 2 * q + r :=
  ⟨7, 81182723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 (ho : Odd 434) (h1 : 1 < 434) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 434 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_435 (ho : Odd 435) (h1 : 1 < 435) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 435 ^ 3 = 2 * q + r :=
  ⟨13, 82312849, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 (ho : Odd 436) (h1 : 1 < 436) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 436 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_437 (ho : Odd 437) (h1 : 1 < 437) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 437 ^ 3 = 2 * q + r :=
  ⟨2, 83453449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 (ho : Odd 438) (h1 : 1 < 438) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 438 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_439 (ho : Odd 439) (h1 : 1 < 439) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 439 ^ 3 = 2 * q + r :=
  ⟨13, 84604493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 (ho : Odd 440) (h1 : 1 < 440) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 440 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_441 (ho : Odd 441) (h1 : 1 < 441) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 441 ^ 3 = 2 * q + r :=
  ⟨67, 85765987, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 (ho : Odd 442) (h1 : 1 < 442) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 442 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_443 (ho : Odd 443) (h1 : 1 < 443) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 443 ^ 3 = 2 * q + r :=
  ⟨3, 86938301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (ho : Odd 444) (h1 : 1 < 444) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 444 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_445 (ho : Odd 445) (h1 : 1 < 445) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 445 ^ 3 = 2 * q + r :=
  ⟨31, 88121063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 (ho : Odd 446) (h1 : 1 < 446) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 446 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_447 (ho : Odd 447) (h1 : 1 < 447) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 447 ^ 3 = 2 * q + r :=
  ⟨7, 89314609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 (ho : Odd 448) (h1 : 1 < 448) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 448 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_449 (ho : Odd 449) (h1 : 1 < 449) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 449 ^ 3 = 2 * q + r :=
  ⟨89, 90518671, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (ho : Odd 450) (h1 : 1 < 450) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 450 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_451 (ho : Odd 451) (h1 : 1 < 451) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 451 ^ 3 = 2 * q + r :=
  ⟨127, 91733597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 (ho : Odd 452) (h1 : 1 < 452) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 452 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_453 (ho : Odd 453) (h1 : 1 < 453) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 453 ^ 3 = 2 * q + r :=
  ⟨2, 92959673, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 (ho : Odd 454) (h1 : 1 < 454) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 454 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_455 (ho : Odd 455) (h1 : 1 < 455) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 455 ^ 3 = 2 * q + r :=
  ⟨3, 94196369, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 (ho : Odd 456) (h1 : 1 < 456) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 456 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_457 (ho : Odd 457) (h1 : 1 < 457) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 457 ^ 3 = 2 * q + r :=
  ⟨3, 95443987, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 (ho : Odd 458) (h1 : 1 < 458) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 458 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_459 (ho : Odd 459) (h1 : 1 < 459) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 459 ^ 3 = 2 * q + r :=
  ⟨31, 96702517, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 (ho : Odd 460) (h1 : 1 < 460) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 460 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_461 (ho : Odd 461) (h1 : 1 < 461) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 461 ^ 3 = 2 * q + r :=
  ⟨11, 97972159, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 (ho : Odd 462) (h1 : 1 < 462) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 462 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_463 (ho : Odd 463) (h1 : 1 < 463) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 463 ^ 3 = 2 * q + r :=
  ⟨37, 99252773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 (ho : Odd 464) (h1 : 1 < 464) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 464 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_465 (ho : Odd 465) (h1 : 1 < 465) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 465 ^ 3 = 2 * q + r :=
  ⟨7, 100544611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 (ho : Odd 466) (h1 : 1 < 466) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 466 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_467 (ho : Odd 467) (h1 : 1 < 467) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 467 ^ 3 = 2 * q + r :=
  ⟨53, 101847457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (ho : Odd 468) (h1 : 1 < 468) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 468 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_469 (ho : Odd 469) (h1 : 1 < 469) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 469 ^ 3 = 2 * q + r :=
  ⟨43, 103161623, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 (ho : Odd 470) (h1 : 1 < 470) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 470 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_471 (ho : Odd 471) (h1 : 1 < 471) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 471 ^ 3 = 2 * q + r :=
  ⟨17, 104487077, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 (ho : Odd 472) (h1 : 1 < 472) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 472 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_473 (ho : Odd 473) (h1 : 1 < 473) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 473 ^ 3 = 2 * q + r :=
  ⟨5, 105823807, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 (ho : Odd 474) (h1 : 1 < 474) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 474 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_475 (ho : Odd 475) (h1 : 1 < 475) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 475 ^ 3 = 2 * q + r :=
  ⟨7, 107171861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 (ho : Odd 476) (h1 : 1 < 476) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 476 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_477 (ho : Odd 477) (h1 : 1 < 477) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 477 ^ 3 = 2 * q + r :=
  ⟨2, 108531329, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 (ho : Odd 478) (h1 : 1 < 478) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 478 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_479 (ho : Odd 479) (h1 : 1 < 479) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 479 ^ 3 = 2 * q + r :=
  ⟨11, 109902217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (ho : Odd 480) (h1 : 1 < 480) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 480 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_481 (ho : Odd 481) (h1 : 1 < 481) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 481 ^ 3 = 2 * q + r :=
  ⟨7, 111284627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 (ho : Odd 482) (h1 : 1 < 482) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 482 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_483 (ho : Odd 483) (h1 : 1 < 483) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 483 ^ 3 = 2 * q + r :=
  ⟨13, 112678561, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 (ho : Odd 484) (h1 : 1 < 484) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 484 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_485 (ho : Odd 485) (h1 : 1 < 485) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 485 ^ 3 = 2 * q + r :=
  ⟨2, 114084121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 (ho : Odd 486) (h1 : 1 < 486) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 486 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_487 (ho : Odd 487) (h1 : 1 < 487) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 487 ^ 3 = 2 * q + r :=
  ⟨97, 115501109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (ho : Odd 488) (h1 : 1 < 488) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 488 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_489 (ho : Odd 489) (h1 : 1 < 489) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 489 ^ 3 = 2 * q + r :=
  ⟨29, 116930111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 (ho : Odd 490) (h1 : 1 < 490) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 490 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_491 (ho : Odd 491) (h1 : 1 < 491) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 491 ^ 3 = 2 * q + r :=
  ⟨2, 118370767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (ho : Odd 492) (h1 : 1 < 492) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 492 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_493 (ho : Odd 493) (h1 : 1 < 493) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 493 ^ 3 = 2 * q + r :=
  ⟨67, 119823023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 (ho : Odd 494) (h1 : 1 < 494) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 494 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_495 (ho : Odd 495) (h1 : 1 < 495) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 495 ^ 3 = 2 * q + r :=
  ⟨23, 121287329, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 (ho : Odd 496) (h1 : 1 < 496) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 496 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_497 (ho : Odd 497) (h1 : 1 < 497) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 497 ^ 3 = 2 * q + r :=
  ⟨2, 122763469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 (ho : Odd 498) (h1 : 1 < 498) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 498 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_499 (ho : Odd 499) (h1 : 1 < 499) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 499 ^ 3 = 2 * q + r :=
  ⟨3, 124251493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 (ho : Odd 500) (h1 : 1 < 500) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 500 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_501 (ho : Odd 501) (h1 : 1 < 501) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 501 ^ 3 = 2 * q + r :=
  ⟨7, 125751487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 (ho : Odd 502) (h1 : 1 < 502) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 502 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_503 (ho : Odd 503) (h1 : 1 < 503) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 503 ^ 3 = 2 * q + r :=
  ⟨2, 127263523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (ho : Odd 504) (h1 : 1 < 504) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 504 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_505 (ho : Odd 505) (h1 : 1 < 505) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 505 ^ 3 = 2 * q + r :=
  ⟨13, 128787599, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 (ho : Odd 506) (h1 : 1 < 506) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 506 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_507 (ho : Odd 507) (h1 : 1 < 507) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 507 ^ 3 = 2 * q + r :=
  ⟨2, 130323839, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 (ho : Odd 508) (h1 : 1 < 508) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 508 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_509 (ho : Odd 509) (h1 : 1 < 509) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 509 ^ 3 = 2 * q + r :=
  ⟨23, 131872183, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (ho : Odd 510) (h1 : 1 < 510) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 510 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_511 (ho : Odd 511) (h1 : 1 < 511) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 511 ^ 3 = 2 * q + r :=
  ⟨37, 133432757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 (ho : Odd 512) (h1 : 1 < 512) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 512 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_513 (ho : Odd 513) (h1 : 1 < 513) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 513 ^ 3 = 2 * q + r :=
  ⟨7, 135005683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 (ho : Odd 514) (h1 : 1 < 514) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 514 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_515 (ho : Odd 515) (h1 : 1 < 515) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 515 ^ 3 = 2 * q + r :=
  ⟨2, 136590871, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 (ho : Odd 516) (h1 : 1 < 516) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 516 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_517 (ho : Odd 517) (h1 : 1 < 517) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 517 ^ 3 = 2 * q + r :=
  ⟨67, 138188279, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 (ho : Odd 518) (h1 : 1 < 518) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 518 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_519 (ho : Odd 519) (h1 : 1 < 519) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 519 ^ 3 = 2 * q + r :=
  ⟨5, 139798349, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 (ho : Odd 520) (h1 : 1 < 520) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 520 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_521 (ho : Odd 521) (h1 : 1 < 521) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 521 ^ 3 = 2 * q + r :=
  ⟨2, 141420757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (ho : Odd 522) (h1 : 1 < 522) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 522 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_523 (ho : Odd 523) (h1 : 1 < 523) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 523 ^ 3 = 2 * q + r :=
  ⟨37, 143055593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (ho : Odd 524) (h1 : 1 < 524) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 524 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_525 (ho : Odd 525) (h1 : 1 < 525) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 525 ^ 3 = 2 * q + r :=
  ⟨11, 144703103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 (ho : Odd 526) (h1 : 1 < 526) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 526 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_527 (ho : Odd 527) (h1 : 1 < 527) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 527 ^ 3 = 2 * q + r :=
  ⟨2, 146363179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 (ho : Odd 528) (h1 : 1 < 528) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 528 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_529 (ho : Odd 529) (h1 : 1 < 529) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 529 ^ 3 = 2 * q + r :=
  ⟨13, 148035863, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 (ho : Odd 530) (h1 : 1 < 530) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 530 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_531 (ho : Odd 531) (h1 : 1 < 531) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 531 ^ 3 = 2 * q + r :=
  ⟨5, 149721281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 (ho : Odd 532) (h1 : 1 < 532) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 532 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_533 (ho : Odd 533) (h1 : 1 < 533) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 533 ^ 3 = 2 * q + r :=
  ⟨3, 151419431, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 (ho : Odd 534) (h1 : 1 < 534) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 534 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_535 (ho : Odd 535) (h1 : 1 < 535) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 535 ^ 3 = 2 * q + r :=
  ⟨13, 153130349, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 (ho : Odd 536) (h1 : 1 < 536) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 536 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_537 (ho : Odd 537) (h1 : 1 < 537) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 537 ^ 3 = 2 * q + r :=
  ⟨2, 154854149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 (ho : Odd 538) (h1 : 1 < 538) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 538 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_539 (ho : Odd 539) (h1 : 1 < 539) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 539 ^ 3 = 2 * q + r :=
  ⟨5, 156590809, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 (ho : Odd 540) (h1 : 1 < 540) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 540 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_541 (ho : Odd 541) (h1 : 1 < 541) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 541 ^ 3 = 2 * q + r :=
  ⟨7, 158340407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (ho : Odd 542) (h1 : 1 < 542) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 542 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_543 (ho : Odd 543) (h1 : 1 < 543) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 543 ^ 3 = 2 * q + r :=
  ⟨13, 160102981, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 (ho : Odd 544) (h1 : 1 < 544) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 544 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_545 (ho : Odd 545) (h1 : 1 < 545) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 545 ^ 3 = 2 * q + r :=
  ⟨11, 161878603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 (ho : Odd 546) (h1 : 1 < 546) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 546 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_547 (ho : Odd 547) (h1 : 1 < 547) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 547 ^ 3 = 2 * q + r :=
  ⟨31, 163667261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (ho : Odd 548) (h1 : 1 < 548) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 548 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_549 (ho : Odd 549) (h1 : 1 < 549) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 549 ^ 3 = 2 * q + r :=
  ⟨43, 165469063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 (ho : Odd 550) (h1 : 1 < 550) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 550 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_551 (ho : Odd 551) (h1 : 1 < 551) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 551 ^ 3 = 2 * q + r :=
  ⟨89, 167283973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 (ho : Odd 552) (h1 : 1 < 552) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 552 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_553 (ho : Odd 553) (h1 : 1 < 553) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 553 ^ 3 = 2 * q + r :=
  ⟨37, 169112303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 (ho : Odd 554) (h1 : 1 < 554) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 554 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_555 (ho : Odd 555) (h1 : 1 < 555) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 555 ^ 3 = 2 * q + r :=
  ⟨19, 170953837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 (ho : Odd 556) (h1 : 1 < 556) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 556 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_557 (ho : Odd 557) (h1 : 1 < 557) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 557 ^ 3 = 2 * q + r :=
  ⟨17, 172808659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 (ho : Odd 558) (h1 : 1 < 558) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 558 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_559 (ho : Odd 559) (h1 : 1 < 559) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 559 ^ 3 = 2 * q + r :=
  ⟨79, 174676721, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 (ho : Odd 560) (h1 : 1 < 560) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 560 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_561 (ho : Odd 561) (h1 : 1 < 561) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 561 ^ 3 = 2 * q + r :=
  ⟨2, 176558477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 (ho : Odd 562) (h1 : 1 < 562) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 562 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_563 (ho : Odd 563) (h1 : 1 < 563) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 563 ^ 3 = 2 * q + r :=
  ⟨29, 178453489, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 (ho : Odd 564) (h1 : 1 < 564) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 564 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_565 (ho : Odd 565) (h1 : 1 < 565) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 565 ^ 3 = 2 * q + r :=
  ⟨7, 180362111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 (ho : Odd 566) (h1 : 1 < 566) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 566 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_567 (ho : Odd 567) (h1 : 1 < 567) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 567 ^ 3 = 2 * q + r :=
  ⟨71, 182284121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 (ho : Odd 568) (h1 : 1 < 568) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 568 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_569 (ho : Odd 569) (h1 : 1 < 569) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 569 ^ 3 = 2 * q + r :=
  ⟨83, 184219843, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 (ho : Odd 570) (h1 : 1 < 570) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 570 ^ 3 = 2 * q + r :=
  absurd ho (by decide)
private theorem exists_571 (ho : Odd 571) (h1 : 1 < 571) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 571 ^ 3 = 2 * q + r :=
  ⟨79, 186169253, by norm_num, by norm_num, by norm_num⟩

private theorem block_422_446 (n : ℕ) (hlo : 422 ≤ n) (hhi : n ≤ 446) (h0 : Odd n) (h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_422 h0 h1
  · exact exists_423 h0 h1
  · exact exists_424 h0 h1
  · exact exists_425 h0 h1
  · exact exists_426 h0 h1
  · exact exists_427 h0 h1
  · exact exists_428 h0 h1
  · exact exists_429 h0 h1
  · exact exists_430 h0 h1
  · exact exists_431 h0 h1
  · exact exists_432 h0 h1
  · exact exists_433 h0 h1
  · exact exists_434 h0 h1
  · exact exists_435 h0 h1
  · exact exists_436 h0 h1
  · exact exists_437 h0 h1
  · exact exists_438 h0 h1
  · exact exists_439 h0 h1
  · exact exists_440 h0 h1
  · exact exists_441 h0 h1
  · exact exists_442 h0 h1
  · exact exists_443 h0 h1
  · exact exists_444 h0 h1
  · exact exists_445 h0 h1
  · exact exists_446 h0 h1
private theorem block_447_471 (n : ℕ) (hlo : 447 ≤ n) (hhi : n ≤ 471) (h0 : Odd n) (h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_447 h0 h1
  · exact exists_448 h0 h1
  · exact exists_449 h0 h1
  · exact exists_450 h0 h1
  · exact exists_451 h0 h1
  · exact exists_452 h0 h1
  · exact exists_453 h0 h1
  · exact exists_454 h0 h1
  · exact exists_455 h0 h1
  · exact exists_456 h0 h1
  · exact exists_457 h0 h1
  · exact exists_458 h0 h1
  · exact exists_459 h0 h1
  · exact exists_460 h0 h1
  · exact exists_461 h0 h1
  · exact exists_462 h0 h1
  · exact exists_463 h0 h1
  · exact exists_464 h0 h1
  · exact exists_465 h0 h1
  · exact exists_466 h0 h1
  · exact exists_467 h0 h1
  · exact exists_468 h0 h1
  · exact exists_469 h0 h1
  · exact exists_470 h0 h1
  · exact exists_471 h0 h1
private theorem block_472_496 (n : ℕ) (hlo : 472 ≤ n) (hhi : n ≤ 496) (h0 : Odd n) (h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_472 h0 h1
  · exact exists_473 h0 h1
  · exact exists_474 h0 h1
  · exact exists_475 h0 h1
  · exact exists_476 h0 h1
  · exact exists_477 h0 h1
  · exact exists_478 h0 h1
  · exact exists_479 h0 h1
  · exact exists_480 h0 h1
  · exact exists_481 h0 h1
  · exact exists_482 h0 h1
  · exact exists_483 h0 h1
  · exact exists_484 h0 h1
  · exact exists_485 h0 h1
  · exact exists_486 h0 h1
  · exact exists_487 h0 h1
  · exact exists_488 h0 h1
  · exact exists_489 h0 h1
  · exact exists_490 h0 h1
  · exact exists_491 h0 h1
  · exact exists_492 h0 h1
  · exact exists_493 h0 h1
  · exact exists_494 h0 h1
  · exact exists_495 h0 h1
  · exact exists_496 h0 h1
private theorem block_497_521 (n : ℕ) (hlo : 497 ≤ n) (hhi : n ≤ 521) (h0 : Odd n) (h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_497 h0 h1
  · exact exists_498 h0 h1
  · exact exists_499 h0 h1
  · exact exists_500 h0 h1
  · exact exists_501 h0 h1
  · exact exists_502 h0 h1
  · exact exists_503 h0 h1
  · exact exists_504 h0 h1
  · exact exists_505 h0 h1
  · exact exists_506 h0 h1
  · exact exists_507 h0 h1
  · exact exists_508 h0 h1
  · exact exists_509 h0 h1
  · exact exists_510 h0 h1
  · exact exists_511 h0 h1
  · exact exists_512 h0 h1
  · exact exists_513 h0 h1
  · exact exists_514 h0 h1
  · exact exists_515 h0 h1
  · exact exists_516 h0 h1
  · exact exists_517 h0 h1
  · exact exists_518 h0 h1
  · exact exists_519 h0 h1
  · exact exists_520 h0 h1
  · exact exists_521 h0 h1
private theorem block_522_546 (n : ℕ) (hlo : 522 ≤ n) (hhi : n ≤ 546) (h0 : Odd n) (h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_522 h0 h1
  · exact exists_523 h0 h1
  · exact exists_524 h0 h1
  · exact exists_525 h0 h1
  · exact exists_526 h0 h1
  · exact exists_527 h0 h1
  · exact exists_528 h0 h1
  · exact exists_529 h0 h1
  · exact exists_530 h0 h1
  · exact exists_531 h0 h1
  · exact exists_532 h0 h1
  · exact exists_533 h0 h1
  · exact exists_534 h0 h1
  · exact exists_535 h0 h1
  · exact exists_536 h0 h1
  · exact exists_537 h0 h1
  · exact exists_538 h0 h1
  · exact exists_539 h0 h1
  · exact exists_540 h0 h1
  · exact exists_541 h0 h1
  · exact exists_542 h0 h1
  · exact exists_543 h0 h1
  · exact exists_544 h0 h1
  · exact exists_545 h0 h1
  · exact exists_546 h0 h1
private theorem block_547_571 (n : ℕ) (hlo : 547 ≤ n) (hhi : n ≤ 571) (h0 : Odd n) (h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_547 h0 h1
  · exact exists_548 h0 h1
  · exact exists_549 h0 h1
  · exact exists_550 h0 h1
  · exact exists_551 h0 h1
  · exact exists_552 h0 h1
  · exact exists_553 h0 h1
  · exact exists_554 h0 h1
  · exact exists_555 h0 h1
  · exact exists_556 h0 h1
  · exact exists_557 h0 h1
  · exact exists_558 h0 h1
  · exact exists_559 h0 h1
  · exact exists_560 h0 h1
  · exact exists_561 h0 h1
  · exact exists_562 h0 h1
  · exact exists_563 h0 h1
  · exact exists_564 h0 h1
  · exact exists_565 h0 h1
  · exact exists_566 h0 h1
  · exact exists_567 h0 h1
  · exact exists_568 h0 h1
  · exact exists_569 h0 h1
  · exact exists_570 h0 h1
  · exact exists_571 h0 h1

private theorem of_range (n : ℕ) (hlo : 422 ≤ n) (hN : n ≤ 571) (h0 : Odd n) (h1 : 1 < n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  rcases Nat.lt_or_ge n 447 with h447 | h447
  · exact block_422_446 n hlo (Nat.lt_succ_iff.mp h447) h0 h1
  rcases Nat.lt_or_ge n 472 with h472 | h472
  · exact block_447_471 n h447 (Nat.lt_succ_iff.mp h472) h0 h1
  rcases Nat.lt_or_ge n 497 with h497 | h497
  · exact block_472_496 n h472 (Nat.lt_succ_iff.mp h497) h0 h1
  rcases Nat.lt_or_ge n 522 with h522 | h522
  · exact block_497_521 n h497 (Nat.lt_succ_iff.mp h522) h0 h1
  rcases Nat.lt_or_ge n 547 with h547 | h547
  · exact block_522_546 n h522 (Nat.lt_succ_iff.mp h547) h0 h1
  exact block_547_571 n h547 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 421 < n → n ≤ 571 → Odd n → 1 < n → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r

def H2 : Prop := ∀ n : ℕ, 571 < n → Odd n → 1 < n → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 422 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a397155_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 571
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a397155_R2_H1_R1_H2_R1_H2_R1_H2_R1
