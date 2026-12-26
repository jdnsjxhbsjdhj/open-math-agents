import OMAReductions.R_oeis_a217157_R3_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a217157.R3.H1.R1.H2.R1.H2.R1 at n = 602 (cases in [453, 602]). -/

namespace OMA.R_oeis_a217157_R3_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a217157

private theorem exists_453 (h5 : ¬ 5 ∣ 453) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (453^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_454 (h5 : ¬ 5 ∣ 454) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (454^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_455 (h5 : ¬ 5 ∣ 455) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (455^k) :=
  absurd (by decide) h5
private theorem exists_456 (h5 : ¬ 5 ∣ 456) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (456^k) :=
  ⟨3, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_457 (h5 : ¬ 5 ∣ 457) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (457^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_458 (h5 : ¬ 5 ∣ 458) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (458^k) :=
  ⟨4, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_459 (h5 : ¬ 5 ∣ 459) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (459^k) :=
  ⟨4, by norm_num, by norm_num, ⟨9, by decide, by decide⟩⟩
private theorem exists_460 (h5 : ¬ 5 ∣ 460) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (460^k) :=
  absurd (by decide) h5
private theorem exists_461 (h5 : ¬ 5 ∣ 461) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (461^k) :=
  ⟨4, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_462 (h5 : ¬ 5 ∣ 462) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (462^k) :=
  ⟨2, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_463 (h5 : ¬ 5 ∣ 463) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (463^k) :=
  ⟨3, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_464 (h5 : ¬ 5 ∣ 464) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (464^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_465 (h5 : ¬ 5 ∣ 465) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (465^k) :=
  absurd (by decide) h5
private theorem exists_466 (h5 : ¬ 5 ∣ 466) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (466^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_467 (h5 : ¬ 5 ∣ 467) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (467^k) :=
  ⟨4, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_468 (h5 : ¬ 5 ∣ 468) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (468^k) :=
  ⟨5, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_469 (h5 : ¬ 5 ∣ 469) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (469^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_470 (h5 : ¬ 5 ∣ 470) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (470^k) :=
  absurd (by decide) h5
private theorem exists_471 (h5 : ¬ 5 ∣ 471) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (471^k) :=
  ⟨2, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_472 (h5 : ¬ 5 ∣ 472) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (472^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_473 (h5 : ¬ 5 ∣ 473) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (473^k) :=
  ⟨2, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_474 (h5 : ¬ 5 ∣ 474) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (474^k) :=
  ⟨2, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_475 (h5 : ¬ 5 ∣ 475) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (475^k) :=
  absurd (by decide) h5
private theorem exists_476 (h5 : ¬ 5 ∣ 476) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (476^k) :=
  ⟨2, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_477 (h5 : ¬ 5 ∣ 477) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (477^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_478 (h5 : ¬ 5 ∣ 478) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (478^k) :=
  ⟨2, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_479 (h5 : ¬ 5 ∣ 479) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (479^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_480 (h5 : ¬ 5 ∣ 480) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (480^k) :=
  absurd (by decide) h5
private theorem exists_481 (h5 : ¬ 5 ∣ 481) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (481^k) :=
  ⟨3, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_482 (h5 : ¬ 5 ∣ 482) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (482^k) :=
  ⟨3, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_483 (h5 : ¬ 5 ∣ 483) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (483^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_484 (h5 : ¬ 5 ∣ 484) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (484^k) :=
  ⟨3, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_485 (h5 : ¬ 5 ∣ 485) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (485^k) :=
  absurd (by decide) h5
private theorem exists_486 (h5 : ¬ 5 ∣ 486) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (486^k) :=
  ⟨3, by norm_num, by norm_num, ⟨7, by decide, by decide⟩⟩
private theorem exists_487 (h5 : ¬ 5 ∣ 487) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (487^k) :=
  ⟨3, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_488 (h5 : ¬ 5 ∣ 488) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (488^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_489 (h5 : ¬ 5 ∣ 489) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (489^k) :=
  ⟨3, by norm_num, by norm_num, ⟨7, by decide, by decide⟩⟩
private theorem exists_490 (h5 : ¬ 5 ∣ 490) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (490^k) :=
  absurd (by decide) h5
private theorem exists_491 (h5 : ¬ 5 ∣ 491) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (491^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_492 (h5 : ¬ 5 ∣ 492) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (492^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_493 (h5 : ¬ 5 ∣ 493) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (493^k) :=
  ⟨3, by norm_num, by norm_num, ⟨7, by decide, by decide⟩⟩
private theorem exists_494 (h5 : ¬ 5 ∣ 494) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (494^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_495 (h5 : ¬ 5 ∣ 495) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (495^k) :=
  absurd (by decide) h5
private theorem exists_496 (h5 : ¬ 5 ∣ 496) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (496^k) :=
  ⟨3, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_497 (h5 : ¬ 5 ∣ 497) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (497^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_498 (h5 : ¬ 5 ∣ 498) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (498^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_499 (h5 : ¬ 5 ∣ 499) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (499^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_500 (h5 : ¬ 5 ∣ 500) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (500^k) :=
  absurd (by decide) h5
private theorem exists_501 (h5 : ¬ 5 ∣ 501) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (501^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_502 (h5 : ¬ 5 ∣ 502) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (502^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_503 (h5 : ¬ 5 ∣ 503) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (503^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_504 (h5 : ¬ 5 ∣ 504) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (504^k) :=
  ⟨7, by norm_num, by norm_num, ⟨11, by decide, by decide⟩⟩
private theorem exists_505 (h5 : ¬ 5 ∣ 505) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (505^k) :=
  absurd (by decide) h5
private theorem exists_506 (h5 : ¬ 5 ∣ 506) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (506^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_507 (h5 : ¬ 5 ∣ 507) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (507^k) :=
  ⟨4, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_508 (h5 : ¬ 5 ∣ 508) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (508^k) :=
  ⟨4, by norm_num, by norm_num, ⟨9, by decide, by decide⟩⟩
private theorem exists_509 (h5 : ¬ 5 ∣ 509) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (509^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_510 (h5 : ¬ 5 ∣ 510) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (510^k) :=
  absurd (by decide) h5
private theorem exists_511 (h5 : ¬ 5 ∣ 511) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (511^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_512 (h5 : ¬ 5 ∣ 512) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (512^k) :=
  ⟨2, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_513 (h5 : ¬ 5 ∣ 513) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (513^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_514 (h5 : ¬ 5 ∣ 514) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (514^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_515 (h5 : ¬ 5 ∣ 515) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (515^k) :=
  absurd (by decide) h5
private theorem exists_516 (h5 : ¬ 5 ∣ 516) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (516^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_517 (h5 : ¬ 5 ∣ 517) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (517^k) :=
  ⟨3, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_518 (h5 : ¬ 5 ∣ 518) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (518^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_519 (h5 : ¬ 5 ∣ 519) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (519^k) :=
  ⟨4, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_520 (h5 : ¬ 5 ∣ 520) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (520^k) :=
  absurd (by decide) h5
private theorem exists_521 (h5 : ¬ 5 ∣ 521) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (521^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_522 (h5 : ¬ 5 ∣ 522) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (522^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_523 (h5 : ¬ 5 ∣ 523) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (523^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_524 (h5 : ¬ 5 ∣ 524) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (524^k) :=
  ⟨3, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_525 (h5 : ¬ 5 ∣ 525) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (525^k) :=
  absurd (by decide) h5
private theorem exists_526 (h5 : ¬ 5 ∣ 526) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (526^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_527 (h5 : ¬ 5 ∣ 527) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (527^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_528 (h5 : ¬ 5 ∣ 528) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (528^k) :=
  ⟨4, by norm_num, by norm_num, ⟨8, by decide, by decide⟩⟩
private theorem exists_529 (h5 : ¬ 5 ∣ 529) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (529^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_530 (h5 : ¬ 5 ∣ 530) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (530^k) :=
  absurd (by decide) h5
private theorem exists_531 (h5 : ¬ 5 ∣ 531) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (531^k) :=
  ⟨4, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_532 (h5 : ¬ 5 ∣ 532) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (532^k) :=
  ⟨5, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_533 (h5 : ¬ 5 ∣ 533) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (533^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_534 (h5 : ¬ 5 ∣ 534) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (534^k) :=
  ⟨3, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_535 (h5 : ¬ 5 ∣ 535) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (535^k) :=
  absurd (by decide) h5
private theorem exists_536 (h5 : ¬ 5 ∣ 536) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (536^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_537 (h5 : ¬ 5 ∣ 537) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (537^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_538 (h5 : ¬ 5 ∣ 538) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (538^k) :=
  ⟨2, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_539 (h5 : ¬ 5 ∣ 539) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (539^k) :=
  ⟨4, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_540 (h5 : ¬ 5 ∣ 540) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (540^k) :=
  absurd (by decide) h5
private theorem exists_541 (h5 : ¬ 5 ∣ 541) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (541^k) :=
  ⟨4, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_542 (h5 : ¬ 5 ∣ 542) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (542^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_543 (h5 : ¬ 5 ∣ 543) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (543^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_544 (h5 : ¬ 5 ∣ 544) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (544^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_545 (h5 : ¬ 5 ∣ 545) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (545^k) :=
  absurd (by decide) h5
private theorem exists_546 (h5 : ¬ 5 ∣ 546) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (546^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_547 (h5 : ¬ 5 ∣ 547) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (547^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_548 (h5 : ¬ 5 ∣ 548) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (548^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_549 (h5 : ¬ 5 ∣ 549) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (549^k) :=
  ⟨5, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_550 (h5 : ¬ 5 ∣ 550) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (550^k) :=
  absurd (by decide) h5
private theorem exists_551 (h5 : ¬ 5 ∣ 551) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (551^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_552 (h5 : ¬ 5 ∣ 552) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (552^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_553 (h5 : ¬ 5 ∣ 553) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (553^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_554 (h5 : ¬ 5 ∣ 554) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (554^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_555 (h5 : ¬ 5 ∣ 555) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (555^k) :=
  absurd (by decide) h5
private theorem exists_556 (h5 : ¬ 5 ∣ 556) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (556^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_557 (h5 : ¬ 5 ∣ 557) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (557^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_558 (h5 : ¬ 5 ∣ 558) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (558^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_559 (h5 : ¬ 5 ∣ 559) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (559^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_560 (h5 : ¬ 5 ∣ 560) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (560^k) :=
  absurd (by decide) h5
private theorem exists_561 (h5 : ¬ 5 ∣ 561) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (561^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_562 (h5 : ¬ 5 ∣ 562) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (562^k) :=
  ⟨2, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_563 (h5 : ¬ 5 ∣ 563) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (563^k) :=
  ⟨4, by norm_num, by norm_num, ⟨9, by decide, by decide⟩⟩
private theorem exists_564 (h5 : ¬ 5 ∣ 564) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (564^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_565 (h5 : ¬ 5 ∣ 565) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (565^k) :=
  absurd (by decide) h5
private theorem exists_566 (h5 : ¬ 5 ∣ 566) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (566^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_567 (h5 : ¬ 5 ∣ 567) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (567^k) :=
  ⟨3, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_568 (h5 : ¬ 5 ∣ 568) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (568^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_569 (h5 : ¬ 5 ∣ 569) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (569^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_570 (h5 : ¬ 5 ∣ 570) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (570^k) :=
  absurd (by decide) h5
private theorem exists_571 (h5 : ¬ 5 ∣ 571) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (571^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_572 (h5 : ¬ 5 ∣ 572) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (572^k) :=
  ⟨5, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_573 (h5 : ¬ 5 ∣ 573) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (573^k) :=
  ⟨3, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_574 (h5 : ¬ 5 ∣ 574) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (574^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_575 (h5 : ¬ 5 ∣ 575) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (575^k) :=
  absurd (by decide) h5
private theorem exists_576 (h5 : ¬ 5 ∣ 576) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (576^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_577 (h5 : ¬ 5 ∣ 577) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (577^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_578 (h5 : ¬ 5 ∣ 578) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (578^k) :=
  ⟨2, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_579 (h5 : ¬ 5 ∣ 579) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (579^k) :=
  ⟨2, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_580 (h5 : ¬ 5 ∣ 580) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (580^k) :=
  absurd (by decide) h5
private theorem exists_581 (h5 : ¬ 5 ∣ 581) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (581^k) :=
  ⟨2, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_582 (h5 : ¬ 5 ∣ 582) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (582^k) :=
  ⟨2, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_583 (h5 : ¬ 5 ∣ 583) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (583^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_584 (h5 : ¬ 5 ∣ 584) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (584^k) :=
  ⟨3, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_585 (h5 : ¬ 5 ∣ 585) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (585^k) :=
  absurd (by decide) h5
private theorem exists_586 (h5 : ¬ 5 ∣ 586) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (586^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_587 (h5 : ¬ 5 ∣ 587) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (587^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_588 (h5 : ¬ 5 ∣ 588) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (588^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_589 (h5 : ¬ 5 ∣ 589) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (589^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_590 (h5 : ¬ 5 ∣ 590) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (590^k) :=
  absurd (by decide) h5
private theorem exists_591 (h5 : ¬ 5 ∣ 591) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (591^k) :=
  ⟨4, by norm_num, by norm_num, ⟨7, by decide, by decide⟩⟩
private theorem exists_592 (h5 : ¬ 5 ∣ 592) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (592^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_593 (h5 : ¬ 5 ∣ 593) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (593^k) :=
  ⟨5, by norm_num, by norm_num, ⟨11, by decide, by decide⟩⟩
private theorem exists_594 (h5 : ¬ 5 ∣ 594) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (594^k) :=
  ⟨4, by norm_num, by norm_num, ⟨8, by decide, by decide⟩⟩
private theorem exists_595 (h5 : ¬ 5 ∣ 595) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (595^k) :=
  absurd (by decide) h5
private theorem exists_596 (h5 : ¬ 5 ∣ 596) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (596^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_597 (h5 : ¬ 5 ∣ 597) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (597^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_598 (h5 : ¬ 5 ∣ 598) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (598^k) :=
  ⟨4, by norm_num, by norm_num, ⟨7, by decide, by decide⟩⟩
private theorem exists_599 (h5 : ¬ 5 ∣ 599) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (599^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_600 (h5 : ¬ 5 ∣ 600) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (600^k) :=
  absurd (by decide) h5
private theorem exists_601 (h5 : ¬ 5 ∣ 601) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (601^k) :=
  ⟨4, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_602 (h5 : ¬ 5 ∣ 602) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (602^k) :=
  ⟨4, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩

private theorem block_453_477 (n : ℕ) (hlo : 453 ≤ n) (hhi : n ≤ 477) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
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
  · exact exists_476 h0
  · exact exists_477 h0
private theorem block_478_502 (n : ℕ) (hlo : 478 ≤ n) (hhi : n ≤ 502) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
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
  · exact exists_501 h0
  · exact exists_502 h0
private theorem block_503_527 (n : ℕ) (hlo : 503 ≤ n) (hhi : n ≤ 527) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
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
  · exact exists_526 h0
  · exact exists_527 h0
private theorem block_528_552 (n : ℕ) (hlo : 528 ≤ n) (hhi : n ≤ 552) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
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
  · exact exists_551 h0
  · exact exists_552 h0
private theorem block_553_577 (n : ℕ) (hlo : 553 ≤ n) (hhi : n ≤ 577) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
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
  · exact exists_576 h0
  · exact exists_577 h0
private theorem block_578_602 (n : ℕ) (hlo : 578 ≤ n) (hhi : n ≤ 602) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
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
  · exact exists_601 h0
  · exact exists_602 h0

private theorem of_range (n : ℕ) (hlo : 453 ≤ n) (hN : n ≤ 602) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  rcases Nat.lt_or_ge n 478 with h478 | h478
  · exact block_453_477 n hlo (Nat.lt_succ_iff.mp h478) h0
  rcases Nat.lt_or_ge n 503 with h503 | h503
  · exact block_478_502 n h478 (Nat.lt_succ_iff.mp h503) h0
  rcases Nat.lt_or_ge n 528 with h528 | h528
  · exact block_503_527 n h503 (Nat.lt_succ_iff.mp h528) h0
  rcases Nat.lt_or_ge n 553 with h553 | h553
  · exact block_528_552 n h528 (Nat.lt_succ_iff.mp h553) h0
  rcases Nat.lt_or_ge n 578 with h578 | h578
  · exact block_553_577 n h553 (Nat.lt_succ_iff.mp h578) h0
  exact block_578_602 n h578 hN h0

def H1 : Prop := ∀ n : ℕ, 452 < n → n ≤ 602 → ¬ 5 ∣ n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k)

def H2 : Prop := ∀ n : ℕ, 602 < n → ¬ 5 ∣ n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 453 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a217157_R3_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 602
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a217157_R3_H1_R1_H2_R1_H2_R1_H2_R1
