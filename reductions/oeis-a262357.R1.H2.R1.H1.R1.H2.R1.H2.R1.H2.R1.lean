import OMAReductions.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a262357.R1.H2.R1.H1.R1.H2.R1.H2.R1 at n = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a262357

private theorem exists_451 (hpos : 0<451) (h4 : ¬4∣451) (hc : (∀ u v : ℕ, 0<u → 451≠u^2+v^2 ∧ 451≠2*u^2+v^2 ∧ 451≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 451 w x y z :=
  have h := hc 9 17 (by decide)
  absurd rfl (h.2.1 : 451≠2*9^2+17^2)
private theorem exists_452 (hpos : 0<452) (h4 : ¬4∣452) (hc : (∀ u v : ℕ, 0<u → 452≠u^2+v^2 ∧ 452≠2*u^2+v^2 ∧ 452≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 452 w x y z :=
  absurd (by decide) h4
private theorem exists_453 (hpos : 0<453) (h4 : ¬4∣453) (hc : (∀ u v : ℕ, 0<u → 453≠u^2+v^2 ∧ 453≠2*u^2+v^2 ∧ 453≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 453 w x y z :=
  ⟨1, 18, 8, 8, by unfold P; exact ⟨by norm_num, by norm_num, ⟨658, by norm_num⟩⟩⟩
private theorem exists_454 (hpos : 0<454) (h4 : ¬4∣454) (hc : (∀ u v : ℕ, 0<u → 454≠u^2+v^2 ∧ 454≠2*u^2+v^2 ∧ 454≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 454 w x y z :=
  have h := hc 9 7 (by decide)
  absurd rfl (h.2.2 : 454≠5*9^2+7^2)
private theorem exists_455 (hpos : 0<455) (h4 : ¬4∣455) (hc : (∀ u v : ℕ, 0<u → 455≠u^2+v^2 ∧ 455≠2*u^2+v^2 ∧ 455≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 455 w x y z :=
  ⟨1, 15, 2, 15, by unfold P; exact ⟨by norm_num, by norm_num, ⟨285, by norm_num⟩⟩⟩
private theorem exists_456 (hpos : 0<456) (h4 : ¬4∣456) (hc : (∀ u v : ℕ, 0<u → 456≠u^2+v^2 ∧ 456≠2*u^2+v^2 ∧ 456≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 456 w x y z :=
  absurd (by decide) h4
private theorem exists_457 (hpos : 0<457) (h4 : ¬4∣457) (hc : (∀ u v : ℕ, 0<u → 457≠u^2+v^2 ∧ 457≠2*u^2+v^2 ∧ 457≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 457 w x y z :=
  have h := hc 4 21 (by decide)
  absurd rfl (h.1 : 457≠1*4^2+21^2)
private theorem exists_458 (hpos : 0<458) (h4 : ¬4∣458) (hc : (∀ u v : ℕ, 0<u → 458≠u^2+v^2 ∧ 458≠2*u^2+v^2 ∧ 458≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 458 w x y z :=
  have h := hc 13 17 (by decide)
  absurd rfl (h.1 : 458≠1*13^2+17^2)
private theorem exists_459 (hpos : 0<459) (h4 : ¬4∣459) (hc : (∀ u v : ℕ, 0<u → 459≠u^2+v^2 ∧ 459≠2*u^2+v^2 ∧ 459≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 459 w x y z :=
  have h := hc 3 21 (by decide)
  absurd rfl (h.2.1 : 459≠2*3^2+21^2)
private theorem exists_460 (hpos : 0<460) (h4 : ¬4∣460) (hc : (∀ u v : ℕ, 0<u → 460≠u^2+v^2 ∧ 460≠2*u^2+v^2 ∧ 460≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 460 w x y z :=
  absurd (by decide) h4
private theorem exists_461 (hpos : 0<461) (h4 : ¬4∣461) (hc : (∀ u v : ℕ, 0<u → 461≠u^2+v^2 ∧ 461≠2*u^2+v^2 ∧ 461≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 461 w x y z :=
  have h := hc 2 21 (by decide)
  absurd rfl (h.2.2 : 461≠5*2^2+21^2)
private theorem exists_462 (hpos : 0<462) (h4 : ¬4∣462) (hc : (∀ u v : ℕ, 0<u → 462≠u^2+v^2 ∧ 462≠2*u^2+v^2 ∧ 462≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 462 w x y z :=
  ⟨1, 0, 19, 10, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1700, by norm_num⟩⟩⟩
private theorem exists_463 (hpos : 0<463) (h4 : ¬4∣463) (hc : (∀ u v : ℕ, 0<u → 463≠u^2+v^2 ∧ 463≠2*u^2+v^2 ∧ 463≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 463 w x y z :=
  ⟨3, 15, 2, 15, by unfold P; exact ⟨by norm_num, by norm_num, ⟨345, by norm_num⟩⟩⟩
private theorem exists_464 (hpos : 0<464) (h4 : ¬4∣464) (hc : (∀ u v : ℕ, 0<u → 464≠u^2+v^2 ∧ 464≠2*u^2+v^2 ∧ 464≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 464 w x y z :=
  absurd (by decide) h4
private theorem exists_465 (hpos : 0<465) (h4 : ¬4∣465) (hc : (∀ u v : ℕ, 0<u → 465≠u^2+v^2 ∧ 465≠2*u^2+v^2 ∧ 465≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 465 w x y z :=
  ⟨6, 16, 2, 13, by unfold P; exact ⟨by norm_num, by norm_num, ⟨436, by norm_num⟩⟩⟩
private theorem exists_466 (hpos : 0<466) (h4 : ¬4∣466) (hc : (∀ u v : ℕ, 0<u → 466≠u^2+v^2 ∧ 466≠2*u^2+v^2 ∧ 466≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 466 w x y z :=
  have h := hc 5 21 (by decide)
  absurd rfl (h.1 : 466≠1*5^2+21^2)
private theorem exists_467 (hpos : 0<467) (h4 : ¬4∣467) (hc : (∀ u v : ℕ, 0<u → 467≠u^2+v^2 ∧ 467≠2*u^2+v^2 ∧ 467≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 467 w x y z :=
  have h := hc 11 15 (by decide)
  absurd rfl (h.2.1 : 467≠2*11^2+15^2)
private theorem exists_468 (hpos : 0<468) (h4 : ¬4∣468) (hc : (∀ u v : ℕ, 0<u → 468≠u^2+v^2 ∧ 468≠2*u^2+v^2 ∧ 468≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 468 w x y z :=
  absurd (by decide) h4
private theorem exists_469 (hpos : 0<469) (h4 : ¬4∣469) (hc : (∀ u v : ℕ, 0<u → 469≠u^2+v^2 ∧ 469≠2*u^2+v^2 ∧ 469≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 469 w x y z :=
  have h := hc 6 17 (by decide)
  absurd rfl (h.2.2 : 469≠5*6^2+17^2)
private theorem exists_470 (hpos : 0<470) (h4 : ¬4∣470) (hc : (∀ u v : ℕ, 0<u → 470≠u^2+v^2 ∧ 470≠2*u^2+v^2 ∧ 470≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 470 w x y z :=
  have h := hc 7 15 (by decide)
  absurd rfl (h.2.2 : 470≠5*7^2+15^2)
private theorem exists_471 (hpos : 0<471) (h4 : ¬4∣471) (hc : (∀ u v : ℕ, 0<u → 471≠u^2+v^2 ∧ 471≠2*u^2+v^2 ∧ 471≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 471 w x y z :=
  ⟨1, 15, 14, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨995, by norm_num⟩⟩⟩
private theorem exists_472 (hpos : 0<472) (h4 : ¬4∣472) (hc : (∀ u v : ℕ, 0<u → 472≠u^2+v^2 ∧ 472≠2*u^2+v^2 ∧ 472≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 472 w x y z :=
  absurd (by decide) h4
private theorem exists_473 (hpos : 0<473) (h4 : ¬4∣473) (hc : (∀ u v : ℕ, 0<u → 473≠u^2+v^2 ∧ 473≠2*u^2+v^2 ∧ 473≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 473 w x y z :=
  have h := hc 4 21 (by decide)
  absurd rfl (h.2.1 : 473≠2*4^2+21^2)
private theorem exists_474 (hpos : 0<474) (h4 : ¬4∣474) (hc : (∀ u v : ℕ, 0<u → 474≠u^2+v^2 ∧ 474≠2*u^2+v^2 ∧ 474≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 474 w x y z :=
  ⟨3, 20, 8, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨370, by norm_num⟩⟩⟩
private theorem exists_475 (hpos : 0<475) (h4 : ¬4∣475) (hc : (∀ u v : ℕ, 0<u → 475≠u^2+v^2 ∧ 475≠2*u^2+v^2 ∧ 475≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 475 w x y z :=
  have h := hc 15 5 (by decide)
  absurd rfl (h.2.1 : 475≠2*15^2+5^2)
private theorem exists_476 (hpos : 0<476) (h4 : ¬4∣476) (hc : (∀ u v : ℕ, 0<u → 476≠u^2+v^2 ∧ 476≠2*u^2+v^2 ∧ 476≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 476 w x y z :=
  absurd (by decide) h4
private theorem exists_477 (hpos : 0<477) (h4 : ¬4∣477) (hc : (∀ u v : ℕ, 0<u → 477≠u^2+v^2 ∧ 477≠2*u^2+v^2 ∧ 477≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 477 w x y z :=
  have h := hc 6 21 (by decide)
  absurd rfl (h.1 : 477≠1*6^2+21^2)
private theorem exists_478 (hpos : 0<478) (h4 : ¬4∣478) (hc : (∀ u v : ℕ, 0<u → 478≠u^2+v^2 ∧ 478≠2*u^2+v^2 ∧ 478≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 478 w x y z :=
  ⟨3, 15, 12, 10, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1155, by norm_num⟩⟩⟩
private theorem exists_479 (hpos : 0<479) (h4 : ¬4∣479) (hc : (∀ u v : ℕ, 0<u → 479≠u^2+v^2 ∧ 479≠2*u^2+v^2 ∧ 479≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 479 w x y z :=
  ⟨2, 5, 3, 21, by unfold P; exact ⟨by norm_num, by norm_num, ⟨595, by norm_num⟩⟩⟩
private theorem exists_480 (hpos : 0<480) (h4 : ¬4∣480) (hc : (∀ u v : ℕ, 0<u → 480≠u^2+v^2 ∧ 480≠2*u^2+v^2 ∧ 480≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 480 w x y z :=
  absurd (by decide) h4
private theorem exists_481 (hpos : 0<481) (h4 : ¬4∣481) (hc : (∀ u v : ℕ, 0<u → 481≠u^2+v^2 ∧ 481≠2*u^2+v^2 ∧ 481≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 481 w x y z :=
  have h := hc 9 20 (by decide)
  absurd rfl (h.1 : 481≠1*9^2+20^2)
private theorem exists_482 (hpos : 0<482) (h4 : ¬4∣482) (hc : (∀ u v : ℕ, 0<u → 482≠u^2+v^2 ∧ 482≠2*u^2+v^2 ∧ 482≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 482 w x y z :=
  have h := hc 11 19 (by decide)
  absurd rfl (h.1 : 482≠1*11^2+19^2)
private theorem exists_483 (hpos : 0<483) (h4 : ¬4∣483) (hc : (∀ u v : ℕ, 0<u → 483≠u^2+v^2 ∧ 483≠2*u^2+v^2 ∧ 483≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 483 w x y z :=
  ⟨1, 0, 19, 11, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1870, by norm_num⟩⟩⟩
private theorem exists_484 (hpos : 0<484) (h4 : ¬4∣484) (hc : (∀ u v : ℕ, 0<u → 484≠u^2+v^2 ∧ 484≠2*u^2+v^2 ∧ 484≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 484 w x y z :=
  absurd (by decide) h4
private theorem exists_485 (hpos : 0<485) (h4 : ¬4∣485) (hc : (∀ u v : ℕ, 0<u → 485≠u^2+v^2 ∧ 485≠2*u^2+v^2 ∧ 485≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 485 w x y z :=
  have h := hc 1 22 (by decide)
  absurd rfl (h.1 : 485≠1*1^2+22^2)
private theorem exists_486 (hpos : 0<486) (h4 : ¬4∣486) (hc : (∀ u v : ℕ, 0<u → 486≠u^2+v^2 ∧ 486≠2*u^2+v^2 ∧ 486≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 486 w x y z :=
  have h := hc 1 22 (by decide)
  absurd rfl (h.2.1 : 486≠2*1^2+22^2)
private theorem exists_487 (hpos : 0<487) (h4 : ¬4∣487) (hc : (∀ u v : ℕ, 0<u → 487≠u^2+v^2 ∧ 487≠2*u^2+v^2 ∧ 487≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 487 w x y z :=
  ⟨1, 17, 14, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨547, by norm_num⟩⟩⟩
private theorem exists_488 (hpos : 0<488) (h4 : ¬4∣488) (hc : (∀ u v : ℕ, 0<u → 488≠u^2+v^2 ∧ 488≠2*u^2+v^2 ∧ 488≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 488 w x y z :=
  absurd (by decide) h4
private theorem exists_489 (hpos : 0<489) (h4 : ¬4∣489) (hc : (∀ u v : ℕ, 0<u → 489≠u^2+v^2 ∧ 489≠2*u^2+v^2 ∧ 489≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 489 w x y z :=
  have h := hc 1 22 (by decide)
  absurd rfl (h.2.2 : 489≠5*1^2+22^2)
private theorem exists_490 (hpos : 0<490) (h4 : ¬4∣490) (hc : (∀ u v : ℕ, 0<u → 490≠u^2+v^2 ∧ 490≠2*u^2+v^2 ∧ 490≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 490 w x y z :=
  have h := hc 7 21 (by decide)
  absurd rfl (h.1 : 490≠1*7^2+21^2)
private theorem exists_491 (hpos : 0<491) (h4 : ¬4∣491) (hc : (∀ u v : ℕ, 0<u → 491≠u^2+v^2 ∧ 491≠2*u^2+v^2 ∧ 491≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 491 w x y z :=
  have h := hc 5 21 (by decide)
  absurd rfl (h.2.1 : 491≠2*5^2+21^2)
private theorem exists_492 (hpos : 0<492) (h4 : ¬4∣492) (hc : (∀ u v : ℕ, 0<u → 492≠u^2+v^2 ∧ 492≠2*u^2+v^2 ∧ 492≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 492 w x y z :=
  absurd (by decide) h4
private theorem exists_493 (hpos : 0<493) (h4 : ¬4∣493) (hc : (∀ u v : ℕ, 0<u → 493≠u^2+v^2 ∧ 493≠2*u^2+v^2 ∧ 493≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 493 w x y z :=
  have h := hc 3 22 (by decide)
  absurd rfl (h.1 : 493≠1*3^2+22^2)
private theorem exists_494 (hpos : 0<494) (h4 : ¬4∣494) (hc : (∀ u v : ℕ, 0<u → 494≠u^2+v^2 ∧ 494≠2*u^2+v^2 ∧ 494≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 494 w x y z :=
  ⟨2, 7, 21, 0, by unfold P; exact ⟨by norm_num, by norm_num, ⟨329, by norm_num⟩⟩⟩
private theorem exists_495 (hpos : 0<495) (h4 : ¬4∣495) (hc : (∀ u v : ℕ, 0<u → 495≠u^2+v^2 ∧ 495≠2*u^2+v^2 ∧ 495≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 495 w x y z :=
  ⟨1, 21, 2, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨161, by norm_num⟩⟩⟩
private theorem exists_496 (hpos : 0<496) (h4 : ¬4∣496) (hc : (∀ u v : ℕ, 0<u → 496≠u^2+v^2 ∧ 496≠2*u^2+v^2 ∧ 496≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 496 w x y z :=
  absurd (by decide) h4
private theorem exists_497 (hpos : 0<497) (h4 : ¬4∣497) (hc : (∀ u v : ℕ, 0<u → 497≠u^2+v^2 ∧ 497≠2*u^2+v^2 ∧ 497≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 497 w x y z :=
  ⟨2, 22, 3, 0, by unfold P; exact ⟨by norm_num, by norm_num, ⟨154, by norm_num⟩⟩⟩
private theorem exists_498 (hpos : 0<498) (h4 : ¬4∣498) (hc : (∀ u v : ℕ, 0<u → 498≠u^2+v^2 ∧ 498≠2*u^2+v^2 ∧ 498≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 498 w x y z :=
  have h := hc 7 20 (by decide)
  absurd rfl (h.2.1 : 498≠2*7^2+20^2)
private theorem exists_499 (hpos : 0<499) (h4 : ¬4∣499) (hc : (∀ u v : ℕ, 0<u → 499≠u^2+v^2 ∧ 499≠2*u^2+v^2 ∧ 499≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 499 w x y z :=
  have h := hc 15 7 (by decide)
  absurd rfl (h.2.1 : 499≠2*15^2+7^2)
private theorem exists_500 (hpos : 0<500) (h4 : ¬4∣500) (hc : (∀ u v : ℕ, 0<u → 500≠u^2+v^2 ∧ 500≠2*u^2+v^2 ∧ 500≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 500 w x y z :=
  absurd (by decide) h4
private theorem exists_501 (hpos : 0<501) (h4 : ¬4∣501) (hc : (∀ u v : ℕ, 0<u → 501≠u^2+v^2 ∧ 501≠2*u^2+v^2 ∧ 501≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 501 w x y z :=
  have h := hc 7 16 (by decide)
  absurd rfl (h.2.2 : 501≠5*7^2+16^2)
private theorem exists_502 (hpos : 0<502) (h4 : ¬4∣502) (hc : (∀ u v : ℕ, 0<u → 502≠u^2+v^2 ∧ 502≠2*u^2+v^2 ∧ 502≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 502 w x y z :=
  have h := hc 3 22 (by decide)
  absurd rfl (h.2.1 : 502≠2*3^2+22^2)
private theorem exists_503 (hpos : 0<503) (h4 : ¬4∣503) (hc : (∀ u v : ℕ, 0<u → 503≠u^2+v^2 ∧ 503≠2*u^2+v^2 ∧ 503≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 503 w x y z :=
  ⟨2, 3, 7, 21, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1329, by norm_num⟩⟩⟩
private theorem exists_504 (hpos : 0<504) (h4 : ¬4∣504) (hc : (∀ u v : ℕ, 0<u → 504≠u^2+v^2 ∧ 504≠2*u^2+v^2 ∧ 504≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 504 w x y z :=
  absurd (by decide) h4
private theorem exists_505 (hpos : 0<505) (h4 : ¬4∣505) (hc : (∀ u v : ℕ, 0<u → 505≠u^2+v^2 ∧ 505≠2*u^2+v^2 ∧ 505≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 505 w x y z :=
  have h := hc 8 21 (by decide)
  absurd rfl (h.1 : 505≠1*8^2+21^2)
private theorem exists_506 (hpos : 0<506) (h4 : ¬4∣506) (hc : (∀ u v : ℕ, 0<u → 506≠u^2+v^2 ∧ 506≠2*u^2+v^2 ∧ 506≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 506 w x y z :=
  ⟨1, 0, 19, 12, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2040, by norm_num⟩⟩⟩
private theorem exists_507 (hpos : 0<507) (h4 : ¬4∣507) (hc : (∀ u v : ℕ, 0<u → 507≠u^2+v^2 ∧ 507≠2*u^2+v^2 ∧ 507≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 507 w x y z :=
  have h := hc 13 13 (by decide)
  absurd rfl (h.2.1 : 507≠2*13^2+13^2)
private theorem exists_508 (hpos : 0<508) (h4 : ¬4∣508) (hc : (∀ u v : ℕ, 0<u → 508≠u^2+v^2 ∧ 508≠2*u^2+v^2 ∧ 508≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 508 w x y z :=
  absurd (by decide) h4
private theorem exists_509 (hpos : 0<509) (h4 : ¬4∣509) (hc : (∀ u v : ℕ, 0<u → 509≠u^2+v^2 ∧ 509≠2*u^2+v^2 ∧ 509≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 509 w x y z :=
  have h := hc 5 22 (by decide)
  absurd rfl (h.1 : 509≠1*5^2+22^2)
private theorem exists_510 (hpos : 0<510) (h4 : ¬4∣510) (hc : (∀ u v : ℕ, 0<u → 510≠u^2+v^2 ∧ 510≠2*u^2+v^2 ∧ 510≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 510 w x y z :=
  ⟨2, 9, 20, 5, by unfold P; exact ⟨by norm_num, by norm_num, ⟨982, by norm_num⟩⟩⟩
private theorem exists_511 (hpos : 0<511) (h4 : ¬4∣511) (hc : (∀ u v : ℕ, 0<u → 511≠u^2+v^2 ∧ 511≠2*u^2+v^2 ∧ 511≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 511 w x y z :=
  ⟨6, 21, 5, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨309, by norm_num⟩⟩⟩
private theorem exists_512 (hpos : 0<512) (h4 : ¬4∣512) (hc : (∀ u v : ℕ, 0<u → 512≠u^2+v^2 ∧ 512≠2*u^2+v^2 ∧ 512≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 512 w x y z :=
  absurd (by decide) h4
private theorem exists_513 (hpos : 0<513) (h4 : ¬4∣513) (hc : (∀ u v : ℕ, 0<u → 513≠u^2+v^2 ∧ 513≠2*u^2+v^2 ∧ 513≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 513 w x y z :=
  have h := hc 6 21 (by decide)
  absurd rfl (h.2.1 : 513≠2*6^2+21^2)
private theorem exists_514 (hpos : 0<514) (h4 : ¬4∣514) (hc : (∀ u v : ℕ, 0<u → 514≠u^2+v^2 ∧ 514≠2*u^2+v^2 ∧ 514≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 514 w x y z :=
  have h := hc 15 17 (by decide)
  absurd rfl (h.1 : 514≠1*15^2+17^2)
private theorem exists_515 (hpos : 0<515) (h4 : ¬4∣515) (hc : (∀ u v : ℕ, 0<u → 515≠u^2+v^2 ∧ 515≠2*u^2+v^2 ∧ 515≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 515 w x y z :=
  ⟨7, 4, 21, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨602, by norm_num⟩⟩⟩
private theorem exists_516 (hpos : 0<516) (h4 : ¬4∣516) (hc : (∀ u v : ℕ, 0<u → 516≠u^2+v^2 ∧ 516≠2*u^2+v^2 ∧ 516≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 516 w x y z :=
  absurd (by decide) h4
private theorem exists_517 (hpos : 0<517) (h4 : ¬4∣517) (hc : (∀ u v : ℕ, 0<u → 517≠u^2+v^2 ∧ 517≠2*u^2+v^2 ∧ 517≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 517 w x y z :=
  ⟨1, 16, 2, 16, by unfold P; exact ⟨by norm_num, by norm_num, ⟨304, by norm_num⟩⟩⟩
private theorem exists_518 (hpos : 0<518) (h4 : ¬4∣518) (hc : (∀ u v : ℕ, 0<u → 518≠u^2+v^2 ∧ 518≠2*u^2+v^2 ∧ 518≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 518 w x y z :=
  ⟨4, 5, 6, 21, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1190, by norm_num⟩⟩⟩
private theorem exists_519 (hpos : 0<519) (h4 : ¬4∣519) (hc : (∀ u v : ℕ, 0<u → 519≠u^2+v^2 ∧ 519≠2*u^2+v^2 ∧ 519≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 519 w x y z :=
  ⟨5, 21, 2, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨245, by norm_num⟩⟩⟩
private theorem exists_520 (hpos : 0<520) (h4 : ¬4∣520) (hc : (∀ u v : ℕ, 0<u → 520≠u^2+v^2 ∧ 520≠2*u^2+v^2 ∧ 520≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 520 w x y z :=
  absurd (by decide) h4
private theorem exists_521 (hpos : 0<521) (h4 : ¬4∣521) (hc : (∀ u v : ℕ, 0<u → 521≠u^2+v^2 ∧ 521≠2*u^2+v^2 ∧ 521≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 521 w x y z :=
  have h := hc 4 21 (by decide)
  absurd rfl (h.2.2 : 521≠5*4^2+21^2)
private theorem exists_522 (hpos : 0<522) (h4 : ¬4∣522) (hc : (∀ u v : ℕ, 0<u → 522≠u^2+v^2 ∧ 522≠2*u^2+v^2 ∧ 522≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 522 w x y z :=
  have h := hc 9 21 (by decide)
  absurd rfl (h.1 : 522≠1*9^2+21^2)
private theorem exists_523 (hpos : 0<523) (h4 : ¬4∣523) (hc : (∀ u v : ℕ, 0<u → 523≠u^2+v^2 ∧ 523≠2*u^2+v^2 ∧ 523≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 523 w x y z :=
  have h := hc 9 19 (by decide)
  absurd rfl (h.2.1 : 523≠2*9^2+19^2)
private theorem exists_524 (hpos : 0<524) (h4 : ¬4∣524) (hc : (∀ u v : ℕ, 0<u → 524≠u^2+v^2 ∧ 524≠2*u^2+v^2 ∧ 524≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 524 w x y z :=
  absurd (by decide) h4
private theorem exists_525 (hpos : 0<525) (h4 : ¬4∣525) (hc : (∀ u v : ℕ, 0<u → 525≠u^2+v^2 ∧ 525≠2*u^2+v^2 ∧ 525≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 525 w x y z :=
  have h := hc 5 20 (by decide)
  absurd rfl (h.2.2 : 525≠5*5^2+20^2)
private theorem exists_526 (hpos : 0<526) (h4 : ¬4∣526) (hc : (∀ u v : ℕ, 0<u → 526≠u^2+v^2 ∧ 526≠2*u^2+v^2 ∧ 526≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 526 w x y z :=
  have h := hc 9 11 (by decide)
  absurd rfl (h.2.2 : 526≠5*9^2+11^2)
private theorem exists_527 (hpos : 0<527) (h4 : ¬4∣527) (hc : (∀ u v : ℕ, 0<u → 527≠u^2+v^2 ∧ 527≠2*u^2+v^2 ∧ 527≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 527 w x y z :=
  ⟨2, 9, 1, 21, by unfold P; exact ⟨by norm_num, by norm_num, ⟨267, by norm_num⟩⟩⟩
private theorem exists_528 (hpos : 0<528) (h4 : ¬4∣528) (hc : (∀ u v : ℕ, 0<u → 528≠u^2+v^2 ∧ 528≠2*u^2+v^2 ∧ 528≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 528 w x y z :=
  absurd (by decide) h4
private theorem exists_529 (hpos : 0<529) (h4 : ¬4∣529) (hc : (∀ u v : ℕ, 0<u → 529≠u^2+v^2 ∧ 529≠2*u^2+v^2 ∧ 529≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 529 w x y z :=
  have h := hc 3 22 (by decide)
  absurd rfl (h.2.2 : 529≠5*3^2+22^2)
private theorem exists_530 (hpos : 0<530) (h4 : ¬4∣530) (hc : (∀ u v : ℕ, 0<u → 530≠u^2+v^2 ∧ 530≠2*u^2+v^2 ∧ 530≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 530 w x y z :=
  have h := hc 1 23 (by decide)
  absurd rfl (h.1 : 530≠1*1^2+23^2)
private theorem exists_531 (hpos : 0<531) (h4 : ¬4∣531) (hc : (∀ u v : ℕ, 0<u → 531≠u^2+v^2 ∧ 531≠2*u^2+v^2 ∧ 531≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 531 w x y z :=
  have h := hc 1 23 (by decide)
  absurd rfl (h.2.1 : 531≠2*1^2+23^2)
private theorem exists_532 (hpos : 0<532) (h4 : ¬4∣532) (hc : (∀ u v : ℕ, 0<u → 532≠u^2+v^2 ∧ 532≠2*u^2+v^2 ∧ 532≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 532 w x y z :=
  absurd (by decide) h4
private theorem exists_533 (hpos : 0<533) (h4 : ¬4∣533) (hc : (∀ u v : ℕ, 0<u → 533≠u^2+v^2 ∧ 533≠2*u^2+v^2 ∧ 533≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 533 w x y z :=
  have h := hc 2 23 (by decide)
  absurd rfl (h.1 : 533≠1*2^2+23^2)
private theorem exists_534 (hpos : 0<534) (h4 : ¬4∣534) (hc : (∀ u v : ℕ, 0<u → 534≠u^2+v^2 ∧ 534≠2*u^2+v^2 ∧ 534≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 534 w x y z :=
  have h := hc 1 23 (by decide)
  absurd rfl (h.2.2 : 534≠5*1^2+23^2)
private theorem exists_535 (hpos : 0<535) (h4 : ¬4∣535) (hc : (∀ u v : ℕ, 0<u → 535≠u^2+v^2 ∧ 535≠2*u^2+v^2 ∧ 535≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 535 w x y z :=
  ⟨1, 23, 2, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨107, by norm_num⟩⟩⟩
private theorem exists_536 (hpos : 0<536) (h4 : ¬4∣536) (hc : (∀ u v : ℕ, 0<u → 536≠u^2+v^2 ∧ 536≠2*u^2+v^2 ∧ 536≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 536 w x y z :=
  absurd (by decide) h4
private theorem exists_537 (hpos : 0<537) (h4 : ¬4∣537) (hc : (∀ u v : ℕ, 0<u → 537≠u^2+v^2 ∧ 537≠2*u^2+v^2 ∧ 537≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 537 w x y z :=
  have h := hc 2 23 (by decide)
  absurd rfl (h.2.1 : 537≠2*2^2+23^2)
private theorem exists_538 (hpos : 0<538) (h4 : ¬4∣538) (hc : (∀ u v : ℕ, 0<u → 538≠u^2+v^2 ∧ 538≠2*u^2+v^2 ∧ 538≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 538 w x y z :=
  have h := hc 3 23 (by decide)
  absurd rfl (h.1 : 538≠1*3^2+23^2)
private theorem exists_539 (hpos : 0<539) (h4 : ¬4∣539) (hc : (∀ u v : ℕ, 0<u → 539≠u^2+v^2 ∧ 539≠2*u^2+v^2 ∧ 539≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 539 w x y z :=
  have h := hc 7 21 (by decide)
  absurd rfl (h.2.1 : 539≠2*7^2+21^2)
private theorem exists_540 (hpos : 0<540) (h4 : ¬4∣540) (hc : (∀ u v : ℕ, 0<u → 540≠u^2+v^2 ∧ 540≠2*u^2+v^2 ∧ 540≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 540 w x y z :=
  absurd (by decide) h4
private theorem exists_541 (hpos : 0<541) (h4 : ¬4∣541) (hc : (∀ u v : ℕ, 0<u → 541≠u^2+v^2 ∧ 541≠2*u^2+v^2 ∧ 541≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 541 w x y z :=
  have h := hc 6 19 (by decide)
  absurd rfl (h.2.2 : 541≠5*6^2+19^2)
private theorem exists_542 (hpos : 0<542) (h4 : ¬4∣542) (hc : (∀ u v : ℕ, 0<u → 542≠u^2+v^2 ∧ 542≠2*u^2+v^2 ∧ 542≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 542 w x y z :=
  ⟨2, 23, 3, 0, by unfold P; exact ⟨by norm_num, by norm_num, ⟨161, by norm_num⟩⟩⟩
private theorem exists_543 (hpos : 0<543) (h4 : ¬4∣543) (hc : (∀ u v : ℕ, 0<u → 543≠u^2+v^2 ∧ 543≠2*u^2+v^2 ∧ 543≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 543 w x y z :=
  ⟨2, 21, 7, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨553, by norm_num⟩⟩⟩
private theorem exists_544 (hpos : 0<544) (h4 : ¬4∣544) (hc : (∀ u v : ℕ, 0<u → 544≠u^2+v^2 ∧ 544≠2*u^2+v^2 ∧ 544≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 544 w x y z :=
  absurd (by decide) h4
private theorem exists_545 (hpos : 0<545) (h4 : ¬4∣545) (hc : (∀ u v : ℕ, 0<u → 545≠u^2+v^2 ∧ 545≠2*u^2+v^2 ∧ 545≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 545 w x y z :=
  have h := hc 4 23 (by decide)
  absurd rfl (h.1 : 545≠1*4^2+23^2)
private theorem exists_546 (hpos : 0<546) (h4 : ¬4∣546) (hc : (∀ u v : ℕ, 0<u → 546≠u^2+v^2 ∧ 546≠2*u^2+v^2 ∧ 546≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 546 w x y z :=
  ⟨1, 15, 16, 8, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1265, by norm_num⟩⟩⟩
private theorem exists_547 (hpos : 0<547) (h4 : ¬4∣547) (hc : (∀ u v : ℕ, 0<u → 547≠u^2+v^2 ∧ 547≠2*u^2+v^2 ∧ 547≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 547 w x y z :=
  have h := hc 3 23 (by decide)
  absurd rfl (h.2.1 : 547≠2*3^2+23^2)
private theorem exists_548 (hpos : 0<548) (h4 : ¬4∣548) (hc : (∀ u v : ℕ, 0<u → 548≠u^2+v^2 ∧ 548≠2*u^2+v^2 ∧ 548≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 548 w x y z :=
  absurd (by decide) h4
private theorem exists_549 (hpos : 0<549) (h4 : ¬4∣549) (hc : (∀ u v : ℕ, 0<u → 549≠u^2+v^2 ∧ 549≠2*u^2+v^2 ∧ 549≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 549 w x y z :=
  have h := hc 2 23 (by decide)
  absurd rfl (h.2.2 : 549≠5*2^2+23^2)
private theorem exists_550 (hpos : 0<550) (h4 : ¬4∣550) (hc : (∀ u v : ℕ, 0<u → 550≠u^2+v^2 ∧ 550≠2*u^2+v^2 ∧ 550≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 550 w x y z :=
  have h := hc 15 10 (by decide)
  absurd rfl (h.2.1 : 550≠2*15^2+10^2)
private theorem exists_551 (hpos : 0<551) (h4 : ¬4∣551) (hc : (∀ u v : ℕ, 0<u → 551≠u^2+v^2 ∧ 551≠2*u^2+v^2 ∧ 551≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 551 w x y z :=
  ⟨5, 7, 6, 21, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1225, by norm_num⟩⟩⟩
private theorem exists_552 (hpos : 0<552) (h4 : ¬4∣552) (hc : (∀ u v : ℕ, 0<u → 552≠u^2+v^2 ∧ 552≠2*u^2+v^2 ∧ 552≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 552 w x y z :=
  absurd (by decide) h4
private theorem exists_553 (hpos : 0<553) (h4 : ¬4∣553) (hc : (∀ u v : ℕ, 0<u → 553≠u^2+v^2 ∧ 553≠2*u^2+v^2 ∧ 553≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 553 w x y z :=
  ⟨3, 16, 12, 12, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1368, by norm_num⟩⟩⟩
private theorem exists_554 (hpos : 0<554) (h4 : ¬4∣554) (hc : (∀ u v : ℕ, 0<u → 554≠u^2+v^2 ∧ 554≠2*u^2+v^2 ∧ 554≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 554 w x y z :=
  have h := hc 5 23 (by decide)
  absurd rfl (h.1 : 554≠1*5^2+23^2)
private theorem exists_555 (hpos : 0<555) (h4 : ¬4∣555) (hc : (∀ u v : ℕ, 0<u → 555≠u^2+v^2 ∧ 555≠2*u^2+v^2 ∧ 555≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 555 w x y z :=
  ⟨11, 12, 13, 11, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1438, by norm_num⟩⟩⟩
private theorem exists_556 (hpos : 0<556) (h4 : ¬4∣556) (hc : (∀ u v : ℕ, 0<u → 556≠u^2+v^2 ∧ 556≠2*u^2+v^2 ∧ 556≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 556 w x y z :=
  absurd (by decide) h4
private theorem exists_557 (hpos : 0<557) (h4 : ¬4∣557) (hc : (∀ u v : ℕ, 0<u → 557≠u^2+v^2 ∧ 557≠2*u^2+v^2 ∧ 557≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 557 w x y z :=
  have h := hc 14 19 (by decide)
  absurd rfl (h.1 : 557≠1*14^2+19^2)
private theorem exists_558 (hpos : 0<558) (h4 : ¬4∣558) (hc : (∀ u v : ℕ, 0<u → 558≠u^2+v^2 ∧ 558≠2*u^2+v^2 ∧ 558≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 558 w x y z :=
  ⟨1, 0, 19, 14, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2380, by norm_num⟩⟩⟩
private theorem exists_559 (hpos : 0<559) (h4 : ¬4∣559) (hc : (∀ u v : ℕ, 0<u → 559≠u^2+v^2 ∧ 559≠2*u^2+v^2 ∧ 559≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 559 w x y z :=
  ⟨1, 21, 6, 9, by unfold P; exact ⟨by norm_num, by norm_num, ⟨561, by norm_num⟩⟩⟩
private theorem exists_560 (hpos : 0<560) (h4 : ¬4∣560) (hc : (∀ u v : ℕ, 0<u → 560≠u^2+v^2 ∧ 560≠2*u^2+v^2 ∧ 560≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 560 w x y z :=
  absurd (by decide) h4
private theorem exists_561 (hpos : 0<561) (h4 : ¬4∣561) (hc : (∀ u v : ℕ, 0<u → 561≠u^2+v^2 ∧ 561≠2*u^2+v^2 ∧ 561≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 561 w x y z :=
  have h := hc 4 23 (by decide)
  absurd rfl (h.2.1 : 561≠2*4^2+23^2)
private theorem exists_562 (hpos : 0<562) (h4 : ¬4∣562) (hc : (∀ u v : ℕ, 0<u → 562≠u^2+v^2 ∧ 562≠2*u^2+v^2 ∧ 562≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 562 w x y z :=
  have h := hc 9 20 (by decide)
  absurd rfl (h.2.1 : 562≠2*9^2+20^2)
private theorem exists_563 (hpos : 0<563) (h4 : ¬4∣563) (hc : (∀ u v : ℕ, 0<u → 563≠u^2+v^2 ∧ 563≠2*u^2+v^2 ∧ 563≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 563 w x y z :=
  have h := hc 13 15 (by decide)
  absurd rfl (h.2.1 : 563≠2*13^2+15^2)
private theorem exists_564 (hpos : 0<564) (h4 : ¬4∣564) (hc : (∀ u v : ℕ, 0<u → 564≠u^2+v^2 ∧ 564≠2*u^2+v^2 ∧ 564≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 564 w x y z :=
  absurd (by decide) h4
private theorem exists_565 (hpos : 0<565) (h4 : ¬4∣565) (hc : (∀ u v : ℕ, 0<u → 565≠u^2+v^2 ∧ 565≠2*u^2+v^2 ∧ 565≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 565 w x y z :=
  have h := hc 6 23 (by decide)
  absurd rfl (h.1 : 565≠1*6^2+23^2)
private theorem exists_566 (hpos : 0<566) (h4 : ¬4∣566) (hc : (∀ u v : ℕ, 0<u → 566≠u^2+v^2 ∧ 566≠2*u^2+v^2 ∧ 566≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 566 w x y z :=
  have h := hc 5 21 (by decide)
  absurd rfl (h.2.2 : 566≠5*5^2+21^2)
private theorem exists_567 (hpos : 0<567) (h4 : ¬4∣567) (hc : (∀ u v : ℕ, 0<u → 567≠u^2+v^2 ∧ 567≠2*u^2+v^2 ∧ 567≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 567 w x y z :=
  ⟨2, 17, 15, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1101, by norm_num⟩⟩⟩
private theorem exists_568 (hpos : 0<568) (h4 : ¬4∣568) (hc : (∀ u v : ℕ, 0<u → 568≠u^2+v^2 ∧ 568≠2*u^2+v^2 ∧ 568≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 568 w x y z :=
  absurd (by decide) h4
private theorem exists_569 (hpos : 0<569) (h4 : ¬4∣569) (hc : (∀ u v : ℕ, 0<u → 569≠u^2+v^2 ∧ 569≠2*u^2+v^2 ∧ 569≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 569 w x y z :=
  have h := hc 7 18 (by decide)
  absurd rfl (h.2.2 : 569≠5*7^2+18^2)
private theorem exists_570 (hpos : 0<570) (h4 : ¬4∣570) (hc : (∀ u v : ℕ, 0<u → 570≠u^2+v^2 ∧ 570≠2*u^2+v^2 ∧ 570≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 570 w x y z :=
  ⟨2, 18, 11, 11, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1174, by norm_num⟩⟩⟩
private theorem exists_571 (hpos : 0<571) (h4 : ¬4∣571) (hc : (∀ u v : ℕ, 0<u → 571≠u^2+v^2 ∧ 571≠2*u^2+v^2 ∧ 571≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 571 w x y z :=
  have h := hc 15 11 (by decide)
  absurd rfl (h.2.1 : 571≠2*15^2+11^2)
private theorem exists_572 (hpos : 0<572) (h4 : ¬4∣572) (hc : (∀ u v : ℕ, 0<u → 572≠u^2+v^2 ∧ 572≠2*u^2+v^2 ∧ 572≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 572 w x y z :=
  absurd (by decide) h4
private theorem exists_573 (hpos : 0<573) (h4 : ¬4∣573) (hc : (∀ u v : ℕ, 0<u → 573≠u^2+v^2 ∧ 573≠2*u^2+v^2 ∧ 573≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 573 w x y z :=
  ⟨3, 8, 4, 22, by unfold P; exact ⟨by norm_num, by norm_num, ⟨844, by norm_num⟩⟩⟩
private theorem exists_574 (hpos : 0<574) (h4 : ¬4∣574) (hc : (∀ u v : ℕ, 0<u → 574≠u^2+v^2 ∧ 574≠2*u^2+v^2 ∧ 574≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 574 w x y z :=
  have h := hc 3 23 (by decide)
  absurd rfl (h.2.2 : 574≠5*3^2+23^2)
private theorem exists_575 (hpos : 0<575) (h4 : ¬4∣575) (hc : (∀ u v : ℕ, 0<u → 575≠u^2+v^2 ∧ 575≠2*u^2+v^2 ∧ 575≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 575 w x y z :=
  ⟨2, 21, 11, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨597, by norm_num⟩⟩⟩
private theorem exists_576 (hpos : 0<576) (h4 : ¬4∣576) (hc : (∀ u v : ℕ, 0<u → 576≠u^2+v^2 ∧ 576≠2*u^2+v^2 ∧ 576≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 576 w x y z :=
  absurd (by decide) h4
private theorem exists_577 (hpos : 0<577) (h4 : ¬4∣577) (hc : (∀ u v : ℕ, 0<u → 577≠u^2+v^2 ∧ 577≠2*u^2+v^2 ∧ 577≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 577 w x y z :=
  have h := hc 1 24 (by decide)
  absurd rfl (h.1 : 577≠1*1^2+24^2)
private theorem exists_578 (hpos : 0<578) (h4 : ¬4∣578) (hc : (∀ u v : ℕ, 0<u → 578≠u^2+v^2 ∧ 578≠2*u^2+v^2 ∧ 578≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 578 w x y z :=
  have h := hc 1 24 (by decide)
  absurd rfl (h.2.1 : 578≠2*1^2+24^2)
private theorem exists_579 (hpos : 0<579) (h4 : ¬4∣579) (hc : (∀ u v : ℕ, 0<u → 579≠u^2+v^2 ∧ 579≠2*u^2+v^2 ∧ 579≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 579 w x y z :=
  have h := hc 5 23 (by decide)
  absurd rfl (h.2.1 : 579≠2*5^2+23^2)
private theorem exists_580 (hpos : 0<580) (h4 : ¬4∣580) (hc : (∀ u v : ℕ, 0<u → 580≠u^2+v^2 ∧ 580≠2*u^2+v^2 ∧ 580≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 580 w x y z :=
  absurd (by decide) h4
private theorem exists_581 (hpos : 0<581) (h4 : ¬4∣581) (hc : (∀ u v : ℕ, 0<u → 581≠u^2+v^2 ∧ 581≠2*u^2+v^2 ∧ 581≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 581 w x y z :=
  have h := hc 1 24 (by decide)
  absurd rfl (h.2.2 : 581≠5*1^2+24^2)
private theorem exists_582 (hpos : 0<582) (h4 : ¬4∣582) (hc : (∀ u v : ℕ, 0<u → 582≠u^2+v^2 ∧ 582≠2*u^2+v^2 ∧ 582≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 582 w x y z :=
  have h := hc 7 22 (by decide)
  absurd rfl (h.2.1 : 582≠2*7^2+22^2)
private theorem exists_583 (hpos : 0<583) (h4 : ¬4∣583) (hc : (∀ u v : ℕ, 0<u → 583≠u^2+v^2 ∧ 583≠2*u^2+v^2 ∧ 583≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 583 w x y z :=
  ⟨1, 17, 2, 17, by unfold P; exact ⟨by norm_num, by norm_num, ⟨323, by norm_num⟩⟩⟩
private theorem exists_584 (hpos : 0<584) (h4 : ¬4∣584) (hc : (∀ u v : ℕ, 0<u → 584≠u^2+v^2 ∧ 584≠2*u^2+v^2 ∧ 584≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 584 w x y z :=
  absurd (by decide) h4
private theorem exists_585 (hpos : 0<585) (h4 : ¬4∣585) (hc : (∀ u v : ℕ, 0<u → 585≠u^2+v^2 ∧ 585≠2*u^2+v^2 ∧ 585≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 585 w x y z :=
  have h := hc 3 24 (by decide)
  absurd rfl (h.1 : 585≠1*3^2+24^2)
private theorem exists_586 (hpos : 0<586) (h4 : ¬4∣586) (hc : (∀ u v : ℕ, 0<u → 586≠u^2+v^2 ∧ 586≠2*u^2+v^2 ∧ 586≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 586 w x y z :=
  have h := hc 15 19 (by decide)
  absurd rfl (h.1 : 586≠1*15^2+19^2)
private theorem exists_587 (hpos : 0<587) (h4 : ¬4∣587) (hc : (∀ u v : ℕ, 0<u → 587≠u^2+v^2 ∧ 587≠2*u^2+v^2 ∧ 587≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 587 w x y z :=
  have h := hc 17 3 (by decide)
  absurd rfl (h.2.1 : 587≠2*17^2+3^2)
private theorem exists_588 (hpos : 0<588) (h4 : ¬4∣588) (hc : (∀ u v : ℕ, 0<u → 588≠u^2+v^2 ∧ 588≠2*u^2+v^2 ∧ 588≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 588 w x y z :=
  absurd (by decide) h4
private theorem exists_589 (hpos : 0<589) (h4 : ¬4∣589) (hc : (∀ u v : ℕ, 0<u → 589≠u^2+v^2 ∧ 589≠2*u^2+v^2 ∧ 589≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 589 w x y z :=
  ⟨2, 12, 21, 0, by unfold P; exact ⟨by norm_num, by norm_num, ⟨564, by norm_num⟩⟩⟩
private theorem exists_590 (hpos : 0<590) (h4 : ¬4∣590) (hc : (∀ u v : ℕ, 0<u → 590≠u^2+v^2 ∧ 590≠2*u^2+v^2 ∧ 590≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 590 w x y z :=
  ⟨2, 1, 21, 12, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2257, by norm_num⟩⟩⟩
private theorem exists_591 (hpos : 0<591) (h4 : ¬4∣591) (hc : (∀ u v : ℕ, 0<u → 591≠u^2+v^2 ∧ 591≠2*u^2+v^2 ∧ 591≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 591 w x y z :=
  ⟨2, 1, 19, 15, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2553, by norm_num⟩⟩⟩
private theorem exists_592 (hpos : 0<592) (h4 : ¬4∣592) (hc : (∀ u v : ℕ, 0<u → 592≠u^2+v^2 ∧ 592≠2*u^2+v^2 ∧ 592≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 592 w x y z :=
  absurd (by decide) h4
private theorem exists_593 (hpos : 0<593) (h4 : ¬4∣593) (hc : (∀ u v : ℕ, 0<u → 593≠u^2+v^2 ∧ 593≠2*u^2+v^2 ∧ 593≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 593 w x y z :=
  have h := hc 8 23 (by decide)
  absurd rfl (h.1 : 593≠1*8^2+23^2)
private theorem exists_594 (hpos : 0<594) (h4 : ¬4∣594) (hc : (∀ u v : ℕ, 0<u → 594≠u^2+v^2 ∧ 594≠2*u^2+v^2 ∧ 594≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 594 w x y z :=
  have h := hc 3 24 (by decide)
  absurd rfl (h.2.1 : 594≠2*3^2+24^2)
private theorem exists_595 (hpos : 0<595) (h4 : ¬4∣595) (hc : (∀ u v : ℕ, 0<u → 595≠u^2+v^2 ∧ 595≠2*u^2+v^2 ∧ 595≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 595 w x y z :=
  ⟨3, 24, 1, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨102, by norm_num⟩⟩⟩
private theorem exists_596 (hpos : 0<596) (h4 : ¬4∣596) (hc : (∀ u v : ℕ, 0<u → 596≠u^2+v^2 ∧ 596≠2*u^2+v^2 ∧ 596≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 596 w x y z :=
  absurd (by decide) h4
private theorem exists_597 (hpos : 0<597) (h4 : ¬4∣597) (hc : (∀ u v : ℕ, 0<u → 597≠u^2+v^2 ∧ 597≠2*u^2+v^2 ∧ 597≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 597 w x y z :=
  ⟨1, 18, 16, 4, by unfold P; exact ⟨by norm_num, by norm_num, ⟨862, by norm_num⟩⟩⟩
private theorem exists_598 (hpos : 0<598) (h4 : ¬4∣598) (hc : (∀ u v : ℕ, 0<u → 598≠u^2+v^2 ∧ 598≠2*u^2+v^2 ∧ 598≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 598 w x y z :=
  ⟨2, 7, 23, 4, by unfold P; exact ⟨by norm_num, by norm_num, ⟨899, by norm_num⟩⟩⟩
private theorem exists_599 (hpos : 0<599) (h4 : ¬4∣599) (hc : (∀ u v : ℕ, 0<u → 599≠u^2+v^2 ∧ 599≠2*u^2+v^2 ∧ 599≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 599 w x y z :=
  ⟨2, 15, 17, 9, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1485, by norm_num⟩⟩⟩
private theorem exists_600 (hpos : 0<600) (h4 : ¬4∣600) (hc : (∀ u v : ℕ, 0<u → 600≠u^2+v^2 ∧ 600≠2*u^2+v^2 ∧ 600≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 600 w x y z :=
  absurd (by decide) h4

private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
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
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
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
private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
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
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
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
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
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
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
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

private theorem of_range (n : ℕ) (hlo : 451 ≤ n) (hN : n ≤ 600) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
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

def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 600 → 0<n → ¬4∣n → (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2) → ∃ w x y z : ℕ, P n w x y z

def H2 : Prop := ∀ n : ℕ, 600 < n → 0<n → ¬4∣n → (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2) → ∃ w x y z : ℕ, P n w x y z

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  have hl : 451 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle a0 a1 a2
  · exact h2 n (by omega) a0 a1 a2

end OMA.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
