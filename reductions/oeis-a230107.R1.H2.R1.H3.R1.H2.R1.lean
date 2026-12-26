import OMAReductions.R_oeis_a230107_R1_H2_R1_H3_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230107.R1.H2.R1.H3.R1 at n = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a230107_R1_H2_R1_H3_R1_H2_R1

open OMA.S_oeis_a230107

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_451 (hr : 451 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 451)) :
    ∃ m : ℕ, 0 < m ∧ m < 451 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 451 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_452 (hr : 452 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 452)) :
    ∃ m : ℕ, 0 < m ∧ m < 452 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 452 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_453 (hr : 453 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 453)) :
    ∃ m : ℕ, 0 < m ∧ m < 453 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 453 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_454 (hr : 454 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 454)) :
    ∃ m : ℕ, 0 < m ∧ m < 454 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 454 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_455 (hr : 455 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 455)) :
    ∃ m : ℕ, 0 < m ∧ m < 455 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 455 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_456 (hr : 456 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 456)) :
    ∃ m : ℕ, 0 < m ∧ m < 456 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 456 = step^[j] m :=
  absurd (show step 444 = 456 by decide) (hs 444)
private theorem exists_457 (hr : 457 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 457)) :
    ∃ m : ℕ, 0 < m ∧ m < 457 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 457 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_458 (hr : 458 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 458)) :
    ∃ m : ℕ, 0 < m ∧ m < 458 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 458 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_459 (hr : 459 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 459)) :
    ∃ m : ℕ, 0 < m ∧ m < 459 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 459 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_460 (hr : 460 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 460)) :
    ∃ m : ℕ, 0 < m ∧ m < 460 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 460 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_461 (hr : 461 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 461)) :
    ∃ m : ℕ, 0 < m ∧ m < 461 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 461 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_462 (hr : 462 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 462)) :
    ∃ m : ℕ, 0 < m ∧ m < 462 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 462 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_463 (hr : 463 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 463)) :
    ∃ m : ℕ, 0 < m ∧ m < 463 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 463 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_464 (hr : 464 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 464)) :
    ∃ m : ℕ, 0 < m ∧ m < 464 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 464 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_465 (hr : 465 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 465)) :
    ∃ m : ℕ, 0 < m ∧ m < 465 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 465 = step^[j] m :=
  absurd (show step 453 = 465 by decide) (hs 453)
private theorem exists_466 (hr : 466 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 466)) :
    ∃ m : ℕ, 0 < m ∧ m < 466 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 466 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_467 (hr : 467 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 467)) :
    ∃ m : ℕ, 0 < m ∧ m < 467 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 467 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_468 (hr : 468 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 468)) :
    ∃ m : ℕ, 0 < m ∧ m < 468 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 468 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_469 (hr : 469 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 469)) :
    ∃ m : ℕ, 0 < m ∧ m < 469 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 469 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_470 (hr : 470 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 470)) :
    ∃ m : ℕ, 0 < m ∧ m < 470 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 470 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_471 (hr : 471 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 471)) :
    ∃ m : ℕ, 0 < m ∧ m < 471 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 471 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_472 (hr : 472 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 472)) :
    ∃ m : ℕ, 0 < m ∧ m < 472 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 472 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_473 (hr : 473 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 473)) :
    ∃ m : ℕ, 0 < m ∧ m < 473 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 473 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_474 (hr : 474 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 474)) :
    ∃ m : ℕ, 0 < m ∧ m < 474 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 474 = step^[j] m :=
  absurd (show step 462 = 474 by decide) (hs 462)
private theorem exists_475 (hr : 475 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 475)) :
    ∃ m : ℕ, 0 < m ∧ m < 475 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 475 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_476 (hr : 476 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 476)) :
    ∃ m : ℕ, 0 < m ∧ m < 476 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 476 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_477 (hr : 477 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 477)) :
    ∃ m : ℕ, 0 < m ∧ m < 477 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 477 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_478 (hr : 478 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 478)) :
    ∃ m : ℕ, 0 < m ∧ m < 478 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 478 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_479 (hr : 479 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 479)) :
    ∃ m : ℕ, 0 < m ∧ m < 479 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 479 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_480 (hr : 480 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 480)) :
    ∃ m : ℕ, 0 < m ∧ m < 480 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 480 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_481 (hr : 481 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 481)) :
    ∃ m : ℕ, 0 < m ∧ m < 481 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 481 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_482 (hr : 482 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 482)) :
    ∃ m : ℕ, 0 < m ∧ m < 482 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 482 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_483 (hr : 483 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 483)) :
    ∃ m : ℕ, 0 < m ∧ m < 483 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 483 = step^[j] m :=
  absurd (show step 471 = 483 by decide) (hs 471)
private theorem exists_484 (hr : 484 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 484)) :
    ∃ m : ℕ, 0 < m ∧ m < 484 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 484 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_485 (hr : 485 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 485)) :
    ∃ m : ℕ, 0 < m ∧ m < 485 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 485 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_486 (hr : 486 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 486)) :
    ∃ m : ℕ, 0 < m ∧ m < 486 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 486 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_487 (hr : 487 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 487)) :
    ∃ m : ℕ, 0 < m ∧ m < 487 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 487 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_488 (hr : 488 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 488)) :
    ∃ m : ℕ, 0 < m ∧ m < 488 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 488 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_489 (hr : 489 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 489)) :
    ∃ m : ℕ, 0 < m ∧ m < 489 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 489 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_490 (hr : 490 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 490)) :
    ∃ m : ℕ, 0 < m ∧ m < 490 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 490 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_491 (hr : 491 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 491)) :
    ∃ m : ℕ, 0 < m ∧ m < 491 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 491 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_492 (hr : 492 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 492)) :
    ∃ m : ℕ, 0 < m ∧ m < 492 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 492 = step^[j] m :=
  absurd (show step 480 = 492 by decide) (hs 480)
private theorem exists_493 (hr : 493 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 493)) :
    ∃ m : ℕ, 0 < m ∧ m < 493 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 493 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_494 (hr : 494 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 494)) :
    ∃ m : ℕ, 0 < m ∧ m < 494 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 494 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_495 (hr : 495 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 495)) :
    ∃ m : ℕ, 0 < m ∧ m < 495 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 495 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_496 (hr : 496 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 496)) :
    ∃ m : ℕ, 0 < m ∧ m < 496 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 496 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_497 (hr : 497 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 497)) :
    ∃ m : ℕ, 0 < m ∧ m < 497 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 497 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_498 (hr : 498 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 498)) :
    ∃ m : ℕ, 0 < m ∧ m < 498 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 498 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_499 (hr : 499 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 499)) :
    ∃ m : ℕ, 0 < m ∧ m < 499 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 499 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_500 (hr : 500 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 500)) :
    ∃ m : ℕ, 0 < m ∧ m < 500 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 500 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_501 (hr : 501 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 501)) :
    ∃ m : ℕ, 0 < m ∧ m < 501 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 501 = step^[j] m :=
  by
  refine ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, 1, 52, ?_⟩
  exact ((by decide : step^[1] 501 = 507)).trans ((step_trans (step_trans (by decide : step^[15] 3 = 114) (by decide : step^[15] 114 = 237)) (step_trans (by decide : step^[15] 237 = 420) (by decide : step^[7] 420 = 507)))).symm
private theorem exists_502 (hr : 502 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 502)) :
    ∃ m : ℕ, 0 < m ∧ m < 502 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 502 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_503 (hr : 503 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 503)) :
    ∃ m : ℕ, 0 < m ∧ m < 503 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 503 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_504 (hr : 504 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 504)) :
    ∃ m : ℕ, 0 < m ∧ m < 504 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 504 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_505 (hr : 505 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 505)) :
    ∃ m : ℕ, 0 < m ∧ m < 505 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 505 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_506 (hr : 506 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 506)) :
    ∃ m : ℕ, 0 < m ∧ m < 506 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 506 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_507 (hr : 507 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 507)) :
    ∃ m : ℕ, 0 < m ∧ m < 507 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 507 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_508 (hr : 508 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 508)) :
    ∃ m : ℕ, 0 < m ∧ m < 508 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 508 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_509 (hr : 509 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 509)) :
    ∃ m : ℕ, 0 < m ∧ m < 509 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 509 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_510 (hr : 510 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 510)) :
    ∃ m : ℕ, 0 < m ∧ m < 510 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 510 = step^[j] m :=
  absurd (show step 489 = 510 by decide) (hs 489)
private theorem exists_511 (hr : 511 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 511)) :
    ∃ m : ℕ, 0 < m ∧ m < 511 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 511 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_512 (hr : 512 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 512)) :
    ∃ m : ℕ, 0 < m ∧ m < 512 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 512 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_513 (hr : 513 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 513)) :
    ∃ m : ℕ, 0 < m ∧ m < 513 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 513 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_514 (hr : 514 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 514)) :
    ∃ m : ℕ, 0 < m ∧ m < 514 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 514 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_515 (hr : 515 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 515)) :
    ∃ m : ℕ, 0 < m ∧ m < 515 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 515 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_516 (hr : 516 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 516)) :
    ∃ m : ℕ, 0 < m ∧ m < 516 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 516 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_517 (hr : 517 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 517)) :
    ∃ m : ℕ, 0 < m ∧ m < 517 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 517 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_518 (hr : 518 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 518)) :
    ∃ m : ℕ, 0 < m ∧ m < 518 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 518 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_519 (hr : 519 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 519)) :
    ∃ m : ℕ, 0 < m ∧ m < 519 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 519 = step^[j] m :=
  absurd (show step 498 = 519 by decide) (hs 498)
private theorem exists_520 (hr : 520 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 520)) :
    ∃ m : ℕ, 0 < m ∧ m < 520 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 520 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_521 (hr : 521 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 521)) :
    ∃ m : ℕ, 0 < m ∧ m < 521 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 521 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_522 (hr : 522 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 522)) :
    ∃ m : ℕ, 0 < m ∧ m < 522 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 522 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_523 (hr : 523 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 523)) :
    ∃ m : ℕ, 0 < m ∧ m < 523 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 523 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_524 (hr : 524 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 524)) :
    ∃ m : ℕ, 0 < m ∧ m < 524 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 524 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_525 (hr : 525 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 525)) :
    ∃ m : ℕ, 0 < m ∧ m < 525 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 525 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_526 (hr : 526 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 526)) :
    ∃ m : ℕ, 0 < m ∧ m < 526 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 526 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_527 (hr : 527 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 527)) :
    ∃ m : ℕ, 0 < m ∧ m < 527 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 527 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_528 (hr : 528 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 528)) :
    ∃ m : ℕ, 0 < m ∧ m < 528 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 528 = step^[j] m :=
  absurd (show step 516 = 528 by decide) (hs 516)
private theorem exists_529 (hr : 529 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 529)) :
    ∃ m : ℕ, 0 < m ∧ m < 529 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 529 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_530 (hr : 530 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 530)) :
    ∃ m : ℕ, 0 < m ∧ m < 530 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 530 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_531 (hr : 531 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 531)) :
    ∃ m : ℕ, 0 < m ∧ m < 531 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 531 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_532 (hr : 532 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 532)) :
    ∃ m : ℕ, 0 < m ∧ m < 532 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 532 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_533 (hr : 533 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 533)) :
    ∃ m : ℕ, 0 < m ∧ m < 533 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 533 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_534 (hr : 534 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 534)) :
    ∃ m : ℕ, 0 < m ∧ m < 534 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 534 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_535 (hr : 535 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 535)) :
    ∃ m : ℕ, 0 < m ∧ m < 535 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 535 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_536 (hr : 536 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 536)) :
    ∃ m : ℕ, 0 < m ∧ m < 536 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 536 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_537 (hr : 537 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 537)) :
    ∃ m : ℕ, 0 < m ∧ m < 537 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 537 = step^[j] m :=
  absurd (show step 525 = 537 by decide) (hs 525)
private theorem exists_538 (hr : 538 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 538)) :
    ∃ m : ℕ, 0 < m ∧ m < 538 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 538 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_539 (hr : 539 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 539)) :
    ∃ m : ℕ, 0 < m ∧ m < 539 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 539 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_540 (hr : 540 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 540)) :
    ∃ m : ℕ, 0 < m ∧ m < 540 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 540 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_541 (hr : 541 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 541)) :
    ∃ m : ℕ, 0 < m ∧ m < 541 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 541 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_542 (hr : 542 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 542)) :
    ∃ m : ℕ, 0 < m ∧ m < 542 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 542 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_543 (hr : 543 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 543)) :
    ∃ m : ℕ, 0 < m ∧ m < 543 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 543 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_544 (hr : 544 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 544)) :
    ∃ m : ℕ, 0 < m ∧ m < 544 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 544 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_545 (hr : 545 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 545)) :
    ∃ m : ℕ, 0 < m ∧ m < 545 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 545 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_546 (hr : 546 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 546)) :
    ∃ m : ℕ, 0 < m ∧ m < 546 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 546 = step^[j] m :=
  absurd (show step 534 = 546 by decide) (hs 534)
private theorem exists_547 (hr : 547 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 547)) :
    ∃ m : ℕ, 0 < m ∧ m < 547 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 547 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_548 (hr : 548 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 548)) :
    ∃ m : ℕ, 0 < m ∧ m < 548 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 548 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_549 (hr : 549 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 549)) :
    ∃ m : ℕ, 0 < m ∧ m < 549 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 549 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_550 (hr : 550 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 550)) :
    ∃ m : ℕ, 0 < m ∧ m < 550 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 550 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_551 (hr : 551 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 551)) :
    ∃ m : ℕ, 0 < m ∧ m < 551 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 551 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_552 (hr : 552 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 552)) :
    ∃ m : ℕ, 0 < m ∧ m < 552 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 552 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_553 (hr : 553 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 553)) :
    ∃ m : ℕ, 0 < m ∧ m < 553 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 553 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_554 (hr : 554 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 554)) :
    ∃ m : ℕ, 0 < m ∧ m < 554 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 554 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_555 (hr : 555 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 555)) :
    ∃ m : ℕ, 0 < m ∧ m < 555 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 555 = step^[j] m :=
  absurd (show step 543 = 555 by decide) (hs 543)
private theorem exists_556 (hr : 556 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 556)) :
    ∃ m : ℕ, 0 < m ∧ m < 556 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 556 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_557 (hr : 557 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 557)) :
    ∃ m : ℕ, 0 < m ∧ m < 557 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 557 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_558 (hr : 558 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 558)) :
    ∃ m : ℕ, 0 < m ∧ m < 558 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 558 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_559 (hr : 559 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 559)) :
    ∃ m : ℕ, 0 < m ∧ m < 559 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 559 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_560 (hr : 560 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 560)) :
    ∃ m : ℕ, 0 < m ∧ m < 560 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 560 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_561 (hr : 561 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 561)) :
    ∃ m : ℕ, 0 < m ∧ m < 561 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 561 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_562 (hr : 562 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 562)) :
    ∃ m : ℕ, 0 < m ∧ m < 562 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 562 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_563 (hr : 563 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 563)) :
    ∃ m : ℕ, 0 < m ∧ m < 563 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 563 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_564 (hr : 564 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 564)) :
    ∃ m : ℕ, 0 < m ∧ m < 564 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 564 = step^[j] m :=
  absurd (show step 552 = 564 by decide) (hs 552)
private theorem exists_565 (hr : 565 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 565)) :
    ∃ m : ℕ, 0 < m ∧ m < 565 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 565 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_566 (hr : 566 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 566)) :
    ∃ m : ℕ, 0 < m ∧ m < 566 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 566 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_567 (hr : 567 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 567)) :
    ∃ m : ℕ, 0 < m ∧ m < 567 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 567 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_568 (hr : 568 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 568)) :
    ∃ m : ℕ, 0 < m ∧ m < 568 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 568 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_569 (hr : 569 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 569)) :
    ∃ m : ℕ, 0 < m ∧ m < 569 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 569 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_570 (hr : 570 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 570)) :
    ∃ m : ℕ, 0 < m ∧ m < 570 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 570 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_571 (hr : 571 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 571)) :
    ∃ m : ℕ, 0 < m ∧ m < 571 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 571 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_572 (hr : 572 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 572)) :
    ∃ m : ℕ, 0 < m ∧ m < 572 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 572 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_573 (hr : 573 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 573)) :
    ∃ m : ℕ, 0 < m ∧ m < 573 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 573 = step^[j] m :=
  absurd (show step 561 = 573 by decide) (hs 561)
private theorem exists_574 (hr : 574 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 574)) :
    ∃ m : ℕ, 0 < m ∧ m < 574 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 574 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_575 (hr : 575 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 575)) :
    ∃ m : ℕ, 0 < m ∧ m < 575 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 575 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_576 (hr : 576 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 576)) :
    ∃ m : ℕ, 0 < m ∧ m < 576 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 576 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_577 (hr : 577 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 577)) :
    ∃ m : ℕ, 0 < m ∧ m < 577 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 577 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_578 (hr : 578 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 578)) :
    ∃ m : ℕ, 0 < m ∧ m < 578 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 578 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_579 (hr : 579 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 579)) :
    ∃ m : ℕ, 0 < m ∧ m < 579 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 579 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_580 (hr : 580 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 580)) :
    ∃ m : ℕ, 0 < m ∧ m < 580 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 580 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_581 (hr : 581 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 581)) :
    ∃ m : ℕ, 0 < m ∧ m < 581 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 581 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_582 (hr : 582 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 582)) :
    ∃ m : ℕ, 0 < m ∧ m < 582 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 582 = step^[j] m :=
  absurd (show step 570 = 582 by decide) (hs 570)
private theorem exists_583 (hr : 583 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 583)) :
    ∃ m : ℕ, 0 < m ∧ m < 583 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 583 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_584 (hr : 584 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 584)) :
    ∃ m : ℕ, 0 < m ∧ m < 584 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 584 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_585 (hr : 585 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 585)) :
    ∃ m : ℕ, 0 < m ∧ m < 585 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 585 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_586 (hr : 586 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 586)) :
    ∃ m : ℕ, 0 < m ∧ m < 586 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 586 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_587 (hr : 587 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 587)) :
    ∃ m : ℕ, 0 < m ∧ m < 587 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 587 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_588 (hr : 588 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 588)) :
    ∃ m : ℕ, 0 < m ∧ m < 588 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 588 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_589 (hr : 589 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 589)) :
    ∃ m : ℕ, 0 < m ∧ m < 589 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 589 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_590 (hr : 590 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 590)) :
    ∃ m : ℕ, 0 < m ∧ m < 590 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 590 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_591 (hr : 591 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 591)) :
    ∃ m : ℕ, 0 < m ∧ m < 591 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 591 = step^[j] m :=
  by
  refine ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, 9, 66, ?_⟩
  exact ((by decide : step^[9] 591 = 723)).trans ((step_trans (step_trans (step_trans (by decide : step^[15] 3 = 114) (by decide : step^[15] 114 = 237)) (step_trans (by decide : step^[15] 237 = 420) (by decide : step^[15] 420 = 624))) (by decide : step^[6] 624 = 723))).symm
private theorem exists_592 (hr : 592 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 592)) :
    ∃ m : ℕ, 0 < m ∧ m < 592 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 592 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_593 (hr : 593 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 593)) :
    ∃ m : ℕ, 0 < m ∧ m < 593 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 593 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_594 (hr : 594 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 594)) :
    ∃ m : ℕ, 0 < m ∧ m < 594 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 594 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_595 (hr : 595 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 595)) :
    ∃ m : ℕ, 0 < m ∧ m < 595 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 595 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_596 (hr : 596 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 596)) :
    ∃ m : ℕ, 0 < m ∧ m < 596 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 596 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_597 (hr : 597 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 597)) :
    ∃ m : ℕ, 0 < m ∧ m < 597 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 597 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_598 (hr : 598 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 598)) :
    ∃ m : ℕ, 0 < m ∧ m < 598 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 598 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_599 (hr : 599 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 599)) :
    ∃ m : ℕ, 0 < m ∧ m < 599 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 599 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_600 (hr : 600 % 9 = 6) (hs : (∀ y : ℕ, step y ≠ 600)) :
    ∃ m : ℕ, 0 < m ∧ m < 600 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 600 = step^[j] m :=
  absurd (show step 579 = 600 by decide) (hs 579)

private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) (h0 : n % 9 = 6) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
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
  · exact exists_472 h0 h1
  · exact exists_473 h0 h1
  · exact exists_474 h0 h1
  · exact exists_475 h0 h1
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) (h0 : n % 9 = 6) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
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
  · exact exists_497 h0 h1
  · exact exists_498 h0 h1
  · exact exists_499 h0 h1
  · exact exists_500 h0 h1
private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : n % 9 = 6) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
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
  · exact exists_522 h0 h1
  · exact exists_523 h0 h1
  · exact exists_524 h0 h1
  · exact exists_525 h0 h1
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : n % 9 = 6) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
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
  · exact exists_547 h0 h1
  · exact exists_548 h0 h1
  · exact exists_549 h0 h1
  · exact exists_550 h0 h1
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : n % 9 = 6) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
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
  · exact exists_572 h0 h1
  · exact exists_573 h0 h1
  · exact exists_574 h0 h1
  · exact exists_575 h0 h1
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : n % 9 = 6) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_576 h0 h1
  · exact exists_577 h0 h1
  · exact exists_578 h0 h1
  · exact exists_579 h0 h1
  · exact exists_580 h0 h1
  · exact exists_581 h0 h1
  · exact exists_582 h0 h1
  · exact exists_583 h0 h1
  · exact exists_584 h0 h1
  · exact exists_585 h0 h1
  · exact exists_586 h0 h1
  · exact exists_587 h0 h1
  · exact exists_588 h0 h1
  · exact exists_589 h0 h1
  · exact exists_590 h0 h1
  · exact exists_591 h0 h1
  · exact exists_592 h0 h1
  · exact exists_593 h0 h1
  · exact exists_594 h0 h1
  · exact exists_595 h0 h1
  · exact exists_596 h0 h1
  · exact exists_597 h0 h1
  · exact exists_598 h0 h1
  · exact exists_599 h0 h1
  · exact exists_600 h0 h1

private theorem of_range (n : ℕ) (hlo : 451 ≤ n) (hN : n ≤ 600) (h0 : n % 9 = 6) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  rcases Nat.lt_or_ge n 476 with h476 | h476
  · exact block_451_475 n hlo (Nat.lt_succ_iff.mp h476) h0 h1
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact block_476_500 n h476 (Nat.lt_succ_iff.mp h501) h0 h1
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n h501 (Nat.lt_succ_iff.mp h526) h0 h1
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551) h0 h1
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576) h0 h1
  exact block_576_600 n h576 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 600 → n % 9 = 6 → (∀ y : ℕ, step y ≠ n) → ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m

def H2 : Prop := ∀ n : ℕ, 600 < n → n % 9 = 6 → (∀ y : ℕ, step y ≠ n) → ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 451 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a230107_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a230107_R1_H2_R1_H3_R1_H2_R1
